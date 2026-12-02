import MkBoot.ElfToImage
import MkBoot.BootImg
import MkBoot.BootImgV2
import MkBoot.Gzip
import MkBoot.Avb2

/-! # Pure-Lean Bare-Metal Image & AVB2 Packager CLI (`mkboot`)

Subcommands:
- `mkboot image <in.elf> <out.Image>`
  Flattens an AArch64 ELF executable into a raw Linux ARM64 `Image` (zero `objcopy`).
- `mkboot pack <in.Image> <key.pem> <pub.pem> <out-boot.img> <out-vbmeta.img> <out-avb_pkmd.bin> [cmdline]`
  Packs AOSP `boot_img_hdr_v4`, signs AVB2 `vbmeta.img` + `avb_pkmd.bin`, and cryptographically
  self-verifies every invariant!
- `mkboot pack-v2 <in.Image> <stock-boot.img> <key.pem> <pub.pem> <out-boot.img> [cmdline]`
  Packs a `boot_img_hdr_v2` partition image for a device whose stock boot image is `stock-boot.img`
  (the Rabbit R1). The page size, load addresses, OS version, device tree and partition size are
  taken from the stock image; the kernel is `in.Image` in a gzip wrapper; the ramdisk is an empty
  archive; `cmdline` is added after the stock image's own. The result ends in an AVB hash footer
  signed with `key.pem`, and every part is read back and checked before anything is written.
- `mkboot check-v2 <boot.img>`
  Parses a `boot_img_hdr_v2` image and packs it again. Passes only if the result is byte for byte
  the original, header `id` included.
- `mkboot dtb <boot.img | dtbo.img> <out.dtb>`
  Writes out the first device tree in a `boot_img_hdr_v2` image, or in an Android DT table image
  such as `dtbo.img`. -/

open MkBoot

private def hex (n : Nat) : String :=
  "0x" ++ String.ofList (Nat.toDigits 16 n)

private def packV2 (imgPath stockPath keyPem pubPem bootOut : String) (extra : List String) : IO UInt32 := do
  let kernelImage ← IO.FS.readBinFile imgPath
  let stockRaw ← IO.FS.readBinFile stockPath
  let stock ← match BootImgV2.parse stockRaw with
    | .ok s => pure s
    | .error e =>
      IO.eprintln s!"mkboot pack-v2 FAILED: stock image {stockPath}: {e}"
      return 1
  let partitionSize := stockRaw.size
  let kernel := Gzip.gzipStored kernelImage
  let cmdline := String.intercalate " " (stock.cmdline :: extra.filter (· != ""))
  let img : BootImgV2.BootImgV2 := { stock with
    kernel, ramdisk := BootImgV2.emptyRamdisk, second := ByteArray.empty,
    recoveryDtbo := ByteArray.empty, cmdline }
  let packed ← match BootImgV2.pack img with
    | .ok p => pure p
    | .error e =>
      IO.eprintln s!"mkboot pack-v2 FAILED: {e}"
      return 1
  -- Read everything back before trusting it.
  match BootImgV2.parse packed with
  | .error e =>
    IO.eprintln s!"mkboot pack-v2 self-check FAILED: {e}"
    return 1
  | .ok back =>
    if back != img then
      IO.eprintln "mkboot pack-v2 self-check FAILED: the packed image does not parse back to what was packed"
      return 1
    match Gzip.gunzipStored back.kernel with
    | .error e =>
      IO.eprintln s!"mkboot pack-v2 self-check FAILED: kernel gzip: {e}"
      return 1
    | .ok plain =>
      if plain != kernelImage then
        IO.eprintln "mkboot pack-v2 self-check FAILED: the gzip wrapper does not hold the Image"
        return 1
  let (vbmeta, _) ← Avb2.signVbmeta "boot" packed keyPem
  let partition ← match Avb2.addHashFooter packed vbmeta partitionSize with
    | .ok p => pure p
    | .error e =>
      IO.eprintln s!"mkboot pack-v2 FAILED: {e}"
      return 1
  let footer ← match Avb2.parseFooter partition with
    | .ok f => pure f
    | .error e =>
      IO.eprintln s!"mkboot pack-v2 self-check FAILED: {e}"
      return 1
  let signedImage := partition.extract 0 footer.originalImageSize
  let signedVbmeta := partition.extract footer.vbmetaOffset (footer.vbmetaOffset + footer.vbmetaSize)
  if signedImage != packed || partition.size != partitionSize then
    IO.eprintln "mkboot pack-v2 self-check FAILED: the footer does not describe the packed image"
    return 1
  match ← Avb2.verifyVbmeta signedVbmeta signedImage pubPem with
  | .error e =>
    IO.eprintln s!"mkboot pack-v2 AVB2 self-verify FAILED: {e}"
    return 1
  | .ok msg =>
    IO.FS.writeBinFile bootOut partition
    IO.println s!"mkboot: {msg}"
    IO.println s!"mkboot: boot_img_hdr_v2, page {img.pageSize}, kernel {kernelImage.size}B as gzip {kernel.size}B at {hex img.kernelAddr}, dtb {img.dtb.size}B at {hex img.dtbAddr}"
    IO.println s!"mkboot: cmdline: {cmdline}"
    IO.println s!"mkboot: wrote {bootOut} ({partition.size}B: image {packed.size}B, vbmeta at {hex footer.vbmetaOffset}, AVB footer at the end)"
    return 0

private def checkV2 (path : String) : IO UInt32 := do
  let raw ← IO.FS.readBinFile path
  match BootImgV2.parse raw with
  | .error e =>
    IO.eprintln s!"mkboot check-v2 FAILED: {e}"
    return 1
  | .ok img =>
    IO.println s!"mkboot: {path}: boot_img_hdr_v2, page {img.pageSize}"
    IO.println s!"mkboot:   kernel {img.kernel.size}B at {hex img.kernelAddr}, ramdisk {img.ramdisk.size}B at {hex img.ramdiskAddr}"
    IO.println s!"mkboot:   dtb {img.dtb.size}B at {hex img.dtbAddr}, tags at {hex img.tagsAddr}, os_version {hex img.osVersion}"
    IO.println s!"mkboot:   cmdline: {img.cmdline}"
    match BootImgV2.pack img with
    | .error e =>
      IO.eprintln s!"mkboot check-v2 FAILED: could not pack it again: {e}"
      return 1
    | .ok packed =>
      if BootImgV2.storedId raw != BootImgV2.imageId img then
        IO.eprintln "mkboot check-v2 FAILED: the header id is not the SHA-1 of the payloads"
        return 1
      if packed.size > raw.size || raw.extract 0 packed.size != packed then
        IO.eprintln "mkboot check-v2 FAILED: packing the parsed image again gives different bytes"
        return 1
      IO.println s!"mkboot:   packed again: {packed.size} bytes, identical to the original, header id included"
      match Avb2.parseFooter raw with
      | .error _ => IO.println "mkboot:   no AVB footer"
      | .ok f =>
        if f.originalImageSize != packed.size then
          IO.eprintln s!"mkboot check-v2 FAILED: AVB footer says the image is {f.originalImageSize}B, the header says {packed.size}B"
          return 1
        IO.println s!"mkboot:   AVB footer: image {f.originalImageSize}B, vbmeta {f.vbmetaSize}B at {hex f.vbmetaOffset}"
      return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | ["image", elfPath, outPath] =>
    let elf ← IO.FS.readBinFile elfPath
    match ElfToImage.flatten elf with
    | .error e =>
      IO.eprintln s!"mkboot image FAILED: {e}"
      return 1
    | .ok img =>
      IO.FS.writeBinFile outPath img
      IO.println s!"mkboot: wrote flat ARM64 Image {outPath} ({img.size} bytes, ARM\\x64 header verified)"
      return 0
  | "pack" :: imgPath :: keyPem :: pubPem :: bootOut :: vbmetaOut :: pkmdOut :: rest =>
    let cmdline := String.intercalate " " rest
    let kernel ← IO.FS.readBinFile imgPath
    let bootImg := BootImg.packV4 { kernel, cmdline }
    match BootImg.parseV4 bootImg with
    | .error e =>
      IO.eprintln s!"mkboot boot.img self-check FAILED: {e}"
      return 1
    | .ok _ => pure ()
    let (vbmeta, pkmd) ← Avb2.signVbmeta "boot" bootImg keyPem
    match ← Avb2.verifyVbmeta vbmeta bootImg pubPem with
    | .error e =>
      IO.eprintln s!"mkboot AVB2 self-verify FAILED: {e}"
      return 1
    | .ok msg =>
      IO.FS.writeBinFile bootOut bootImg
      IO.FS.writeBinFile vbmetaOut vbmeta
      IO.FS.writeBinFile pkmdOut pkmd
      IO.println s!"mkboot: {msg}"
      IO.println s!"mkboot: wrote {bootOut} ({bootImg.size}B), {vbmetaOut} ({vbmeta.size}B), {pkmdOut} ({pkmd.size}B)"
      return 0
  | "pack-v2" :: imgPath :: stockPath :: keyPem :: pubPem :: bootOut :: rest =>
    packV2 imgPath stockPath keyPem pubPem bootOut rest
  | ["check-v2", path] => checkV2 path
  | ["dtb", path, outPath] =>
    let raw ← IO.FS.readBinFile path
    let table := if raw.extract 0 8 == BootImgV2.bootMagic then (BootImgV2.parse raw).map (·.dtb) else .ok raw
    match table >>= BootImgV2.firstDeviceTree with
    | .error e =>
      IO.eprintln s!"mkboot dtb FAILED: {e}"
      return 1
    | .ok tree =>
      IO.FS.writeBinFile outPath tree
      IO.println s!"mkboot: wrote {outPath} ({tree.size} bytes)"
      return 0
  | _ =>
    IO.eprintln "usage:"
    IO.eprintln "  mkboot image <in.elf> <out.Image>"
    IO.eprintln "  mkboot pack <in.Image> <key.pem> <pub.pem> <boot.img> <vbmeta.img> <avb_pkmd.bin> [cmdline]"
    IO.eprintln "  mkboot pack-v2 <in.Image> <stock-boot.img> <key.pem> <pub.pem> <boot.img> [cmdline]"
    IO.eprintln "  mkboot check-v2 <boot.img>"
    IO.eprintln "  mkboot dtb <boot.img | dtbo.img> <out.dtb>"
    return 2
