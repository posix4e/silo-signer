import MkBoot.Sha1

/-! # Android boot image, header version 2 (`MkBoot.BootImgV2`)

The Rabbit R1 (MediaTek MT6765) boots a `boot_img_hdr_v2` image, not the v4 one the Pixel takes
(`MkBoot.BootImg`). Version 2 differs in ways that matter here:

- the page size is a header field (2,048 bytes on the R1), not a fixed 4,096;
- the header says where in memory the kernel, ramdisk and device tree go;
- the device tree travels inside the image, after the kernel and ramdisk;
- the header holds an `id`, the SHA-1 of the payloads, each followed by its length.

Layout (AOSP `bootimg.h`), all integers little-endian:

    0     magic "ANDROID!"            48    name[16]
    8     kernel_size, kernel_addr    64    cmdline[512]
    16    ramdisk_size, ramdisk_addr  576   id[32]
    24    second_size, second_addr    608   extra_cmdline[1024]
    32    tags_addr                   1632  recovery_dtbo_size, recovery_dtbo_offset (u64)
    36    page_size                   1644  header_size (1660)
    40    header_version (2)          1648  dtb_size, dtb_addr (u64)
    44    os_version

then, each starting on a page boundary: kernel, ramdisk, second, recovery dtbo, dtb. -/

namespace MkBoot.BootImgV2

def bootMagic : ByteArray := "ANDROID!".toUTF8
def headerSize : Nat := 1660
def nameSize : Nat := 16
def cmdlineSize : Nat := 512
def idSize : Nat := 32
def extraCmdlineSize : Nat := 1024

private def alignUp (n align : Nat) : Nat :=
  ((n + align - 1) / align) * align

private def pushU32Le (b : ByteArray) (v : Nat) : ByteArray :=
  b.push (v &&& 0xff).toUInt8
   |>.push ((v >>> 8) &&& 0xff).toUInt8
   |>.push ((v >>> 16) &&& 0xff).toUInt8
   |>.push ((v >>> 24) &&& 0xff).toUInt8

private def pushU64Le (b : ByteArray) (v : Nat) : ByteArray :=
  pushU32Le (pushU32Le b (v &&& 0xffffffff)) (v >>> 32)

private def readU32Le (b : ByteArray) (off : Nat) : Nat :=
  if off + 4 ≤ b.size then
    (b.get! off).toNat |||
    ((b.get! (off + 1)).toNat <<< 8) |||
    ((b.get! (off + 2)).toNat <<< 16) |||
    ((b.get! (off + 3)).toNat <<< 24)
  else 0

private def readU64Le (b : ByteArray) (off : Nat) : Nat :=
  readU32Le b off ||| (readU32Le b (off + 4) <<< 32)

private def readBe32 (b : ByteArray) (off : Nat) : Nat :=
  if off + 4 ≤ b.size then
    ((b.get! off).toNat <<< 24) |||
    ((b.get! (off + 1)).toNat <<< 16) |||
    ((b.get! (off + 2)).toNat <<< 8) |||
    (b.get! (off + 3)).toNat
  else 0

/-- `n` zero bytes, built in 4 KiB pieces so that megabytes of padding stay cheap. -/
def zeros (n : Nat) : ByteArray := Id.run do
  let chunk := ByteArray.mk (Array.replicate 4096 0)
  let mut out := ByteArray.empty
  for _ in [0:n / 4096] do
    out := out ++ chunk
  return out ++ chunk.extract 0 (n % 4096)

private def padTo (b : ByteArray) (size : Nat) : ByteArray :=
  if b.size ≥ size then b else b ++ zeros (size - b.size)

/-- The bytes of a fixed-size header text field, up to its first NUL. -/
private def fieldText (raw : ByteArray) (off size : Nat) : Except String String := do
  let mut bytes := ByteArray.empty
  for i in [0:size] do
    let c := raw.get! (off + i)
    if c == 0 then break
    bytes := bytes.push c
  match String.fromUTF8? bytes with
  | some s => return s
  | none => throw s!"header text field at offset {off} is not UTF-8"

structure BootImgV2 where
  kernel : ByteArray
  ramdisk : ByteArray := ByteArray.empty
  second : ByteArray := ByteArray.empty
  recoveryDtbo : ByteArray := ByteArray.empty
  dtb : ByteArray := ByteArray.empty
  kernelAddr : Nat
  ramdiskAddr : Nat
  secondAddr : Nat := 0
  tagsAddr : Nat
  dtbAddr : Nat
  pageSize : Nat := 2048
  osVersion : Nat := 0
  name : String := ""
  cmdline : String := ""
  extraCmdline : String := ""
  deriving BEq, Inhabited

/-- The header's `id` field, as AOSP `mkbootimg` computes it: SHA-1 over each payload followed by its
length as a little-endian 32-bit number, in image order, padded with zeros to 32 bytes. -/
def imageId (img : BootImgV2) : ByteArray :=
  let part (b : ByteArray) : ByteArray := pushU32Le b b.size
  let all := part img.kernel ++ part img.ramdisk ++ part img.second ++ part img.recoveryDtbo ++ part img.dtb
  padTo (Sha1.sha1 all) idSize

/-- How many bytes `pack` writes for this image: the header page and each payload rounded up to a page. -/
def packedSize (img : BootImgV2) : Nat :=
  img.pageSize + alignUp img.kernel.size img.pageSize + alignUp img.ramdisk.size img.pageSize +
    alignUp img.second.size img.pageSize + alignUp img.recoveryDtbo.size img.pageSize +
    alignUp img.dtb.size img.pageSize

/-- Packs a `BootImgV2` into `boot_img_hdr_v2` bytes. -/
def pack (img : BootImgV2) : Except String ByteArray := do
  let page := img.pageSize
  if page < headerSize then throw s!"page size {page} is smaller than the {headerSize}-byte header"
  if img.name.utf8ByteSize > nameSize then throw "name is longer than 16 bytes"
  if img.cmdline.utf8ByteSize ≥ cmdlineSize then throw "cmdline does not fit in 512 bytes with its NUL"
  if img.extraCmdline.utf8ByteSize ≥ extraCmdlineSize then throw "extra cmdline does not fit in 1024 bytes with its NUL"
  for (what, v) in [("kernel size", img.kernel.size), ("ramdisk size", img.ramdisk.size),
      ("second size", img.second.size), ("recovery dtbo size", img.recoveryDtbo.size),
      ("dtb size", img.dtb.size), ("kernel address", img.kernelAddr), ("ramdisk address", img.ramdiskAddr),
      ("second address", img.secondAddr), ("tags address", img.tagsAddr), ("os version", img.osVersion),
      ("page size", page)] do
    if v ≥ 4294967296 then throw s!"{what} does not fit in 32 bits"
  let kPages := alignUp img.kernel.size page
  let rPages := alignUp img.ramdisk.size page
  let sPages := alignUp img.second.size page
  let recoveryDtboOffset := if img.recoveryDtbo.size == 0 then 0 else page + kPages + rPages + sPages
  let mut hdr := bootMagic
  hdr := pushU32Le hdr img.kernel.size
  hdr := pushU32Le hdr img.kernelAddr
  hdr := pushU32Le hdr img.ramdisk.size
  hdr := pushU32Le hdr img.ramdiskAddr
  hdr := pushU32Le hdr img.second.size
  hdr := pushU32Le hdr img.secondAddr
  hdr := pushU32Le hdr img.tagsAddr
  hdr := pushU32Le hdr page
  hdr := pushU32Le hdr 2
  hdr := pushU32Le hdr img.osVersion
  hdr := hdr ++ padTo img.name.toUTF8 nameSize
  hdr := hdr ++ padTo img.cmdline.toUTF8 cmdlineSize
  hdr := hdr ++ imageId img
  hdr := hdr ++ padTo img.extraCmdline.toUTF8 extraCmdlineSize
  hdr := pushU32Le hdr img.recoveryDtbo.size
  hdr := pushU64Le hdr recoveryDtboOffset
  hdr := pushU32Le hdr headerSize
  hdr := pushU32Le hdr img.dtb.size
  hdr := pushU64Le hdr img.dtbAddr
  if hdr.size != headerSize then throw s!"internal: built a {hdr.size}-byte header"
  let paged (b : ByteArray) : ByteArray := padTo b (alignUp b.size page)
  return padTo hdr page ++ paged img.kernel ++ paged img.ramdisk ++ paged img.second ++
    paged img.recoveryDtbo ++ paged img.dtb

/-- The `id` field as stored in a packed image. -/
def storedId (raw : ByteArray) : ByteArray :=
  raw.extract 576 (576 + idSize)

/-- Parses a `boot_img_hdr_v2` image. `raw` may be a whole partition: anything after the last payload
(padding, a verified-boot footer) is ignored. -/
def parse (raw : ByteArray) : Except String BootImgV2 := do
  if raw.size < headerSize then throw "boot image shorter than a v2 header"
  if raw.extract 0 8 != bootMagic then throw "boot image missing ANDROID! magic"
  let version := readU32Le raw 40
  if version != 2 then throw s!"expected boot image header v2, got v{version}"
  if readU32Le raw 1644 != headerSize then throw s!"unexpected v2 header_size {readU32Le raw 1644}"
  let page := readU32Le raw 36
  if page < headerSize || page > 65536 then throw s!"unreasonable page size {page}"
  let kSize := readU32Le raw 8
  let rSize := readU32Le raw 16
  let sSize := readU32Le raw 24
  let rdSize := readU32Le raw 1632
  let dSize := readU32Le raw 1648
  let kOff := page
  let rOff := kOff + alignUp kSize page
  let sOff := rOff + alignUp rSize page
  let rdOff := sOff + alignUp sSize page
  let dOff := rdOff + alignUp rdSize page
  if dOff + alignUp dSize page > raw.size then throw "boot image is shorter than its header says"
  if rdSize != 0 && readU64Le raw 1636 != rdOff then throw "recovery dtbo offset does not match the layout"
  return {
    kernel := raw.extract kOff (kOff + kSize)
    ramdisk := raw.extract rOff (rOff + rSize)
    second := raw.extract sOff (sOff + sSize)
    recoveryDtbo := raw.extract rdOff (rdOff + rdSize)
    dtb := raw.extract dOff (dOff + dSize)
    kernelAddr := readU32Le raw 12
    ramdiskAddr := readU32Le raw 20
    secondAddr := readU32Le raw 28
    tagsAddr := readU32Le raw 32
    dtbAddr := readU64Le raw 1652
    pageSize := page
    osVersion := readU32Le raw 44
    name := (← fieldText raw 48 nameSize)
    cmdline := (← fieldText raw 64 cmdlineSize)
    extraCmdline := (← fieldText raw 608 extraCmdlineSize)
  }

/-- The first device tree in a boot image's `dtb` payload. MediaTek wraps the tree in an Android DT
table (`0xd7b7ab1e`: a 32-byte header, then 32-byte entries of size and offset); a bare tree
(`0xd00dfeed`) is returned as it is. -/
def firstDeviceTree (dtb : ByteArray) : Except String ByteArray := do
  if readBe32 dtb 0 == 0xd00dfeed then return dtb
  if readBe32 dtb 0 != 0xd7b7ab1e then throw "dtb payload is neither a device tree nor a DT table"
  if readBe32 dtb 16 == 0 then throw "DT table has no entries"
  let entry := readBe32 dtb 20
  let size := readBe32 dtb entry
  let off := readBe32 dtb (entry + 4)
  if entry + 32 > dtb.size || off + size > dtb.size then throw "DT table entry is out of bounds"
  let tree := dtb.extract off (off + size)
  if readBe32 tree 0 != 0xd00dfeed then throw "DT table entry is not a device tree"
  return tree

/-- An empty `newc` cpio archive, padded to 512 bytes: a ramdisk with nothing in it. The R1's
bootloader has an assertion that the ramdisk is not empty, and nothing on the device reads this one. -/
def emptyRamdisk : ByteArray :=
  let hdr := "070701" ++ "00000000" ++ "00000000" ++ "00000000" ++ "00000000" ++ "00000001" ++
    "00000000" ++ "00000000" ++ "00000000" ++ "00000000" ++ "00000000" ++ "00000000" ++
    "0000000B" ++ "00000000" ++ "TRAILER!!!"
  padTo hdr.toUTF8 512

end MkBoot.BootImgV2
