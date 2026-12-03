import MkBoot.ElfToImage
import MkBoot.BootImg
import MkBoot.BootImgV2
import MkBoot.Sha1
import MkBoot.Gzip
import MkBoot.Avb2
import Kernel.VaultStore
import Kernel.Wire
import Kernel.Fdt
import Kernel.GpioKeys

/-! # Pure-Lean Boot Image v4, AVB2 & Bare-Metal Kernel Subsystems Test Suite (`boot-img-test`)

Tests:
0. What the Rabbit R1's `boot_img_hdr_v2` image is made of: SHA-1 for the header `id`, the gzip
   wrapper (read back here and by the system's `gzip`), the v2 header, and the AVB hash footer.
1. AOSP `boot_img_hdr_v4` pack/parse round-trip (zero ramdisk, cmdline preservation).
2. RSA-4096 AVB2 `vbmeta.img` + `avb_pkmd.bin` generation, cryptographic verification, AND
   1-byte tamper rejection on BOTH `boot.img` AND `vbmeta.img`!
3. End-to-end executable verification of `Kernel.VaultStore` (2-slot torn write & wipe),
   `Kernel.Wire` (CRC-32 round-trip & tamper rejection), and `Kernel.GpioKeys` debounce! -/

open MkBoot Kernel

private def expect (name : String) (ok : Bool) (detail : String := "") : IO Unit := do
  if ok then IO.println s!"ok    {name}"
  else throw <| IO.userError s!"FAIL  {name}: {detail}"

private def flipByte (b : ByteArray) (idx : Nat) : ByteArray :=
  if h : idx < b.size then b.set idx (b[idx] ^^^ 0x01) h else b

private def hexOf (b : ByteArray) : String := Id.run do
  let digits := "0123456789abcdef".toList.toArray
  let mut s := ""
  for i in [0:b.size] do
    let v := (b.get! i).toNat
    s := s.push digits[v >>> 4]! |>.push digits[v &&& 0xf]!
  return s

/-- `n` bytes that do not repeat with any short period, so a block boundary in the wrong place shows. -/
private def patternBytes (n : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  let mut x : UInt32 := 0x1701
  for _ in [0:n] do
    x := x * 1664525 + 1013904223
    out := out.push (x >>> 24).toUInt8
  return out

/-- Asks the system's `gzip` whether `gz` is a sound gzip stream that holds exactly `plain`. -/
private def systemGunzipAgrees (dir : String) (gz plain : ByteArray) : IO Bool := do
  IO.FS.writeBinFile s!"{dir}/stored.gz" gz
  IO.FS.writeBinFile s!"{dir}/stored.bin" plain
  let out ← IO.Process.output {
    cmd := "sh", args := #["-c", s!"gzip -t '{dir}/stored.gz' && gzip -dc '{dir}/stored.gz' | cmp -s - '{dir}/stored.bin'"] }
  return out.exitCode == 0

def main : IO Unit := do
  let tmpDir := "/tmp/tricorder-avb2-test"
  IO.FS.createDirAll tmpDir

  -- 0a. SHA-1 (FIPS 180-4 examples) and CRC-32 (the standard check value)
  expect "SHA-1 of the empty message" (hexOf (Sha1.sha1 ByteArray.empty) == "da39a3ee5e6b4b0d3255bfef95601890afd80709")
  expect "SHA-1 of \"abc\"" (hexOf (Sha1.sha1 "abc".toUTF8) == "a9993e364706816aba3e25717850c26c9cd0d89d")
  expect "SHA-1 of the 56-byte FIPS example (two blocks)"
    (hexOf (Sha1.sha1 "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".toUTF8) ==
      "84983e441c3bd26ebaae4aa1f95129e5e54670f1")
  expect "CRC-32 of \"123456789\" is cbf43926" (Gzip.crc32 "123456789".toUTF8 == 0xCBF43926)

  -- 0b. gzip in stored blocks: read back here, and by the system's gzip, across block boundaries
  for n in [0, 1, 65535, 65536, 65537, 200000] do
    let plain := patternBytes n
    let gz := Gzip.gzipStored plain
    let back := match Gzip.gunzipStored gz with | .ok b => b == plain | .error _ => false
    expect s!"gzip stored blocks round-trip, {n} bytes" back
    expect s!"system gzip reads the stored-block stream, {n} bytes" (← systemGunzipAgrees tmpDir gz plain)
  let gzSample := Gzip.gzipStored (patternBytes 1000)
  expect "gunzipStored rejects a flipped data byte (CRC-32)" (!(Gzip.gunzipStored (flipByte gzSample 500)).isOk)
  expect "gunzipStored rejects a flipped block length" (!(Gzip.gunzipStored (flipByte gzSample 11)).isOk)

  -- 0c. boot_img_hdr_v2 round-trip, with the addresses and page size of the Rabbit R1's stock image
  let v2 : BootImgV2.BootImgV2 := {
    kernel := Gzip.gzipStored (patternBytes 70000)
    ramdisk := BootImgV2.emptyRamdisk
    dtb := patternBytes 5000
    kernelAddr := 0x40080000, ramdiskAddr := 0x51b00000, tagsAddr := 0x47880000, dtbAddr := 0x47880000
    pageSize := 2048, osVersion := 0x18000177
    cmdline := "bootopt=64S3,32N2,64N2 buildvariant=user tricorder.board=r1" }
  match BootImgV2.pack v2 with
  | .error e => throw <| IO.userError s!"BootImgV2.pack failed: {e}"
  | .ok packedV2 =>
    expect "boot_img_hdr_v2 packs to whole 2048-byte pages"
      (packedV2.size % 2048 == 0 && packedV2.size == BootImgV2.packedSize v2)
    expect "boot_img_hdr_v2 round-trip (kernel, ramdisk, dtb, addresses, cmdline)"
      (match BootImgV2.parse packedV2 with | .ok p => p == v2 | .error _ => false)
    expect "boot_img_hdr_v2 header id is the SHA-1 of the payloads"
      (BootImgV2.storedId packedV2 == BootImgV2.imageId v2)
    expect "boot_img_hdr_v2 parse rejects a v4 image"
      (!(BootImgV2.parse (BootImg.packV4 { kernel := patternBytes 100 })).isOk)
  expect "boot_img_hdr_v2 pack rejects a cmdline that fills the 512-byte field"
    (!(BootImgV2.pack { v2 with cmdline := String.ofList (List.replicate 512 'a') }).isOk)
  expect "the empty ramdisk is a 512-byte newc archive ending in TRAILER!!!"
    (BootImgV2.emptyRamdisk.size == 512 && BootImgV2.emptyRamdisk.extract 110 120 == "TRAILER!!!".toUTF8)

  -- 1. BootImg v4 round-trip
  let fakeKernel := ByteArray.mk (Array.replicate 12345 0x42)
  let bootImg := BootImg.packV4 { kernel := fakeKernel, cmdline := "tricorder.net=regtest" }
  match BootImg.parseV4 bootImg with
  | .error e => throw <| IO.userError s!"BootImg.parseV4 failed: {e}"
  | .ok parsed =>
    expect "boot_img_hdr_v4 round-trip (kernel, 0 ramdisk, cmdline)"
      (parsed.kernel == fakeKernel && parsed.ramdisk.size == 0 && parsed.cmdline == "tricorder.net=regtest")

  -- 2. AVB2 RSA-4096 signing, avb_pkmd.bin, verification & 1-byte tamper rejection
  let keyPem := s!"{tmpDir}/avb.pem"
  let pubPem := s!"{tmpDir}/avb_pub.pem"
  let gen ← IO.Process.output { cmd := "openssl", args := #["genrsa", "-out", keyPem, "4096"] }
  if gen.exitCode != 0 then throw <| IO.userError s!"openssl genrsa failed: {gen.stderr}"
  let pub ← IO.Process.output { cmd := "openssl", args := #["rsa", "-in", keyPem, "-pubout", "-out", pubPem] }
  if pub.exitCode != 0 then throw <| IO.userError s!"openssl pubout failed: {pub.stderr}"

  let (vbmeta, pkmd) ← Avb2.signVbmeta "boot" bootImg keyPem
  expect s!"avb_pkmd.bin exact RSA-4096 size ({pkmd.size} == 1032B)" (pkmd.size == 8 + 512 + 512)
  let vOk ← Avb2.verifyVbmeta vbmeta bootImg pubPem
  expect "AVB2 RSA-4096 verifyVbmeta passes on clean boot.img + vbmeta.img" vOk.isOk

  let badBoot := flipByte bootImg 5000
  let vBadBoot ← Avb2.verifyVbmeta vbmeta badBoot pubPem
  expect "AVB2 rejects 1-byte tamper in boot.img" (!vBadBoot.isOk)

  let badVb := flipByte vbmeta 300
  let vBadVb ← Avb2.verifyVbmeta badVb bootImg pubPem
  expect "AVB2 rejects 1-byte tamper in vbmeta.img signature" (!vBadVb.isOk)

  -- 2b. AVB hash footer: the image, its vbmeta and a footer in the last 64 bytes of the partition
  match Avb2.addHashFooter bootImg vbmeta (1024 * 1024) with
  | .error e => throw <| IO.userError s!"Avb2.addHashFooter failed: {e}"
  | .ok part =>
    expect "AVB hash footer fills the partition exactly" (part.size == 1024 * 1024)
    match Avb2.parseFooter part with
    | .error e => throw <| IO.userError s!"Avb2.parseFooter failed: {e}"
    | .ok f =>
      expect "AVB footer records the image size and a 4096-aligned vbmeta offset"
        (f.originalImageSize == bootImg.size && f.vbmetaOffset % 4096 == 0 && f.vbmetaSize == vbmeta.size)
      let img := part.extract 0 f.originalImageSize
      let vb := part.extract f.vbmetaOffset (f.vbmetaOffset + f.vbmetaSize)
      let vFooter ← Avb2.verifyVbmeta vb img pubPem
      expect "AVB2 verifies the image through its footer" vFooter.isOk
    expect "AVB footer is refused when the partition is too small"
      (!(Avb2.addHashFooter bootImg vbmeta (bootImg.size + 100)).isOk)
    expect "parseFooter rejects an image with no footer" (!(Avb2.parseFooter bootImg).isOk)

  -- 3. Zero-FS 2-slot VaultStore crash-consistency runtime test
  let d0 : VaultStore.DualDisk := { slot0 := VaultStore.zeroSlot, slot1 := VaultStore.zeroSlot }
  expect "VaultStore empty disk recovers none" (VaultStore.recover d0 == none)
  let d1 := VaultStore.commit d0 0 (some "VAULT_V1".toUTF8) none
  let d2 := VaultStore.commit d1 1 (some "VAULT_V1".toUTF8) (some "DESC_V2".toUTF8)
  -- Simulate torn write to the inactive slot (slot0, since d2 committed to slot1 with seq=2!)
  let (nextSlot, _) := VaultStore.planWrite d2
  let dTorn := d2.set nextSlot (flipByte (d2.get nextSlot) 100)
  match VaultStore.recover dTorn with
  | some (idx, rec) =>
    expect "VaultStore survives torn write to inactive slot"
      (idx == true && rec.seq == 2 && rec.failedAttempts == 1 && rec.descriptor? == some "DESC_V2".toUTF8)
  | none => throw <| IO.userError "VaultStore lost valid slot after torn write!"
  expect "VaultStore wipeBoth erases both slots" (VaultStore.recover (VaultStore.wipeBoth d2) == none)

  -- 4. Wire frame CRC-32 round-trip & 1-byte tamper rejection
  let frame : Wire.Frame := { op := .pushDescriptor, flags := 0, payload := "tr(NUMS,sortedmulti_a(2,...))".toUTF8 }
  let raw := Wire.encode frame
  let wireOk := match Wire.decode raw with | .ok f => f == frame | .error _ => false
  expect "Wire encode/decode round-trip" wireOk
  expect "Wire rejects 1-byte CRC tamper" (!(Wire.decode (flipByte raw 10)).isOk)

  -- 5. GpioKeys debounce & no-auto-repeat
  let (k1, e1) := ({} : GpioKeys.KeysState).poll { power := true }
  let (k2, e2) := k1.poll { power := true }
  let (k3, e3) := k2.poll { power := true }
  let (_,  e4) := k3.poll { power := true }
  expect "GpioKeys debounces 2 ticks, fires on tick 3, never auto-repeats on tick 4"
    (e1 == none && e2 == none && e3 == some .select && e4 == none)

  IO.println "boot-img-test: ALL BARE-METAL BOOTIMG, AVB2 & KERNEL TESTS PASSED!"
