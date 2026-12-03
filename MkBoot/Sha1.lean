/-! # SHA-1 for the boot image `id` field (`MkBoot.Sha1`)

An Android boot image header before version 3 carries an `id`: the SHA-1 of the kernel, ramdisk and
the other payloads, each followed by its length. Nothing here uses SHA-1 for security. It is here so
that a repacked stock image comes out byte for byte the same as the original, which is how
`mkboot check-v2` shows the packer agrees with the vendor's. -/

namespace MkBoot.Sha1

private def rotl (x : UInt32) (n : UInt32) : UInt32 :=
  (x <<< n) ||| (x >>> (32 - n))

private def be32At (b : ByteArray) (off : Nat) : UInt32 :=
  (b.get! off).toUInt32 <<< 24 |||
  (b.get! (off + 1)).toUInt32 <<< 16 |||
  (b.get! (off + 2)).toUInt32 <<< 8 |||
  (b.get! (off + 3)).toUInt32

private def pushBe32 (b : ByteArray) (v : UInt32) : ByteArray :=
  b.push (v >>> 24).toUInt8 |>.push (v >>> 16).toUInt8 |>.push (v >>> 8).toUInt8 |>.push v.toUInt8

/-- The message followed by FIPS 180-4 padding: a `0x80` byte, zeros, and the bit length in 64 bits. -/
private def padded (msg : ByteArray) : ByteArray := Id.run do
  let zeros := (119 - msg.size % 64) % 64
  let mut m := msg.push 0x80
  for _ in [0:zeros] do
    m := m.push 0
  let bits := msg.size * 8
  for i in [0:8] do
    m := m.push ((bits >>> (8 * (7 - i))) &&& 0xff).toUInt8
  return m

/-- SHA-1 of `msg` (FIPS 180-4), 20 bytes. -/
def sha1 (msg : ByteArray) : ByteArray := Id.run do
  let m := padded msg
  let mut h0 : UInt32 := 0x67452301
  let mut h1 : UInt32 := 0xEFCDAB89
  let mut h2 : UInt32 := 0x98BADCFE
  let mut h3 : UInt32 := 0x10325476
  let mut h4 : UInt32 := 0xC3D2E1F0
  let mut w : Array UInt32 := Array.replicate 80 0
  for blk in [0:m.size / 64] do
    for t in [0:16] do
      w := w.set! t (be32At m (blk * 64 + 4 * t))
    for t in [16:80] do
      w := w.set! t (rotl (w[t - 3]! ^^^ w[t - 8]! ^^^ w[t - 14]! ^^^ w[t - 16]!) 1)
    let mut a := h0
    let mut b := h1
    let mut c := h2
    let mut d := h3
    let mut e := h4
    for t in [0:80] do
      let (f, k) : UInt32 × UInt32 :=
        if t < 20 then ((b &&& c) ||| ((~~~b) &&& d), 0x5A827999)
        else if t < 40 then (b ^^^ c ^^^ d, 0x6ED9EBA1)
        else if t < 60 then ((b &&& c) ||| (b &&& d) ||| (c &&& d), 0x8F1BBCDC)
        else (b ^^^ c ^^^ d, 0xCA62C1D6)
      let tmp := rotl a 5 + f + e + k + w[t]!
      e := d
      d := c
      c := rotl b 30
      b := a
      a := tmp
    h0 := h0 + a
    h1 := h1 + b
    h2 := h2 + c
    h3 := h3 + d
    h4 := h4 + e
  return pushBe32 (pushBe32 (pushBe32 (pushBe32 (pushBe32 ByteArray.empty h0) h1) h2) h3) h4

end MkBoot.Sha1
