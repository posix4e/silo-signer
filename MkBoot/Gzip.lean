/-! # A gzip wrapper with no compression (`MkBoot.Gzip`)

The Rabbit R1's bootloader (MediaTek LK) will only start a 64-bit kernel that arrives as a gzip
stream: it reports `gzip header is not correct` for anything else. DEFLATE allows "stored" blocks,
which carry their bytes unchanged, so a valid gzip stream needs no compressor: a ten-byte header,
the image cut into blocks of at most 65,535 bytes, then a CRC-32 and the length (RFC 1951, RFC 1952).
The result is a few bytes per 64 KiB larger than the image and any inflate implementation reads it. -/

namespace MkBoot.Gzip

/-- The 256-entry table for the IEEE 802.3 CRC-32 (reflected polynomial `0xEDB88320`). -/
private def crcTable : Array UInt32 := Id.run do
  let mut t : Array UInt32 := Array.replicate 256 0
  for n in [0:256] do
    let mut c : UInt32 := n.toUInt32
    for _ in [0:8] do
      c := if (c &&& 1) != 0 then (c >>> 1) ^^^ 0xEDB88320 else c >>> 1
    t := t.set! n c
  return t

/-- IEEE 802.3 CRC-32, as gzip uses it. -/
def crc32 (b : ByteArray) : UInt32 := Id.run do
  let table := crcTable
  let mut c : UInt32 := 0xFFFFFFFF
  for i in [0:b.size] do
    c := table[((c ^^^ (b.get! i).toUInt32) &&& 0xff).toNat]! ^^^ (c >>> 8)
  return c ^^^ 0xFFFFFFFF

private def pushU16Le (b : ByteArray) (v : Nat) : ByteArray :=
  b.push (v &&& 0xff).toUInt8 |>.push ((v >>> 8) &&& 0xff).toUInt8

private def pushU32Le (b : ByteArray) (v : Nat) : ByteArray :=
  pushU16Le (pushU16Le b (v &&& 0xffff)) ((v >>> 16) &&& 0xffff)

private def readU16Le (b : ByteArray) (off : Nat) : Nat :=
  (b.get! off).toNat ||| ((b.get! (off + 1)).toNat <<< 8)

private def readU32Le (b : ByteArray) (off : Nat) : Nat :=
  readU16Le b off ||| (readU16Le b (off + 2) <<< 16)

/-- The most a stored DEFLATE block can hold. -/
def storedBlockMax : Nat := 65535

/-- The ten-byte gzip header: magic, DEFLATE, no flags, no timestamp, no extra flags, Unix. -/
def header : ByteArray := ByteArray.mk #[0x1f, 0x8b, 0x08, 0, 0, 0, 0, 0, 0, 3]

/-- `data` as one gzip member made of stored blocks. -/
def gzipStored (data : ByteArray) : ByteArray := Id.run do
  let mut out := header
  let blocks := if data.size == 0 then 1 else (data.size + storedBlockMax - 1) / storedBlockMax
  for i in [0:blocks] do
    let start := i * storedBlockMax
    let len := min storedBlockMax (data.size - start)
    out := out.push (if i + 1 == blocks then 1 else 0) -- BFINAL in bit 0, BTYPE = 00 (stored)
    out := pushU16Le out len
    out := pushU16Le out (len ^^^ 0xffff)
    out := out ++ data.extract start (start + len)
  out := pushU32Le out (crc32 data).toNat
  return pushU32Le out (data.size % 4294967296)

/-- Reads back a gzip member that holds only stored blocks, checking every length, the CRC-32 and the
size. It refuses compressed blocks: it is the self-check for `gzipStored`, not a general inflate. -/
def gunzipStored (gz : ByteArray) : Except String ByteArray := do
  if gz.size < 18 then throw "gzip stream shorter than a header and trailer"
  if gz.extract 0 3 != header.extract 0 3 then throw "gzip header is not 1f 8b 08"
  if gz.get! 3 != 0 then throw "gzip header has optional fields"
  let mut pos := 10
  let mut out := ByteArray.empty
  let mut final := false
  let mut fuel := gz.size
  while !final && fuel > 0 do
    fuel := fuel - 1
    if pos + 5 > gz.size then throw "gzip stream ends inside a block header"
    let head := gz.get! pos
    if head &&& 0x06 != 0 then throw "gzip stream has a block that is not stored"
    let len := readU16Le gz (pos + 1)
    if readU16Le gz (pos + 3) != (len ^^^ 0xffff) then throw "stored block length does not match its complement"
    if pos + 5 + len > gz.size then throw "gzip stream ends inside a stored block"
    out := out ++ gz.extract (pos + 5) (pos + 5 + len)
    pos := pos + 5 + len
    final := head &&& 1 != 0
  if !final then throw "gzip stream has no final block"
  if pos + 8 != gz.size then throw "gzip stream does not end with an eight-byte trailer"
  if readU32Le gz pos != (crc32 out).toNat then throw "gzip CRC-32 mismatch"
  if readU32Le gz (pos + 4) != out.size % 4294967296 then throw "gzip length mismatch"
  return out

end MkBoot.Gzip
