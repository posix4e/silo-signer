import SelfTest
import Winnow.Crypto.Sha2
import Kernel.Hw
import Kernel.Fdt
import Kernel.Rng
import Kernel.Qemu.VirtioMmio
import Kernel.Qemu.Ramfb
import Kernel.Komodo
import Kernel.R1

/-! # Bare-Metal AArch64 Hardware & MMU Probe (`Tricorder.ProbeMain`)

Modeled directly on `silo-os/ProbeMain.lean`. Boots bare-metal on QEMU `-M virt -cpu max` and
Pixel 9 Pro XL (`komodo` slot `_b`), and is built for the Rabbit R1 (`r1`), reporting:
- CPU identity (`MIDR_EL1`), initial EL, `FEAT_DIT` status, `FEAT_RNG` (`RNDR`) status
- Verified `Kernel.Fdt.parse` dump of memory ranges, `bootargs`, VirtIO & `komodo` nodes
- Hardware RNG health-checked 32-byte sample (`Kernel.Rng.collectRndr` / `VirtioRng`)
- `SelfTest.transcript` SHA-256 digest & arbitrary-precision arithmetic check on bare metal
- On the R1: where its device tree puts each peripheral, the watchdog's registers, the bootloader's
  framebuffer, and any reserved memory inside the stretch the image keeps its heap in
- Runtime MMU protection checks (`check=none|write-code|write-constant|run-data|run-heap|run-stack|read-zero|overflow|beside-device`) -/

namespace Tricorder.ProbeMain

open Kernel Kernel.Qemu

private def log (s : String) : BaseIO Unit :=
  Hw.consoleWrite (s ++ "\n").toUTF8

private def hexByte (b : UInt8) : String :=
  let digits := "0123456789abcdef".toList.toArray
  let hi := digits[(b.toNat >>> 4) &&& 0xf]!
  let lo := digits[b.toNat &&& 0xf]!
  String.ofList [hi, lo]

private def hexBytes (bs : ByteArray) : String := Id.run do
  let mut s := ""
  for i in [0:bs.size] do
    s := s ++ hexByte (bs.get! i)
  return s

private def hex64 (v : UInt64) : String := Id.run do
  let digits := "0123456789abcdef".toList.toArray
  let mut cs : List Char := []
  for i in [0:16] do
    let nib := ((v >>> (UInt64.ofNat (60 - 4 * i))) &&& 0xf).toNat
    cs := cs ++ [digits[nib]!]
  return "0x" ++ String.ofList cs

/-- A number in hex without its leading zeros: the R1's screen is 38 characters wide. -/
private def hexShort (v : UInt64) : String :=
  "0x" ++ String.ofList (Nat.toDigits 16 v.toNat)

private def hexOpt (v : Option UInt64) : String :=
  match v with
  | some x => hexShort x
  | none => "none"

/-- What a probe reports on a Rabbit R1, where the screen is the only way out. -/
private def reportR1 (fdt : Fdt.ParsedFdt) (r1 : R1.R1Hw) (wdt : UInt64) : BaseIO Unit := do
  log s!"probe: R1 wdt={hexShort wdt} usb={hexOpt r1.usbBase?} kp={hexOpt r1.keypadBase?} pwrap={hexOpt r1.pwrapBase?} trng={hexOpt r1.trngBase?}"
  log s!"probe: R1 i2c4={hexOpt r1.touchI2cBase?} touch={r1.hasTouchNode} i2c6={hexOpt r1.wheelI2cBase?} wheel={r1.hasWheelNode} fw-rng={r1.hasFirmwareRng}"
  match ← R1.readWatchdog wdt with
  | some regs =>
    log s!"probe: R1 wdt MODE={hexShort regs[0]!.toUInt64} LEN={hexShort regs[1]!.toUInt64} STA={hexShort regs[2]!.toUInt64} NONRST={hexShort regs[3]!.toUInt64} NONRST2={hexShort regs[4]!.toUInt64}"
  | none => log "probe: R1 wdt registers not announced"
  let fb ← Hw.fbInfo
  log s!"probe: R1 fb={hexShort fb.base} {fb.width}x{fb.height} stride={fb.stride}"
  let reserved := R1.reservedInKernelWindow fdt
  if reserved.isEmpty then
    log s!"probe: R1 nothing reserved in {hexShort R1.kernelWindowBase}-{hexShort R1.kernelWindowEnd}"
  for (name, b, s) in reserved do
    log s!"probe: R1 RESERVED IN KERNEL WINDOW: {name} {hexShort b}+{hexShort s}"

@[export tricorder_bare_main]
def bareMain : IO UInt32 := do
  log "probe: Tricorder bare-metal AArch64 OS probe starting"
  let cpu ← Hw.cpuInfo
  log s!"probe: CPU MIDR={hex64 cpu.midr} initEL={cpu.currentEl} DIT={cpu.ditEnabled} RNDR={cpu.hasRndr}"
  let cmd := String.fromUTF8! (← Hw.commandLine)
  log s!"probe: bootargs: {cmd}"

  -- 1. Parse live FDT using our formally verified pure-Lean FDT parser
  let fdtRaw ← Hw.fdtBytes
  match Fdt.parse fdtRaw with
  | .error e => log s!"probe: FDT parse error ({fdtRaw.size}B): {e}"
  | .ok fdt =>
    log s!"probe: FDT OK: {fdt.memoryRanges.size} memory range(s), {fdt.nodes.size} device node(s)"
    for (b, s) in fdt.memoryRanges do
      log s!"probe:   RAM {hex64 b} size {hex64 s}"
    let kom := Komodo.discoverFromFdt fdt
    if kom.deconBase?.isSome || kom.ufsBase?.isSome || kom.dwc3Base?.isSome then
      log s!"probe:   komodo FDT: uart={kom.uartBase?.map hex64} decon={kom.deconBase?.map hex64} wdt={kom.wdtBase?.map hex64} gpio={kom.gpioAliveBase?.map hex64} ufs={kom.ufsBase?.map hex64} dwc3={kom.dwc3Base?.map hex64}"
    let r1 := R1.discoverFromFdt fdt
    if let some wdt := r1.wdtBase? then
      reportR1 fdt r1 wdt

  -- 2. Discover announced MMIO windows & VirtIO devices
  let wins ← Hw.windows
  log s!"probe: {wins.size} capability-checked MMIO windows announced"
  let vdevs ← VirtioMmio.discover
  for d in vdevs do
    log s!"probe:   virtio-mmio v2 device id={d.id} at {hex64 d.base}"

  -- 3. Hardware entropy health check (`RNDR` or `virtio-rng`)
  if cpu.hasRndr then
    match ← Rng.collectRndr 32 with
    | .ok ent => log s!"probe: RNDR health-checked 32B: {hexBytes ent}"
    | .error e => log s!"probe: RNDR FAILED: {e}"
  else
    log "probe: RNDR absent on this CPU"

  if let some vrng ← VirtioMmio.VirtioRng.init vdevs then
    if let some (_, ent) ← vrng.readBytes 32 then
      log s!"probe: virtio-rng 32B: {hexBytes ent}"

  -- 4. Pure-Lean crypto & minimal-runtime arithmetic self-test on bare metal
  let selfDig := Winnow.sha256 SelfTest.transcript
  log s!"probe: SelfTest SHA-256: {hexBytes selfDig}"
  let a : Nat := (1 <<< 256) + 0x170147
  let b : Nat := (1 <<< 129) + 1701
  let bigOk := ((a * b + 47) / b == a) && ((a * b + 47) % b == 47)
  log s!"probe: BigNat bare-metal check: {bigOk}"

  -- 5. Run MMU fault-injection check if `check=<name>` was requested on bootargs!
  let chk ← Hw.bootCheck
  if chk == 0 then
    log "probe: boot check passed (exit 0)"
    return 0
  else if chk == 1 then
    log "probe: no check= requested; probe complete"
    return 0
  else
    log s!"probe: boot check returned unexpected code {chk}"
    return chk

/-- Dummy hosted main so Lake computes the full C transitive closure cleanly. -/
def main : IO UInt32 := bareMain

end Tricorder.ProbeMain
