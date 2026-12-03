import Kernel.Hw
import Kernel.R1
import Kernel.Touch
import Kernel.GpioKeys

/-! # Rabbit R1 Polled Physical Inputs (`Kernel.R1Input`)

Bare-metal polled drivers (no interrupts, no Linux) for all physical inputs on the Rabbit R1
(MediaTek MT6765 + MT6357):

- **Side button**: MT6765 keypad matrix (`kp@10010000`, `KPROW0`/`KPCOL1` key 1) plus MT6357 PMIC
  `PWRKEY` via `pwrap@1000d000` and raw `GPIO94` fallback.
- **Scroll wheel**: Orient Chip `och1970` 3D Hall sensor (`0x0d` on `i2c6@1100d000`, FIFO mode,
  integer `atan2` on 20° steps -> `.prev`/`.next`).
- **Touchscreen**: Hynitron `CST836` (`0x15`) or fallback `CST340` (`0x1a`) on `i2c4@11011000`,
  feeding `Kernel.Touch.TapState` at native `480×640` resolution. -/

namespace Kernel.R1Input

open Kernel

private def hasWindow (wins : Array Hw.Window) (addr len : UInt64) : Bool :=
  wins.any fun w => addr ≥ w.base && w.size ≥ len && addr - w.base ≤ w.size - len

/-- Busy-wait using `CNTVCT_EL0` (`13 MHz` on MT6765: 13 ticks/µs). -/
def delayUs (us : UInt64) : BaseIO Unit := do
  let t0 ← Hw.ticks
  let need := us * 13
  for _ in [0:4000000] do
    let t1 ← Hw.ticks
    if t1 - t0 ≥ need then break
    Hw.pause

private def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n) else Char.ofNat ('A'.toNat + n - 10)

def hex16 (v : UInt32) : String :=
  String.ofList [
    hexDigit ((v >>> 12) &&& 0xF).toNat,
    hexDigit ((v >>> 8) &&& 0xF).toNat,
    hexDigit ((v >>> 4) &&& 0xF).toNat,
    hexDigit (v &&& 0xF).toNat
  ]

def hex8 (v : UInt8) : String :=
  String.ofList [
    hexDigit (v >>> 4).toNat,
    hexDigit (v &&& 0xF).toNat
  ]

/-! ## MediaTek MT6765 GPIO (`pio@10005000`, `pinctrl-mt6765.c`) -/

def gpioBase : UInt64 := 0x10005000

def gpioSetMode (pin mode : Nat) : BaseIO Unit := do
  let addr := gpioBase + 0x300 + ((pin / 8) * 0x10).toUInt64
  let shift := ((pin % 8) * 4).toUInt32
  let mask : UInt32 := 0xF <<< shift
  let cur ← Hw.read32 addr
  Hw.write32 addr ((cur &&& (~~~mask)) ||| ((mode.toUInt32 &&& 0xF) <<< shift))

def gpioSetDirOut (pin : Nat) : BaseIO Unit :=
  Hw.write32 (gpioBase + 0x004 + ((pin / 32) * 0x10).toUInt64) ((1 : UInt32) <<< (pin % 32).toUInt32)

def gpioSetDirIn (pin : Nat) : BaseIO Unit :=
  Hw.write32 (gpioBase + 0x008 + ((pin / 32) * 0x10).toUInt64) ((1 : UInt32) <<< (pin % 32).toUInt32)

def gpioWrite (pin : Nat) (high : Bool) : BaseIO Unit :=
  let off : UInt64 := if high then 0x104 else 0x108
  Hw.write32 (gpioBase + off + ((pin / 32) * 0x10).toUInt64) ((1 : UInt32) <<< (pin % 32).toUInt32)

def gpioRead (pin : Nat) : BaseIO Bool := do
  let v ← Hw.read32 (gpioBase + 0x200 + ((pin / 32) * 0x10).toUInt64)
  return ((v >>> (pin % 32).toUInt32) &&& 1) != 0

/-! ## Physical Side Button (`kp@10010000` + `MT6357 PWRKEY` + `GPIO94` fallback) -/

def kpBase : UInt64 := R1.kpDefaultBase
def kpRegMem1 : UInt64 := kpBase + 0x04
def kpRegDebounce : UInt64 := kpBase + 0x18
def kpRegSel : UInt64 := kpBase + 0x20

structure SideButton where
  pwrapBase : UInt64 := R1.pwrapDefaultBase
  useKp : Bool := false
  usePmic : Bool := false
  useGpio94 : Bool := false
  diag : String := ""
  deriving Repr, Inhabited

def initSideButton : BaseIO (Option SideButton) := do
  let wins ← Hw.windows
  if !hasWindow wins gpioBase 0x1000 || !hasWindow wins kpBase 0x40 then return none
  -- Configure KPROW0 (GPIO92), KPCOL0 (GPIO93), KPCOL1 (GPIO94) in keypad mode (func 1).
  gpioWrite 92 false
  gpioSetDirOut 92
  gpioSetMode 92 1
  gpioSetDirIn 93
  gpioSetMode 93 1
  gpioSetDirIn 94
  gpioSetMode 94 1

  -- Program MT6765 keypad for 1 row x 2 cols, 32 ms debounce (1024 ticks at 32 kHz), single-key mode.
  Hw.write32 kpRegDebounce 1024
  Hw.write32 kpRegSel 0x0C10
  delayUs 5000

  let kpMem1 ← Hw.read32 kpRegMem1
  let top? ← if hasWindow wins R1.pwrapDefaultBase 0x1000 then R1.readTopStatus else pure none
  let g94 ← gpioRead 94
  let useKp := (kpMem1 &&& 0x0002) != 0
  let usePmic := match top? with | some v => (v &&& R1.mt6357PwrkeyMask) != 0 | none => false
  let diag := s!"KP={hex16 kpMem1}" ++
    match top? with | some v => s!"/P={hex16 v}" | none => ""
  return some {
    pwrapBase := R1.pwrapDefaultBase
    useKp
    usePmic
    useGpio94 := g94
    diag
  }

def SideButton.sample (b : SideButton) : BaseIO Bool := do
  let kpPressed ←
    if b.useKp then
      pure (((← Hw.read32 kpRegMem1) &&& 0x0002) == 0)
    else
      pure false
  let pmicPressed ←
    if b.usePmic then
      pure ((← R1.sampleSideButton b.pwrapBase).getD false)
    else
      pure false
  let gpioPressed ←
    if !b.useKp && b.useGpio94 then
      pure (!(← gpioRead 94))
    else
      pure false
  return kpPressed || pmicPressed || gpioPressed

/-! ## MediaTek MT6765 Polled FIFO I2C (`drivers/i2c/busses/i2c-mt65xx.c`) -/

def topckgenBase : UInt64 := 0x10000000
def i2c4Base : UInt64 := 0x11011000
def i2c6Base : UInt64 := 0x1100D000

private def offDataPort : UInt64 := 0x00
private def offSlaveAddr : UInt64 := 0x04
private def offIntrMask : UInt64 := 0x08
private def offIntrStat : UInt64 := 0x0C
private def offControl : UInt64 := 0x10
private def offTransferLen : UInt64 := 0x14
private def offTransacLen : UInt64 := 0x18
private def offDelayLen : UInt64 := 0x1C
private def offTiming : UInt64 := 0x20
private def offStart : UInt64 := 0x24
private def offExtConf : UInt64 := 0x28
private def offLtiming : UInt64 := 0x2C
private def offHs : UInt64 := 0x30
private def offIoConfig : UInt64 := 0x34
private def offFifoAddrClr : UInt64 := 0x38
private def offMcuIntr : UInt64 := 0x40
private def offTransferLenAux : UInt64 := 0x44
private def offClockDiv : UInt64 := 0x48
private def offHwTimeout : UInt64 := 0x4C
private def offSoftReset : UInt64 := 0x50

private def apChan : UInt64 := 0x0100

private def intrComp : UInt32 := 0x0001
private def intrErrMask : UInt32 := 0x01EE -- ACKERR | HS_NACKERR | ARB_LOST | TIMEOUT | DMAERR | IBI | BUS_ERR
private def intrPollMask : UInt32 := 0x01FF
private def intrIrqMask : UInt32 := 0x01A9 -- TRANSAC_COMP | ARB_LOST | TIMEOUT | BUS_ERR (ap_irq_gate + ch_offset)

structure MtkI2c where
  base : UInt64
  timingReg : UInt32
  ltimingReg : UInt32
  hsReg : UInt32
  interClkDiv : UInt32
  hwTimeout : UInt32
  extConf : UInt32
  deriving Repr, Inhabited

private def parentClockHz : BaseIO Nat := do
  let cfg6 ← Hw.read32 (topckgenBase + 0xA0)
  return match (cfg6 &&& 0x7).toNat with
    | 0 => 26000000
    | 1 => 124800000
    | 2 => 249600000
    | 3 => 136500000
    | 4 => 91000000
    | _ => 124800000

private def calcCounts (clkSrc speedHz : Nat) : Nat × Nat := Id.run do
  let hclk := clkSrc / 1000
  let khz := speedHz / 1000
  if hclk == 0 || khz == 0 then return (1, 1)
  let minDiv := (hclk / 2 + khz - 1) / khz
  let mut best := 8 * 64 + 1
  let mut bestSample := 0
  let mut bestStep := 1
  for s in [1:9] do
    let n := (minDiv + s - 1) / s
    if n > 0 && n ≤ 64 && !(s == 1 && n == 64) then
      if s * n < best then
        best := s * n
        bestSample := s - 1
        bestStep := if s == 1 then n else n - 1
  return (bestStep, bestSample)

private def writeBank (bus : MtkI2c) (bank : UInt64) (off : UInt64) (val : UInt32) : BaseIO Unit :=
  Hw.write32 (bus.base + bank + off) val

private def readBank (bus : MtkI2c) (bank : UInt64) (off : UInt64) : BaseIO UInt32 :=
  Hw.read32 (bus.base + bank + off)

private def configureBank (bus : MtkI2c) (bank : UInt64) : BaseIO Unit := do
  writeBank bus bank offIoConfig 0x0003
  writeBank bus bank offClockDiv bus.interClkDiv
  writeBank bus bank offHwTimeout bus.hwTimeout
  writeBank bus bank offTiming (bus.timingReg ||| 0x0001)
  writeBank bus bank offHs bus.hsReg
  writeBank bus bank offLtiming bus.ltimingReg
  writeBank bus bank offExtConf bus.extConf
  -- ACKERR_DET_EN (bit 5) | CLK_EXT_EN (bit 3); FIFO mode leaves DMA_EN clear
  writeBank bus bank offControl 0x0028
  writeBank bus bank offDelayLen 10

def MtkI2c.init (base : UInt64) : BaseIO (Option MtkI2c) := do
  let wins ← Hw.windows
  if !hasWindow wins base 0x200 || !hasWindow wins topckgenBase 0x100 then return none
  let parentHz ← parentClockHz
  let clkDiv := 5
  let clkSrc := parentHz / clkDiv
  let (step, sample) := calcCounts clkSrc 100000
  let timing := (sample <<< 8) ||| step
  let ltiming := (sample <<< 6) ||| step
  let denom := ((ltiming &&& 0x3F) + 1) * (((ltiming >>> 6) &&& 7) + 1)
  let hwTout := ((clkSrc / 1000) * 2 + max 1 denom - 1) / max 1 denom
  let bus : MtkI2c := {
    base
    timingReg := timing.toUInt32
    ltimingReg := ltiming.toUInt32
    hsReg := 0
    interClkDiv := ((clkDiv - 1) * 0x0101).toUInt32
    hwTimeout := hwTout.toUInt32
    extConf := 0x8001
  }
  writeBank bus 0 offIntrMask 0
  writeBank bus 0 offStart 0
  let st0 ← readBank bus 0 offIntrStat
  writeBank bus 0 offIntrStat st0
  writeBank bus 0 offSoftReset 1
  delayUs 10
  writeBank bus 0 offSoftReset 0
  configureBank bus 0
  writeBank bus apChan offIntrMask 0
  let st1 ← readBank bus apChan offIntrStat
  writeBank bus apChan offIntrStat st1
  configureBank bus apChan
  return some bus

private def waitAndFinish (bus : MtkI2c) (addr8 : UInt32) (ctrl : UInt32) (len1 len2 transac : UInt32)
    (tx : ByteArray) (rxLen : Nat) : BaseIO (Except UInt32 ByteArray) := do
  writeBank bus apChan offIntrMask 0
  configureBank bus apChan
  writeBank bus apChan offControl ctrl
  writeBank bus apChan offSlaveAddr addr8
  writeBank bus apChan offIntrStat intrPollMask
  writeBank bus apChan offFifoAddrClr 0x0005
  writeBank bus apChan offTransferLen len1
  if len2 != 0 then
    writeBank bus apChan offTransferLenAux len2
  writeBank bus apChan offTransacLen transac
  for i in [0:tx.size] do
    writeBank bus apChan offDataPort (tx.get! i).toUInt32
  writeBank bus apChan offIntrMask intrIrqMask
  writeBank bus apChan offMcuIntr 1
  writeBank bus apChan offStart 1

  let t0 ← Hw.ticks
  let mut stat : UInt32 := 0
  for _ in [0:50000] do
    let s ← readBank bus apChan offIntrStat
    if (s &&& intrPollMask) != 0 then
      stat := s
      break
    let now ← Hw.ticks
    if now - t0 ≥ 65000 then -- 5 ms timeout at 13 MHz
      stat := s
      break
    Hw.pause

  writeBank bus apChan offIntrMask 0
  writeBank bus apChan offIntrStat stat
  if (stat &&& intrErrMask) != 0 || (stat &&& intrComp) == 0 then
    return .error stat

  let mut out := ByteArray.empty
  for _ in [0:rxLen] do
    let b ← readBank bus apChan offDataPort
    out := out.push (b &&& 0xFF).toUInt8
  return .ok out

def MtkI2c.write (bus : MtkI2c) (addr7 : UInt8) (data : ByteArray) : BaseIO (Except UInt32 Unit) := do
  if data.size == 0 || data.size > 8 then return .error 0xFFFF
  let addr8 := (addr7.toUInt32 <<< 1)
  match ← waitAndFinish bus addr8 0x0028 data.size.toUInt32 0 1 data 0 with
  | .ok _ => return .ok ()
  | .error e => return .error e

def MtkI2c.read (bus : MtkI2c) (addr7 : UInt8) (len : Nat) : BaseIO (Except UInt32 ByteArray) := do
  if len == 0 || len > 8 then return .error 0xFFFF
  let addr8 := (addr7.toUInt32 <<< 1) ||| 1
  waitAndFinish bus addr8 0x0028 len.toUInt32 0 1 ByteArray.empty len

def MtkI2c.writeRead (bus : MtkI2c) (addr7 : UInt8) (tx : ByteArray) (rxLen : Nat) :
    BaseIO (Except UInt32 ByteArray) := do
  if tx.size == 0 || tx.size > 8 || rxLen == 0 || rxLen > 8 then return .error 0xFFFF
  let addr8 := (addr7.toUInt32 <<< 1)
  -- ACKERR_DET_EN (0x20) | DIR_CHANGE (0x10) | CLK_EXT_EN (0x08) | RS (0x02) = 0x3A
  waitAndFinish bus addr8 0x003A tx.size.toUInt32 rxLen.toUInt32 2 tx rxLen

/-! ## Scroll Wheel (`ocs,och1970` @ `0x0d` on `i2c6@1100d000`) -/

private def ochAddr : UInt8 := 0x0D
private def ochRegWia : UInt8 := 0x00
private def ochRegStXyz : UInt8 := 0x17
private def ochRegCntl2 : UInt8 := 0x21
private def ochStepDeg : Int := 20

private def tanQ16 : Array Nat := #[
  0, 1144, 2289, 3435, 4583, 5734, 6888, 8047,
  9210, 10380, 11556, 12739, 13930, 15130, 16340, 17560,
  18792, 20036, 21294, 22566, 23853, 25157, 26478, 27818,
  29179, 30560, 31964, 33392, 34846, 36327, 37837, 39378,
  40951, 42560, 44205, 45889, 47615, 49385, 51202, 53070,
  54991, 56970, 59009, 61113, 63287, 65536
]

private def atanOctant (small big : Nat) : Nat := Id.run do
  if big == 0 then return 0
  let ratio := (small <<< 16) / big
  for d in [1:tanQ16.size] do
    let cur := tanQ16[d]!
    if ratio ≤ cur then
      let prev := tanQ16[d - 1]!
      return if ratio - prev < cur - ratio then d - 1 else d
  return 45

private def ochAngle (s c : Int) : Option Nat :=
  if s == 0 && c == 0 then none
  else
    let absS := s.natAbs
    let absC := c.natAbs
    let a0 : Int :=
      if absS ≤ absC then Int.ofNat (atanOctant absS absC)
      else 90 - Int.ofNat (atanOctant absC absS)
    let a1 := if c < 0 then 180 - a0 else a0
    let a2 := if s < 0 then 360 - a1 else a1
    some ((a2 % 360 + 360) % 360).toNat

private def s16Be (b : ByteArray) (o : Nat) : Int :=
  let u := ((b.get! o).toNat <<< 8) ||| (b.get! (o + 1)).toNat
  if u ≥ 0x8000 then Int.ofNat u - 0x10000 else Int.ofNat u

structure Och1970 where
  bus : MtkI2c
  haveBase : Bool := false
  baseDeg : Nat := 0
  lastDeg : Nat := 0
  movedTicks : UInt64 := 0
  wia : UInt8 := 0
  deriving Repr, Inhabited

def Och1970.init : BaseIO (Except String Och1970) := do
  let wins ← Hw.windows
  if !hasWindow wins gpioBase 0x1000 then return .error "W:NOGPIO"
  gpioSetMode 161 1 -- SCL6
  gpioSetMode 162 1 -- SDA6
  gpioSetDirOut 173
  gpioSetMode 173 0 -- GPIO173 reset (active low)
  gpioWrite 173 false
  delayUs 10000
  gpioWrite 173 true
  delayUs 5000

  let some bus ← MtkI2c.init i2c6Base | return .error "W:NOI2C6"
  let wia ← match ← bus.writeRead ochAddr (ByteArray.mk #[ochRegWia]) 1 with
    | .ok b => pure (b.get! 0)
    | .error e => return .error s!"W:WIA={hex16 e}"
  let cntl2 ← match ← bus.writeRead ochAddr (ByteArray.mk #[ochRegCntl2]) 1 with
    | .ok b => pure (b.get! 0)
    | .error e => return .error s!"W:C2={hex16 e}"
  let baseCntl2 := (cntl2 &&& 0xC0) ||| 0x20 -- KEEP | SMR_HIGH_RANGE
  match ← bus.write ochAddr (ByteArray.mk #[ochRegCntl2, baseCntl2]) with
  | .error e => return .error s!"W:STB={hex16 e}"
  | .ok () => pure ()
  match ← bus.write ochAddr (ByteArray.mk #[ochRegCntl2, baseCntl2 ||| 0x0E]) with
  | .error e => return .error s!"W:RUN={hex16 e}"
  | .ok () => pure ()
  return .ok { bus, wia }

def Och1970.poll (w : Och1970) (nowTicks : UInt64) : BaseIO (Och1970 × List GpioKeys.KeyEvent) := do
  let .ok buf ← w.bus.writeRead ochAddr (ByteArray.mk #[ochRegStXyz]) 8
    | return (w, [])
  let x := s16Be buf 2
  let z := s16Be buf 6
  let some deg := ochAngle x z | return (w, [])
  if !w.haveBase then
    return ({ w with haveBase := true, baseDeg := deg, lastDeg := deg, movedTicks := nowTicks }, [])
  let degI := Int.ofNat deg
  let baseI := Int.ofNat w.baseDeg
  let rawDelta := degI - baseI
  let delta :=
    if rawDelta > 180 then rawDelta - 360
    else if rawDelta ≤ -180 then rawDelta + 360
    else rawDelta
  let rawSteps := delta / ochStepDeg
  let (nextBase, evs) : Nat × List GpioKeys.KeyEvent :=
    if rawSteps == 0 then
      (w.baseDeg, [])
    else
      let newBase := ((baseI + rawSteps * ochStepDeg) % 360 + 360) % 360
      let count := min 4 rawSteps.natAbs
      let ev : GpioKeys.KeyEvent := if rawSteps > 0 then .next else .prev
      (newBase.toNat, List.replicate count ev)
  let moved := (degI - Int.ofNat w.lastDeg).natAbs
  let angDist := min moved (360 - moved)
  let (movedTicks', lastDeg', finalBase) :=
    if angDist ≥ 2 then
      (nowTicks, deg, nextBase)
    else if delta % ochStepDeg != 0 && nowTicks - w.movedTicks ≥ 5200000 then -- 400 ms rest at 13 MHz
      (w.movedTicks, w.lastDeg, deg)
    else
      (w.movedTicks, w.lastDeg, nextBase)
  return ({
    w with
    baseDeg := finalBase
    lastDeg := lastDeg'
    movedTicks := movedTicks'
  }, evs)

/-! ## Touchscreen (`CST836` @ `0x15` and fallback `CST340` @ `0x1a` on `i2c4@11011000`) -/

inductive TouchChip where
  | cst836
  | cst340
  deriving BEq, DecidableEq, Repr, Inhabited

def TouchChip.label : TouchChip → String
  | .cst836 => "CST836"
  | .cst340 => "CST340"

structure R1Touch where
  bus : MtkI2c
  chip : TouchChip
  tap : Touch.TapState := {}
  lastDownTicks : UInt64 := 0
  deriving Repr, Inhabited

private def cst836ReadReg (bus : MtkI2c) (reg : UInt8) (len : Nat) : BaseIO (Except UInt32 ByteArray) := do
  -- Preserve the vendor driver's STOP between register write and read.
  match ← bus.write 0x15 (ByteArray.mk #[reg]) with
  | .error e => return .error e
  | .ok () => bus.read 0x15 len

def R1Touch.init : BaseIO (Except String R1Touch) := do
  let wins ← Hw.windows
  if !hasWindow wins gpioBase 0x1000 then return .error "T:NOGPIO"
  gpioSetMode 105 1 -- SCL4
  gpioSetMode 106 1 -- SDA4
  gpioSetDirIn 0
  gpioSetMode 0 0   -- GPIO0 IRQ
  gpioSetDirOut 174
  gpioSetMode 174 0 -- GPIO174 reset (active low)
  gpioWrite 174 false
  delayUs 20000
  gpioWrite 174 true
  delayUs 100000

  let some bus ← MtkI2c.init i2c4Base | return .error "T:NOI2C4"
  -- 1. Try primary R1 touch controller: Hynitron CST836 at 0x15
  match ← cst836ReadReg bus 0xA6 2 with
  | .ok _ => return .ok { bus, chip := .cst836 }
  | .error e836 =>
    -- 2. Try fallback R1 touch controller: Hynitron CST340 at 0x1a
    match ← bus.write 0x1A (ByteArray.mk #[0xD1, 0x01]) with
    | .ok () =>
      delayUs 10000
      match ← bus.writeRead 0x1A (ByteArray.mk #[0xD1, 0xFC]) 4 with
      | .ok _ =>
        delayUs 10000
        let _ ← bus.write 0x1A (ByteArray.mk #[0xD1, 0x09])
        delayUs 5000
        return .ok { bus, chip := .cst340 }
      | .error e340 =>
        return .error s!"T:{hex16 e836}/{hex16 e340}"
    | .error e340 =>
      return .error s!"T:{hex16 e836}/{hex16 e340}"

private def stepTap (t : R1Touch) (nowTicks : UInt64) (s : Touch.Sample) :
    R1Touch × Option (Nat × Nat) :=
  let lastDown := match s with | .down _ => nowTicks | .up => t.lastDownTicks
  let (tap', pt?) := t.tap.step s
  let t' := { t with tap := tap', lastDownTicks := lastDown }
  match pt? with
  | some p => (t', some (Touch.toPicture p 4799 6399 480 640))
  | none => (t', none)

def R1Touch.poll (t : R1Touch) (nowTicks : UInt64) : BaseIO (R1Touch × Option (Nat × Nat)) := do
  let irqHigh ← gpioRead 0
  let downActive := t.tap.start?.isSome
  match t.chip with
  | .cst836 =>
    if irqHigh && !downActive then return (t, none)
    match ← cst836ReadReg t.bus 0 5, ← cst836ReadReg t.bus 5 5 with
    | .ok b0, .ok b1 =>
      let rep := b0 ++ b1
      let count := (rep.get! 2 &&& 0x0F).toNat
      if (rep.get! 0 &&& 0x70) != 0 || count > 2 then
        return stepTap t nowTicks .up
      if count == 0 then
        return stepTap t nowTicks .up
      let p0 := rep.get! 3
      let p1 := rep.get! 4
      let p2 := rep.get! 5
      let p3 := rep.get! 6
      let event := p0 >>> 6
      let x := (((p0 &&& 0x0F).toNat) <<< 8) ||| p1.toNat
      let y := (((p2 &&& 0x0F).toNat) <<< 8) ||| p3.toNat
      if event == 1 || event == 3 || x ≥ 480 || y ≥ 640 then
        return stepTap t nowTicks .up
      return stepTap t nowTicks (.down { x := x * 10, y := y * 10 })
    | _, _ =>
      if downActive then return stepTap t nowTicks .up else return (t, none)
  | .cst340 =>
    if irqHigh && !downActive then return (t, none)
    match ← t.bus.writeRead 0x1A (ByteArray.mk #[0xD0, 0x00]) 7 with
    | .ok buf =>
      if buf.size < 7 || buf.get! 6 != 0xAB || buf.get! 0 == 0xAB then
        if downActive && irqHigh && nowTicks - t.lastDownTicks ≥ 1040000 then
          return stepTap t nowTicks .up
        return (t, none)
      let _ ← t.bus.write 0x1A (ByteArray.mk #[0xD0, 0x00, 0xAB])
      let touchCnt := (buf.get! 5 &&& 0x7F).toNat
      if touchCnt == 0 then
        return stepTap t nowTicks .up
      let sw := (buf.get! 0 &&& 0x0F) >>> 1
      let x := ((buf.get! 1).toNat <<< 4) ||| (((buf.get! 3).toNat >>> 4) &&& 0x0F)
      let y := ((buf.get! 2).toNat <<< 4) ||| ((buf.get! 3).toNat &&& 0x0F)
      if sw != 3 || x ≥ 480 || y ≥ 640 then
        return stepTap t nowTicks .up
      return stepTap t nowTicks (.down { x := x * 10, y := y * 10 })
    | .error _ =>
      if downActive && irqHigh && nowTicks - t.lastDownTicks ≥ 1040000 then
        return stepTap t nowTicks .up
      return (t, none)

end Kernel.R1Input
