import Kernel.Hw
import Kernel.Fdt

/-! # Rabbit R1 (MediaTek MT6765) hardware discovery (`Kernel.R1`)

Finds the R1's peripherals in the device tree its bootloader hands over in `x0`. The names and
addresses below are from the tree in Rabbit's stock firmware (rabbit_OS v0.8.293): the base tree
inside `boot.img` and the overlay in `dtbo.img` that the bootloader applies to it.

What the signer will need on this device, and where the tree says it is:

- **Watchdog and reset**: `toprgu@10007000` (`mediatek,mt6765-wdt`). The boot stub stops it.
- **Screen**: the framebuffer the bootloader left running, 480x640. Its address comes in `/chosen`
  (`atag,videolfb-*`), which the boot stub reads; `Hw.fbInfo` reports it.
- **USB**: `usb0@11200000` (`mediatek,mt6765-usb20`), a Mentor MUSB controller, not the Pixel's DWC3.
- **Touch**: a Hynitron controller at address `0x15` on `i2c4@11011000` (`hynitron,hyn_ts`).
- **Scroll wheel**: an OCH1970 hall sensor at `0x0d` on `i2c6@1100d000` (`och1970`).
- **Side button**: the keypad block `kp@10010000` (`mediatek,kp`) and the power-management chip
  behind `pwrap@1000d000` (`mediatek,mt6765-pwrap`).
- **Entropy**: a firmware call (`mediatek,mt67xx-rng`), which the boot stub asks for random words,
  and a `mediatek,trng` block at `0x1020f000`.

Only the watchdog and the firmware's random-number call are used so far. The rest is found and
reported, so that a probe run on the device shows whether the tree it was really given matches the
stock one. -/

namespace Kernel.R1

open Kernel.Fdt

/-- What the device tree says about the R1's peripherals. -/
structure R1Hw where
  wdtBase? : Option UInt64 := none
  usbBase? : Option UInt64 := none
  keypadBase? : Option UInt64 := none
  pwrapBase? : Option UInt64 := none
  trngBase? : Option UInt64 := none
  touchI2cBase? : Option UInt64 := none
  wheelI2cBase? : Option UInt64 := none
  /-- The overlay's touch-controller node is there: the bootloader applied `dtbo`. -/
  hasTouchNode : Bool := false
  hasWheelNode : Bool := false
  hasFirmwareRng : Bool := false
  deriving Repr, Inhabited

/-- Reads `R1Hw` out of a parsed device tree. `wdtBase?` is `none` on anything that is not an MT6765. -/
def discoverFromFdt (fdt : ParsedFdt) : R1Hw :=
  let base (compat : String) : Option UInt64 :=
    (fdt.findCompatible compat)[0]? |>.bind (·.regs[0]?) |>.map (·.1)
  let named (prefix_ : String) : Option UInt64 :=
    fdt.nodes.find? (·.name.startsWith prefix_) |>.bind (·.regs[0]?) |>.map (·.1)
  {
    wdtBase? := base "mediatek,mt6765-wdt"
    usbBase? := base "mediatek,mt6765-usb20"
    keypadBase? := base "mediatek,kp"
    pwrapBase? := base "mediatek,mt6765-pwrap"
    trngBase? := base "mediatek,trng"
    touchI2cBase? := named "i2c4@"
    wheelI2cBase? := named "i2c6@"
    hasTouchNode := (fdt.findCompatible "hynitron,hyn_ts").size > 0
    hasWheelNode := (fdt.findCompatible "och1970").size > 0
    hasFirmwareRng := (fdt.findCompatible "mediatek,mt67xx-rng").size > 0
  }

/-! ## Where the image may put its memory

The stock boot image loads the kernel at `0x40080000` and the device tree at `0x47880000`. The boot
stub keeps the image, its heap and its DMA arena between the two, on the reasoning that the
bootloader unpacks any kernel there and so keeps the stretch free. The bootloader also carves out
memory for other firmware and writes each carve-out into the tree as a node with a `reg`; none of
them should land in this window. `reservedInKernelWindow` lists any that do. -/

def kernelWindowBase : UInt64 := 0x40080000
def kernelWindowEnd : UInt64 := 0x47880000

/-- Nodes, other than `/memory` itself, with a `reg` that reaches into the kernel window. Device
registers are all below the start of RAM, so whatever turns up here is reserved memory. -/
def reservedInKernelWindow (fdt : ParsedFdt) : Array (String × UInt64 × UInt64) := Id.run do
  let mut out : Array (String × UInt64 × UInt64) := #[]
  for n in fdt.nodes do
    if n.name.startsWith "memory" then continue
    for (b, s) in n.regs do
      if s != 0 && b < kernelWindowEnd && b + s > kernelWindowBase then
        out := out.push (n.name, b, s)
  return out

/-! ## Watchdog registers (`toprgu`), as in Linux `drivers/watchdog/mtk_wdt.c` -/

def wdtRegMode : UInt64 := 0x00
def wdtRegLength : UInt64 := 0x04
def wdtRegStatus : UInt64 := 0x0C
def wdtRegNonRst : UInt64 := 0x20
def wdtRegNonRst2 : UInt64 := 0x24

/-- The watchdog's mode, timeout, last-reset status and the two registers that survive a reset, in
that order. `none` if the boot stub did not announce the watchdog's registers. -/
def readWatchdog (wdtBase : UInt64) : BaseIO (Option (Array UInt32)) := do
  if !(← Hw.windows).any (fun w => w.base == wdtBase && w.size ≥ 0x28) then return none
  let mut out : Array UInt32 := #[]
  for r in [wdtRegMode, wdtRegLength, wdtRegStatus, wdtRegNonRst, wdtRegNonRst2] do
    out := out.push (← Hw.read32 (wdtBase + r))
  return some out

end Kernel.R1
