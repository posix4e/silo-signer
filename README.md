# silo-signer

The override key of a [silo](https://github.com/posix4e/silo) wallet, on a phone that runs nothing else.

silo is a co-signer for an exchange's Bitcoin hot wallet. The wallet is two of three keys: the exchange's,
silo's in an AWS Nitro Enclave, and an override key that a person holds. The exchange's key and the override
key spend without silo. That is how a payment above silo's limits is made on purpose, and how the funds come
out if the enclave is lost. This repository is the device for that third key. Its working name in the code is
"tricorder".

It is a Google Pixel 9 Pro XL with the signer as its whole software: no Android, no Linux, no C library, no
file system and no network. The signer is written in Lean 4 and runs on the minimal runtime of
[silo-os](https://github.com/posix4e/silo-os), copied here (see "The copy of silo-os" below). The same image
runs under QEMU, which is where it is tested.

## Status

- The image from this branch has run under QEMU only, where it co-signs for Taproot and SegWit v0 wallets of
  two of three keys against Bitcoin Core on regtest (`scripts/qemu-regtest-e2e`).
- An earlier image, commit `b605672`, ran on a Pixel 9 Pro XL on 2026-11-22: it made a key from the phone's
  hardware random source, and co-signed two payments from a Taproot wallet of two of three keys that a signet
  confirmed.
- An image built for mainnet from commit `519e5f0` ran on the same phone later that day. Its holder restored
  a key from 12 words on the touchscreen, accepted a SegWit v0 wallet of two of three keys, and signed one
  payment of 25,000 sats from it, which mainnet confirmed in block 977,106
  (`ad56e89c5505c7f8c457defaeef69575cd03e26edf62ecf335f9882bb317fefe`). The wallet held under 100,000 sats.
  Nothing changed after that commit has run on the phone.
- That is the only wallet with money in it whose key it has held, and nobody but its author has read it.
- On the Pixel the key is in memory only: switching the phone off loses it, and it comes back from its 12 or
  24 words. Keeping it on the phone's storage is written and tested under QEMU but is not safe to use yet (see
  `THREAT_MODEL.md`).
- The phone's bootloader is unlocked. Anyone holding the phone can put another image on it.
- A probe image for the Rabbit R1 builds, and runs under QEMU on a Cortex-A53 with the R1's device tree
  (`scripts/qemu-r1`). One R1 has had its bootloader unlocked and its state read over fastboot
  (`scripts/flash-r1 state`). The probe has been sent to it once, to start from memory. The R1 took it and
  reset about fifteen seconds later, and it is not known whether the probe ran.

## What it does

1. Makes 24 words from the phone's hardware random source, or takes 24 words its holder enters, and derives
   one account from them: `m/86'/coin'/0'`.
2. Is shown a wallet as a descriptor, `tr(KEY, sortedmulti_a(k, …))` or `wsh(sortedmulti(k, …))`. It takes the
   wallet only if its own key is in it, at least two different keys must sign, and its holder accepts it on
   the screen, where the first address is shown to compare.
3. Is handed a payment as a PSBT. It checks every input is the wallet's (for SegWit v0, against the whole
   previous transaction), works out what leaves, and refuses a fee over a tenth of the inputs.
4. Shows the payment: what leaves, the fee, and every output with its whole address, three to a page. It can
   be armed only from the last page, and signs only on a second press after arming.
5. Gives the signed PSBT back over the cable, and as a QR code on the screen.

Nothing sent over the cable signs. While a wallet or a payment is on the screen, nothing sent over the cable
replaces it. Left unlocked and alone for about five minutes, it locks and wipes its secrets from memory.

## What is proved, and what is not

`lake build TricorderGate` fails if any theorem named in `Tricorder/Gate.lean` has an unproved step or depends
on an axiom beyond Lean's three (`propext`, `Quot.sound`, `Classical.choice`).

Proved:

- The signing code (`SecpCt`, from [winnow-lean](https://github.com/winnowwallet/winnow-lean) at `v0.9.27`)
  signs what the plain reference signs, and a signature it checks is a valid one.
- The screens, as a state machine (`Tricorder/Proofs/StateProofs.lean`): a signature is asked for only by the
  confirm button, unlocked, on an armed payment, and for that payment; arming happens only from the last page
  of the outputs; a payment that arrives starts unarmed at the first page; locking wipes the secrets.
- A text no longer than the lines it is given is shown whole (`wrapChars_complete`), which is what the address
  lines rely on; a press lands on the button that is drawn there (`LayoutProofs.lean`).
- The rules for the cable (`Kernel/WireProofs.lean`): locked, nothing private is answered; while reviewing,
  nothing is replaced; only a regtest build lets the host press the buttons.
- Smaller facts about the page tables, the device-tree header, the storage slots, the frame buffer's bounds and
  the buttons' debounce (`Kernel/*Proofs.lean`), and about the runtime's allocator and big numbers (`Mini/`,
  `Runtime/`).

Not proved:

- That what is drawn is what was reviewed: the theorems are about the state machine and the layout, and the
  drawing code between them is tested (`Tests/JourneyTest.lean` reads the addresses off the drawn screen).
- That the firmware runs the state machine as written: `Tricorder/OsMain.lean`, the drivers and the boot code
  are tested, under QEMU and on the phone, and not proved.
- The review of a payment (`Tricorder/Signer/Review.lean`) and the wallet code under it, which is winnow's.
- About 2,400 lines of C and assembly in `boot/aarch64/` and `rt/`.
- Some proofs copied from silo-os use `bv_decide` (`Mini/WordProofs.lean`, `Runtime/Utf8Proofs.lean`). They are
  built, and are not among the gated theorems.

## Layout

```text
Tricorder/   Keys and the vault (Crypto/), wallets, review and signing (Signer/), the QR encoder (Qr/),
             the screens (Ui/), their proofs (Proofs/), the gate (Gate.lean), the firmware's main loop (OsMain.lean)
Kernel/      Page tables, device tree, entropy, storage slots, the cable's frames, USB, frame buffer, buttons
MkBoot/      The boot image and its signature, made in Lean
boot/, rt/   Boot code, and the runtime's C
Mini/, Runtime/   The runtime's Lean, from silo-os
Tests/       signer-test, journey-test, regtest-cli, boot-img-test
scripts/     build-bare, qemu-checks, qemu-regtest-e2e, qemu-r1, regtest-e2e, flash-komodo, r1-fastboot,
             flash-r1
tools/       tricorder_usb.c, the command line for the cable on macOS
```

## Building and testing

The Lean toolchain is named in `lean-toolchain`. The images also need Lean's AArch64 libraries in
`~/.elan/cross/` (or at `TRICORDER_ARM64_TOOLCHAIN`), `qemu-system-aarch64`, and for the runs against Bitcoin
Core `bitcoind` and `bitcoin-cli`.

```bash
lake build                          # everything, the proof gate included
.lake/build/bin/signer-test         # keys, vault, review, signing
.lake/build/bin/journey-test        # every screen by its buttons, to a signed payment
.lake/build/bin/boot-img-test       # the boot image and its signature

scripts/build-min regtest-cli && scripts/regtest-e2e      # the signer as a process, against Bitcoin Core
scripts/build-bare probe qemu regtest && scripts/qemu-checks       # nine things the memory layout must refuse
scripts/build-bare os qemu regtest && scripts/qemu-regtest-e2e     # the image under QEMU, against Bitcoin Core
```

`scripts/qemu-regtest-e2e` drives the image by the cable's frames. In a regtest build the host may press the
buttons, which is how the script gets through the screens. In a signet or mainnet build that frame is refused.

## On the Pixel

```bash
scripts/build-bare os komodo signet
scripts/flash-komodo slot-b os signet
clang -O2 -Wall -Wextra -framework IOKit -framework CoreFoundation -o build/tricorder-usb tools/tricorder_usb.c
```

`flash-komodo` writes slot `_b` only and leaves the phone's own system in slot `_a`. `build-bare` makes a
signing key for the image in `build/avb-keys/` the first time; `build/` is not in the repository.

```bash
build/tricorder-usb ping
build/tricorder-usb keys                        # refused while locked
build/tricorder-usb push-descriptor wallet.txt  # the wallet, for its holder to accept on the screen
build/tricorder-usb push-override payment.psbt  # a payment, for its holder to read, arm and sign
build/tricorder-usb poll                        # the signed payment, once it is signed
```

The live demo page in [silo-site](https://github.com/posix4e/silo-site) speaks the same frames from the browser
over WebUSB. Its test runs `regtest-cli` as the override key of the wallet silo's `scripts/live-signer start`
makes, of both kinds. The page has been run against a stand-in for the device, not against the Pixel.

## On the Rabbit R1

No image from here is known to have run on an R1. What there is: a probe image built for it, a way to run
that image under QEMU, and scripts that put an R1 into fastboot and send it the image. One R1 has been
unlocked and its bootloader's state read with them, and the probe has been sent to it once; what happened is
at the end of this section.

```bash
R1_STOCK_BOOT=/path/to/boot.img scripts/build-bare probe r1 signet
R1_STOCK_BOOT=/path/to/boot.img R1_STOCK_DTBO=/path/to/dtbo.img scripts/qemu-r1
```

`boot.img` and `dtbo.img` are the ones in Rabbit's published firmware
([rabbit-hmi-oss/firmware](https://github.com/rabbit-hmi-oss/firmware), rabbit_OS v0.8.293). The R1 is a
MediaTek MT6765, and its bootloader takes a different boot image from the Pixel's: header version 2,
2,048-byte pages, the kernel in a gzip wrapper, the device tree inside the image. `mkboot pack-v2` copies the
page size, the load addresses and the device tree from Rabbit's image, and `mkboot check-v2` packs Rabbit's
image again and passes only if every byte comes out the same. The output is a whole 32 MiB boot partition
that ends in an AVB footer signed with the key in `build/avb-keys/`: Rabbit's `vbmeta` points to the boot
partition with a chain descriptor, so the bootloader looks for a footer there.

The probe stops the watchdog, then writes its report on the screen the bootloader left running, 38 characters
across, a page at a time, and resets the device two minutes after the last page. `scripts/qemu-r1` runs the
same image on QEMU's Cortex-A53 with the R1's device tree and saves each page to `build/r1-sim/`.

What QEMU cannot show, and a first run on the device has to:

- That an unlocked R1 starts an image whose footer is signed with a key that is not Rabbit's.
- That the bootloader's framebuffer is 480 pixels to a row and 32 bits to a pixel. The bootloader passes its
  address and nothing else. The band along the top of the screen is light blue if it is.
- That the 120 MiB between where the bootloader loads a kernel and where it puts the device tree are free.
  The image keeps its heap there, 106 MiB of it, of which the probe uses 72. The probe lists any reserved
  memory the device tree places inside.
- That the firmware answers its random-number call. The R1's processor has no random-number instruction, so
  this is the only source. If the firmware refuses, a probe says so and starts anyway; the signer would not
  start.

The R1's processor also has no data-independent-timing mode, which `THREAT_MODEL.md` counts on for the Pixel.

Not written for the R1: USB (a Mentor MUSB controller, not the Pixel's DWC3), the touchscreen, the scroll
wheel, the side button, and screens laid out for 480 by 640.

### Putting the image on an R1

Rabbit lets an owner unlock the bootloader, at the cost of the warranty and of everything on the device.
Their instructions are at <https://www.rabbit.tech/support/article/unlock-bootloader-rabbit-r1>. Three
things they do not say, found on one R1 in December 2026:

- The switches are in OS3 on the web (`os3.rabbit.tech`, settings, r1), under "developer mode".
- The R1 takes the "bootloader unlock" switch only if it is awake on its home screen and on Wi-Fi at the
  moment the switch is turned on. Rabbit's server accepts the switch either way. Until the R1 has taken it,
  `fastboot flashing get_unlock_ability` answers 0 and `fastboot flashing unlock` is refused. Turning the
  switch off and on again with the R1 awake was what made it answer otherwise.
- There is no button combination for fastboot, and Rabbit's system has no adb. A powered-off R1 that is
  plugged in shows its preloader as a USB serial port for about a second and a half, and writing `FASTBOOT`
  to that port stops the bootloader in fastboot. Rabbit's web flash tool does this after a click that has to
  land inside the same second and a half. `scripts/r1-fastboot` waits for the port and writes to it the
  moment it appears. It is written for macOS only.

```bash
scripts/r1-fastboot            # then unplug the R1, switch it off, and plug it back in
fastboot flashing unlock       # once, after the R1 has taken the switch; wipes the R1
scripts/flash-r1 state         # what the bootloader says: locked or not, which slot, each slot's health
scripts/flash-r1 ram probe     # start the probe from memory, once; nothing on the R1 is written
scripts/flash-r1 slot probe    # write it to the slot the R1 is not using, and start that slot
scripts/flash-r1 back a        # start slot a again
```

`flash-r1` picks the R1 out of the fastboot devices by its product name and names it by serial number in
every command, so a phone that is also in fastboot is not written. It waits for an R1 with `r1-fastboot` if
none is there. `ram` and `slot` refuse a locked bootloader, `slot` refuses an image that is not the size of
the partition, and each of `ram`, `slot` and `back` says what it is about to do and asks first. `--dry-run`
prints the commands that would write or restart and sends none of them. `slot` does not write the slot
Rabbit's system runs from, and `back` returns to it; what the other slot's boot partition held, the system
from before the last update, is lost. Never run `fastboot flashing lock` on an R1 that holds anything but
Rabbit's own images.

`state` and the dry runs of the other three have been run against the unlocked R1, and `ram probe` has been
run once. `slot` and `back` have not.

In that one run the bootloader took the image and the R1 left USB without answering the `boot` command, so
`fastboot` reported a failed read. Fifteen seconds after the image was sent the R1 showed its preloader
again, which is a reset, and it then started the way it does when it is plugged in while off. Nobody was
watching the screen. Nothing on the R1 was written.
[Issue 15](https://github.com/posix4e/silo-signer/issues/15) has the times and what to try next.

Not known about that R1:

- Why that run ended in a reset: whether the probe ran and the watchdog it should have stopped reset it, or
  the bootloader never reached the probe. Starting from memory is a different path in the bootloader from
  starting a boot partition, which is what `slot` uses.
- Whether the device tree in `boot.img` suits it. That R1 runs firmware newer than any Rabbit has published:
  its bootloader was built on 2026-09-10, and the newest published firmware, v0.8.293, is from May 2025.
  `boot.img` carries v0.8.293's device tree, and the bootloader lays the R1's own, newer overlay over it.
- Whether the bootloader goes back to the other slot by itself when the slot it was told to start never
  marks itself good. Both slots show one try left.

## The copy of silo-os

`Mini/`, `Runtime/`, `fuzz/` and most of `rt/` are silo-os's, copied in November 2026 and not a dependency, so
they will drift. `rt/bare/` and `Kernel/Hw.lean` differ from silo-os's because the machine does.

See `THREAT_MODEL.md` for who it is meant to stand against and where it does not.

## License

Licensed under the GNU Affero General Public License, version 3 ([LICENSE](LICENSE)).
