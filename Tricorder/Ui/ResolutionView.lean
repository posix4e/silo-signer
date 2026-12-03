import Tricorder.Network
import Tricorder.Qr.Encode
import Tricorder.Ui.Font
import Tricorder.Ui.Layout
import Tricorder.Ui.State
import Tricorder.Ui.View

/-! # Resolution Editorial Light-Paper UI (`Tricorder.Ui.ResolutionView`)

Native `480 × 640` UI for the Rabbit R1 themed after <https://resolution.org/> (Light Paper):
- `#FFFFFF` paper background, `#16181D` ink, `#435A78` slate accent, `#DADCDD` hairline rules
- Every interactive control uses `DrawCmd.button`, so hitboxes and focus rings match identically. -/

namespace Tricorder.Ui.ResolutionView

open Tricorder.Signer

def paper : Color := Color.rgb 255 255 255
def ink : Color := Color.rgb 22 24 29
def accent : Color := Color.rgb 67 90 120
def highlight : Color := Color.rgb 46 59 78
def muted : Color := Color.rgb 122 127 138
def rule : Color := Color.rgb 218 220 221
def surface : Color := Color.rgb 244 245 247
def surfaceBtn : Color := Color.rgb 231 234 239
def alert : Color := Color.rgb 184 50 50
def ok : Color := Color.rgb 34 122 75
def regtestBadge : Color := Color.rgb 138 90 43

def bgColor : Color := paper
def focusRingColor : Color := ink

private def truncStr (s : String) (maxLen : Nat) : String :=
  if s.length ≤ maxLen then s else (s.take (maxLen - 3)).toString ++ "..."

private def wrapLines (s : String) (cols : Nat) (maxLines : Nat) : List String :=
  (wrapChars cols maxLines s.toList).map String.ofList

/-- Editorial Light-Paper chrome at `480 × 640`. Returns the usable body rectangle `(20, 120, 440, 478)`. -/
private def resolutionChrome (net : Network) (title statusMsg : String) (isErr unlocked : Bool) :
    List DrawCmd × Rect :=
  let w := 480
  let pad := 20
  let cw := w - 2 * pad
  let badgeColor := match net with
    | .mainnet => alert
    | .signet => accent
    | .regtest => regtestBadge
  let statusBg := if isErr then alert else surface
  let statusFg := if isErr then paper else highlight
  let lockTag := if unlocked then "LEAN 4 // OPEN" else "LEAN 4 // LOCK"
  let chrome : List DrawCmd := [
    -- Top slate accent rule
    .rect { x := 0, y := 0, w := w, h := 4 } accent,
    -- Masthead & network badge
    .text pad 18 "RESOLUTION" 3 ink,
    .pill { x := 368, y := 14, w := 92, h := 28 } badgeColor 6,
    .textCentered { x := 368, y := 14, w := 92, h := 28 } net.upperName 2 paper,
    -- Header hairline rule
    .rect { x := pad, y := 52, w := cw, h := 2 } rule,
    -- Sub-header title & lock indicator
    .text pad 62 (truncStr title 18) 2 accent,
    .text (w - pad - Font.textWidth lockTag 2) 62 lockTag 2 muted,
    -- Status strip
    .pill { x := pad, y := 84, w := cw, h := 28 } statusBg 6,
    .textCentered { x := pad + 6, y := 84, w := cw - 12, h := 28 } (truncStr statusMsg 34) 2 statusFg,
    -- Footer hairline rule & colophon
    .rect { x := pad, y := 604, w := cw, h := 2 } rule,
    .textCentered { x := pad, y := 612, w := cw, h := 20 } "RESOLUTION.ORG // LEAN 4" 2 muted
  ]
  (chrome, { x := pad, y := 120, w := cw, h := 478 })

/-- Editorial card with top and bottom hairline rules. -/
private def cardCmds (r : Rect) (fill : Color := surface) : List DrawCmd :=
  [ .pill r fill 8,
    .rect { x := r.x, y := r.y, w := r.w, h := 2 } rule,
    .rect { x := r.x, y := r.y + r.h - 2, w := r.w, h := 2 } rule ]

/-- Compact `480 × 640` 3×4 numeric PIN pad (`cy .. cy + 324`). -/
private def pinPadR1 (cx cy cw : Nat) (pinLen : Nat) (submitLabel : String) : List DrawCmd := Id.run do
  let boxH := 46
  let mut cmds : List DrawCmd := cardCmds { x := cx, y := cy, w := cw, h := boxH } surface ++ [
    .textCentered { x := cx, y := cy, w := cw, h := boxH }
      (if pinLen == 0 then "------" else String.ofList (List.replicate pinLen '*')) 3 ink
  ]
  let gap := 8
  let btnW := (cw - 2 * gap) / 3 -- 141 px
  let btnH := 60
  let startY := cy + boxH + 10
  let rows : List (List (String × ButtonId × Color × Color)) := [
    [("1", .pinDigit 1, surfaceBtn, ink), ("2", .pinDigit 2, surfaceBtn, ink), ("3", .pinDigit 3, surfaceBtn, ink)],
    [("4", .pinDigit 4, surfaceBtn, ink), ("5", .pinDigit 5, surfaceBtn, ink), ("6", .pinDigit 6, surfaceBtn, ink)],
    [("7", .pinDigit 7, surfaceBtn, ink), ("8", .pinDigit 8, surfaceBtn, ink), ("9", .pinDigit 9, surfaceBtn, ink)],
    [("DEL", .pinBackspace, rule, ink), ("0", .pinDigit 0, surfaceBtn, ink), (submitLabel, .pinSubmit, accent, paper)]
  ]
  let mut ry := startY
  for row in rows do
    let mut rx := cx
    for (lbl, id, bg, fg) in row do
      cmds := cmds ++ [.button id { x := rx, y := ry, w := btnW, h := btnH } lbl bg fg 2 8]
      rx := rx + btnW + gap
    ry := ry + btnH + gap
  return cmds

/-- Builds the `480 × 640` Resolution Light-Paper `List DrawCmd` for every signer screen. -/
def view (m : Model) : List DrawCmd :=
  let title := match m.screen with
    | .locked => "ACCESS LOCKED"
    | .setupChoice => "INIT KEY"
    | .setupWords _ p => s!"WORDS {p + 1}/2"
    | .setupRestore entered _ => s!"RESTORE WORD {min 24 (entered.size + 1)}"
    | .setupPin _ none _ => "SET PIN"
    | .setupPin _ (some _) _ => "CONFIRM PIN"
    | .home => "HOME"
    | .keys _ => "PUBLIC KEYS"
    | .inbox _ => "AIR-GAP INBOX"
    | .reviewDescriptor .. => "VERIFY WALLET"
    | .reviewTx _ false => "REVIEW TX"
    | .reviewTx _ true => "ARMED TO SIGN"
    | .signed _ => "SIGNED"
    | .diagnostics .. => "DIAGNOSTICS"
  let (chrome, body) := resolutionChrome m.network title m.statusMsg m.isError m.secrets.isSome
  let cx := body.x; let cy := body.y; let cw := body.w; let ch := body.h
  let content : List DrawCmd := match m.screen with
  | .locked =>
    let remaining := Vault.maxFailedAttempts - min m.failedAttempts Vault.maxFailedAttempts
    cardCmds { x := cx, y := cy, w := cw, h := 46 } surface ++
    [ .text (cx + 12) (cy + 6) "AIR-GAPPED SIGNER" 2 accent,
      .text (cx + 12) (cy + 26) s!"ATTEMPTS REMAINING: {remaining} / {Vault.maxFailedAttempts}" 2
        (if remaining ≤ 3 then alert else ink) ] ++
    pinPadR1 cx (cy + 56) cw m.pinInput.length "OPEN"

  | .setupChoice =>
    cardCmds { x := cx, y := cy + 4, w := cw, h := 196 } surface ++
    [ .text (cx + 16) (cy + 20) "RESOLUTION" 3 ink,
      .text (cx + 16) (cy + 54) "FORMALLY VERIFIED SIGNER" 2 accent,
      .rect { x := cx + 16, y := cy + 80, w := cw - 32, h := 1 } rule,
      .text (cx + 16) (cy + 94) "LEAN 4 // SECPCT // NO OS" 2 highlight,
      .text (cx + 16) (cy + 122) s!"NETWORK: {m.network.upperName} (AIR-GAPPED)" 2 accent,
      .text (cx + 16) (cy + 150) "SIDE KEY: SELECT" 2 muted,
      .text (cx + 16) (cy + 172) "HOLD 3S: REBOOT TO FASTBOOT" 2 muted,
      .button .setupGenerate { x := cx, y := cy + 220, w := cw, h := 76 } "GENERATE NEW 24 WORDS" accent paper 2 10,
      .button .setupRestore { x := cx, y := cy + 312, w := cw, h := 76 } "RESTORE 12 OR 24 WORDS" surfaceBtn ink 2 10 ]

  | .setupWords words page => Id.run do
    let startIdx := if page == 0 then 0 else 12
    let mut cmds : List DrawCmd := [
      .text cx cy "WRITE ON PAPER - NEVER PHOTOGRAPH" 2 alert
    ]
    let colW := (cw - 10) / 2
    let rowH := 46
    let gap := 8
    for row in [0:6] do
      for col in [0:2] do
        let idx := startIdx + row * 2 + col
        let word := words[idx]?.getD ""
        let bx := cx + col * (colW + 10)
        let by' := cy + 24 + row * (rowH + gap)
        cmds := cmds ++ cardCmds { x := bx, y := by', w := colW, h := rowH } surface ++ [
          .text (bx + 10) (by' + 16) s!"{idx + 1}. {word.toUpper}" 2 ink
        ]
    let btnY := cy + ch - 72
    let halfW := (cw - 12) / 2
    if page == 0 then
      cmds := cmds ++ [
        .button .setupPrevPage { x := cx, y := btnY, w := halfW, h := 64 } "BACK" surfaceBtn ink 2 8,
        .button .setupNextPage { x := cx + halfW + 12, y := btnY, w := halfW, h := 64 } "WORDS 13-24" accent paper 2 8
      ]
    else
      cmds := cmds ++ [
        .button .setupPrevPage { x := cx, y := btnY, w := halfW, h := 64 } "WORDS 1-12" surfaceBtn ink 2 8,
        .button .setupToPin { x := cx + halfW + 12, y := btnY, w := halfW, h := 64 } "SET PIN" ok paper 2 8
      ]
    return cmds

  | .setupRestore entered pref => Id.run do
    let cands := Bip39Ascii.matchingPrefix pref 6
    let mut cmds : List DrawCmd := cardCmds { x := cx, y := cy, w := cw, h := 40 } surface ++ [
      .text (cx + 12) (cy + 12) s!"WORD {min 24 (entered.size + 1)}: {pref.toUpper}_" 2 ink
    ]
    let sugY := cy + 48
    let halfW := (cw - 8) / 2
    for i in [0:cands.size] do
      let col := i % 2; let row := i / 2
      let wStr := cands[i]!
      cmds := cmds ++ [
        .button (.restorePickWord wStr)
          { x := cx + col * (halfW + 8), y := sugY + row * 44, w := halfW, h := 38 }
          wStr.toUpper accent paper 2 6
      ]
    let kbY := sugY + 136
    let letters := "ABCDEFGHIJKLMNOPQRSTUVWXYZ".toList.toArray
    let keyGap := 5
    let keyW := (cw - 6 * keyGap) / 7 -- 58 px
    let keyH := 44
    for i in [0:letters.size] do
      let col := i % 7; let row := i / 7
      let ch' := letters[i]!
      cmds := cmds ++ [
        .button (.restoreLetter ch')
          { x := cx + col * (keyW + keyGap), y := kbY + row * (keyH + keyGap), w := keyW, h := keyH }
          (String.singleton ch') surfaceBtn ink 2 6
      ]
    let actY := cy + ch - 68
    let thirdW := (cw - 16) / 3
    cmds := cmds ++ [
      .button .restoreBackspace { x := cx, y := actY, w := thirdW, h := 60 } "DEL CHR" surfaceBtn ink 2 8,
      .button .restorePopWord { x := cx + thirdW + 8, y := actY, w := thirdW, h := 60 } "UNDO W" surfaceBtn ink 2 8,
      .button .restoreSubmit { x := cx + 2 * (thirdW + 8), y := actY, w := thirdW, h := 60 }
        (if Bip39Ascii.acceptedLength entered.size then s!"OK {entered.size}" else s!"{entered.size}/12")
        (if Bip39Ascii.acceptedLength entered.size then ok else surface)
        (if Bip39Ascii.acceptedLength entered.size then paper else muted) 2 8
    ]
    return cmds

  | .setupPin _ first? buf =>
    let prompt := match first? with
      | none => "CREATE 6-12 DIGIT ACCESS CODE"
      | some _ => "CONFIRM ACCESS CODE"
    cardCmds { x := cx, y := cy, w := cw, h := 44 } surface ++
    [ .text (cx + 12) (cy + 14) prompt 2 accent ] ++
    pinPadR1 cx (cy + 52) cw buf.length "NEXT" ++
    [ .button .abortReview { x := cx, y := cy + ch - 64, w := cw, h := 56 } "ABORT SETUP" alert paper 2 8 ]

  | .home =>
    let fpStr := match m.secrets with
      | some (id, _) => id.fingerprintHex.toUpper
      | none => "LOCKED"
    let (wKind, wAddr) := match m.wallet with
      | some wal => (wal.kindLabel, truncStr wal.firstAddress 32)
      | none => ("NONE REGISTERED", "DROP INBOX/DESCRIPTOR.TXT")
    cardCmds { x := cx, y := cy, w := cw, h := 114 } surface ++
    [ .text (cx + 12) (cy + 10) s!"MASTER FP: {fpStr}" 2 ink,
      .text (cx + 12) (cy + 36) "ROLE:      OVERRIDE KEY" 2 accent,
      .text (cx + 12) (cy + 62) s!"WALLET:    {wKind}" 2 highlight,
      .text (cx + 12) (cy + 88) wAddr 2 muted,
      .button .navInbox { x := cx, y := cy + 130, w := cw, h := 66 } "SCAN AIR-GAP INBOX" accent paper 2 8,
      .button .navKeys { x := cx, y := cy + 208, w := cw, h := 66 } "PUBLIC KEYS & QR" surfaceBtn ink 2 8,
      .button .navDiag { x := cx, y := cy + 286, w := cw, h := 66 } "RUNTIME DIAGNOSTICS" surfaceBtn ink 2 8,
      .button .lockNow { x := cx, y := cy + 364, w := cw, h := 66 } "LOCK & WIPE RAM" alert paper 2 8 ]

  | .keys tab => Id.run do
    let halfTab := (cw - 8) / 2
    let mut cmds : List DrawCmd := [
      .button (.keysTab 0) { x := cx, y := cy, w := halfTab, h := 44 } "OVERRIDE KEY"
        (if tab == 0 then accent else surfaceBtn) (if tab == 0 then paper else ink) 2 6,
      .button (.keysTab 1) { x := cx + halfTab + 8, y := cy, w := halfTab, h := 44 } "ADDRESS 0"
        (if tab == 1 then accent else surfaceBtn) (if tab == 1 then paper else ink) 2 6
    ]
    let (hdr, payload) := match m.secrets, tab with
      | some (id, _), 0 => ("OVERRIDE XPUB EXPRESSION", id.overrideKeyExpression)
      | _, _ =>
        match m.wallet with
        | some wal => (s!"{wal.kindLabel} RECEIVE #0", wal.firstAddress)
        | none => ("NO WALLET REGISTERED", "")
    cmds := cmds ++ [.text cx (cy + 52) hdr 2 accent]
    if let some qr := Qr.encode payload then
      if !payload.isEmpty then
        cmds := cmds ++ [.qr { x := cx, y := cy + 74, w := cw, h := 236 } qr]
    let lines := wrapLines payload 34 3
    let mut ly := cy + 318
    for ln in lines do
      cmds := cmds ++ [.text cx ly ln 2 ink]
      ly := ly + 20
    let btnY := cy + ch - 68
    let halfW := (cw - 12) / 2
    cmds := cmds ++ [
      .button .navHome { x := cx, y := btnY, w := halfW, h := 60 } "HOME" surfaceBtn ink 2 8,
      .button .exportKeys { x := cx + halfW + 12, y := btnY, w := halfW, h := 60 } "EXPORT FILE" accent paper 2 8
    ]
    return cmds

  | .inbox entries => Id.run do
    let mut cmds : List DrawCmd := [
      .text cx cy "DROP DESCRIPTOR / PSBT IN INBOX/" 2 accent
    ]
    if entries.isEmpty then
      cmds := cmds ++ cardCmds { x := cx, y := cy + 30, w := cw, h := 120 } surface ++ [
        .text (cx + 12) (cy + 48) "NO FILES DETECTED" 2 muted,
        .text (cx + 12) (cy + 80) "INBOX/DESCRIPTOR.TXT | PSBT.B64" 2 ink,
        .text (cx + 12) (cy + 106) "INBOX/APPROVE.B64" 2 ink
      ]
    else
      let maxShow := min 5 entries.size
      for i in [0:maxShow] do
        let e := entries[i]!
        let kindTag := match e.kind with
          | .descriptor => "[DESC] "
          | .overridePsbt => "[PSBT] "
        let bg := match e.kind with
          | .descriptor => surfaceBtn
          | .overridePsbt => accent
        let fg := match e.kind with
          | .descriptor => ink
          | .overridePsbt => paper
        cmds := cmds ++ [
          .button (.openInboxItem i) { x := cx, y := cy + 28 + i * 72, w := cw, h := 62 }
            (truncStr (kindTag ++ e.fileName.toUpper) 30) bg fg 2 8
        ]
    let btnY := cy + ch - 68
    let halfW := (cw - 12) / 2
    cmds := cmds ++ [
      .button .navHome { x := cx, y := btnY, w := halfW, h := 60 } "HOME" surfaceBtn ink 2 8,
      .button .scanInbox { x := cx + halfW + 12, y := btnY, w := halfW, h := 60 } "RESCAN" accent paper 2 8
    ]
    return cmds

  | .reviewDescriptor fileName wal => Id.run do
    let mut cmds : List DrawCmd := cardCmds { x := cx, y := cy, w := cw, h := 290 } surface ++ [
      .text (cx + 14) (cy + 14) s!"FILE: {truncStr fileName.toUpper 26}" 2 muted,
      .text (cx + 14) (cy + 44) wal.kindLabel 2 ink,
      .text (cx + 14) (cy + 78) "VERIFY RECEIVE ADDRESS #0:" 2 accent
    ]
    let addrLines := wrapLines wal.firstAddress 30 3
    let mut ay := cy + 108
    for ln in addrLines do
      cmds := cmds ++ [.text (cx + 14) ay ln 2 ok]
      ay := ay + 24
    cmds := cmds ++ [
      .text (cx + 14) (cy + 196) "OUR OVERRIDE KEY: VERIFIED" 2 ok,
      .text (cx + 14) (cy + 226) s!"THRESHOLD: {wal.threshold} OF {wal.keyCount} KEYS" 2 ink,
      .text (cx + 14) (cy + 256) "CHECKSUM: VALID" 2 ink
    ]
    let btnY := cy + ch - 72
    let halfW := (cw - 12) / 2
    cmds := cmds ++ [
      .button .abortReview { x := cx, y := btnY, w := halfW, h := 64 } "ABORT" alert paper 2 8,
      .button .registerWallet { x := cx + halfW + 12, y := btnY, w := halfW, h := 64 } "REGISTER" ok paper 2 8
    ]
    return cmds

  | .reviewTx tx armed => Id.run do
    let mut cmds : List DrawCmd := cardCmds { x := cx, y := cy, w := cw, h := 74 } surface ++ [
      .text (cx + 12) (cy + 8) (truncStr s!"{tx.roleLabel} {tx.txidDisplay.take 8}" 34) 2 accent,
      .text (cx + 12) (cy + 30)
        (match tx.leaving with
         | some lv => s!"LEAVING: {View.formatSats lv}"
         | none => s!"INPUTS: {tx.inputCount}") 2 ink,
      .text (cx + 12) (cy + 52)
        (match tx.fee with
         | some fee => s!"FEE: {View.formatSats fee}  IN:{tx.inputCount}"
         | none => s!"OUTPUTS: {tx.outputs.size}") 2 highlight
    ]
    -- Every output is on exactly one page, with its whole address (30 cols × 3 lines holds up to 90 chars).
    let pages := tx.pageCount
    let page := min m.reviewPage (pages - 1)
    let first := page * outputsPerPage
    let last := min (first + outputsPerPage) tx.outputs.size
    let mut oy := cy + 82
    for i in [first:last] do
      let o := tx.outputs[i]!
      let badge := if o.isChange then "CHANGE" else "EXTERNAL"
      let bCol := if o.isChange then ok else alert
      let addrLines := wrapLines o.address 30 3
      cmds := cmds ++ cardCmds { x := cx, y := oy, w := cw, h := 80 } surface ++ [
        .text (cx + 12) (oy + 6) s!"OUT {i + 1}/{tx.outputs.size} {badge}: {View.formatSats o.sats}" 2 bCol,
        .text (cx + 12) (oy + 24) (addrLines[0]?.getD "") 2 ink,
        .text (cx + 12) (oy + 42) (addrLines[1]?.getD "") 2 ink,
        .text (cx + 12) (oy + 60) (addrLines[2]?.getD "") 2 ink
      ]
      oy := oy + 86
    let btnY := cy + ch - 70
    let halfW := (cw - 12) / 2
    if armed then
      cmds := cmds ++ [
        .button .abortReview { x := cx, y := btnY, w := halfW, h := 62 } "CANCEL" surfaceBtn ink 2 8,
        .button .confirmSign { x := cx + halfW + 12, y := btnY, w := halfW, h := 62 } "SIGN NOW" alert paper 2 8
      ]
    else
      if pages > 1 then
        let pagerY := btnY - 58
        if tx.isLastPage page then
          cmds := cmds ++ [
            .button .reviewPrevPage { x := cx, y := pagerY, w := cw, h := 48 } s!"BACK TO PAGE {page} OF {pages}" surfaceBtn ink 2 8 ]
        else
          cmds := cmds ++ [
            .button .reviewNextPage { x := cx, y := pagerY, w := halfW, h := 48 } s!"NEXT {page + 2}/{pages}" accent paper 2 8 ] ++
            (if page > 0 then
              [ .button .reviewPrevPage { x := cx + halfW + 12, y := pagerY, w := halfW, h := 48 } "PREVIOUS" surfaceBtn ink 2 8 ]
             else [])
      cmds := cmds ++ [
        .button .abortReview { x := cx, y := btnY, w := halfW, h := 62 } "ABORT" surfaceBtn ink 2 8 ] ++
        (if tx.isLastPage page then
          [ .button .armSign { x := cx + halfW + 12, y := btnY, w := halfW, h := 62 } "ARM SIGNER" accent paper 2 8 ]
         else [])
    return cmds

  | .signed res => Id.run do
    let mut cmds : List DrawCmd := cardCmds { x := cx, y := cy, w := cw, h := 86 } surface ++ [
      .text (cx + 12) (cy + 10) (truncStr res.summary 32) 2 ok,
      .text (cx + 12) (cy + 36) s!"TXID: {truncStr res.txidDisplay 26}" 2 ink,
      .text (cx + 12) (cy + 62) s!"OUT:  {truncStr res.outFileName.toUpper 26}" 2 accent
    ]
    if let some qr := Qr.encode res.payloadText then
      cmds := cmds ++ [.qr { x := cx, y := cy + 98, w := cw, h := 290 } qr]
    else
      cmds := cmds ++ cardCmds { x := cx, y := cy + 98, w := cw, h := 110 } surface ++ [
        .text (cx + 14) (cy + 128) "PSBT EXCEEDS SINGLE QR CAPACITY" 2 accent,
        .text (cx + 14) (cy + 158) "RETRIEVE FROM OUTBOX FILE" 2 ink
      ]
    let btnY := cy + ch - 70
    let halfW := (cw - 12) / 2
    cmds := cmds ++ [
      .button .navHome { x := cx, y := btnY, w := halfW, h := 62 } "HOME" accent paper 2 8,
      .button .lockNow { x := cx + halfW + 12, y := btnY, w := halfW, h := 62 } "LOCK NOW" alert paper 2 8
    ]
    return cmds

  | .diagnostics digest bigOk entropyHex =>
    let bigStr := match bigOk with
      | none => "NOT RUN YET"
      | some true => "PASS (216K CHECKS)"
      | some false => "FAILED"
    let bigCol := match bigOk with
      | some true => ok
      | some false => alert
      | none => muted
    cardCmds { x := cx, y := cy, w := cw, h := 200 } surface ++
    [ .text (cx + 12) (cy + 14) "VERIFIED MINIMAL RUNTIME" 2 accent,
      .text (cx + 12) (cy + 42) "SELF-TEST DIGEST:" 2 highlight,
      .text (cx + 12) (cy + 66) (truncStr digest 32) 2 ok,
      .text (cx + 12) (cy + 98) s!"BIG-NUMBERS: {bigStr}" 2 bigCol,
      .text (cx + 12) (cy + 128) "HARDWARE RANDOM SAMPLE:" 2 highlight,
      .text (cx + 12) (cy + 152) (truncStr entropyHex 32) 2 ink,
      .text (cx + 12) (cy + 178) "ALLOCATOR: MINI/ALLOC ZERO-ON-FREE" 2 muted,
      .button .runSelfTest { x := cx, y := cy + 218, w := cw, h := 62 } "RE-RUN SELF-TEST & ENTROPY" accent paper 2 8,
      .button .runBigTest { x := cx, y := cy + 292, w := cw, h := 62 } "RUN BIG-NUMBER VERIFY" surfaceBtn ink 2 8,
      .button .navHome { x := cx, y := cy + 366, w := cw, h := 62 } "RETURN HOME" surfaceBtn ink 2 8 ]
  chrome ++ content

end Tricorder.Ui.ResolutionView
