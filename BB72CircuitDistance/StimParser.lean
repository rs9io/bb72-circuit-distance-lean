/-
Copyright (c) 2026 Dale Richards-Smith, RS9 Systems.
Pure, kernel-checked `.stim` subset parser, validator, and circuit bridge inside Lean 4:
  1. Parses verbatim `.stim` lines directly from UTF-8 `ByteArray` (`String.toByteArray.data.toList`)
     purely inside Lean 4's kernel (single-pass tail-recursive, zero `sorry`, zero `native_decide`).
  2. Enforces strict line boundaries (rejects embedded `\n`), mandatory token whitespace, valid
     `DETECTOR(...)` integer coordinate tuples, strict positive finite decimal probability literals
     `0.<d1>...<dk>` (`1 ≤ k ≤ 9`, nonzero), pairwise-disjoint qubit targets within every gate/noise
     batch (ensuring Stim's simultaneous-gate-then-noise semantics matches sequential lowering),
     and exact gate/noise target pairing.
  3. Resolves EVERY `DETECTOR` `rec[-k]` operand against the complete chronological measurement log
     (checking exact basis, cycle, and check index against `sparsifyDetR`), plus terminal data
     readout and all 12 `OBSERVABLE_INCLUDE` masks against `lzRow` / `lxRow`. Note: `TICK`
     instructions are accepted as Stim timing-annotation separators (no Pauli-frame effect).
  4. Proves exact semantic lifting from the parsed `.stim` op stream (`stripNoiselessIdle`)
     to `ibmBB72CircuitR`, plus the universal terminal-cycle stabilizer-membership theorem
     (`tail_cycle_silent_zero_syndrome`) showing every silent error has zero final syndrome.
  5. Verifies exact compilation of the pinned IBM `fa77e33` BB72 specialization (Z-memory, X-memory)
     and valid `d = 3` comparison `.stim` files via `decide +kernel`, plus 9 `.stim` negative controls
     (including relocated detector blocks, zero-exponent noise, embedded newlines, overlapping CNOT
     batches, and malformed detector coordinates).
-/
import BB72CircuitDistance.BitOps
import BB72CircuitDistance.BB72Code
import BB72CircuitDistance.Circuit
import BB72CircuitDistance.SearchCore
import BB72CircuitDistance.PinnedStim

namespace BB72CircuitDistance

/-! ### 1. Pure Stim Subset AST & Single-Pass ByteArray Parser -/

/-- Parsed instruction from the standard QEC memory subset of Stim `.stim` format. -/
inductive StimInst where
  | R (qs : List Nat)
  | RX (qs : List Nat)
  | M (qs : List Nat)
  | MX (qs : List Nat)
  | CX (pairs : List (Nat × Nat))
  | DEPOLARIZE1 (qs : List Nat)
  | DEPOLARIZE2 (pairs : List (Nat × Nat))
  | X_ERROR (qs : List Nat)
  | Z_ERROR (qs : List Nat)
  | TICK
  | DETECTOR (recOffsets : List Nat)
  | OBSERVABLE_INCLUDE (idx : Nat) (recOffsets : List Nat)
  deriving DecidableEq, Repr

@[inline] private def byteNat (u : UInt8) : Nat := u.toBitVec.toFin.val
@[inline] private def isWsByte (b : Nat) : Bool := b == 32 || b == 9 || b == 13
@[inline] private def isDigByte (b : Nat) : Bool := 48 ≤ b && b ≤ 57

private def skipWsBytes : List UInt8 → List UInt8
  | [] => []
  | u :: rest => if isWsByte (byteNat u) then skipWsBytes rest else u :: rest

private def readOpBytes (acc : List Nat) : List UInt8 → List Nat × List UInt8
  | [] => (acc.reverse, [])
  | u :: rest =>
    let b := byteNat u
    if isWsByte b || b == 40 || b == 35 then (acc.reverse, u :: rest)
    else readOpBytes (b :: acc) rest

private def readParenBytes (acc : List Nat) : List UInt8 → Option (List Nat × List UInt8)
  | [] => none
  | u :: rest =>
    let b := byteNat u
    if b == 41 then some (acc.reverse, rest)
    else readParenBytes (b :: acc) rest

private def parseNatBytesAux : List Nat → Nat → Option Nat
  | [], acc => some acc
  | b :: bs, acc =>
    if isDigByte b then parseNatBytesAux bs (acc * 10 + (b - 48))
    else none

private def parseNatBytes : List Nat → Option Nat
  | [] => none
  | bs => parseNatBytesAux bs 0

/-- Reject any embedded LF (`\n`, byte 10) inside a line element of `List String`. -/
private def hasNewlineBytes : List UInt8 → Bool
  | [] => false
  | u :: rest => if byteNat u == 10 then true else hasNewlineBytes rest

/-- Check that a probability argument inside `(...)` is a strict positive finite decimal literal
    of the form `0.<d1>...<dk>` (`1 ≤ k ≤ 9`, at least one nonzero digit, no sign or exponent).
    Every accepted literal denotes a valid Stim probability strictly in `[10⁻⁹, 1 - 10⁻⁹]`,
    guaranteeing nonzero fault support in Stim and rejecting `0`, `0.0`, `0e1`, `1e-9999`,
    `-0.1`, `2`, and malformed decimals such as `1..2`. -/
private def validPosProbBytes : List Nat → Bool
  | 48 :: 46 :: rest =>
    let rec go (len : Nat) (hasNZ : Bool) : List Nat → Bool
      | [] => len ≥ 1 && len ≤ 9 && hasNZ
      | b :: bs =>
        if isDigByte b && len < 9 then go (len + 1) (hasNZ || b != 48) bs
        else false
    go 0 false rest
  | _ => false

private inductive CoordState where
  | start
  | inNum
  | afterNum

/-- Validate optional `DETECTOR(...)` coordinate tuple: nonempty comma-separated list of
    non-negative decimal integers (with optional spaces/tabs around commas). -/
private def validDetCoordsBytes (bs : List Nat) : Bool :=
  let rec go (st : CoordState) : List Nat → Bool
    | [] => match st with | .start => false | .inNum | .afterNum => true
    | b :: rest =>
      match st with
      | .start =>
        if isWsByte b then go .start rest
        else if isDigByte b then go .inNum rest
        else false
      | .inNum =>
        if isDigByte b then go .inNum rest
        else if isWsByte b then go .afterNum rest
        else if b == 44 then go .start rest
        else false
      | .afterNum =>
        if isWsByte b then go .afterNum rest
        else if b == 44 then go .start rest
        else false
  go .start bs

/-- Verify that all qubit indices in a batch are pairwise distinct (`< 144`), ensuring that
    Stim's simultaneous-gate-then-noise semantics matches sequential per-gate lowering. -/
private def allDistinctQubits (seen : Nat) : List Nat → Bool
  | [] => true
  | q :: qs =>
    if seen.testBit q then false
    else allDistinctQubits (seen ^^^ (1 <<< q)) qs

/-- Single-pass structurally-recursive parse of whitespace-separated qubit indices `< 144`. -/
private def parseQubitsBytesAux (inNum : Bool) (cur : Nat) (acc : List Nat) : List UInt8 → Option (List Nat)
  | [] =>
    if inNum then
      if cur < 144 then some (cur :: acc).reverse else none
    else
      match acc with | [] => none | _ => some acc.reverse
  | u :: rest =>
    let b := byteNat u
    if inNum then
      if isDigByte b then
        let cur' := cur * 10 + (b - 48)
        if cur' < 144 then parseQubitsBytesAux true cur' acc rest else none
      else if isWsByte b then
        if cur < 144 then parseQubitsBytesAux false 0 (cur :: acc) rest else none
      else if b == 35 then
        if cur < 144 then some (cur :: acc).reverse else none
      else none
    else
      if isWsByte b then parseQubitsBytesAux false 0 acc rest
      else if b == 35 then
        match acc with | [] => none | _ => some acc.reverse
      else if isDigByte b then parseQubitsBytesAux true (b - 48) acc rest
      else none

/-- Require at least one leading whitespace separator, valid `< 144` targets, and pairwise distinctness. -/
private def parseQubitsBytes : List UInt8 → Option (List Nat)
  | [] => none
  | u :: rest =>
    if isWsByte (byteNat u) then
      match parseQubitsBytesAux false 0 [] rest with
      | some qs => if allDistinctQubits 0 qs then some qs else none
      | none => none
    else none

/-- Structurally-recursive pairing of even-length qubit lists into `(ctrl, tgt)` pairs (`ctrl ≠ tgt`). -/
private def pairUpQubitsAux (pending : Option Nat) (acc : List (Nat × Nat)) : List Nat → Option (List (Nat × Nat))
  | [] =>
    match pending, acc with
    | none, _ :: _ => some acc.reverse
    | _, _ => none
  | q :: rest =>
    match pending with
    | none => pairUpQubitsAux (some q) acc rest
    | some c =>
      if c != q then pairUpQubitsAux none ((c, q) :: acc) rest else none

private def pairUpQubits (qs : List Nat) : Option (List (Nat × Nat)) :=
  pairUpQubitsAux none [] qs

private inductive RecParseState where
  | needWs
  | idle
  | gotR
  | gotE
  | gotC
  | gotL
  | digits (cur : Nat) (hasDig : Bool)

/-- Single-pass structurally-recursive parse of whitespace-separated `rec[-k]` targets (`k > 0`),
    requiring whitespace before the first target and between consecutive targets. -/
private def parseRecsBytesAux (st : RecParseState) (acc : List Nat) : List UInt8 → Option (List Nat)
  | [] =>
    match st, acc with
    | .idle, _ :: _ => some acc.reverse
    | .needWs, _ :: _ => some acc.reverse
    | _, _ => none
  | u :: rest =>
    let b := byteNat u
    match st with
    | .needWs =>
      if isWsByte b then parseRecsBytesAux .idle acc rest
      else if b == 35 then
        match acc with | [] => none | _ => some acc.reverse
      else none
    | .idle =>
      if isWsByte b then parseRecsBytesAux .idle acc rest
      else if b == 35 then
        match acc with | [] => none | _ => some acc.reverse
      else if b == 114 then parseRecsBytesAux .gotR acc rest
      else none
    | .gotR => if b == 101 then parseRecsBytesAux .gotE acc rest else none
    | .gotE => if b == 99 then parseRecsBytesAux .gotC acc rest else none
    | .gotC => if b == 91 then parseRecsBytesAux .gotL acc rest else none
    | .gotL => if b == 45 then parseRecsBytesAux (.digits 0 false) acc rest else none
    | .digits cur hasDig =>
      if isDigByte b then parseRecsBytesAux (.digits (cur * 10 + (b - 48)) true) acc rest
      else if b == 93 && hasDig && cur > 0 then parseRecsBytesAux .needWs (cur :: acc) rest
      else none

private def parseRecsBytes (bs : List UInt8) : Option (List Nat) :=
  parseRecsBytesAux .needWs [] bs

private def restIsEmptyBytes : List UInt8 → Bool
  | [] => true
  | u :: rest =>
    let b := byteNat u
    if isWsByte b then restIsEmptyBytes rest else b == 35

-- Precomputed ASCII byte codes for opcodes
private def opR : List Nat := [82]
private def opRX : List Nat := [82, 88]
private def opM : List Nat := [77]
private def opMX : List Nat := [77, 88]
private def opCX : List Nat := [67, 88]
private def opTICK : List Nat := [84, 73, 67, 75]
private def opDEP1 : List Nat := [68, 69, 80, 79, 76, 65, 82, 73, 90, 69, 49]
private def opDEP2 : List Nat := [68, 69, 80, 79, 76, 65, 82, 73, 90, 69, 50]
private def opXERR : List Nat := [88, 95, 69, 82, 82, 79, 82]
private def opZERR : List Nat := [90, 95, 69, 82, 82, 79, 82]
private def opDET : List Nat := [68, 69, 84, 69, 67, 84, 79, 82]
private def opOBS : List Nat := [79, 66, 83, 69, 82, 86, 65, 66, 76, 69, 95, 73, 78, 67, 76, 85, 68, 69]

private def parseStimLineBytes (line : List UInt8) : Option (Option StimInst) :=
  if hasNewlineBytes line then none
  else
  match skipWsBytes line with
  | [] => some none
  | u :: rest =>
    if byteNat u == 35 then some none
    else
      let (op, afterOp) := readOpBytes [] (u :: rest)
      let (argOpt, tailBytes) : Option (List Nat) × Option (List UInt8) :=
        match afterOp with
        | u' :: r' =>
          if byteNat u' == 40 then
            match readParenBytes [] r' with
            | none => (none, none)
            | some (arg, after) => (some arg, some after)
          else (none, some (u' :: r'))
        | [] => (none, some [])
      match tailBytes with
      | none => none
      | some tb =>
        if op == opCX then
          match argOpt with
          | none =>
            match parseQubitsBytes tb with
            | none => none
            | some qs => (pairUpQubits qs).map (some ∘ StimInst.CX)
          | some _ => none
        else if op == opDEP2 then
          match argOpt with
          | some arg =>
            if validPosProbBytes arg then
              match parseQubitsBytes tb with
              | none => none
              | some qs => (pairUpQubits qs).map (some ∘ StimInst.DEPOLARIZE2)
            else none
          | none => none
        else if op == opDET then
          let coordsOk := match argOpt with
            | none => true
            | some arg => validDetCoordsBytes arg
          if coordsOk then (parseRecsBytes tb).map (some ∘ StimInst.DETECTOR) else none
        else if op == opTICK then
          match argOpt with
          | none => if restIsEmptyBytes tb then some (some StimInst.TICK) else none
          | some _ => none
        else if op == opDEP1 then
          match argOpt with
          | some arg =>
            if validPosProbBytes arg then (parseQubitsBytes tb).map (some ∘ StimInst.DEPOLARIZE1) else none
          | none => none
        else if op == opR then
          match argOpt with
          | none => (parseQubitsBytes tb).map (some ∘ StimInst.R)
          | some _ => none
        else if op == opRX then
          match argOpt with
          | none => (parseQubitsBytes tb).map (some ∘ StimInst.RX)
          | some _ => none
        else if op == opM then
          match argOpt with
          | none => (parseQubitsBytes tb).map (some ∘ StimInst.M)
          | some _ => none
        else if op == opMX then
          match argOpt with
          | none => (parseQubitsBytes tb).map (some ∘ StimInst.MX)
          | some _ => none
        else if op == opXERR then
          match argOpt with
          | some arg =>
            if validPosProbBytes arg then (parseQubitsBytes tb).map (some ∘ StimInst.X_ERROR) else none
          | none => none
        else if op == opZERR then
          match argOpt with
          | some arg =>
            if validPosProbBytes arg then (parseQubitsBytes tb).map (some ∘ StimInst.Z_ERROR) else none
          | none => none
        else if op == opOBS then
          match argOpt with
          | some arg =>
            match parseNatBytes arg, parseRecsBytes tb with
            | some idx, some recs => some (some (StimInst.OBSERVABLE_INCLUDE idx recs))
            | _, _ => none
          | none => none
        else none

private def parseStringLinesAux : List String → List StimInst → Option (List StimInst)
  | [], acc => some acc.reverse
  | l :: ls, acc =>
    match parseStimLineBytes l.toByteArray.data.toList with
    | none => none
    | some none => parseStringLinesAux ls acc
    | some (some inst) => parseStringLinesAux ls (inst :: acc)

/-- Pure kernel-checked parser from verbatim `.stim` lines to `List StimInst`. -/
def parseStimLines (lines : List String) : Option (List StimInst) :=
  parseStringLinesAux lines []

/-! ### 2. Strict Stim-to-Circuit Compiler & Detector/Observable Validator -/

private def rangeData : List Nat := List.range 72
private def rangeZA : List Nat := List.range' 72 36
private def rangeXA : List Nat := List.range' 108 36
private def rangeDataZA : List Nat := List.range 108

/-- Convert a list of `rec[-k]` offsets against a 72-qubit terminal readout into a 72-bit mask,
    requiring every `1 ≤ k ≤ 72` and no duplicates. -/
private def recOffsetsToDataMask : List Nat → Nat → Option Nat
  | [], acc => some acc
  | k :: ks, acc =>
    if 1 ≤ k && k ≤ 72 then
      let q := 72 - k
      if acc.testBit q then none
      else recOffsetsToDataMask ks (acc ^^^ (1 <<< q))
    else none

/-- Verify that the trailing instructions are exactly the 12 `OBSERVABLE_INCLUDE(0..11)`
    definitions matching `lzRow` (for Z-memory / `Sector.X`) or `lxRow` (for X-memory / `Sector.Z`). -/
private def verifyObservables (sec : Sector) (a : Nat) : List StimInst → Bool
  | [] => a == 12
  | .OBSERVABLE_INCLUDE idx recs :: rest =>
    if idx == a && a < 12 then
      let expected := match sec with | .X => lzRow a | .Z => lxRow a
      match recOffsetsToDataMask recs 0 with
      | some m => if m == expected then verifyObservables sec (a + 1) rest else false
      | none => false
    else false
  | _ :: _ => false

private def prependPairsAsCnot (noisy : Bool) : List (Nat × Nat) → List Op → List Op
  | [], acc => acc
  | (c, t) :: ps, acc => prependPairsAsCnot noisy ps (Op.cnot c t noisy :: acc)

private def prependIdleTrue : List Nat → List Op → List Op
  | [], acc => acc
  | q :: qs, acc => prependIdleTrue qs (Op.idle q true :: acc)

private def prependPrepX (noisy : Bool) : Nat → List Op → List Op
  | 0, acc => acc
  | k + 1, acc => prependPrepX noisy k (Op.prepX (35 - k) noisy :: acc)

private def prependPrepZ (noisy : Bool) : Nat → List Op → List Op
  | 0, acc => acc
  | k + 1, acc => prependPrepZ noisy k (Op.prepZ (35 - k) noisy :: acc)

private def prependMeasZ (cyc : Nat) (noisy : Bool) : Nat → List Op → List Op
  | 0, acc => acc
  | k + 1, acc =>
    let j := 35 - k
    prependMeasZ cyc noisy k (Op.measZ j (36 * cyc + j) noisy :: acc)

private def prependMeasX (cyc : Nat) (noisy : Bool) : Nat → List Op → List Op
  | 0, acc => acc
  | k + 1, acc =>
    let j := 35 - k
    prependMeasX cyc noisy k (Op.measX j (36 * cyc + j) noisy :: acc)

private inductive StimPending where
  | none
  | rx (qs : List Nat)
  | r (qs : List Nat)
  | cx (ps : List (Nat × Nat))
  | xerr (qs : List Nat)
  | zerr (qs : List Nat)

private def flushPending : StimPending → List Op → Option (List Op)
  | .none, opsRev => some opsRev
  | .rx qs, opsRev => if qs == rangeXA then some (prependPrepX false 36 opsRev) else none
  | .r qs, opsRev => if qs == rangeZA then some (prependPrepZ false 36 opsRev) else none
  | .cx ps, opsRev => some (prependPairsAsCnot false ps opsRev)
  | .xerr _, _ => none
  | .zerr _, _ => none

/-- Resolve a Stim backward measurement reference `rec[-k]` (`k ≥ 1`) against the complete
    chronological log of 36-ancilla measurement blocks executed so far (`measLogRev`, newest first).
    Each log entry `(isZ, cyc)` records 36 consecutive measurements of Z-ancillas (`isZ = true`)
    or X-ancillas (`isZ = false`) for cycle `cyc`, returning `(isZ, cyc, checkIdx)`. -/
private def resolveRecLog : List (Bool × Nat) → Nat → Option (Bool × Nat × Nat)
  | [], _ => none
  | (isZ, cyc) :: rest, k =>
    if 1 ≤ k && k ≤ 36 then some (isZ, cyc, 36 - k)
    else if k > 36 then resolveRecLog rest (k - 36)
    else none

/-- Strictly 1-element structurally-recursive compiler/validator over `List StimInst`.
    Maintains the complete chronological measurement log `measLogRev` so every `DETECTOR`
    `rec[-k]` target is verified for exact basis, cycle, and check index. -/
private def compileStimBody (sec : Sector) (numCycles : Nat) :
    Nat → Nat → Nat → List (Bool × Nat) → StimPending → List Op → List StimInst → Option (List Op)
  | _, _, _, _, _, _, [] => none
  | zCyc, xCyc, detCount, measLogRev, pend, opsRev, inst :: rest =>
    -- First check paired (gate + noise) or (noise + measurement) combinations
    match pend, inst with
    | .rx qs, .Z_ERROR qs' =>
      if qs == rangeXA && qs' == rangeXA then
        compileStimBody sec numCycles zCyc xCyc detCount measLogRev .none (prependPrepX true 36 opsRev) rest
      else none
    | .r qs, .X_ERROR qs' =>
      if qs == rangeZA && qs' == rangeZA then
        compileStimBody sec numCycles zCyc xCyc detCount measLogRev .none (prependPrepZ true 36 opsRev) rest
      else none
    | .cx ps, .DEPOLARIZE2 ps' =>
      if ps == ps' then
        compileStimBody sec numCycles zCyc xCyc detCount measLogRev .none (prependPairsAsCnot true ps opsRev) rest
      else none
    | .xerr qs, .M qs' =>
      if qs == rangeZA && qs' == rangeZA then
        compileStimBody sec numCycles (zCyc + 1) xCyc detCount ((true, zCyc) :: measLogRev) .none
          (prependMeasZ zCyc true 36 opsRev) rest
      else none
    | .zerr qs, .MX qs' =>
      if qs == rangeXA && qs' == rangeXA then
        compileStimBody sec numCycles zCyc (xCyc + 1) detCount ((false, xCyc) :: measLogRev) .none
          (prependMeasX xCyc true 36 opsRev) rest
      else none
    | _, _ =>
      -- Otherwise flush any pending noiseless gate and process `inst` directly
      match flushPending pend opsRev with
      | none => none
      | some opsRev' =>
        match inst with
        | .TICK =>
          compileStimBody sec numCycles zCyc xCyc detCount measLogRev .none opsRev' rest
        | .RX qs =>
          compileStimBody sec numCycles zCyc xCyc detCount measLogRev (.rx qs) opsRev' rest
        | .R qs =>
          compileStimBody sec numCycles zCyc xCyc detCount measLogRev (.r qs) opsRev' rest
        | .CX ps =>
          compileStimBody sec numCycles zCyc xCyc detCount measLogRev (.cx ps) opsRev' rest
        | .X_ERROR qs =>
          compileStimBody sec numCycles zCyc xCyc detCount measLogRev (.xerr qs) opsRev' rest
        | .Z_ERROR qs =>
          compileStimBody sec numCycles zCyc xCyc detCount measLogRev (.zerr qs) opsRev' rest
        | .DEPOLARIZE1 qs =>
          compileStimBody sec numCycles zCyc xCyc detCount measLogRev .none (prependIdleTrue qs opsRev') rest
        | .M qs =>
          if qs == rangeZA then
            compileStimBody sec numCycles (zCyc + 1) xCyc detCount ((true, zCyc) :: measLogRev) .none
              (prependMeasZ zCyc false 36 opsRev') rest
          else if sec == Sector.X && qs == rangeData then
            let totalCycles := numCycles + 2
            if zCyc == totalCycles && xCyc == totalCycles && detCount == 36 * totalCycles &&
               verifyObservables Sector.X 0 rest then
              some opsRev'.reverse
            else none
          else none
        | .MX qs =>
          if qs == rangeXA then
            compileStimBody sec numCycles zCyc (xCyc + 1) detCount ((false, xCyc) :: measLogRev) .none
              (prependMeasX xCyc false 36 opsRev') rest
          else if sec == Sector.Z && qs == rangeData then
            let totalCycles := numCycles + 2
            if zCyc == totalCycles && xCyc == totalCycles && detCount == 36 * totalCycles &&
               verifyObservables Sector.Z 0 rest then
              some opsRev'.reverse
            else none
          else none
        | .DETECTOR recs =>
          let cyc := detCount / 36
          let j := detCount % 36
          let wantZ : Bool := match sec with | .X => true | .Z => false
          let detOk : Bool :=
            if cyc == 0 then
              match recs with
              | [k1] => resolveRecLog measLogRev k1 == some (wantZ, 0, j)
              | _ => false
            else
              match recs with
              | [k1, k2] =>
                resolveRecLog measLogRev k1 == some (wantZ, cyc, j) &&
                resolveRecLog measLogRev k2 == some (wantZ, cyc - 1, j)
              | _ => false
          if detOk then
            compileStimBody sec numCycles zCyc xCyc (detCount + 1) measLogRev .none opsRev' rest
          else none
        | .DEPOLARIZE2 _ | .OBSERVABLE_INCLUDE _ _ => none

/-- Compile and validate a parsed Stim memory circuit for sector `sec` and `numCycles` noisy rounds. -/
def compileStimMemory (sec : Sector) (numCycles : Nat) (insts : List StimInst) : Option (List Op) :=
  match sec, insts with
  | .X, .R qs :: .TICK :: rest =>
    if qs == rangeDataZA then compileStimBody Sector.X numCycles 0 0 0 [] .none [] rest else none
  | .X, .R qs1 :: .R qs2 :: .TICK :: rest =>
    if qs1 == rangeData && qs2 == rangeZA then compileStimBody Sector.X numCycles 0 0 0 [] .none [] rest else none
  | .Z, .RX qs1 :: .R qs2 :: .TICK :: rest =>
    if qs1 == rangeData && qs2 == rangeZA then compileStimBody Sector.Z numCycles 0 0 0 [] .none [] rest else none
  | _, _ => none

/-- End-to-end pure kernel `.stim` parser + validator + circuit lowerer. -/
def parseAndCompileStimLines (sec : Sector) (numCycles : Nat) (lines : List String) : Option (List Op) :=
  match parseStimLines lines with
  | none => none
  | some insts => compileStimMemory sec numCycles insts

/-- Tail-recursive list equality on `List Op` (avoids kernel recursion depth > 5000 on `DecidableEq`). -/
def listOpEq : List Op → List Op → Bool
  | [], [] => true
  | x :: xs, y :: ys => if x == y then listOpEq xs ys else false
  | _, _ => false

theorem listOpEq_sound (xs ys : List Op) (h : listOpEq xs ys = true) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons _ _ => simp [listOpEq] at h
  | cons x xs ih =>
    cases ys with
    | nil => simp [listOpEq] at h
    | cons y ys =>
      unfold listOpEq at h
      cases hxy : (x == y)
      · simp [hxy] at h
      · simp only [hxy, ↓reduceIte] at h
        rw [beq_iff_eq.mp hxy, ih ys h]

def optListOpEq : Option (List Op) → Option (List Op) → Bool
  | none, none => true
  | some xs, some ys => listOpEq xs ys
  | _, _ => false

theorem optListOpEq_sound (a b : Option (List Op)) (h : optListOpEq a b = true) : a = b := by
  cases a <;> cases b <;> simp [optListOpEq] at h
  · rfl
  · exact congrArg some (listOpEq_sound _ _ h)

/-! ### 3. Semantic Preservation Under Stripping Noiseless `idle` Operations -/

private def isNoiselessIdle : Op → Bool
  | .idle _ false => true
  | _ => false

def stripNoiselessIdleAux : List Op → List Op → List Op
  | [], acc => acc.reverse
  | op :: ops, acc =>
    if isNoiselessIdle op then stripNoiselessIdleAux ops acc
    else stripNoiselessIdleAux ops (op :: acc)

def stripNoiselessIdle (ops : List Op) : List Op :=
  stripNoiselessIdleAux ops []

private theorem stripNoiselessIdleAux_eq (ops acc : List Op) :
    stripNoiselessIdleAux ops acc = acc.reverse ++ ops.filter (fun o => !isNoiselessIdle o) := by
  induction ops generalizing acc with
  | nil => simp [stripNoiselessIdleAux]
  | cons op ops ih =>
    simp only [stripNoiselessIdleAux, List.filter_cons]
    cases h : isNoiselessIdle op
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, ih, List.reverse_cons, List.append_assoc,
        List.singleton_append]
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, ih]

theorem stripNoiselessIdle_eq_filter (ops : List Op) :
    stripNoiselessIdle ops = ops.filter (fun o => !isNoiselessIdle o) := by
  simpa [stripNoiselessIdle] using stripNoiselessIdleAux_eq ops []

/-- **Exact Lifting Theorem from Parsed `.stim` Ops (`stripNoiselessIdle ops`) to `ops`:**
    Any physical fault history `hist` on `stripNoiselessIdle ops` lifts to a history `hist'`
    on `ops` with IDENTICAL `physWeight` and IDENTICAL forward execution `(finalFrame, rawMeas)`! -/
theorem liftHistFromStripped (sec : Sector) (ops : List Op) (hist : List PhysFault) :
    ∃ hist' : List PhysFault,
      physWeight hist' = physWeight hist ∧
      execFwd sec ops (List.zipWith (opFaultMask sec) ops hist') 0 0 =
      execFwd sec (stripNoiselessIdle ops)
        (List.zipWith (opFaultMask sec) (stripNoiselessIdle ops) hist) 0 0 := by
  rw [stripNoiselessIdle_eq_filter]
  suffices ∀ (ops : List Op) (hist : List PhysFault) (st rec : Nat),
      ∃ hist' : List PhysFault,
        physWeight hist' = physWeight hist ∧
        execFwd sec ops (List.zipWith (opFaultMask sec) ops hist') st rec =
        execFwd sec (ops.filter (fun o => !isNoiselessIdle o))
          (List.zipWith (opFaultMask sec) (ops.filter (fun o => !isNoiselessIdle o)) hist) st rec by
    exact this ops hist 0 0
  intro ops
  induction ops with
  | nil => intro hist st rec; exact ⟨hist, rfl, rfl⟩
  | cons op ops ih =>
    intro hist st rec
    by_cases hni : isNoiselessIdle op = true
    · cases op with
      | idle q noisy =>
        cases noisy with
        | false =>
          obtain ⟨hist', hw, hex⟩ := ih hist st rec
          refine ⟨PhysFault.none :: hist', ?_, ?_⟩
          · simp only [physWeight, List.filter_cons, PhysFault.isActive, Bool.false_eq_true, ↓reduceIte]
            exact hw
          · simp only [List.zipWith_cons_cons, opFaultMask, execFwd, stepWithMask, opFaultBefore,
              Bool.false_eq_true, ↓reduceIte, stepOp, Nat.xor_zero, List.filter_cons, isNoiselessIdle,
              Bool.not_true]
            exact hex
        | true => simp [isNoiselessIdle] at hni
      | cnot _ _ _ | prepX _ _ | prepZ _ _ | measX _ _ _ | measZ _ _ _ =>
        simp [isNoiselessIdle] at hni
    · have hni_f : isNoiselessIdle op = false := Bool.eq_false_iff.mpr hni
      cases hist with
      | nil =>
        obtain ⟨hist', hw, hex⟩ := ih [] (stepOp sec op st rec).1 (stepOp sec op st rec).2
        refine ⟨PhysFault.none :: hist', ?_, ?_⟩
        · simp only [physWeight, List.filter_cons, PhysFault.isActive, Bool.false_eq_true, ↓reduceIte]
          exact hw
        · have hm0 : opFaultMask sec op PhysFault.none = 0 := by
            cases op with
            | cnot _ _ n | idle _ n | prepX _ n | prepZ _ n | measX _ _ n | measZ _ _ n =>
              cases n <;> cases sec <;> rfl
          simp only [List.zipWith_cons_cons, List.zipWith_nil_right, hm0, execFwd,
              stepWithMask, List.filter_cons, hni_f, Bool.not_false, ↓reduceIte]
          have hstep : (if opFaultBefore op = true then stepOp sec op (st ^^^ 0) rec
                        else ((stepOp sec op st rec).1 ^^^ 0, (stepOp sec op st rec).2)) =
                       stepOp sec op st rec := by
            cases opFaultBefore op <;> simp
          rw [hstep]
          simpa [List.zipWith_nil_right] using hex
      | cons f fs =>
        let nxt := stepWithMask sec op (opFaultMask sec op f) st rec
        obtain ⟨hist', hw, hex⟩ := ih fs nxt.1 nxt.2
        refine ⟨f :: hist', ?_, ?_⟩
        · simp only [physWeight, List.filter_cons]
          cases f.isActive
          · exact hw
          · simp only [↓reduceIte, List.length_cons]; exact congrArg Nat.succ hw
        · simp only [List.zipWith_cons_cons, execFwd, List.filter_cons, hni_f,
            Bool.not_false, ↓reduceIte]
          exact hex

/-! ### 4. Universal Stabilizer-Membership Theorem via Terminal Noiseless Cycle -/

private theorem execFwd_append (sec : Sector) (xs ys : List Op) (ms : List Nat) (st rec : Nat) :
    execFwd sec (xs ++ ys) ms st rec =
    let mid := execFwd sec xs (ms.take xs.length) st rec
    execFwd sec ys (ms.drop xs.length) mid.1 mid.2 := by
  induction xs generalizing ms st rec with
  | nil => simp [execFwd]
  | cons x xs ih =>
    cases ms with
    | nil =>
      simp only [List.cons_append, execFwd, List.take_nil, List.drop_nil]
      simpa only [List.take_nil, List.drop_nil] using ih [] _ _
    | cons m ms =>
      simp only [List.cons_append, execFwd, List.length_cons, List.take_succ_cons, List.drop_succ_cons]
      exact ih ms _ _

private theorem execFwd_noiseless_rec_shift (sec : Sector) (ops : List Op) (st rec : Nat) :
    execFwd sec ops [] st rec =
    ((execFwd sec ops [] st 0).1, rec ^^^ (execFwd sec ops [] st 0).2) := by
  have hrec : ∀ (r : Nat), execFwd sec ops [] 0 r = (0, r) := by
    induction ops with
    | nil => intro r; rfl
    | cons op ops ih =>
      intro r
      simp only [execFwd]
      have hst0 : stepOp sec op 0 r = (0, r) := by
        cases op <;> cases sec <;> simp [stepOp, Nat.zero_testBit]
      rw [hst0]; exact ih r
  have h := execFwd_xor sec ops [] [] st 0 0 rec
  simp only [xorMasks, Nat.xor_zero, Nat.zero_xor, hrec rec] at h
  simpa [Nat.xor_comm] using h

private theorem execFwd_masks_zero (sec : Sector) (ops : List Op) (ms : List Nat)
    (h0 : ∀ m ∈ ms, m = 0) (st rec : Nat) :
    execFwd sec ops ms st rec = execFwd sec ops [] st rec := by
  induction ops generalizing ms st rec with
  | nil => rfl
  | cons op ops ih =>
    cases ms with
    | nil => rfl
    | cons m ms =>
      have hm : m = 0 := h0 m (List.mem_cons_self ..)
      have hms : ∀ x ∈ ms, x = 0 := fun x hx => h0 x (List.mem_cons_of_mem m hx)
      subst hm
      simp only [execFwd, stepWithMask]
      have hstep : (if opFaultBefore op = true then stepOp sec op (st ^^^ 0) rec
                    else ((stepOp sec op st rec).1 ^^^ 0, (stepOp sec op st rec).2)) =
                   stepOp sec op st rec := by
        cases opFaultBefore op <;> simp
      rw [hstep]
      exact ih ms hms _ _

private theorem execFwd_state_lt144 (sec : Sector) (ops : List Op) {nDet : Nat}
    (hwf : ∀ op ∈ ops, op.wfR nDet) (hist : List PhysFault) (st rec : Nat) (hst : st < 2 ^ 144) :
    (execFwd sec ops (List.zipWith (opFaultMask sec) ops hist) st rec).1 < 2 ^ 144 := by
  have h1shl : ∀ q, q < 144 → (1 : Nat) <<< q < 2 ^ 144 := fun q hq => by
    rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by omega) hq
  have hstepOp : ∀ (op : Op) (hop : op.wfR nDet) (s r : Nat), s < 2 ^ 144 → (stepOp sec op s r).1 < 2 ^ 144 := by
    intro op hop s r hs
    cases op with
    | cnot ctrl tgt _ =>
      rcases hop with ⟨hc, ht, _⟩
      cases sec <;> simp only [stepOp] <;> split
      · exact Nat.xor_lt_two_pow hs (h1shl tgt ht)
      · exact hs
      · exact Nat.xor_lt_two_pow hs (h1shl ctrl hc)
      · exact hs
    | prepX j _ =>
      simp only [Op.wfR] at hop; simp only [stepOp]; split
      · exact Nat.xor_lt_two_pow hs (h1shl (xAncWire j) (by simp [xAncWire]; omega))
      · exact hs
    | prepZ j _ =>
      simp only [Op.wfR] at hop; simp only [stepOp]; split
      · exact Nat.xor_lt_two_pow hs (h1shl (zAncWire j) (by simp [zAncWire]; omega))
      · exact hs
    | measX _ _ _ | measZ _ _ _ | idle _ _ => cases sec <;> exact hs
  have hmask : ∀ (op : Op) (hop : op.wfR nDet) (f : PhysFault), opFaultMask sec op f < 2 ^ 144 := by
    intro op hop f
    cases op with
    | cnot ctrl tgt noisy =>
      rcases hop with ⟨hc, ht, _⟩
      cases noisy <;> cases f <;> simp only [opFaultMask]
      · exact Nat.pow_pos (by omega)
      · exact Nat.pow_pos (by omega)
      · exact Nat.pow_pos (by omega)
      · exact Nat.pow_pos (by omega)
      · exact Nat.pow_pos (by omega)
      · rename_i p1 p2
        apply Nat.xor_lt_two_pow
        · cases p1.sectorBit sec; exact Nat.pow_pos (by omega); exact h1shl ctrl hc
        · cases p2.sectorBit sec; exact Nat.pow_pos (by omega); exact h1shl tgt ht
    | idle q noisy =>
      cases noisy <;> cases f <;> simp only [opFaultMask]
      · exact Nat.pow_pos (by omega)
      · exact Nat.pow_pos (by omega)
      · exact Nat.pow_pos (by omega)
      · exact Nat.pow_pos (by omega)
      · rename_i p; cases p.sectorBit sec; exact Nat.pow_pos (by omega); exact h1shl q hop
      · exact Nat.pow_pos (by omega)
    | prepX j noisy =>
      simp only [Op.wfR] at hop
      cases noisy <;> cases f <;> cases sec <;> simp only [opFaultMask]
      all_goals first | exact Nat.pow_pos (by omega) | (split; exact h1shl (xAncWire j) (by simp [xAncWire]; omega); exact Nat.pow_pos (by omega))
    | measX j _ noisy =>
      simp only [Op.wfR] at hop
      cases noisy <;> cases f <;> cases sec <;> simp only [opFaultMask]
      all_goals first | exact Nat.pow_pos (by omega) | (split; exact h1shl (xAncWire j) (by simp [xAncWire]; omega); exact Nat.pow_pos (by omega))
    | prepZ j noisy =>
      simp only [Op.wfR] at hop
      cases noisy <;> cases f <;> cases sec <;> simp only [opFaultMask]
      all_goals first | exact Nat.pow_pos (by omega) | (split; exact h1shl (zAncWire j) (by simp [zAncWire]; omega); exact Nat.pow_pos (by omega))
    | measZ j _ noisy =>
      simp only [Op.wfR] at hop
      cases noisy <;> cases f <;> cases sec <;> simp only [opFaultMask]
      all_goals first | exact Nat.pow_pos (by omega) | (split; exact h1shl (zAncWire j) (by simp [zAncWire]; omega); exact Nat.pow_pos (by omega))
  induction ops generalizing hist st rec with
  | nil => exact hst
  | cons op ops ih =>
    have hop := hwf op (List.mem_cons_self ..)
    have hops : ∀ o ∈ ops, o.wfR nDet := fun o ho => hwf o (List.mem_cons_of_mem op ho)
    cases hist with
    | nil =>
      simp only [List.zipWith_nil_right, execFwd]
      simpa [List.zipWith_nil_right] using ih hops [] _ _ (hstepOp op hop st rec hst)
    | cons f fs =>
      simp only [List.zipWith_cons_cons, execFwd]
      apply ih hops fs
      unfold stepWithMask
      cases opFaultBefore op
      · exact Nat.xor_lt_two_pow (hstepOp op hop st rec hst) (hmask op hop f)
      · exact hstepOp op hop (st ^^^ opFaultMask sec op f) rec (Nat.xor_lt_two_pow hst (hmask op hop f))

private theorem prepZ_clears_zAnc (sec : Sector) (st rec : Nat) :
    ∀ j < 36, (execFwd sec ((List.range 36).map (fun k => Op.prepZ k false)) [] st rec).1.testBit (zAncWire j) = false := by
  have hfold : ∀ n ≤ 36, ∀ st rec, ∀ j < n,
      (execFwd sec ((List.range n).map (fun k => Op.prepZ k false)) [] st rec).1.testBit (zAncWire j) = false := by
    intro n hn
    induction n with
    | zero => intro _ _ j hj; omega
    | succ n ih =>
      intro st rec j hj
      rw [List.range_succ, List.map_append, execFwd_append]
      simp only [List.take_nil, List.drop_nil, List.map_cons, List.map_nil, execFwd, stepOp]
      by_cases hjn : j = n
      · subst hjn
        split
        · rename_i htb; rw [Nat.testBit_xor, htb, Nat.testBit_shiftLeft]; simp
        · rename_i htb; simpa using htb
      · have hlt : j < n := by omega
        have hprev := ih (Nat.le_of_lt hn) st rec j hlt
        split
        · rw [Nat.testBit_xor, hprev, Nat.testBit_shiftLeft]
          have hne : zAncWire j ≠ zAncWire n := by simp [zAncWire]; omega
          by_cases hle : zAncWire n ≤ zAncWire j
          · have hsub : zAncWire j - zAncWire n ≠ 0 := by omega
            cases hm : zAncWire j - zAncWire n with
            | zero => exact absurd hm hsub
            | succ t => simp [hle, Nat.testBit_succ]
          · simp [hle]
        · exact hprev
  exact fun j hj => hfold 36 (Nat.le_refl 36) st rec j hj

private theorem mem_zipWith_apply {α β γ : Type} (f : α → β → γ) (xs : List α) (ys : List β) {z : γ}
    (hz : z ∈ List.zipWith f xs ys) : ∃ x ∈ xs, ∃ y ∈ ys, f x y = z := by
  induction xs generalizing ys with
  | nil => simp at hz
  | cons x xs ih =>
    cases ys with
    | nil => simp at hz
    | cons y ys =>
      simp only [List.zipWith_cons_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact ⟨x, List.mem_cons_self .., y, List.mem_cons_self .., rfl⟩
      · obtain ⟨x', hx', y', hy', h⟩ := ih ys hz
        exact ⟨x', List.mem_cons_of_mem x hx', y', List.mem_cons_of_mem y hy', h⟩

private theorem ibmCycle_noiseless_opFaultMask_zero (sec : Sector) (sched : Schedule) (cyc : Nat)
    (op : Op) (hop : op ∈ ibmCycle sched cyc false) (f : PhysFault) :
    opFaultMask sec op f = 0 := by
  unfold ibmCycle at hop
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter] at hop
  rcases hop with (((((((((⟨_, _, rfl⟩ | h) | ⟨_, _, rfl⟩) | h) | ⟨_, _, rfl⟩) | h) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩)
  all_goals try (cases f <;> rfl)
  · cases hsz : sched.sZ 0 with
    | none => rw [hsz] at h; simp at h
    | some d => rw [hsz] at h; simp only [List.mem_map] at h; rcases h with ⟨_, _, rfl⟩; cases f <;> rfl
  · rcases h with ⟨t, _, ht⟩
    rcases ht with hx | hz
    · cases hsx : sched.sX t with
      | none => rw [hsx] at hx; simp at hx
      | some d => rw [hsx] at hx; simp only [List.mem_map] at hx; rcases hx with ⟨_, _, rfl⟩; cases f <;> rfl
    · cases hsz : sched.sZ t with
      | none => rw [hsz] at hz; simp at hz
      | some d => rw [hsz] at hz; simp only [List.mem_map] at hz; rcases hz with ⟨_, _, rfl⟩; cases f <;> rfl
  · cases hsx : sched.sX 6 with
    | none => rw [hsx] at h; simp at h
    | some d => rw [hsx] at h; simp only [List.mem_map] at h; rcases h with ⟨_, _, rfl⟩; cases f <;> rfl

private theorem ibmCycle_shift_meas (sec : Sector) (sched : Schedule) (cyc : Nat) (st : Nat) :
    (execFwd sec (ibmCycle sched cyc false) [] st 0).1 = (execFwd sec (ibmCycle sched 0 false) [] st 0).1 ∧
    (execFwd sec (ibmCycle sched cyc false) [] st 0).2 = ((execFwd sec (ibmCycle sched 0 false) [] st 0).2 <<< (36 * cyc)) := by
  let shiftOp (off : Nat) : Op → Op
    | .measX j bit n => .measX j (off + bit) n
    | .measZ j bit n => .measZ j (off + bit) n
    | o => o
  have hshl_add : ∀ a b : Nat, (1 : Nat) <<< (a + b) = ((1 : Nat) <<< b) <<< a := fun a b => by
    simp [Nat.shiftLeft_eq, Nat.pow_add, Nat.mul_comm]
  have hshift_list : ∀ (ops : List Op) (st rec : Nat),
      (execFwd sec (ops.map (shiftOp (36 * cyc))) [] st (rec <<< (36 * cyc))).1 =
        (execFwd sec ops [] st rec).1 ∧
      (execFwd sec (ops.map (shiftOp (36 * cyc))) [] st (rec <<< (36 * cyc))).2 =
        ((execFwd sec ops [] st rec).2 <<< (36 * cyc)) := by
    intro ops
    induction ops with
    | nil => intro st rec; exact ⟨rfl, rfl⟩
    | cons op ops ih =>
      intro st rec
      simp only [List.map_cons, execFwd]
      cases op with
      | cnot c t n =>
        simp only [shiftOp]
        have hr : (stepOp sec (Op.cnot c t n) st (rec <<< (36 * cyc))).2 = rec <<< (36 * cyc) ∧
                  (stepOp sec (Op.cnot c t n) st rec).2 = rec ∧
                  (stepOp sec (Op.cnot c t n) st (rec <<< (36 * cyc))).1 = (stepOp sec (Op.cnot c t n) st rec).1 := by
          cases sec <;> simp [stepOp]
        rw [hr.1, hr.2.1, hr.2.2]; exact ih _ rec
      | prepX j n =>
        simp only [shiftOp]
        have hr : (stepOp sec (Op.prepX j n) st (rec <<< (36 * cyc))).2 = rec <<< (36 * cyc) ∧
                  (stepOp sec (Op.prepX j n) st rec).2 = rec ∧
                  (stepOp sec (Op.prepX j n) st (rec <<< (36 * cyc))).1 = (stepOp sec (Op.prepX j n) st rec).1 := by
          simp [stepOp]
        rw [hr.1, hr.2.1, hr.2.2]; exact ih _ rec
      | prepZ j n =>
        simp only [shiftOp]
        have hr : (stepOp sec (Op.prepZ j n) st (rec <<< (36 * cyc))).2 = rec <<< (36 * cyc) ∧
                  (stepOp sec (Op.prepZ j n) st rec).2 = rec ∧
                  (stepOp sec (Op.prepZ j n) st (rec <<< (36 * cyc))).1 = (stepOp sec (Op.prepZ j n) st rec).1 := by
          simp [stepOp]
        rw [hr.1, hr.2.1, hr.2.2]; exact ih _ rec
      | idle q n =>
        simp only [shiftOp, stepOp]; exact ih st rec
      | measX j bit _ =>
        cases sec
        · simp only [shiftOp, stepOp]; exact ih st rec
        · simp only [shiftOp, stepOp]
          cases st.testBit (xAncWire j)
          · exact ih st rec
          · simp only [↓reduceIte]
            have hxor : (rec <<< (36 * cyc)) ^^^ (1 <<< (36 * cyc + bit)) =
                        ((rec ^^^ (1 <<< bit)) <<< (36 * cyc)) := by
              rw [Nat.shiftLeft_xor_distrib, hshl_add]
            rw [hxor]; exact ih st _
      | measZ j bit _ =>
        cases sec
        · simp only [shiftOp, stepOp]
          cases st.testBit (zAncWire j)
          · exact ih st rec
          · simp only [↓reduceIte]
            have hxor : (rec <<< (36 * cyc)) ^^^ (1 <<< (36 * cyc + bit)) =
                        ((rec ^^^ (1 <<< bit)) <<< (36 * cyc)) := by
              rw [Nat.shiftLeft_xor_distrib, hshl_add]
            rw [hxor]; exact ih st _
        · simp only [shiftOp, stepOp]; exact ih st rec
  have hmap : ibmCycle sched cyc false = (ibmCycle sched 0 false).map (shiftOp (36 * cyc)) := by
    have hZ0 : (match sched.sZ 0 with
      | none => []
      | some d => List.map (fun j => Op.cnot (dataWire (zNb j d)) (zAncWire j) false) (List.range 36)) =
      List.map (shiftOp (36 * cyc)) (match sched.sZ 0 with
      | none => []
      | some d => List.map (fun j => Op.cnot (dataWire (zNb j d)) (zAncWire j) false) (List.range 36)) := by
      cases sched.sZ 0 <;> simp [shiftOp]
    have hX6 : (match sched.sX 6 with
      | none => []
      | some d => List.map (fun j => Op.cnot (xAncWire j) (dataWire (xNb j d)) false) (List.range 36)) =
      List.map (shiftOp (36 * cyc)) (match sched.sX 6 with
      | none => []
      | some d => List.map (fun j => Op.cnot (xAncWire j) (dataWire (xNb j d)) false) (List.range 36)) := by
      cases sched.sX 6 <;> simp [shiftOp]
    have h15 : ∀ t : Fin 7,
      ((match sched.sX t with
        | none => []
        | some d => List.map (fun j => Op.cnot (xAncWire j) (dataWire (xNb j d)) false) (List.range 36)) ++
       (match sched.sZ t with
        | none => []
        | some d => List.map (fun j => Op.cnot (dataWire (zNb j d)) (zAncWire j) false) (List.range 36))) =
      List.map (shiftOp (36 * cyc))
      ((match sched.sX t with
        | none => []
        | some d => List.map (fun j => Op.cnot (xAncWire j) (dataWire (xNb j d)) false) (List.range 36)) ++
       (match sched.sZ t with
        | none => []
        | some d => List.map (fun j => Op.cnot (dataWire (zNb j d)) (zAncWire j) false) (List.range 36))) := by
      intro t; rw [List.map_append]; congr 1
      · cases sched.sX t <;> simp [shiftOp]
      · cases sched.sZ t <;> simp [shiftOp]
    unfold ibmCycle
    simp only [List.map_append]
    have hflat :
        List.map (shiftOp (36 * cyc))
          (List.flatMap (fun t =>
            (match sched.sX t with | none => [] | some d => List.map (fun j => Op.cnot (xAncWire j) (dataWire (xNb j d)) false) (List.range 36)) ++
            (match sched.sZ t with | none => [] | some d => List.map (fun j => Op.cnot (dataWire (zNb j d)) (zAncWire j) false) (List.range 36)))
            ([⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩] : List (Fin 7))) =
        List.flatMap (fun t =>
          (match sched.sX t with | none => [] | some d => List.map (fun j => Op.cnot (xAncWire j) (dataWire (xNb j d)) false) (List.range 36)) ++
          (match sched.sZ t with | none => [] | some d => List.map (fun j => Op.cnot (dataWire (zNb j d)) (zAncWire j) false) (List.range 36)))
          ([⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩] : List (Fin 7)) := by
      rw [List.map_flatMap]; congr 1; funext t; exact (h15 t).symm
    have hcongr : ∀ {a1 a2 b1 b2 : List Op}, a1 = a2 → b1 = b2 → a1 ++ b1 = a2 ++ b2 := fun h1 h2 => by rw [h1, h2]
    refine hcongr (hcongr (hcongr (hcongr (hcongr (hcongr (hcongr (hcongr (hcongr
      (by simp [shiftOp]) hZ0) (by simp [shiftOp])) hflat.symm)
      (by simp [shiftOp])) hX6) (by simp [shiftOp])) (by simp [shiftOp]))
      (by simp [shiftOp])) (by simp [shiftOp])
  rw [hmap]
  simpa using hshift_list (ibmCycle sched 0 false) st 0

/-- Basis check for noiseless cycle 0: data qubits `0..71` are preserved and output `synFn`,
    while X-ancillas `108..143` are reset by `s0_prepX` and contribute `(0, 0)`. -/
def checkTailCycleBasis (sec : Sector) (sched : Schedule) : Bool :=
  let synFn := match sec with | .X => hzSyndrome | .Z => hxSyndrome
  allRange 72 (fun q =>
    let res := execFwd sec (ibmCycle sched 0 false) [] (1 <<< q) 0
    ((res.1 &&& ((1 <<< 72) - 1)) == (1 <<< q)) && (res.2 == synFn (1 <<< q))) &&
  allRange 36 (fun j =>
    let res := execFwd sec (ibmCycle sched 0 false) [] (1 <<< xAncWire j) 0
    ((res.1 &&& ((1 <<< 72) - 1)) == 0) && (res.2 == 0))

/-- **Universal Terminal-Cycle Syndrome Theorem:**
    For ANY `R : Nat`, ANY valid schedule `sched` passing `checkTailCycleBasis`, and ANY
    physical fault history `hist : List PhysFault` on `ibmBB72CircuitR R sched`:
    if all `36 * (R + 2)` sparsified detectors vanish (`sparsifyDetR (36 * (R + 2)) res.2 = 0`),
    then the final 72-bit data error has ZERO check syndrome (`hzSyndrome` / `hxSyndrome = 0`)! -/
theorem tail_cycle_silent_zero_syndrome (R : Nat) (sec : Sector) (sched : Schedule)
    (hwf_pre : ∀ op ∈ ((List.range R).flatMap (fun c => ibmCycle sched c true) ++ ibmCycle sched R false),
      op.wfR (36 * (R + 1)))
    (hwf_all : ∀ op ∈ ibmBB72CircuitR R sched, op.wfR (36 * (R + 2)))
    (hbasis : checkTailCycleBasis sec sched = true)
    (synFn : Nat → Nat)
    (hsyn_def : synFn = match sec with | .X => hzSyndrome | .Z => hxSyndrome)
    (hsyn0 : synFn 0 = 0)
    (hsyn_xor : ∀ a b, synFn (a ^^^ b) = synFn a ^^^ synFn b)
    (hist : List PhysFault) :
    let ops := ibmBB72CircuitR R sched
    let res := execFwd sec ops (List.zipWith (opFaultMask sec) ops hist) 0 0
    sparsifyDetR (36 * (R + 2)) res.2 = 0 →
    synFn (res.1 &&& ((1 <<< 72) - 1)) = 0 := by
  intro ops res hdet
  let pre := (List.range R).flatMap (fun c => ibmCycle sched c true) ++ ibmCycle sched R false
  let tail := ibmCycle sched (R + 1) false
  have hrec_lt : res.2 < 2 ^ (36 * (R + 2)) :=
    execFwd_rec_ltR (36 * (R + 2)) sec ops hwf_all _ 0 0 (Nat.pow_pos (by omega))
  have hrec0 : res.2 = 0 := (sparsifyDetR_eq_zero_iff (36 * (R + 2)) res.2 hrec_lt).mp hdet
  have hzip_split : ∀ (xs ys : List Op) (hs : List PhysFault),
      List.zipWith (opFaultMask sec) (xs ++ ys) hs =
      List.zipWith (opFaultMask sec) xs (hs.take xs.length) ++
      List.zipWith (opFaultMask sec) ys (hs.drop xs.length) := by
    intro xs; induction xs with
    | nil => intro ys hs; simp
    | cons x xs ih =>
      intro ys hs
      cases hs with
      | nil => simp
      | cons h hs => simp only [List.cons_append, List.zipWith_cons_cons, List.length_cons,
          List.take_succ_cons, List.drop_succ_cons, ih]
  have htail_ms0 : ∀ m ∈ List.zipWith (opFaultMask sec) tail (hist.drop pre.length), m = 0 := by
    intro m hm
    obtain ⟨op, hop, f, _, rfl⟩ := mem_zipWith_apply _ _ _ hm
    exact ibmCycle_noiseless_opFaultMask_zero sec sched (R + 1) op hop f
  let mid := execFwd sec pre (List.zipWith (opFaultMask sec) pre (hist.take pre.length)) 0 0
  have hres_eq : res = execFwd sec tail [] mid.1 mid.2 := by
    change execFwd sec (pre ++ tail) (List.zipWith (opFaultMask sec) (pre ++ tail) hist) 0 0 = _
    rw [hzip_split pre tail hist, execFwd_append]
    have hlen_le : (List.zipWith (opFaultMask sec) pre (hist.take pre.length)).length ≤ pre.length := by
      rw [List.length_zipWith]; exact Nat.min_le_left _ _
    by_cases hlen : pre.length ≤ hist.length
    · have hlen_eq : (List.zipWith (opFaultMask sec) pre (hist.take pre.length)).length = pre.length := by
        rw [List.length_zipWith, List.length_take]; omega
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
          List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append]
      exact execFwd_masks_zero sec tail _ htail_ms0 mid.1 mid.2
    · have hdrop_nil : hist.drop pre.length = [] := List.drop_eq_nil_of_le (by omega)
      rw [hdrop_nil, List.zipWith_nil_right, List.append_nil,
          List.take_of_length_le hlen_le, List.drop_eq_nil_of_le hlen_le]
  have hmid_st : mid.1 < 2 ^ 144 :=
    execFwd_state_lt144 sec pre hwf_pre (hist.take pre.length) 0 0 (Nat.pow_pos (by omega))
  have hmid_rec : mid.2 < 2 ^ (36 * (R + 1)) :=
    execFwd_rec_ltR (36 * (R + 1)) sec pre hwf_pre _ 0 0 (Nat.pow_pos (by omega))
  have hmid_zAnc : ∀ j < 36, mid.1.testBit (zAncWire j) = false := by
    let pre1 := (List.range R).flatMap (fun c => ibmCycle sched c true)
    let cycR := ibmCycle sched R false
    have hcycR_split : ∃ body, cycR = body ++ (List.range 36).map (fun j => Op.prepZ j false) := by
      unfold cycR ibmCycle; exact ⟨_, rfl⟩
    obtain ⟨body, hbody⟩ := hcycR_split
    have hpre_end : pre = (pre1 ++ body) ++ (List.range 36).map (fun j => Op.prepZ j false) := by
      change pre1 ++ cycR = _; rw [hbody, List.append_assoc]
    let msPre := List.zipWith (opFaultMask sec) pre (hist.take pre.length)
    have hprepZ_ms0 : ∀ m ∈ msPre.drop (pre1 ++ body).length, m = 0 := by
      intro m hm
      have hzip2 : msPre =
          List.zipWith (opFaultMask sec) (pre1 ++ body) ((hist.take pre.length).take (pre1 ++ body).length) ++
          List.zipWith (opFaultMask sec) ((List.range 36).map (fun j => Op.prepZ j false))
            ((hist.take pre.length).drop (pre1 ++ body).length) := by
        dsimp only [msPre]; rw [hpre_end]; exact hzip_split _ _ _
      rw [hzip2] at hm
      by_cases hlen : (pre1 ++ body).length ≤ (hist.take pre.length).length
      · have hle : (List.zipWith (opFaultMask sec) (pre1 ++ body) ((hist.take pre.length).take (pre1 ++ body).length)).length =
            (pre1 ++ body).length := by
          rw [List.length_zipWith, List.length_take]; omega
        rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append] at hm
        obtain ⟨op, hop, f, _, rfl⟩ := mem_zipWith_apply _ _ _ hm
        simp only [List.mem_map] at hop; rcases hop with ⟨_, _, rfl⟩; cases f <;> rfl
      · have hdn : (hist.take pre.length).drop (pre1 ++ body).length = [] := List.drop_eq_nil_of_le (by omega)
        rw [hdn, List.zipWith_nil_right, List.append_nil] at hm
        have hle : (List.zipWith (opFaultMask sec) (pre1 ++ body) ((hist.take pre.length).take (pre1 ++ body).length)).length ≤
            (pre1 ++ body).length := by
          rw [List.length_zipWith]; exact Nat.min_le_left _ _
        rw [List.drop_eq_nil_of_le hle] at hm; cases hm
    have hmid_end : mid =
        execFwd sec ((List.range 36).map (fun j => Op.prepZ j false)) []
          (execFwd sec (pre1 ++ body) (msPre.take (pre1 ++ body).length) 0 0).1
          (execFwd sec (pre1 ++ body) (msPre.take (pre1 ++ body).length) 0 0).2 := by
      change execFwd sec pre msPre 0 0 = _
      rw [hpre_end, execFwd_append]
      exact execFwd_masks_zero sec _ _ hprepZ_ms0 _ _
    intro j hj; rw [hmid_end]; exact prepZ_clears_zAnc sec _ _ j hj
  have hcyc0_lin : ∀ k ≤ 144,
      let x := (List.range k).foldl (fun acc q => if mid.1.testBit q then acc ^^^ (1 <<< q) else acc) 0
      ((execFwd sec (ibmCycle sched 0 false) [] x 0).1 &&& ((1 <<< 72) - 1)) = (x &&& ((1 <<< 72) - 1)) ∧
      (execFwd sec (ibmCycle sched 0 false) [] x 0).2 = synFn (x &&& ((1 <<< 72) - 1)) := by
    have hdata_xor : ∀ a b,
        ((execFwd sec (ibmCycle sched 0 false) [] (a ^^^ b) 0).1 &&& ((1 <<< 72) - 1)) =
        ((execFwd sec (ibmCycle sched 0 false) [] a 0).1 &&& ((1 <<< 72) - 1)) ^^^
        ((execFwd sec (ibmCycle sched 0 false) [] b 0).1 &&& ((1 <<< 72) - 1)) := by
      intro a b
      have hx := execFwd_xor sec (ibmCycle sched 0 false) [] [] a 0 b 0
      simp only [xorMasks, Nat.xor_zero] at hx; rw [hx]
      apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_and, Nat.testBit_xor]
      cases ((1 <<< 72) - 1).testBit i <;> simp
    have hand_xor : ∀ a b,
        ((a ^^^ b) &&& ((1 <<< 72) - 1)) = (a &&& ((1 <<< 72) - 1)) ^^^ (b &&& ((1 <<< 72) - 1)) := by
      intro a b; apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_and, Nat.testBit_xor]
      cases ((1 <<< 72) - 1).testBit i <;> simp
    unfold checkTailCycleBasis at hbasis
    simp only [Bool.and_eq_true] at hbasis
    intro k hk
    induction k with
    | zero => simp [execFwd_zero, hsyn0]
    | succ k ih =>
      have ih' := ih (Nat.le_of_lt hk)
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      cases htb : mid.1.testBit k
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih'
      · simp only [↓reduceIte]
        have h1shl72 : (1 : Nat) <<< 72 = 2 ^ 72 := by rw [Nat.shiftLeft_eq, Nat.one_mul]
        by_cases hk72 : k < 72
        · have hb := allRange_sound 72 _ hbasis.1 k hk72
          simp only [Bool.and_eq_true, beq_iff_eq] at hb
          have hb2 : (execFwd sec (ibmCycle sched 0 false) [] (1 <<< k) 0).2 = synFn (1 <<< k) := by
            rw [hsyn_def]; cases sec <;> exact hb.2
          have hbit_mask : (1 <<< k) &&& ((1 <<< 72) - 1) = 1 <<< k := by
            rw [h1shl72, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt]
            rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by omega) hk72
          constructor
          · rw [hdata_xor, hand_xor, hbit_mask, ih'.1, hb.1]
          · have hx := execFwd_xor sec (ibmCycle sched 0 false) [] []
              ((List.range k).foldl (fun acc q => if mid.1.testBit q then acc ^^^ (1 <<< q) else acc) 0) 0 (1 <<< k) 0
            simp only [xorMasks, Nat.xor_zero] at hx
            rw [hx, hand_xor, hbit_mask, hsyn_xor, ih'.2, hb2]
        · by_cases hk108 : k < 108
          · exfalso
            have hj : k - 72 < 36 := by omega
            have hz := hmid_zAnc (k - 72) hj
            have heq : zAncWire (k - 72) = k := by simp [zAncWire]; omega
            rw [heq, htb] at hz; cases hz
          · have hj : k - 108 < 36 := by omega
            have heq : xAncWire (k - 108) = k := by simp [xAncWire]; omega
            have hb := allRange_sound 36 _ hbasis.2 (k - 108) hj
            simp only [Bool.and_eq_true, beq_iff_eq, heq] at hb
            have hbit_zero : (1 <<< k) &&& ((1 <<< 72) - 1) = 0 := by
              apply Nat.eq_of_testBit_eq; intro i
              rw [Nat.testBit_and, h1shl72, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftLeft, Nat.zero_testBit]
              by_cases hi : i < 72
              · have hlt : ¬ k ≤ i := by omega
                simp [hi, hlt]
              · simp [hi]
            constructor
            · rw [hdata_xor, hand_xor, hbit_zero, ih'.1, hb.1]
            · have hx := execFwd_xor sec (ibmCycle sched 0 false) [] []
                ((List.range k).foldl (fun acc q => if mid.1.testBit q then acc ^^^ (1 <<< q) else acc) 0) 0 (1 <<< k) 0
              simp only [xorMasks, Nat.xor_zero] at hx
              rw [hx, hand_xor, hbit_zero, Nat.xor_zero, ih'.2, hb.2, Nat.xor_zero]
  have h144 := hcyc0_lin 144 (Nat.le_refl 144)
  have hrep := nat_eq_xor_bits 144 mid.1 hmid_st
  rw [← hrep] at h144
  have hshift := ibmCycle_shift_meas sec sched (R + 1) mid.1
  have hrec_shift := execFwd_noiseless_rec_shift sec tail mid.1 mid.2
  have hst_eq : (res.1 &&& ((1 <<< 72) - 1)) = (mid.1 &&& ((1 <<< 72) - 1)) := by
    rw [hres_eq, hrec_shift, hshift.1, h144.1]
  have hrec_eq : res.2 = mid.2 ^^^ (synFn (mid.1 &&& ((1 <<< 72) - 1)) <<< (36 * (R + 1))) := by
    rw [hres_eq, hrec_shift, hshift.2, h144.2]
  rw [hrec_eq] at hrec0
  rw [hst_eq]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.zero_testBit]
  have hbit : (mid.2 ^^^ (synFn (mid.1 &&& ((1 <<< 72) - 1)) <<< (36 * (R + 1)))).testBit (36 * (R + 1) + i) = false := by
    rw [hrec0]; exact Nat.zero_testBit _
  rw [Nat.testBit_xor, Nat.testBit_shiftLeft] at hbit
  have hmid_hi : mid.2.testBit (36 * (R + 1) + i) = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hmid_rec (Nat.pow_le_pow_right (by omega) (by omega)))
  have hle : 36 * (R + 1) ≤ 36 * (R + 1) + i := by omega
  have hsub : 36 * (R + 1) + i - 36 * (R + 1) = i := by omega
  simpa [hmid_hi, hle, hsub] using hbit

/-! ### 5. Pinned `.stim` Files & Kernel-Checked Parse/Compile Bridge -/

theorem pinnedStimR6Z_compiles :
    parseAndCompileStimLines Sector.X 6 pinnedStimR6ZLines =
    some (stripNoiselessIdle (ibmBB72Circuit ibmStandardSchedule)) :=
  optListOpEq_sound _ _ (by decide +kernel)

theorem pinnedStimR6X_compiles :
    parseAndCompileStimLines Sector.Z 6 pinnedStimR6XLines =
    some (stripNoiselessIdle (ibmBB72Circuit ibmStandardSchedule)) :=
  optListOpEq_sound _ _ (by decide +kernel)

theorem pinnedStimCompD3Z_compiles :
    parseAndCompileStimLines Sector.X 6 pinnedStimCompD3ZLines =
    some (stripNoiselessIdle (ibmBB72Circuit comparisonD3Schedule)) :=
  optListOpEq_sound _ _ (by decide +kernel)

/-! ### 6. Mandatory `.stim`-Level Negative Controls -/

def replaceStimLine (lines : List String) (idx : Nat) (newLine : String) : List String :=
  let rec go : Nat → List String → List String → List String
    | _, [], acc => acc.reverse
    | 0, _ :: ls, acc => acc.reverse ++ (newLine :: ls)
    | k + 1, l :: ls, acc => go k ls (l :: acc)
  go idx lines []

set_option maxHeartbeats 1000000 in
/-- `.stim` Negative Control 1: Mutating a single qubit in a `CX` line (line 4: `54 72` → `55 72`,
    mismatching its `DEPOLARIZE2` channel) causes the `.stim` validator to reject the file (`none`). -/
theorem neg_control_stim_mutated_gate :
    let bad := replaceStimLine pinnedStimR6ZLines 4
      "CX 55 72 55 73 56 74 57 75 58 76 59 77 60 78 61 79 62 80 63 81 64 82 65 83 66 84 67 85 68 86 69 87 70 88 71 89 36 90 37 91 38 92 39 93 40 94 41 95 42 96 43 97 44 98 45 99 46 100 47 101 48 102 49 103 50 104 51 105 52 106 53 107"
    parseAndCompileStimLines Sector.X 6 bad = none :=
  Option.isNone_iff_eq_none.mp (by decide +kernel)

set_option maxHeartbeats 1000000 in
/-- `.stim` Negative Control 2: Mutating a single `rec[-k]` offset in a `DETECTOR` line
    (line 35: `rec[-36]` → `rec[-35]`) causes the `.stim` validator to reject the file (`none`). -/
theorem neg_control_stim_mutated_detector :
    let bad := replaceStimLine pinnedStimR6ZLines 35 "DETECTOR(0, 0, 0, 3) rec[-35]"
    parseAndCompileStimLines Sector.X 6 bad = none :=
  Option.isNone_iff_eq_none.mp (by decide +kernel)

set_option maxHeartbeats 1000000 in
/-- `.stim` Negative Control 3: Zeroing out a single noise parameter on line 5
    (`DEPOLARIZE2(0.001)` → `DEPOLARIZE2(0)`) causes the `.stim` parser to reject the file (`none`). -/
theorem neg_control_stim_mutated_noise :
    let bad := replaceStimLine pinnedStimR6ZLines 5
      "DEPOLARIZE2(0) 54 72 55 73 56 74 57 75 58 76 59 77 60 78 61 79 62 80 63 81 64 82 65 83 66 84 67 85 68 86 69 87 70 88 71 89 36 90 37 91 38 92 39 93 40 94 41 95 42 96 43 97 44 98 45 99 46 100 47 101 48 102 49 103 50 104 51 105 52 106 53 107"
    parseAndCompileStimLines Sector.X 6 bad = none :=
  Option.isNone_iff_eq_none.mp (by decide +kernel)

set_option maxHeartbeats 1000000 in
/-- `.stim` Negative Control 4: Dropping a single qubit from `OBSERVABLE_INCLUDE(0)` (line 587)
    causes the `.stim` validator to reject the file (`none`). -/
theorem neg_control_stim_mutated_observable :
    let bad := replaceStimLine pinnedStimR6ZLines 587
      "OBSERVABLE_INCLUDE(0) rec[-70] rec[-69] rec[-68] rec[-65] rec[-64] rec[-63] rec[-62] rec[-60] rec[-54] rec[-53] rec[-50] rec[-48] rec[-47] rec[-46] rec[-34] rec[-33] rec[-30] rec[-28] rec[-27] rec[-23] rec[-22]"
    parseAndCompileStimLines Sector.X 6 bad = none :=
  Option.isNone_iff_eq_none.mp (by decide +kernel)

set_option maxHeartbeats 1000000 in
/-- `.stim` Negative Control 5 (Astra Phase-2 Audit Regression): Relocating the cycle-1 Z-detector
    block (1-based lines 115–150) immediately after the cycle-1 `MX` readout (1-based line 157)
    produces a deterministic distance-1 Stim circuit while keeping all gates, noise, and literal
    `rec[-k]` offsets verbatim. Resolving `rec[-k]` against the complete chronological measurement
    log rejects this mutation (`none`). -/
theorem neg_control_stim_relocated_detector_block :
    let p := pinnedStimR6ZLines
    let moved := p.take 114 ++ (p.drop 150).take 7 ++ (p.drop 114).take 36 ++ p.drop 157
    parseAndCompileStimLines Sector.X 6 moved = none :=
  Option.isNone_iff_eq_none.mp (by decide +kernel)

set_option maxHeartbeats 1000000 in
/-- `.stim` Negative Control 6 (Astra Phase-2 Audit Regression): Replacing `DEPOLARIZE2(0.001)`
    with `DEPOLARIZE2(0e1)` (which Stim parses as probability zero) is rejected (`none`). -/
theorem neg_control_stim_zero_exp_noise :
    let bad := replaceStimLine pinnedStimR6ZLines 5
      "DEPOLARIZE2(0e1) 54 72 55 73 56 74 57 75 58 76 59 77 60 78 61 79 62 80 63 81 64 82 65 83 66 84 67 85 68 86 69 87 70 88 71 89 36 90 37 91 38 92 39 93 40 94 41 95 42 96 43 97 44 98 45 99 46 100 47 101 48 102 49 103 50 104 51 105 52 106 53 107"
    parseAndCompileStimLines Sector.X 6 bad = none :=
  Option.isNone_iff_eq_none.mp (by decide +kernel)

/-- `.stim` Negative Control 7: Embedded newline (`\n`) inside a line element is rejected. -/
theorem neg_control_stim_embedded_newline :
    parseStimLines ["# ordinary comment\nX 0"] = none :=
  Option.isNone_iff_eq_none.mp (by decide +kernel)

/-- `.stim` Negative Control 8: Overlapping qubits across pairs in a single `CX` batch are rejected. -/
theorem neg_control_stim_overlapping_cx_batch :
    parseStimLines ["CX 0 1 1 2"] = none :=
  Option.isNone_iff_eq_none.mp (by decide +kernel)

/-- `.stim` Negative Control 9: Malformed `DETECTOR` coordinates (`DETECTOR(rubbish)`) are rejected. -/
theorem neg_control_stim_bad_detector_coords :
    parseStimLines ["DETECTOR(rubbish) rec[-1]"] = none :=
  Option.isNone_iff_eq_none.mp (by decide +kernel)

end BB72CircuitDistance
