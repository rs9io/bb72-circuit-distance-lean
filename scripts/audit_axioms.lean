/-
Copyright (c) 2026 Dale Richards-Smith, RS9 Systems.
**Fail-Closed Complete Verification Gate (`scripts/audit_axioms.lean`):**
1. Direct evaluated byte-for-byte check: compares the actual evaluated Lean constants
   `pinnedStimR6ZLines`, `pinnedStimR6XLines`, and `pinnedStimCompD3ZLines` against
   `manifests/bb72_fa77e33_r6_z.stim`, `manifests/bb72_fa77e33_r6_x.stim`, and
   `manifests/bb72_comparison_d3_r6_z.stim` byte-for-byte (unconditional failure on mismatch).
2. Complete module-owned declaration audit across ALL 16 project modules (`BB72CircuitDistance`
   and `BB72CircuitDistance.*`): rejects ANY custom `axiom` declaration and audits EVERY
   theorem entry owned by any project module via `Lean.collectAxioms`, failing unconditionally
   if ANY theorem depends on ANY axiom outside `{propext, Classical.choice, Quot.sound}`.
3. Headline proposition type-check checklist: verifies existence, theorem declaration kind,
   list uniqueness, and exact expected proposition types of all 75 headline theorems so
   omissions or weakened statements fail compilation unconditionally.
Run with: `lake env lean scripts/audit_axioms.lean`
-/
import Lean
import BB72CircuitDistance

open Lean Elab Command
open BB72CircuitDistance

/-! ### Part 1: Exact Expected Proposition Type-Checks for Flagship Headline Theorems -/

section HeadlineTypeChecks

-- Code algebra & exact stabilizer reconstruction
private theorem _tc_hx_hz_orthogonal : ∀ i < 36, ∀ j < 36, dotGF2 72 (hxRow i) (hzRow j) = false :=
  hx_hz_orthogonal
private theorem _tc_hx_lz_orthogonal : ∀ cx < 36, ∀ a < 12, dotGF2 72 (hxRow cx) (lzRow a) = false :=
  hx_lz_orthogonal
private theorem _tc_lx_hz_orthogonal : ∀ a < 12, ∀ cz < 36, dotGF2 72 (lxRow a) (hzRow cz) = false :=
  lx_hz_orthogonal
private theorem _tc_lx_lz_symplectic : ∀ a < 12, ∀ b < 12, dotGF2 72 (lxRow a) (lzRow b) = decide (a = b) :=
  lx_lz_symplectic
private theorem _tc_ker_hz_in_hx :
    ∀ e < 2 ^ 72,
      (∀ cz < 36, dotGF2 72 (hzRow cz) e = false) →
      (∀ a < 12, dotGF2 72 (lzRow a) e = false) → InRowSpan hxIndepRows e :=
  ker_hz_ker_lz_in_hxRowSpan
private theorem _tc_ker_hx_in_hz :
    ∀ e < 2 ^ 72,
      (∀ cx < 36, dotGF2 72 (hxRow cx) e = false) →
      (∀ a < 12, dotGF2 72 (lxRow a) e = false) → InRowSpan hzIndepRows e :=
  ker_hx_ker_lx_in_hzRowSpan

-- Ideal 1-cycle stabilizer-flow theorems
private theorem _tc_std_meas_HZ :
    ∀ e < 2 ^ 72,
      let res := runNoiselessCycle Sector.X ibmStandardSchedule e
      (res.1 &&& ((1 <<< 72) - 1)) = e ∧ res.2 = hzSyndrome e :=
  ibmStandard_noiseless_measures_HZ
private theorem _tc_std_meas_HX :
    ∀ e < 2 ^ 72,
      let res := runNoiselessCycle Sector.Z ibmStandardSchedule e
      (res.1 &&& ((1 <<< 72) - 1)) = e ∧ res.2 = hxSyndrome e :=
  ibmStandard_noiseless_measures_HX
private theorem _tc_d3_meas_HZ :
    ∀ e < 2 ^ 72,
      let res := runNoiselessCycle Sector.X comparisonD3Schedule e
      (res.1 &&& ((1 <<< 72) - 1)) = e ∧ res.2 = hzSyndrome e :=
  comparisonD3_noiseless_measures_HZ
private theorem _tc_d3_meas_HX :
    ∀ e < 2 ^ 72,
      let res := runNoiselessCycle Sector.Z comparisonD3Schedule e
      (res.1 &&& ((1 <<< 72) - 1)) = e ∧ res.2 = hxSyndrome e :=
  comparisonD3_noiseless_measures_HX

-- Ancilla-flow schedule validity & reset-convention equivalence
private theorem _tc_std_valid : ibmStandardSchedule.isValidCnotFlow = true := ibmStandardSchedule_valid_cnot_flow
private theorem _tc_alt_valid : altGoodD6Schedule.isValidCnotFlow = true := altGoodD6Schedule_valid_cnot_flow
private theorem _tc_d5_valid  : hookD5Schedule.isValidCnotFlow = true := hookD5Schedule_valid_cnot_flow
private theorem _tc_d4_valid  : hookD4Schedule.isValidCnotFlow = true := hookD4Schedule_valid_cnot_flow
private theorem _tc_d3_valid  : comparisonD3Schedule.isValidCnotFlow = true := comparisonD3Schedule_valid_cnot_flow
private theorem _tc_swap_rej  : astraSwappedSlotSchedule.isValidCnotFlow = false := neg_control_astra_swapped_slot_rejected

private theorem _tc_reset_equiv :
    ∀ (R : Nat) (sec : Sector) (sched : Schedule),
      sched.isValidCnotFlow = true →
      ∀ (hist : List PhysFault),
        let ops := ibmBB72CircuitR R sched
        let ms := List.zipWith (opFaultMask sec) ops hist
        let rIBM := execFwdIBM sec ops ms 0 0
        let rLean := execFwd sec ops ms 0 0
        rIBM.2 = rLean.2 ∧
        (match sec with
         | .X => lzLogical (rIBM.1 &&& ((1 <<< 72) - 1)) = lzLogical (rLean.1 &&& ((1 <<< 72) - 1)) ∧
                 InRowSpan hxIndepRows ((rIBM.1 &&& ((1 <<< 72) - 1)) ^^^ (rLean.1 &&& ((1 <<< 72) - 1)))
         | .Z => lxLogical (rIBM.1 &&& ((1 <<< 72) - 1)) = lxLogical (rLean.1 &&& ((1 <<< 72) - 1)) ∧
                 InRowSpan hzIndepRows ((rIBM.1 &&& ((1 <<< 72) - 1)) ^^^ (rLean.1 &&& ((1 <<< 72) - 1)))) :=
  ibm_reset_equiv_mod_stabilizers

-- Verified .stim parser bridge (lower bounds + stabilizer membership + upper witnesses)
private theorem _tc_stim_Z_lb :
    ∃ ops : List Op,
      parseAndCompileStimLines Sector.X 6 pinnedStimR6ZLines = some ops ∧
      ∀ (hist : List PhysFault), physWeight hist ≤ 5 →
        let res := execFwd Sector.X ops (List.zipWith (opFaultMask Sector.X) ops hist) 0 0
        sparsifyDet res.2 = 0 →
        lzLogical res.1 = 0 ∧ InRowSpan hxIndepRows (res.1 &&& ((1 <<< 72) - 1)) :=
  bb72_stim_Z_memory_silent_is_stabilizer

private theorem _tc_stim_X_lb :
    ∃ ops : List Op,
      parseAndCompileStimLines Sector.Z 6 pinnedStimR6XLines = some ops ∧
      ∀ (hist : List PhysFault), physWeight hist ≤ 5 →
        let res := execFwd Sector.Z ops (List.zipWith (opFaultMask Sector.Z) ops hist) 0 0
        sparsifyDet res.2 = 0 →
        lxLogical res.1 = 0 ∧ InRowSpan hzIndepRows (res.1 &&& ((1 <<< 72) - 1)) :=
  bb72_stim_X_memory_silent_is_stabilizer

private theorem _tc_stim_Z_ub :
    ∃ ops : List Op,
      parseAndCompileStimLines Sector.X 6 pinnedStimR6ZLines = some ops ∧
      let res := execFwd Sector.X ops (List.zipWith (opFaultMask Sector.X) ops witnessX6) 0 0
      physWeight witnessX6 = 6 ∧ sparsifyDet res.2 = 0 ∧ lzLogical res.1 ≠ 0 :=
  bb72_stim_Z_memory_witness_weight_6

private theorem _tc_stim_X_ub :
    ∃ ops : List Op,
      parseAndCompileStimLines Sector.Z 6 pinnedStimR6XLines = some ops ∧
      let res := execFwd Sector.Z ops (List.zipWith (opFaultMask Sector.Z) ops witnessZ6) 0 0
      physWeight witnessZ6 = 6 ∧ sparsifyDet res.2 = 0 ∧ lxLogical res.1 ≠ 0 :=
  bb72_stim_X_memory_witness_weight_6

-- All-Rounds Persistence (∀ R : Nat, both sectors, both reset conventions)
private theorem _tc_all_rounds_lean :
    ∀ (R : Nat) (hist : List PhysFault), physWeight hist ≤ 5 →
      let ops := ibmBB72CircuitR R ibmStandardSchedule
      let resX := execFwd Sector.X ops (List.zipWith (opFaultMask Sector.X) ops hist) 0 0
      let resZ := execFwd Sector.Z ops (List.zipWith (opFaultMask Sector.Z) ops hist) 0 0
      (sparsifyDetR (36 * (R + 2)) resX.2 = 0 → InRowSpan hxIndepRows (resX.1 &&& ((1 <<< 72) - 1))) ∧
      (sparsifyDetR (36 * (R + 2)) resZ.2 = 0 → InRowSpan hzIndepRows (resZ.1 &&& ((1 <<< 72) - 1))) :=
  bb72_all_rounds_silent_is_stabilizer

private theorem _tc_all_rounds_ibm :
    ∀ (R : Nat) (hist : List PhysFault), physWeight hist ≤ 5 →
      let ops := ibmBB72CircuitR R ibmStandardSchedule
      let resX := execFwdIBM Sector.X ops (List.zipWith (opFaultMask Sector.X) ops hist) 0 0
      let resZ := execFwdIBM Sector.Z ops (List.zipWith (opFaultMask Sector.Z) ops hist) 0 0
      (sparsifyDetR (36 * (R + 2)) resX.2 = 0 → lzLogical resX.1 = 0 ∧ InRowSpan hxIndepRows (resX.1 &&& ((1 <<< 72) - 1))) ∧
      (sparsifyDetR (36 * (R + 2)) resZ.2 = 0 → lxLogical resZ.1 = 0 ∧ InRowSpan hzIndepRows (resZ.1 &&& ((1 <<< 72) - 1))) :=
  bb72_all_rounds_ibm_reset_silent_is_stabilizer

-- Multi-round exact d=6 lower bounds (R=3, 6, 12)
private theorem _tc_r3_X : ∀ (hist : List PhysFault), physWeight hist ≤ 5 →
    let ops := ibmBB72CircuitR 3 ibmStandardSchedule
    let res := execFwd Sector.X ops (List.zipWith (opFaultMask Sector.X) ops hist) 0 0
    sparsifyDetR 180 res.2 = 0 → lzLogical res.1 = 0 := CertR3.X.bb72_X_r3_distance_ge_6
private theorem _tc_r3_Z : ∀ (hist : List PhysFault), physWeight hist ≤ 5 →
    let ops := ibmBB72CircuitR 3 ibmStandardSchedule
    let res := execFwd Sector.Z ops (List.zipWith (opFaultMask Sector.Z) ops hist) 0 0
    sparsifyDetR 180 res.2 = 0 → lxLogical res.1 = 0 := CertR3.Z.bb72_Z_r3_distance_ge_6
private theorem _tc_r12_X : ∀ (hist : List PhysFault), physWeight hist ≤ 5 →
    let ops := ibmBB72CircuitR 12 ibmStandardSchedule
    let res := execFwd Sector.X ops (List.zipWith (opFaultMask Sector.X) ops hist) 0 0
    sparsifyDetR 504 res.2 = 0 → lzLogical res.1 = 0 := CertR12.X.bb72_X_r12_distance_ge_6
private theorem _tc_r12_Z : ∀ (hist : List PhysFault), physWeight hist ≤ 5 →
    let ops := ibmBB72CircuitR 12 ibmStandardSchedule
    let res := execFwd Sector.Z ops (List.zipWith (opFaultMask Sector.Z) ops hist) 0 0
    sparsifyDetR 504 res.2 = 0 → lxLogical res.1 = 0 := CertR12.Z.bb72_Z_r12_distance_ge_6

-- Schedule suite lower bounds (AltD6=6, HookD5=5, HookD4=4, CompD3=3, both sectors)
private theorem _tc_altd6_X : ∀ (hist : List PhysFault), physWeight hist ≤ 5 →
    let ops := ibmBB72Circuit altGoodD6Schedule
    let res := execFwd Sector.X ops (List.zipWith (opFaultMask Sector.X) ops hist) 0 0
    sparsifyDet res.2 = 0 → lzLogical res.1 = 0 := AltD6.X.altGoodD6_X_distance_ge_6
private theorem _tc_altd6_Z : ∀ (hist : List PhysFault), physWeight hist ≤ 5 →
    let ops := ibmBB72Circuit altGoodD6Schedule
    let res := execFwd Sector.Z ops (List.zipWith (opFaultMask Sector.Z) ops hist) 0 0
    sparsifyDet res.2 = 0 → lxLogical res.1 = 0 := AltD6.Z.altGoodD6_Z_distance_ge_6
private theorem _tc_d5_X : ∀ (hist : List PhysFault), physWeight hist ≤ 4 →
    let ops := ibmBB72Circuit hookD5Schedule
    let res := execFwd Sector.X ops (List.zipWith (opFaultMask Sector.X) ops hist) 0 0
    sparsifyDet res.2 = 0 → lzLogical res.1 = 0 := ScheduleSuite.HookD5_X.distance_ge_5
private theorem _tc_d5_Z : ∀ (hist : List PhysFault), physWeight hist ≤ 4 →
    let ops := ibmBB72Circuit hookD5Schedule
    let res := execFwd Sector.Z ops (List.zipWith (opFaultMask Sector.Z) ops hist) 0 0
    sparsifyDet res.2 = 0 → lxLogical res.1 = 0 := ScheduleSuite.HookD5_Z.distance_ge_5
private theorem _tc_d4_X : ∀ (hist : List PhysFault), physWeight hist ≤ 3 →
    let ops := ibmBB72Circuit hookD4Schedule
    let res := execFwd Sector.X ops (List.zipWith (opFaultMask Sector.X) ops hist) 0 0
    sparsifyDet res.2 = 0 → lzLogical res.1 = 0 := ScheduleSuite.HookD4_X.distance_ge_4
private theorem _tc_d4_Z : ∀ (hist : List PhysFault), physWeight hist ≤ 3 →
    let ops := ibmBB72Circuit hookD4Schedule
    let res := execFwd Sector.Z ops (List.zipWith (opFaultMask Sector.Z) ops hist) 0 0
    sparsifyDet res.2 = 0 → lxLogical res.1 = 0 := ScheduleSuite.HookD4_Z.distance_ge_4
private theorem _tc_d3_X : ∀ (hist : List PhysFault), physWeight hist ≤ 2 →
    let ops := ibmBB72Circuit comparisonD3Schedule
    let res := execFwd Sector.X ops (List.zipWith (opFaultMask Sector.X) ops hist) 0 0
    sparsifyDet res.2 = 0 → lzLogical res.1 = 0 := ScheduleSuite.CompD3_X.distance_ge_3
private theorem _tc_d3_Z : ∀ (hist : List PhysFault), physWeight hist ≤ 2 →
    let ops := ibmBB72Circuit comparisonD3Schedule
    let res := execFwd Sector.Z ops (List.zipWith (opFaultMask Sector.Z) ops hist) 0 0
    sparsifyDet res.2 = 0 → lxLogical res.1 = 0 := ScheduleSuite.CompD3_Z.distance_ge_3

-- Pinned .stim compilations, tail lemma, stripped-idle lifting, and 9 .stim negative controls
private theorem _tc_pinned_r6z :
    parseAndCompileStimLines Sector.X 6 pinnedStimR6ZLines = some (stripNoiselessIdle ibmBB72Circuit) :=
  pinnedStimR6Z_compiles
private theorem _tc_pinned_r6x :
    parseAndCompileStimLines Sector.Z 6 pinnedStimR6XLines = some (stripNoiselessIdle ibmBB72Circuit) :=
  pinnedStimR6X_compiles
private theorem _tc_pinned_d3z :
    parseAndCompileStimLines Sector.X 6 pinnedStimCompD3ZLines =
      some (stripNoiselessIdle (ibmBB72Circuit comparisonD3Schedule)) :=
  pinnedStimCompD3Z_compiles
private theorem _tc_tail_cycle_silent :
    ∀ (R : Nat) (sec : Sector) (sched : Schedule),
      (∀ op ∈ (List.range R).flatMap (fun c => ibmCycle sched c true) ++ ibmCycle sched R false,
        Op.wfR (36 * (R + 1)) op) →
      (∀ op ∈ ibmBB72CircuitR R sched, Op.wfR (36 * (R + 2)) op) →
      ∀ (_hbasis : checkTailCycleBasis sec sched = true) (synFn : Nat → Nat),
        synFn = (match sec with | .X => hzSyndrome | .Z => hxSyndrome) →
        synFn 0 = 0 →
        (∀ a b : Nat, synFn (a ^^^ b) = synFn a ^^^ synFn b) →
        ∀ (hist : List PhysFault),
          let ops := ibmBB72CircuitR R sched
          let res := execFwd sec ops (List.zipWith (opFaultMask sec) ops hist) 0 0
          sparsifyDetR (36 * (R + 2)) res.2 = 0 → synFn (res.1 &&& ((1 <<< 72) - 1)) = 0 :=
  tail_cycle_silent_zero_syndrome
private theorem _tc_lift_stripped :
    ∀ (sec : Sector) (ops : List Op) (hist : List PhysFault),
      ∃ hist',
        physWeight hist' = physWeight hist ∧
        execFwd sec ops (List.zipWith (opFaultMask sec) ops hist') 0 0 =
          execFwd sec (stripNoiselessIdle ops) (List.zipWith (opFaultMask sec) (stripNoiselessIdle ops) hist) 0 0 :=
  liftHistFromStripped
private theorem _tc_neg_stim_gate :
    let bad := replaceStimLine pinnedStimR6ZLines 4
      "CX 55 72 55 73 56 74 57 75 58 76 59 77 60 78 61 79 62 80 63 81 64 82 65 83 66 84 67 85 68 86 69 87 70 88 71 89 36 90 37 91 38 92 39 93 40 94 41 95 42 96 43 97 44 98 45 99 46 100 47 101 48 102 49 103 50 104 51 105 52 106 53 107"
    parseAndCompileStimLines Sector.X 6 bad = none := neg_control_stim_mutated_gate
private theorem _tc_neg_stim_det :
    let bad := replaceStimLine pinnedStimR6ZLines 35 "DETECTOR(0, 0, 0, 3) rec[-35]"
    parseAndCompileStimLines Sector.X 6 bad = none := neg_control_stim_mutated_detector
private theorem _tc_neg_stim_noise :
    let bad := replaceStimLine pinnedStimR6ZLines 5
      "DEPOLARIZE2(0) 54 72 55 73 56 74 57 75 58 76 59 77 60 78 61 79 62 80 63 81 64 82 65 83 66 84 67 85 68 86 69 87 70 88 71 89 36 90 37 91 38 92 39 93 40 94 41 95 42 96 43 97 44 98 45 99 46 100 47 101 48 102 49 103 50 104 51 105 52 106 53 107"
    parseAndCompileStimLines Sector.X 6 bad = none := neg_control_stim_mutated_noise
private theorem _tc_neg_stim_obs :
    let bad := replaceStimLine pinnedStimR6ZLines 587
      "OBSERVABLE_INCLUDE(0) rec[-70] rec[-69] rec[-68] rec[-65] rec[-64] rec[-63] rec[-62] rec[-60] rec[-54] rec[-53] rec[-50] rec[-48] rec[-47] rec[-46] rec[-34] rec[-33] rec[-30] rec[-28] rec[-27] rec[-23] rec[-22]"
    parseAndCompileStimLines Sector.X 6 bad = none := neg_control_stim_mutated_observable
private theorem _tc_neg_stim_reloc :
    let p := pinnedStimR6ZLines
    let moved := List.take 114 p ++ List.take 7 (List.drop 150 p) ++ List.take 36 (List.drop 114 p) ++ List.drop 157 p
    parseAndCompileStimLines Sector.X 6 moved = none := neg_control_stim_relocated_detector_block
private theorem _tc_neg_stim_zero_exp :
    let bad := replaceStimLine pinnedStimR6ZLines 5
      "DEPOLARIZE2(0e1) 54 72 55 73 56 74 57 75 58 76 59 77 60 78 61 79 62 80 63 81 64 82 65 83 66 84 67 85 68 86 69 87 70 88 71 89 36 90 37 91 38 92 39 93 40 94 41 95 42 96 43 97 44 98 45 99 46 100 47 101 48 102 49 103 50 104 51 105 52 106 53 107"
    parseAndCompileStimLines Sector.X 6 bad = none := neg_control_stim_zero_exp_noise
private theorem _tc_neg_stim_newline :
    parseStimLines ["# ordinary comment\nX 0"] = none := neg_control_stim_embedded_newline
private theorem _tc_neg_stim_overlap :
    parseStimLines ["CX 0 1 1 2"] = none := neg_control_stim_overlapping_cx_batch
private theorem _tc_neg_stim_coords :
    parseStimLines ["DETECTOR(rubbish) rec[-1]"] = none := neg_control_stim_bad_detector_coords

-- Flagship R=6 DSL lower bounds, full-Pauli theorems & witnesses
private theorem _tc_r6_X : ∀ (hist : List PhysFault), physWeight hist ≤ 5 →
    let ops := ibmBB72Circuit
    let res := execFwd Sector.X ops (List.zipWith (opFaultMask Sector.X) ops hist) 0 0
    sparsifyDet res.2 = 0 → lzLogical res.1 = 0 := SectorX.bb72_X_sector_distance_ge_6
private theorem _tc_r6_Z : ∀ (hist : List PhysFault), physWeight hist ≤ 5 →
    let ops := ibmBB72Circuit
    let res := execFwd Sector.Z ops (List.zipWith (opFaultMask Sector.Z) ops hist) 0 0
    sparsifyDet res.2 = 0 → lxLogical res.1 = 0 := SectorZ.bb72_Z_sector_distance_ge_6
private theorem _tc_full_pauli_d6 : ∀ (hist : List PhysFault), physWeight hist ≤ 5 →
    let ops := ibmBB72Circuit
    let resX := execFwd Sector.X ops (List.zipWith (opFaultMask Sector.X) ops hist) 0 0
    let resZ := execFwd Sector.Z ops (List.zipWith (opFaultMask Sector.Z) ops hist) 0 0
    (sparsifyDet resX.2 = 0 → lzLogical resX.1 = 0) ∧
    (sparsifyDet resZ.2 = 0 → lxLogical resZ.1 = 0) := bb72_full_pauli_distance_ge_6
private theorem _tc_full_pauli_stab : ∀ (hist : List PhysFault), physWeight hist ≤ 5 →
    let ops := ibmBB72Circuit
    let resX := execFwd Sector.X ops (List.zipWith (opFaultMask Sector.X) ops hist) 0 0
    let resZ := execFwd Sector.Z ops (List.zipWith (opFaultMask Sector.Z) ops hist) 0 0
    (sparsifyDet resX.2 = 0 → lzLogical resX.1 = 0 ∧ InRowSpan hxIndepRows (resX.1 &&& ((1 <<< 72) - 1))) ∧
    (sparsifyDet resZ.2 = 0 → lxLogical resZ.1 = 0 ∧ InRowSpan hzIndepRows (resZ.1 &&& ((1 <<< 72) - 1))) :=
  bb72_full_pauli_silent_is_stabilizer
private theorem _tc_r6_X_wit :
    let ops := ibmBB72Circuit
    let res := execFwd Sector.X ops (List.zipWith (opFaultMask Sector.X) ops witnessX6) 0 0
    physWeight witnessX6 = 6 ∧ sparsifyDet res.2 = 0 ∧ lzLogical res.1 ≠ 0 := bb72_X_sector_witness_weight_6
private theorem _tc_r6_Z_wit :
    let ops := ibmBB72Circuit
    let res := execFwd Sector.Z ops (List.zipWith (opFaultMask Sector.Z) ops witnessZ6) 0 0
    physWeight witnessZ6 = 6 ∧ sparsifyDet res.2 = 0 ∧ lxLogical res.1 ≠ 0 := bb72_Z_sector_witness_weight_6

-- R=3, R=12, All-Rounds single-sector, and Schedule-Suite witnesses
private theorem _tc_r3_X_wit :
    let ops := ibmBB72CircuitR 3
    let res := execFwd Sector.X ops (List.zipWith (opFaultMask Sector.X) ops CertR3.X.witnessX6) 0 0
    physWeight CertR3.X.witnessX6 = 6 ∧ sparsifyDetR 180 res.2 = 0 ∧ lzLogical res.1 ≠ 0 :=
  CertR3.X.bb72_X_r3_witness_weight_6
private theorem _tc_r3_Z_wit :
    let ops := ibmBB72CircuitR 3
    let res := execFwd Sector.Z ops (List.zipWith (opFaultMask Sector.Z) ops CertR3.Z.witnessZ6) 0 0
    physWeight CertR3.Z.witnessZ6 = 6 ∧ sparsifyDetR 180 res.2 = 0 ∧ lxLogical res.1 ≠ 0 :=
  CertR3.Z.bb72_Z_r3_witness_weight_6
private theorem _tc_r12_X_wit :
    let ops := ibmBB72CircuitR 12
    let res := execFwd Sector.X ops (List.zipWith (opFaultMask Sector.X) ops CertR12.X.witnessX6) 0 0
    physWeight CertR12.X.witnessX6 = 6 ∧ sparsifyDetR 504 res.2 = 0 ∧ lzLogical res.1 ≠ 0 :=
  CertR12.X.bb72_X_r12_witness_weight_6
private theorem _tc_r12_Z_wit :
    let ops := ibmBB72CircuitR 12
    let res := execFwd Sector.Z ops (List.zipWith (opFaultMask Sector.Z) ops CertR12.Z.witnessZ6) 0 0
    physWeight CertR12.Z.witnessZ6 = 6 ∧ sparsifyDetR 504 res.2 = 0 ∧ lxLogical res.1 ≠ 0 :=
  CertR12.Z.bb72_Z_r12_witness_weight_6
private theorem _tc_all_rounds_X : ∀ (R : Nat) (hist : List PhysFault), physWeight hist ≤ 5 →
    let ops := ibmBB72CircuitR R
    let res := execFwd Sector.X ops (List.zipWith (opFaultMask Sector.X) ops hist) 0 0
    sparsifyDetR (36 * (R + 2)) res.2 = 0 → lzLogical res.1 = 0 := bb72_X_sector_all_rounds_distance_ge_6
private theorem _tc_all_rounds_Z : ∀ (R : Nat) (hist : List PhysFault), physWeight hist ≤ 5 →
    let ops := ibmBB72CircuitR R
    let res := execFwd Sector.Z ops (List.zipWith (opFaultMask Sector.Z) ops hist) 0 0
    sparsifyDetR (36 * (R + 2)) res.2 = 0 → lxLogical res.1 = 0 := bb72_Z_sector_all_rounds_distance_ge_6
private theorem _tc_altd6_X_wit :
    let ops := ibmBB72Circuit altGoodD6Schedule
    let res := execFwd Sector.X ops (List.zipWith (opFaultMask Sector.X) ops AltD6.X.witnessX6) 0 0
    physWeight AltD6.X.witnessX6 = 6 ∧ sparsifyDet res.2 = 0 ∧ lzLogical res.1 ≠ 0 := AltD6.X.altGoodD6_X_witness_weight_6
private theorem _tc_altd6_Z_wit :
    let ops := ibmBB72Circuit altGoodD6Schedule
    let res := execFwd Sector.Z ops (List.zipWith (opFaultMask Sector.Z) ops AltD6.Z.witnessZ6) 0 0
    physWeight AltD6.Z.witnessZ6 = 6 ∧ sparsifyDet res.2 = 0 ∧ lxLogical res.1 ≠ 0 := AltD6.Z.altGoodD6_Z_witness_weight_6
private theorem _tc_d5_X_wit :
    let ops := ibmBB72Circuit hookD5Schedule
    let res := execFwd Sector.X ops (List.zipWith (opFaultMask Sector.X) ops ScheduleSuite.HookD5_X.witness) 0 0
    physWeight ScheduleSuite.HookD5_X.witness = 5 ∧ sparsifyDet res.2 = 0 ∧ lzLogical res.1 ≠ 0 :=
  ScheduleSuite.HookD5_X.exact_witness_weight_5
private theorem _tc_d5_Z_wit :
    let ops := ibmBB72Circuit hookD5Schedule
    let res := execFwd Sector.Z ops (List.zipWith (opFaultMask Sector.Z) ops ScheduleSuite.HookD5_Z.witness) 0 0
    physWeight ScheduleSuite.HookD5_Z.witness = 5 ∧ sparsifyDet res.2 = 0 ∧ lxLogical res.1 ≠ 0 :=
  ScheduleSuite.HookD5_Z.exact_witness_weight_5
private theorem _tc_d4_X_wit :
    let ops := ibmBB72Circuit hookD4Schedule
    let res := execFwd Sector.X ops (List.zipWith (opFaultMask Sector.X) ops ScheduleSuite.HookD4_X.witness) 0 0
    physWeight ScheduleSuite.HookD4_X.witness = 4 ∧ sparsifyDet res.2 = 0 ∧ lzLogical res.1 ≠ 0 :=
  ScheduleSuite.HookD4_X.exact_witness_weight_4
private theorem _tc_d4_Z_wit :
    let ops := ibmBB72Circuit hookD4Schedule
    let res := execFwd Sector.Z ops (List.zipWith (opFaultMask Sector.Z) ops ScheduleSuite.HookD4_Z.witness) 0 0
    physWeight ScheduleSuite.HookD4_Z.witness = 4 ∧ sparsifyDet res.2 = 0 ∧ lxLogical res.1 ≠ 0 :=
  ScheduleSuite.HookD4_Z.exact_witness_weight_4
private theorem _tc_d3_X_wit :
    let ops := ibmBB72Circuit comparisonD3Schedule
    let res := execFwd Sector.X ops (List.zipWith (opFaultMask Sector.X) ops ScheduleSuite.CompD3_X.witness) 0 0
    physWeight ScheduleSuite.CompD3_X.witness = 3 ∧ sparsifyDet res.2 = 0 ∧ lzLogical res.1 ≠ 0 :=
  ScheduleSuite.CompD3_X.exact_witness_weight_3
private theorem _tc_d3_Z_wit :
    let ops := ibmBB72Circuit comparisonD3Schedule
    let res := execFwd Sector.Z ops (List.zipWith (opFaultMask Sector.Z) ops ScheduleSuite.CompD3_Z.witness) 0 0
    physWeight ScheduleSuite.CompD3_Z.witness = 3 ∧ sparsifyDet res.2 = 0 ∧ lxLogical res.1 ≠ 0 :=
  ScheduleSuite.CompD3_Z.exact_witness_weight_3
private theorem _tc_comp_d3_wit :
    let ops := ibmBB72Circuit comparisonD3Schedule
    let res := execFwd Sector.X ops (List.zipWith (opFaultMask Sector.X) ops witnessComparisonD3) 0 0
    physWeight witnessComparisonD3 = 3 ∧ sparsifyDet res.2 = 0 ∧ lzLogical res.1 ≠ 0 :=
  comparison_schedule_witness_weight_3

-- Core certificate & separator negative controls (5)
private theorem _tc_neg_drop_tv :
    let badBuckets := { SectorX.buckets with b0 := { SectorX.buckets.b0 with v0 := SectorX.buckets.b0.v0.tail } }
    bwdCheckCatalogue Sector.X ibmBB72Circuit SectorX.keys badBuckets SectorX.keyTrie = false :=
  neg_control_dropped_time_variant
private theorem _tc_neg_zero_sep :
    guards256 0 [SectorX.buckets.get 0, SectorX.buckets.get 1, SectorX.buckets.get 2, SectorX.buckets.get 3, SectorX.buckets.get 4] = false :=
  neg_control_zero_separator
private theorem _tc_neg_wrong_sched :
    bwdCheckCatalogue Sector.X (ibmBB72Circuit comparisonD3Schedule) SectorX.keys SectorX.buckets SectorX.keyTrie = false :=
  neg_control_wrong_schedule
private theorem _tc_neg_drop_readout :
    ∃ dropped : List Op,
      bwdCheckCatalogue Sector.X dropped SectorX.keys SectorX.buckets SectorX.keyTrie = false :=
  ⟨_, neg_control_dropped_readout⟩
private theorem _tc_neg_corrupt_sep_X :
    let badLeaf := { SectorX.sepTrie.v7.v6 with v1 := [((0, 67, 87, 96, 107), 0)] }
    let badMid := { SectorX.sepTrie.v7 with v6 := badLeaf }
    let badSepTrie := { SectorX.sepTrie with v7 := badMid }
    checkOrbitRep SectorX.keys SectorX.buckets SectorX.pairTrie badSepTrie 0 = false :=
  neg_control_corrupted_real_separator_X

end HeadlineTypeChecks

/-! ### Part 2: Evaluated Byte Audit, Full-Module Axiom Audit & Headline Checklist -/

private def allowedAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

private def requiredTheorems : List Name := [
  -- 1. BB72 Code Algebra & Exact Stabilizer Reconstruction
  ``BB72CircuitDistance.hx_hz_orthogonal,
  ``BB72CircuitDistance.hx_lz_orthogonal,
  ``BB72CircuitDistance.lx_hz_orthogonal,
  ``BB72CircuitDistance.lx_lz_symplectic,
  ``BB72CircuitDistance.ker_hz_ker_lz_in_hxRowSpan,
  ``BB72CircuitDistance.ker_hx_ker_lx_in_hzRowSpan,
  -- 2. Full Ancilla-Flow Schedule Validity & Reset-Convention Equivalence
  ``BB72CircuitDistance.ibmStandardSchedule_valid_cnot_flow,
  ``BB72CircuitDistance.altGoodD6Schedule_valid_cnot_flow,
  ``BB72CircuitDistance.hookD5Schedule_valid_cnot_flow,
  ``BB72CircuitDistance.hookD4Schedule_valid_cnot_flow,
  ``BB72CircuitDistance.comparisonD3Schedule_valid_cnot_flow,
  ``BB72CircuitDistance.neg_control_astra_swapped_slot_rejected,
  ``BB72CircuitDistance.ibm_reset_equiv_mod_stabilizers,
  -- 3. Ideal 1-Cycle Stabilizer-Flow Theorems
  ``BB72CircuitDistance.ibmStandard_noiseless_measures_HZ,
  ``BB72CircuitDistance.ibmStandard_noiseless_measures_HX,
  ``BB72CircuitDistance.comparisonD3_noiseless_measures_HZ,
  ``BB72CircuitDistance.comparisonD3_noiseless_measures_HX,
  -- 4. Pure Kernel-Checked .stim Parser Bridge & 9 .stim Negative Controls
  ``BB72CircuitDistance.pinnedStimR6Z_compiles,
  ``BB72CircuitDistance.pinnedStimR6X_compiles,
  ``BB72CircuitDistance.pinnedStimCompD3Z_compiles,
  ``BB72CircuitDistance.tail_cycle_silent_zero_syndrome,
  ``BB72CircuitDistance.liftHistFromStripped,
  ``BB72CircuitDistance.neg_control_stim_mutated_gate,
  ``BB72CircuitDistance.neg_control_stim_mutated_detector,
  ``BB72CircuitDistance.neg_control_stim_mutated_noise,
  ``BB72CircuitDistance.neg_control_stim_mutated_observable,
  ``BB72CircuitDistance.neg_control_stim_relocated_detector_block,
  ``BB72CircuitDistance.neg_control_stim_zero_exp_noise,
  ``BB72CircuitDistance.neg_control_stim_embedded_newline,
  ``BB72CircuitDistance.neg_control_stim_overlapping_cx_batch,
  ``BB72CircuitDistance.neg_control_stim_bad_detector_coords,
  -- 5. Flagship IBM fa77e33 R=6 Full-Sector Completeness, Witnesses & .stim Headline Theorems
  ``BB72CircuitDistance.SectorX.bb72_X_sector_distance_ge_6,
  ``BB72CircuitDistance.SectorZ.bb72_Z_sector_distance_ge_6,
  ``BB72CircuitDistance.bb72_full_pauli_distance_ge_6,
  ``BB72CircuitDistance.bb72_full_pauli_silent_is_stabilizer,
  ``BB72CircuitDistance.bb72_stim_Z_memory_silent_is_stabilizer,
  ``BB72CircuitDistance.bb72_stim_X_memory_silent_is_stabilizer,
  ``BB72CircuitDistance.bb72_stim_Z_memory_witness_weight_6,
  ``BB72CircuitDistance.bb72_stim_X_memory_witness_weight_6,
  ``BB72CircuitDistance.bb72_X_sector_witness_weight_6,
  ``BB72CircuitDistance.bb72_Z_sector_witness_weight_6,
  -- 6. Multi-Round Scaling Suite (R = 3, R = 12, Both Sectors)
  ``BB72CircuitDistance.CertR3.X.bb72_X_r3_distance_ge_6,
  ``BB72CircuitDistance.CertR3.X.bb72_X_r3_witness_weight_6,
  ``BB72CircuitDistance.CertR3.Z.bb72_Z_r3_distance_ge_6,
  ``BB72CircuitDistance.CertR3.Z.bb72_Z_r3_witness_weight_6,
  ``BB72CircuitDistance.CertR12.X.bb72_X_r12_distance_ge_6,
  ``BB72CircuitDistance.CertR12.X.bb72_X_r12_witness_weight_6,
  ``BB72CircuitDistance.CertR12.Z.bb72_Z_r12_distance_ge_6,
  ``BB72CircuitDistance.CertR12.Z.bb72_Z_r12_witness_weight_6,
  -- 7. All-Rounds Persistence Theorem (∀ R : Nat, Both Sectors, Both Reset Conventions)
  ``BB72CircuitDistance.bb72_X_sector_all_rounds_distance_ge_6,
  ``BB72CircuitDistance.bb72_Z_sector_all_rounds_distance_ge_6,
  ``BB72CircuitDistance.bb72_all_rounds_silent_is_stabilizer,
  ``BB72CircuitDistance.bb72_all_rounds_ibm_reset_silent_is_stabilizer,
  -- 8. 5-Schedule Compiler/Auditor Comparison Suite (d = 6, 6, 5, 4, 3 in Both Sectors)
  ``BB72CircuitDistance.AltD6.X.altGoodD6_X_distance_ge_6,
  ``BB72CircuitDistance.AltD6.X.altGoodD6_X_witness_weight_6,
  ``BB72CircuitDistance.AltD6.Z.altGoodD6_Z_distance_ge_6,
  ``BB72CircuitDistance.AltD6.Z.altGoodD6_Z_witness_weight_6,
  ``BB72CircuitDistance.ScheduleSuite.HookD5_X.distance_ge_5,
  ``BB72CircuitDistance.ScheduleSuite.HookD5_X.exact_witness_weight_5,
  ``BB72CircuitDistance.ScheduleSuite.HookD5_Z.distance_ge_5,
  ``BB72CircuitDistance.ScheduleSuite.HookD5_Z.exact_witness_weight_5,
  ``BB72CircuitDistance.ScheduleSuite.HookD4_X.distance_ge_4,
  ``BB72CircuitDistance.ScheduleSuite.HookD4_X.exact_witness_weight_4,
  ``BB72CircuitDistance.ScheduleSuite.HookD4_Z.distance_ge_4,
  ``BB72CircuitDistance.ScheduleSuite.HookD4_Z.exact_witness_weight_4,
  ``BB72CircuitDistance.ScheduleSuite.CompD3_X.distance_ge_3,
  ``BB72CircuitDistance.ScheduleSuite.CompD3_X.exact_witness_weight_3,
  ``BB72CircuitDistance.ScheduleSuite.CompD3_Z.distance_ge_3,
  ``BB72CircuitDistance.ScheduleSuite.CompD3_Z.exact_witness_weight_3,
  ``BB72CircuitDistance.comparison_schedule_witness_weight_3,
  -- 9. Core Certificate & Separator Negative Controls
  ``BB72CircuitDistance.neg_control_dropped_time_variant,
  ``BB72CircuitDistance.neg_control_zero_separator,
  ``BB72CircuitDistance.neg_control_wrong_schedule,
  ``BB72CircuitDistance.neg_control_dropped_readout,
  ``BB72CircuitDistance.neg_control_corrupted_real_separator_X
]

private def isProjectModuleName (m : Name) : Bool :=
  let s := m.toString
  s == "BB72CircuitDistance" || s.startsWith "BB72CircuitDistance."

private def checkPinnedFile (path : System.FilePath) (lines : List String) (label : String) : CommandElabM Unit := do
  let diskBytes ← IO.FS.readBinFile path
  let leanBytes := ("\n".intercalate lines ++ "\n").toUTF8
  if diskBytes != leanBytes then
    throwError "FAIL-CLOSED BYTE AUDIT: `{label}` differs from `{path}` ({leanBytes.size} vs {diskBytes.size} bytes)!"
  logInfo m!"PASS EVALUATED BYTE CHECK: {label} == {path} ({diskBytes.size} bytes, {lines.length} lines)"

run_cmd do
  -- 1. Evaluated byte-for-byte check of Lean constants against manifests/*.stim
  checkPinnedFile "manifests/bb72_fa77e33_r6_z.stim" pinnedStimR6ZLines "pinnedStimR6ZLines"
  checkPinnedFile "manifests/bb72_fa77e33_r6_x.stim" pinnedStimR6XLines "pinnedStimR6XLines"
  checkPinnedFile "manifests/bb72_comparison_d3_r6_z.stim" pinnedStimCompD3ZLines "pinnedStimCompD3ZLines"

  -- 2. Complete module-owned declaration audit across ALL 16 project modules
  let env ← getEnv
  let mut projModIdxs : Std.HashSet Nat := {}
  let mut projModCount : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if isProjectModuleName m then
      projModIdxs := projModIdxs.insert i
      projModCount := projModCount + 1
  if projModCount != 16 then
    throwError "FAIL-CLOSED MODULE AUDIT: Expected 16 BB72CircuitDistance modules, found {projModCount}!"

  let mut projTheorems : Array Name := #[]
  let mut projAxioms : Array Name := #[]
  for (name, info) in env.constants.map₁.toList do
    match env.getModuleIdxFor? name with
    | some idx =>
      if projModIdxs.contains idx.toNat then
        match info with
        | .axiomInfo _ => projAxioms := projAxioms.push name
        | .thmInfo _ => projTheorems := projTheorems.push name
        | _ => pure ()
    | none => pure ()

  if !projAxioms.isEmpty then
    throwError "FAIL-CLOSED AXIOM AUDIT: Project modules declare forbidden custom axioms: {projAxioms.toList}"

  let mut totalAudited : Nat := 0
  for thm in projTheorems do
    let axioms ← Lean.collectAxioms thm
    let bad := axioms.toList.filter (fun ax => !allowedAxioms.contains ax)
    if !bad.isEmpty then
      throwError "FAIL-CLOSED AXIOM AUDIT: Project theorem `{thm}` uses disallowed axioms: {bad}"
    totalAudited := totalAudited + 1

  -- 3. Headline checklist: exact count (75), uniqueness, theorem kind, and transitive axiom check
  if requiredTheorems.length != 75 then
    throwError "FAIL-CLOSED CHECKLIST AUDIT: Expected 75 headline theorems, found {requiredTheorems.length}!"
  if requiredTheorems.eraseDups.length != requiredTheorems.length then
    throwError "FAIL-CLOSED CHECKLIST AUDIT: Duplicate entries in requiredTheorems!"

  -- Pin the concrete dropped-readout mutation inside neg_control_dropped_readout (whose helper dropOpsTR is private)
  match env.find? ``BB72CircuitDistance.neg_control_dropped_readout with
  | some (.thmInfo ti) =>
    let tyStr := (← liftTermElabM (Meta.ppExpr ti.type)).pretty 10000
    let hasSub (sub : String) : Bool := (tyStr.splitOn sub).length > 1
    let ok :=
      hasSub "Op.measZ 0 180 true => true" &&
      hasSub "ibmBB72Circuit" &&
      hasSub "bwdCheckCatalogue Sector.X dropped" &&
      hasSub "= false"
    if !ok then
      throwError "FAIL-CLOSED CHECKLIST AUDIT: `neg_control_dropped_readout` type does not pin exact measZ 0 180 true mutation: {tyStr}"
  | _ =>
    throwError "FAIL-CLOSED CHECKLIST AUDIT: `neg_control_dropped_readout` missing or not a theorem!"

  let mut headlineChecked : Nat := 0
  for thm in requiredTheorems do
    match env.find? thm with
    | none =>
      throwError "FAIL-CLOSED CHECKLIST AUDIT: Required headline theorem `{thm}` is missing!"
    | some (.thmInfo _) =>
      let axioms ← Lean.collectAxioms thm
      let bad := axioms.toList.filter (fun ax => !allowedAxioms.contains ax)
      if !bad.isEmpty then
        throwError "FAIL-CLOSED CHECKLIST AUDIT: Headline theorem `{thm}` uses disallowed axioms: {bad}"
      headlineChecked := headlineChecked + 1
    | some _ =>
      throwError "FAIL-CLOSED CHECKLIST AUDIT: Required entry `{thm}` is not a theorem declaration!"

  logInfo m!"=== COMPLETE MODULE-OWNED AXIOM AUDIT PASSED: {projModCount} modules, {totalAudited} theorem entries, 0 project axioms, {headlineChecked}/{requiredTheorems.length} headline theorems strictly ⊆ [propext, Classical.choice, Quot.sound] ==="
