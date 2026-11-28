# `bb72-circuit-distance-lean`

**Author:** Dale Richards-Smith, RS9 Systems (`rs9.com.au`, `lab@rs9.com.au`)

Machine-checked Lean 4 (`v4.36.0`) formalization proving exact circuit-level detector/observable distance, sector-wise stabilizer membership (`InRowSpan`), verified `.stim` parsing with chronological measurement-log detector resolution, ancilla-flow schedule validity, reset-convention equivalence, and **All-Rounds Persistence (`∀ R : Nat`)** for the BB72 (`[[72, 12, 6]]`) specialization of IBM's pinned `fa77e33` syndrome-extraction schedule (`sbravyi/BivariateBicycleCodes@fa77e33`).

## Key Formal Results (2,045 Module-Owned Theorem Entries; 75 Type-Checked Headline Theorems)

- **Zero `sorry`**, **zero `native_decide`**, **zero custom axioms**: `scripts/audit_axioms.lean` audits **every** module-owned theorem entry across all 16 project modules (`2,045` entries, `0` project axioms, all strictly `⊆ [propext, Classical.choice, Quot.sound]`), type-checks exact expected proposition types for all `75` headline theorems, and evaluates `PinnedStim` constants byte-for-byte against `manifests/*.stim`, followed by standalone `lake env leanchecker BB72CircuitDistance`.
- **Verified `.stim` parser bridge (`StimParser.lean`, `PinnedStim.lean`):** Pure structurally recursive UTF-8 `.stim` subset parser inside Lean 4 enforcing chronological measurement-log `rec[-k]` detector binding (basis, cycle, check index), strict positive finite decimal probability literals (`0.<d1..dk>`, `1 ≤ k ≤ 9`, nonzero), pairwise-disjoint gate/noise qubit batches, line/token hygiene, and integer `DETECTOR(...)` coordinates. Proves exact `d_circ = 6` (both lower bounds with sector-wise `InRowSpan` stabilizer membership and explicit weight-6 witnesses) directly on the compiled Z-memory (`65,568` B, `599` lines) and X-memory (`65,536` B, `600` lines) `.stim` streams (`bb72_stim_Z/X_memory_silent_is_stabilizer`, `bb72_stim_Z/X_memory_witness_weight_6`), with **9** `.stim` negative controls (including relocated-detector-block distance-1 and `0e1`-noise regressions).
- **Full ancilla-flow schedule validity & reset-convention equivalence (`ScheduleValidity.lean`):** `Schedule.isValidCnotFlow` validates all 5 benchmark schedules while rejecting swapped-slot X/Z crossing bugs (`neg_control_astra_swapped_slot_rejected`), and `ibm_reset_equiv_mod_stabilizers` proves exact detector/observable/stabilizer equivalence between two-sector reset clearing (`execFwd`) and IBM's basis-specific reset (`execFwdIBM`) for all `R : Nat`.
- **Multi-round scaling & All-Rounds Persistence (`SectorXCert.lean`, `SectorZCert.lean`, `CertR3.lean`, `CertR12.lean`, `AllRoundsPersistence.lean`):**
  - Exact `d_circ = 6` (lower bound + weight-6 witnesses) proved in both sectors at `R ∈ {3, 6, 12}` on the circuit DSL.
  - **All-Rounds Persistence Theorem:** `∀ R : Nat` (same standard schedule each round, 2 noiseless closing cycles), `d_circ(BB72, R) ≥ 6` (vacuous at `R = 0`) and every silent weight `≤ 5` history leaves a sector-wise stabilizer error (`InRowSpan`) in both sectors under both `execFwd` and `execFwdIBM`.
- **5-Schedule Compiler/Auditor Suite (`AltD6Cert.lean`, `ScheduleSuite.lean`):** Exact lower + upper bounds certified in both sectors across 5 valid depth-7 BB72 schedules: `ibmStandardSchedule` (`d = 6`), `altGoodD6Schedule` (`d = 6`), `hookD5Schedule` (`d = 5`), `hookD4Schedule` (`d = 4`), and `comparisonD3Schedule` (`d = 3`).
- **15 Kernel-Verified Negative Controls:** 9 `.stim` parser/validator controls, 1 swapped-slot schedule crossing bug, and 5 certificate/separator/readout corruption checks (including corrupting the live X-sector dual separator `(0, 67, 87, 96, 107)` inside `SectorX.sepTrie`).

## Reproducing From Scratch

```bash
# 1. Clean Lean 4.36.0 kernel build (all 16 modules)
rm -rf .lake/build && lake build

# 2. Run all 4 fail-closed verification gates (recursive hygiene scan, manifest SHA-256,
#    Lean-evaluated .stim byte check + complete 16-module axiom/type audit, and leanchecker)
bash scripts/ci_audit.sh

# 3. Optional: compile the paper PDF (requires tectonic)
tectonic paper/main.tex
```

## Licensing & Third-Party Notices

Original code and documentation are licensed under the MIT License (`LICENSE`). Reference files under `refs/` are unmodified upstream comparison files outside the Lean 4 TCB under Apache-2.0 (IBM `BivariateBicycleCodes@fa77e33`) and MIT (`tropidist`, Copyright Feng Pan); see [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md).

See [GATE_EVIDENCE_REPORT.md](GATE_EVIDENCE_REPORT.md) and [paper/main.pdf](paper/main.pdf) for complete manifest-backed benchmark tables, larger-code scaling witnesses (`BB90`, `BB108`, `Gross`), and related-work comparisons.
