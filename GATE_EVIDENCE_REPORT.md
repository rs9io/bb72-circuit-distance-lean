# BB72 Circuit-Level Distance & All-Rounds Persistence — Phase 2 Evidence Report

**Author:** Dale Richards-Smith, RS9 Systems (`rs9.com.au`, `lab@rs9.com.au`)  
**Artifact:** BB72 Circuit-Level Distance — Verified `.stim` Bridge, Multi-Round & All-Rounds Lean 4 Formalization  
**Target Circuit:** BB72 (`[[72, 12, 6]]`) specialization of IBM's pinned `fa77e33` schedule (`sbravyi/BivariateBicycleCodes@fa77e33`, `decoder_setup.py`), across `R ∈ {3, 6, 12}` and universal `∀ R : Nat` (same standard schedule each round, 2 noiseless closing cycles), plus 5 valid depth-7 BB72 schedules (`d ∈ {6, 6, 5, 4, 3}`)  
**Toolchain:** Lean `v4.36.0` (`arm64-apple-darwin24.6.0`), Lake `5.0.0`, Python `3.13.15`, Stim `1.16.0`, NumPy `2.5.5`, SciPy `1.18.1`  
**Hardware / Cost:** Local Apple M5 Ultra workstation, **$0** cloud/GPU spend  
**Verdict:** **PASS — ALL PHASE 2 MILESTONES + WEEK-1 & PHASE-2 ASTRA REFEREE FIXES VERIFIED**

---

## 1. Phase 2 Milestone & Astra Referee Scorecard

| Milestone / Gate | Requirement | Measured Result | Status |
|---|---|---|---|
| **M1: Verified `.stim` Bridge & Sector-Wise Stabilizer Membership** | Export verbatim pinned `.stim` files; implement pure kernel-checked `.stim` parser (`StimParser.lean`) with chronological measurement-log detector resolution, strict positive finite decimal probability literals, pairwise-disjoint gate/noise batches, line/token hygiene, and integer detector coordinates; prove direct bridge to `execFwd` + sector-wise stabilizer membership (`InRowSpan`) + parsed-stream weight-6 witnesses; add `.stim` negative controls (including relocated-detector-block distance-1 regression). | `bb72_fa77e33_r6_z.stim` (`65,568` B, `599` lines, SHA-256 `320081c6...`), `bb72_fa77e33_r6_x.stim` (`65,536` B, `600` lines, SHA-256 `8aa8e336...`), and `bb72_comparison_d3_r6_z.stim` (`65,568` B, `599` lines, SHA-256 `baa5c639...`) compile inside Lean's kernel (`decide +kernel`) and match Lean's evaluated constants byte-for-byte. Headline theorems `bb72_stim_Z/X_memory_silent_is_stabilizer` and `bb72_stim_Z/X_memory_witness_weight_6` prove exact `d_circ = 6` + sector-wise `InRowSpan` directly on the compiled `.stim` streams. All **9** `.stim` negative controls (including Astra's relocated-detector-block distance-1 mutation and `0e1` noise) return `none`. | **PASS** |
| **Astra Fix #2: Full Ancilla-Flow Schedule Validity** | Replace data-only schedule check with full CNOT ancilla-flow validity (`Schedule.isValidCnotFlow`); reject Astra's swapped-slot schedule `[0,4,3,5,1,2]` as permanent regression test. | All 5 valid schedules pass `isValidCnotFlow = true` (`ScheduleValidity.lean`, restricted fixed-idle-slot class: 25,920 collision-free / 936 crossing-valid); `neg_control_astra_swapped_slot_rejected` proves `astraSwappedSlotSchedule.isValidCnotFlow = false`. | **PASS** |
| **Astra Fix #3: Reset-Convention Equivalence** | Prove formal equivalence modulo stabilizers between Lean's two-sector reset clearing (`execFwd`) and IBM's basis-specific reset (`execFwdIBM`). | `ibm_reset_equiv_mod_stabilizers` proved for **arbitrary `R : Nat`**, both sectors, any valid schedule, and any fault history (`rec_IBM = rec_Lean`, identical logical parities, residual data XOR `∈ InRowSpan`). Composed into `bb72_all_rounds_ibm_reset_silent_is_stabilizer`. | **PASS** |
| **Astra Fix #4 & Phase-2 Audit Gate Fix** | Certify `d ≥ 3` lower bound on `comparisonD3Schedule` (both sectors), corrupt live X-sector separator `(0,67,87,96,107)`, evaluate `.stim` bytes directly inside Lean, and audit EVERY module-owned theorem + headline proposition types. | Exact `d = 3` (`CompD3_X`/`Z.distance_ge_3` + wt-3 witnesses) proved; `neg_control_corrupted_real_separator_X` proved `= false`; `scripts/audit_axioms.lean` evaluates `PinnedStim` constants byte-for-byte against `manifests/*.stim`, audits all **2,045** module-owned theorem entries across all **16** project modules (`0` custom axioms), and type-checks all **75** headline theorems strictly `⊆ [propext, Classical.choice, Quot.sound]`. | **PASS** |
| **M2a: Multi-Round Scaling (`R ∈ {3, 6, 12}`)** | Reuse `SearchCore.lean` to certify exact `d_circ = 6` at `R = 3, 6, 12` in both sectors (DSL). | `CertR3` (`121.4s`, `4.21 GiB`, `4.25 MiB`), `SectorXCert`/`SectorZCert` (`134.7s`/`132.9s`, `5.61`/`5.62 GiB`), `CertR12` (`724.5s`, `8.53 GiB`, `14.45 MiB`) all prove exact `d_circ = 6` (lower bound + weight-6 witnesses) in both sectors. `CertR3`–`ScheduleSuite` regenerate byte-for-byte from `scripts/gen_phase2_certs.py`. | **PASS** |
| **M2b: All-Rounds Persistence (`∀ R : Nat`)** | Prove universal multi-round persistence theorem inside Lean 4 (DSL, same standard schedule each round, 2 clean closing cycles). | `AllRoundsPersistence.lean` (`56.1s`, `3.73 GiB`, `8.64 MiB`) proves `∀ R : Nat`, `d_circ(BB72, R) ≥ 6` (vacuous at `R=0`) and sector-wise stabilizer membership (`InRowSpan`) in both sectors under both `execFwd` and `execFwdIBM`. | **PASS** |
| **M2c: 5-Schedule Compiler/Auditor Suite** | Certify exact lower + upper bounds on ≥ 4 valid BB72 schedules (DSL). | 5 valid depth-7 schedules certified in both sectors: `ibmStandardSchedule` (`d = 6`), `altGoodD6Schedule` (`d = 6`), `hookD5Schedule` (`d = 5`), `hookD4Schedule` (`d = 4`), `comparisonD3Schedule` (`d = 3`). | **PASS** |
| **M3: Larger IBM BB Structural Probe & Witnesses** | Probe `BB90`, `BB108`, `Gross` (`[[144,12,12]]`); replay physical upper witnesses; enumerate torus orbits & low-weight collisions; record honest analytical scaling boundary. | Replayed silent Z-memory physical witnesses of weight `8`, `8`, `10` (matching IBM Table 1, strictly below static `10`, `10`, `12`) at both `R=6` and canonical `R=d_stat`; explicit $\mathbb{Z}_\ell \times \mathbb{Z}_m$ torus action confirms 5 full orbits (`36, 45, 54, 72`) and `0` complete weight-$\le 4$ coarse conflicts across all 14 sampled cases; analytical half-table $\binom{K}{h}$ at $d_{\mathrm{ub}}$ grows $116\times$ (`BB90`), $201\times$ (`BB108`), and $42{,}721\times$ (`Gross`). | **PASS (Stop Rule Enforced)** |
| **M4: Clean Artifact, Paper, Notices & `leanchecker`** | Fresh clean rebuild, fail-closed CI audit, `leanchecker`, MIT `LICENSE` + `THIRD_PARTY_NOTICES.md` (Apache-2.0 IBM + MIT `tropidist`), CI workflow, `paper/main.pdf`, clean local git commit (no public push). | Fresh `rm -rf .lake/build && lake build` + `scripts/ci_audit.sh` pass all 4 gates on the committed revision (`2,045` module-owned theorem entries, `0` custom axioms, `75/75` headline theorems, `leanchecker` exit `0`). | **PASS** |

---

## 2. Measured Performance & Resource Budgets (Untrusted Generator vs. Trusted Kernel)

### 2.1 Untrusted Baselines & Certificate Generators (`$0` CPU, Python 3.13 + Stim 1.16.0)
All timings come directly from `manifests/larger_bb_scaling_probe_single_sector.json`, `manifests/r6_cert_stats.json`, and `manifests/phase2_cert_stats.json` with consistent scope labels:

| Scope / Task | Measured Wall Time | Output / Notes |
|---|---:|---|
| Python exact search+separator stage (`probe_bb_single_sector.py`, identical pipeline) | **0.10s / 0.09s** (`R=3`), **0.34s / 0.31s** (`R=6`), **1.45s / 1.32s** (`R=12`) | X / Z sector search+orbit+separator stage only |
| Whole-file R=6 Lean emission (`scripts/gen_sector_cert.py`, both sectors) | **0.74 s** | Byte-identical `SectorXCert.lean` (1 sep) + `SectorZCert.lean` (9 seps) |
| Whole-file Phase-2 Lean emission (`scripts/gen_phase2_certs.py`, 4 modules) | **11.57 s** total | `CertR3`: 0.34s; `CertR12`: 5.53s; `AltD6Cert`: 1.24s; `ScheduleSuite`: 3.84s |
| Stim 1.16.0 heuristic UB (`search_for_undetectable_logical_errors`, X / Z) | **0.19s / 0.19s** (`R=3`), **0.46s / 0.53s** (`R=6`), **1.19s / 1.09s** (`R=12`) | Unverified upper bound (`6`) only |

### 2.2 Trusted Lean 4.36.0 Per-Module Kernel Verification (Sequential Single-Module Measurements)
Generated directly from `manifests/phase2_cold_build_timings.json` (each module timed sequentially with prerequisites built; exact UTF-8 source bytes and `.olean` bytes verified from disk):

| Module | Wall Time | User CPU | Peak RSS | Source Size (UTF-8) | `.olean` Size |
|---|---:|---:|---:|---:|---:|
| `BB72CircuitDistance.BitOps` | 1.61 s | 0.88 s | 0.66 GiB | 18.6 KiB | 0.58 MiB |
| `BB72CircuitDistance.BB72Code` | 5.83 s | 10.82 s | 1.09 GiB | 23.1 KiB | 3.26 MiB |
| `BB72CircuitDistance.Circuit` | 4.20 s | 4.43 s | 0.67 GiB | 50.9 KiB | 4.03 MiB |
| `BB72CircuitDistance.SearchCore` | 2.62 s | 4.29 s | 0.67 GiB | 87.9 KiB | 4.82 MiB |
| `BB72CircuitDistance.PinnedStim` | 1.57 s | 0.71 s | 0.67 GiB | 203.6 KiB | 2.08 MiB |
| `BB72CircuitDistance.StimParser` | 235.46 s | 220.46 s | 10.06 GiB | 62.4 KiB | 3.33 MiB |
| `BB72CircuitDistance.ScheduleValidity` | 172.76 s | 168.83 s | 5.54 GiB | 75.8 KiB | 3.15 MiB |
| `BB72CircuitDistance.SectorXCert` (`R=6`, X) | **134.71 s** | 137.39 s | **5.61 GiB** | 714.4 KiB | 89.46 MiB |
| `BB72CircuitDistance.SectorZCert` (`R=6`, Z) | **132.91 s** | 135.35 s | **5.62 GiB** | 716.6 KiB | 89.66 MiB |
| `BB72CircuitDistance.CertR3` (`R=3`, X+Z) | **121.37 s** | 115.44 s | **4.21 GiB** | 98.6 KiB | 4.25 MiB |
| `BB72CircuitDistance.CertR12` (`R=12`, X+Z) | **724.48 s** | 710.17 s | **8.53 GiB** | 946.6 KiB | 14.45 MiB |
| `BB72CircuitDistance.AltD6Cert` (X+Z) | 275.73 s | 283.22 s | 6.92 GiB | 1,398.4 KiB | 148.92 MiB |
| `BB72CircuitDistance.ScheduleSuite` (`d=5,4,3`, X+Z) | 293.84 s | 303.78 s | 7.07 GiB | 2,077.0 KiB | 162.88 MiB |
| `BB72CircuitDistance.AllRoundsPersistence` (`∀ R`, X+Z) | **56.05 s** | 59.01 s | **3.73 GiB** | 146.7 KiB | 8.64 MiB |
| `BB72CircuitDistance.MainTheorems` | 113.24 s | 107.65 s | 3.13 GiB | 30.5 KiB | 0.63 MiB |
| `BB72CircuitDistance` (root) | 1.53 s | 0.51 s | 0.67 GiB | 0.6 KiB | 2.8 KiB |
| **Summed Sequential Single-Module Totals (16 modules)** | **2,277.91 s (37m 58s)** | **2,262.94 s** | **10.06 GiB max** | **6.50 MiB** (`6,811,323 B`) | **540.14 MiB** (`566,378,080 B`) |

*(A fresh parallel `rm -rf .lake/build && lake build` on the final revision completed in **18m 41s** (`1,121.42 s` real, `2,525.54 s` user CPU, `10.03 GiB` max RSS), immediately followed by `bash scripts/ci_audit.sh` passing all 4 gates including standalone `leanchecker` exit `0`.)*

---

## 3. Accurate Side-by-Side Comparison with Existing QEC Verification Work

| System / Paper | Target Scope & Scale | Fault / Noise Model | Verification Outcome | Trusted Computing Base (TCB) | Exact Distinction of This Work |
|---|---|---|---|---|---|
| **This Work (`BB72CircuitDistance`, Lean 4.36.0)** | BB72 specialization of IBM `fa77e33` (`R ∈ {3, 6, 12}` + `∀ R : Nat` DSL), 5 valid depth-7 BB72 schedules (`d ∈ {6,6,5,4,3}`), fixed `R=6` `.stim` text | Unit-cost joint 15-Pauli two-qubit CNOT faults, 3-Pauli idle faults, prep/meas basis flips; both sectors; both reset conventions | Exact detector/observable circuit distance + sector-wise stabilizer membership (`InRowSpan`) + verified `.stim` parser bridge | Lean 4.36.0 kernel + standalone `leanchecker` replay (`[propext, Classical.choice, Quot.sound]` only, 0 `sorry`, 0 `native_decide`) | Lean-kernel-checked exact detector/observable circuit distance, sector-wise stabilizer membership, and all-rounds lower-bound persistence for IBM's multi-round BB72 specialization under unit-cost joint two-qubit Pauli faults, parsed directly from pinned `.stim` files. |
| **PC-QEC** (Ye & Palsberg, `arXiv:2611.12985v2`) | Parametric rotated/unrotated surface & toric programs + finite BB `[[18,4,4]]` and HGP `[[72,8,4]]`, `[[98,18,4]]` benchmarks | Proof-carrying fault-tolerant circuit verification (single-wire fault charging; hooks still propagate) | Parametric surface/toric exactness + finite BB/HGP circuit benchmarks | Lean 4 metatheory + **trusted OCaml certificate checker** | Targets IBM's multi-round BB72 detector contract under **unit-cost joint 15-Pauli CNOT charging**, checked purely inside Lean 4's kernel without an external OCaml checker. |
| **Lean-QEC** (Ehatamm et al., `arXiv:2605.16523`) | Static CSS codes through `BB90` (`[[90,8,10]]`); 144-qubit result outside kernel | Static code-capacity error model | Verified SAT/LRAT static code distance in Lean 4 | Lean 4 kernel + Lean compiler (`native_decide` on concrete orthogonality checks) | Moves from static code-capacity distance to **noisy multi-round syndrome-extraction circuit distance**, separating 5 valid schedules on the same static `[[72,12,6]]` code across `d_circ ∈ {3,4,5,6}`, with zero `native_decide`. |
| **QECLean** (Jain, Raveendran & Albarghouthi, `arXiv:2611.21236`) | Compositional code combinators, parametric families, and exact static **distance 24** on a 360-qubit IBM code | Static stabilizer & code-capacity specification | Compositional static code proofs in Lean 4 | Lean 4 kernel | Targets **noisy multi-round syndrome-extraction circuits** and hook-error schedule auditing rather than static code-capacity proofs. |
| **QECert** (He et al., `arXiv:2611.05047`) | Foundational & asymptotic QEC theory + concrete constructions under explicit hypotheses | Abstract/asymptotic QEC channel & code theory | Formal QEC foundations, asymptotics, and constructions | Lean 4 kernel | Complements foundational theory with concrete noisy extraction circuits, chronological detector semantics, and physical fault locations on BB72. |
| **DEMVal** (Luo & Suzuki, `arXiv:2611.20501`) | Differential testing of QEC compiler stages | Reconstructed vs. emitted **symptom classes** and rates (structural probability floor + numerical tolerance) | Differential compiler-stage DEM/rate testing | External testing / validation tooling | Proves exact detector/observable circuit distance directly inside Lean 4's kernel from pinned `.stim` text without external DEM compilers. |
| **`tropidist`** (Cheng, Guo & Pan, `arXiv:2611.08247v1`) | Exact distance at scale + sweep of **8,496 uniform depth-7 one-ancilla schedules per code** across 4 weight-6 BB codes (BB72 `R=6` distribution: **48 / 24 / 1,008 / 7,416** at `d = 3 / 4 / 5 / 6`) + torus lifting | Circuit-level DEM / Pauli fault model | Constructive witnesses & computational certificates in Python and C+OpenMP | Unverified Python / C+OpenMP / Stim stack | Prior work established the schedule dependence and numerical distances; our contribution is **Lean-kernel-checked exact certification**, verified `.stim` bridge, and all-rounds persistence. |

---

## 4. Larger IBM BB Code Structural Probe & Replayed Witnesses (`manifests/larger_bb_scaling_probe_single_sector.json`)

| Code | Static `[[n,k,d_stat]]` | Replayed `d_circ ≤` | Sigs (`R=6`, Z-mem) | Coarse `K` | Torus Orbits (Enumerated) | `w ≤ 4` Coarse Conflicts | Analytical `C(K, h)` at `d_ub` | Replayed Z-mem Witness (0-based Stim inst → qubits; `obs` flip) |
|---|---|---|---|---:|---|---:|---:|---|
| `BB72` | `[[72,12,6]]` | **6** | 2,268 | 180 | `5 × 36` | 0 | `16,110` (`h=2`) | `470 → 0,3,6,12,27,30` (`0xc05`) |
| `BB90` | `[[90,8,10]]` | **8** | 2,835 | 225 | `5 × 45` | 0 | `1,873,200` (`h=3`, `116×`) | `200 → 157,172`; `202 → 13,28`; `207 → 54,59,74,84` (`0x59`) |
| `BB108` | `[[108,8,10]]` | **8** | 3,402 | 270 | `5 × 54` | 0 | `3,244,140` (`h=3`, `201×`) | `218 → 168,171,174,177`; `225 → 79,82,98,101` (`0x6e`) |
| `Gross` | `[[144,12,12]]` | **10** | 4,536 | 360 | `5 × 72` | 0 | `688,235,310` (`h=4`, `42,721×`) | `254 → 275,276`; `256 → 14`; `261 → 80,90,95,112,136,137,138` (`0x3c0`) |

*(All witnesses verified silently with `0` detectors fired at both `R = 6` and canonical `R = d_stat` via `X_ERROR(1.0)` on `build_ibm_single_sector_stim`; upper bounds match Bravyi et al., Nature 2024, Table 1. Analytical half-table counts characterize one proof strategy and are not measured Lean runtimes/RSS.)*

---

## 5. Fail-Closed Complete Verification Gates (`scripts/ci_audit.sh`)

Running `bash scripts/ci_audit.sh` executes four unconditional, fail-closed checks:
1. **Recursive comment/string-stripped source hygiene scan** across all 16 Lean files: **0** `sorry`, **0** `admit`, **0** `native_decide`, **0** `Lean.ofReduceBool`/`Lean.trustCompiler`, **0** custom `axiom` declarations.
2. **Unconditional manifest SHA-256 & byte-length check** (immune to `PYTHONOPTIMIZE=1`) on `manifests/bb72_fa77e33_r6_z.stim` (`65,568 B`), `manifests/bb72_fa77e33_r6_x.stim` (`65,536 B`), and `manifests/bb72_comparison_d3_r6_z.stim` (`65,568 B`).
3. **Lean-native evaluated byte check + complete 16-module axiom & headline type audit (`scripts/audit_axioms.lean`)**:
   - Evaluates `pinnedStimR6ZLines`, `pinnedStimR6XLines`, `pinnedStimCompD3ZLines` inside Lean and verifies exact UTF-8 byte identity with `manifests/*.stim`.
   - Audits **all 2,045 module-owned theorem entries** across all **16** project modules (`0` project axioms, all strictly `⊆ [propext, Classical.choice, Quot.sound]`).
   - Type-checks exact expected proposition types and theorem declaration kind for all **75** headline theorems.
4. **Standalone Lean 4.36.0 kernel replay**: `lake env leanchecker BB72CircuitDistance` exits `0`.
