# Third-Party Notices & Upstream Licenses

All original Lean 4 code, certificate generators, audit scripts, and documentation in this
repository are Copyright (c) 2026 Dale Richards-Smith, RS9 Systems (`rs9.com.au`), and are
licensed under the MIT License (see `LICENSE`).

The `refs/` directory contains unmodified reference files vendored solely for external
provenance comparison and baseline benchmarking (outside the Lean 4 Trusted Computing Base).
Those files remain under their respective upstream licenses:

---

## 1. `refs/ibm_decoder_setup_fa77e33.py`

- **Upstream Repository:** `https://github.com/sbravyi/BivariateBicycleCodes`
- **Pinned Commit:** `fa77e3333d3ec44c79d8f914dd24c040d1da471b` (`decoder_setup.py`)
- **Paper:** S. Bravyi, A. W. Cross, J. M. Gambetta, D. Maslov, P. Rall, and T. J. Yoder,
  "High-threshold and low-overhead fault-tolerant quantum memory," *Nature* 627, 778–782 (2024),
  `arXiv:2308.07915`.
- **License:** Apache License, Version 2.0 (see `refs/LICENSE_IBM_APACHE2.txt` and
  `https://www.apache.org/licenses/LICENSE-2.0`).

---

## 2. `refs/tropidist_bb6_depth7.py`, `refs/tropidist_bravyi_repo_check.py`, `refs/tropidist_bravyi_repo_circuit.py`, `refs/tropidist_stabcode.py`

- **Upstream Repository:** `https://github.com/Fanerst/tropidist`
- **Paper:** B. Cheng, N. Guo, and F. Pan, "Certifying quantum code and circuit distances at scale,"
  `arXiv:2611.08247v1` (2026).
- **License:** MIT License (Copyright Feng Pan; see `refs/LICENSE_TROPIDIST_MIT.txt`).
