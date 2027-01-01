# Changelog

All notable changes to this verified release archive are documented in this file.

## [1.0.0] — 2027-01-01

### Added
- **Pure-`Init` Lean 4.37.1 Palomar-Ready Formalization (`lean/`):**
  - Verbatim Definition 1.1 of Zhang & Zhou (`arXiv:2610.34805v1`) on arbitrary predicates `Ω : Vec4 → Prop` (`lean/Challenge.lean`, `lean/Core.lean`).
  - Positive non-vacuity control `LeeCompleteCovering4.exists_complete_covering_4_1` via the 14-center Golomb–Welch mod-9 lattice witness (`lean/Sanity_4_1.lean`).
  - Machine-checked nonexistence proofs `LeeCompleteCovering4.no_complete_covering_4_2` (568 refutation nodes across 4 $B_4$-canonical roots, `lean/Proof_4_2.lean`) and `LeeCompleteCovering4.no_complete_covering_4_3` (66 refutation nodes across 3 $B_4$-canonical roots, `lean/Proof_4_3.lean`).
  - Clean-room Lake project (`lean/lakefile.toml`, `lean/lean-toolchain`, `lean/Solution.lean`, `lean/Proof.lean`), Palomar specification (`lean/comparator.json`, `lean/formalization.yaml`), and multi-kernel verification log (`logs/lean_verify.log`).
- **100% Symmetry-Free DIMACS CNFs and `drat-trim` `s VERIFIED` Certificates (`sat/`, `certificates/`):**
  - Deterministic symmetry-free CNF generator (`sat/build_cnf.py`) matching all four certified CNFs `(4, 2)`, `(4, 3)`, `(5, 2)`, `(5, 3)` byte-for-byte plus positive controls `(3, 2)` and `(4, 1)`.
  - `zstd -19` compressed pure-RUP DRAT certificates (`0 RAT lemmas in core`) for all four open pairs (`certificates/n4_r2_nosym.drat.zst`, `certificates/n4_r3_nosym.drat.zst`, `certificates/n5_r2_nosym.drat.zst`, `certificates/n5_r3_nosym.drat.zst`) with clean-room `drat-trim` replay log (`logs/drat_trim_verify.log`).
- **Independent Verification & Audit Infrastructure:**
  - Zero-dependency Python 3 verifier (`scripts/verify_all.py`) auditing positive witnesses, analytical shell counts and Lemma 4.2 exclusion of `(5, 4)`, clause-by-clause CNF soundness directly from $d_{\mathrm{L}}(x, z) \le r$, Lean source integrity, and optional `drat-trim` / OR-Tools CP-SAT cross-checks (`logs/independent_verify.log`).
  - 12-platform prior-art audit (`PRIOR_ART.md`), GitHub Actions CI (`.github/workflows/verify.yml`, `.github/workflows/palomar-preflight.yml`), cryptographic manifest (`SHA256SUMS`), and full mathematical/reproducibility documentation (`README.md`, `RESULTS.md`, `VERIFICATION.md`, `REPRODUCIBILITY.md`, `AUTHORS.md`, `CITATION.cff`).
