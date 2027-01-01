# Complete Resolution of Lee-Ball Complete Coverings in $\mathbb{Z}^4$ and $\mathbb{Z}^5$

[![Verify Lean 4 & DRAT](https://github.com/VyMath/lee-ball-complete-covering-4d-5d/actions/workflows/verify.yml/badge.svg)](https://github.com/VyMath/lee-ball-complete-covering-4d-5d/actions/workflows/verify.yml)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

> **Main Theorem:** No complete covering of the Lee ball $B^n(r)$ by its translates (Definition 1.1 of Jing Zhang & Yue Zhou, [`arXiv:2610.34805v1`](https://arxiv.org/abs/2610.34805), Oct 26, 2026) exists for **any radius $r \ge 2$** in **$\mathbb{Z}^4$ or $\mathbb{Z}^5$**.

This archive settles all four remaining open pairs **$(4, 2)$, $(4, 3)$, $(5, 2)$, and $(5, 3)$**, which — combined with Špacapan's theorem ($r \ge n$, Corollary 2.6 of `arXiv:2610.34805v1`) and Zhang–Zhou Lemma 4.2 + eq. (28) for $(5, 4)$ ($6 L_3 = 1020 > 1002 = L_5$) — completes the classification of complete coverings in dimensions $4$ and $5$ across every radius $r \ge 1$.

By Proposition 2.4(ii) of `arXiv:2610.34805v1`, it follows immediately that for $n \in \{4, 5\}$ and every $r \ge 2$:
1. No radius-$r$ ball in the Cartesian product of cycles $C_{\ell_1} \times \cdots \times C_{\ell_n}$ with $\ell_i \ge 4r + 3$ admits an optimal local structure; and
2. No perfect $r$-error-correcting Lee code (translational tiling of $\mathbb{Z}^n$ by $B^n(r)$) exists in $\mathbb{Z}^4$ or $\mathbb{Z}^5$, established by a **purely first-shell local proof**.

---

## Summary of Complete Resolution ($n \in \{4, 5\}$) and Controls

| $(n, r)$ | $|S^n(r+1)|$ | $|S^n(2r+1)|$ | Status in `arXiv:2610.34805v1` | Resolution | Independent Verification |
|---:|---:|---:|---|---|---|
| $(3, 2)$ | 38 | 102 | Exists (Theorem 3.2, 10 centers) | **SAT** (control) | Verified verbatim from Def. 1.1 + non-extendability at $(-2,-1,-1)$ + raw CP-SAT |
| $(4, 1)$ | 32 | 88 | Exists (Golomb–Welch $r = 1$) | **SAT** (control) | **Pure-`Init` Lean 4.37.1** (`exists_complete_covering_4_1`, 14 centers) + 6-kernel Comparator + raw CP-SAT |
| **$(4, 2)$** | **88** | **360** | **OPEN** | **UNSAT (Nonexistent)** | **Pure-`Init` Lean 4.37.1** (`no_complete_covering_4_2`, 568 nodes) + **6-kernel Comparator** + **Symmetry-free `drat-trim` `s VERIFIED` (0 RAT)** + raw CP-SAT |
| **$(4, 3)$** | **192** | **952** | **OPEN** | **UNSAT (Nonexistent)** | **Pure-`Init` Lean 4.37.1** (`no_complete_covering_4_3`, 66 nodes) + **6-kernel Comparator** + **Symmetry-free `drat-trim` `s VERIFIED` (0 RAT)** + raw CP-SAT |
| $(4, r \ge 4)$ | — | — | Nonexistent (Špacapan Cor. 2.6) | Nonexistent | Cited externally (Špacapan 2007) |
| **$(5, 2)$** | **170** | **1,002** | **OPEN** | **UNSAT (Nonexistent)** | **Symmetry-free `drat-trim` `s VERIFIED` (0 RAT, 243,036 core lemmas)** + raw CP-SAT |
| **$(5, 3)$** | **450** | **3,530** | **OPEN** | **UNSAT (Nonexistent)** | **Symmetry-free `drat-trim` `s VERIFIED` (0 RAT, 47,609 core lemmas)** |
| $(5, 4)$ | 1,002 | 9,290 | Excluded (Lemma 4.2 + eq. (28)) | Nonexistent | $6 L_3 = 6 \cdot 170 = 1020 > 1002 = L_5$ (checked in `scripts/verify_all.py`) |
| $(5, r \ge 5)$ | — | — | Nonexistent (Špacapan Cor. 2.6) | Nonexistent | Cited externally (Špacapan 2007) |

---

## Triple-Redundant Zero-Trust Verification

1. **Pure-`Init` Lean 4.37.1 Formal Proofs + 6-Kernel Palomar Comparator (`lean/` → `logs/lean_verify.log`):**
   - Verbatim encoding of Definition 1.1 (`IsCompleteCovering4 r Ω` for arbitrary predicates `Ω : Vec4 → Prop`, zero finiteness or symmetry assumptions) in zero-dependency `Init` (zero Mathlib, `0 sorry` in proof modules, `0 admit`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only).
   - Proves all three theorems in `Solution.lean` with exact type parity against `Challenge.lean`:
     - `LeeCompleteCovering4.exists_complete_covering_4_1` (non-vacuity control via the 14-center Golomb–Welch mod-9 lattice)
     - `LeeCompleteCovering4.no_complete_covering_4_2` (4 $B_4$-canonical roots, 568 refutation nodes, 8,633 conflict-witness prunes)
     - `LeeCompleteCovering4.no_complete_covering_4_3` (3 $B_4$-canonical roots, 66 refutation nodes, 1,959 conflict-witness prunes)
   - Accepted (`"judgement": "accepted"`) by sandboxed `lake comparator --config comparator.json --paranoid --json` across **all 6 independent Lean kernels**: `Lean default`, `Lean paranoid`, `nanoda`, `lean4lean` (2,090 decls), `con-ron` (2,093 decls), and `con-leche` (2,093 decls).
2. **100% Symmetry-Free DIMACS CNFs & `drat-trim` `s VERIFIED` Certificates (`sat/`, `certificates/` → `logs/drat_trim_verify.log`):**
   - Zero symmetry-breaking clauses, zero auxiliary variables; every positive clause encodes exact coverers of $x \in S^n(r+1)$ under raw $d_{\mathrm{L}}(x, z) \le r$, and every negative binary clause $(-u, -w)$ is backed by an explicit witness point $w \in S^n(r+1)$ covered by both $z_u$ and $z_w$.
   - All four compressed certificates (`certificates/n{4,5}_r{2,3}_nosym.drat.zst`, `15.6 MiB` total) decompress to exact certified SHA-256 digests and verify `s VERIFIED` with **`0 RAT lemmas in core`** (100% pure RUP resolution steps) under `drat-trim`.
3. **Independent Zero-Dependency Python 3 & Raw OR-Tools CP-SAT Cross-Checks (`scripts/verify_all.py` → `logs/independent_verify.log`, `logs/cpsat_crosscheck.log`):**
   - Independently audits positive controls `(3, 2)` and `(4, 1)` directly against Definition 1.1, verifies every clause of all four CNFs byte-for-byte, and cross-checks `(3, 2)`, `(4, 1)`, `(4, 2)`, `(4, 3)`, and `(5, 2)` with raw zero-symmetry-breaking OR-Tools CP-SAT.

---

## Quick Verification

```bash
# 1. Verify cryptographic hashes of all repository artifacts
sha256sum -c SHA256SUMS

# 2. Regenerate all symmetry-free CNFs byte-for-byte and audit every clause + positive controls
python3 sat/build_cnf.py --out-dir /tmp/regen_cnfs
for f in n3_r2_nosym_ctrl.cnf n4_r1_nosym_ctrl.cnf n4_r2_nosym.cnf n4_r3_nosym.cnf n5_r2_nosym.cnf n5_r3_nosym.cnf; do
  cmp -s "sat/$f" "/tmp/regen_cnfs/$f"
done
python3 scripts/verify_all.py

# 3. Replay drat-trim on all 4 compressed DRAT certificates (pure RUP, 0 RAT lemmas)
git clone --depth 1 https://github.com/marijnheule/drat-trim.git /tmp/drat-trim-src
gcc /tmp/drat-trim-src/drat-trim.c -std=gnu99 -O2 -o /tmp/drat-trim-src/drat-trim
python3 scripts/verify_all.py --drat-trim /tmp/drat-trim-src/drat-trim

# 4. Build and audit the pure-Init Lean 4.37.1 formal proofs (and 6-kernel Comparator if installed)
cd lean
lake build
lake env lean Proof.lean
lake env leanchecker Solution
lake comparator --config comparator.json --paranoid --json
```

---

## Repository Structure

| Path | Description |
|---|---|
| `lean/` | Palomar-ready pure-`Init` Lean 4.37.1 project (`Challenge.lean`, `Core.lean`, `Sanity_4_1.lean`, `Proof_4_2.lean`, `Proof_4_3.lean`, `Solution.lean`, `Proof.lean`, `lakefile.toml`, `lean-toolchain`, `comparator.json`, `formalization.yaml`) |
| `sat/` | Deterministic symmetry-free CNF builder (`build_cnf.py`), the 4 audited UNSAT CNFs (`n{4,5}_r{2,3}_nosym.cnf`), and 2 SAT positive-control CNFs (`n3_r2_nosym_ctrl.cnf`, `n4_r1_nosym_ctrl.cnf`) |
| `certificates/` | `zstd -19` compressed pure-RUP DRAT UNSAT proofs for `(4, 2)`, `(4, 3)`, `(5, 2)`, and `(5, 3)` (`15.6 MiB` total) |
| `scripts/verify_all.py` | Zero-dependency independent Python 3 auditor (with optional `--drat-trim` and `--cpsat` stages) |
| `logs/` | Clean-room verification logs: `lean_verify.log`, `drat_trim_verify.log`, `independent_verify.log`, `cpsat_crosscheck.log` |
| `RESULTS.md` | Full mathematical statements, definitions, canonical root reductions, and exact certificate tables |
| `VERIFICATION.md` | Trust-base analysis, axiom audit, 6-kernel Comparator summary, and clause-by-clause CNF/DRAT audit |
| `REPRODUCIBILITY.md` | Step-by-step clean-room reproduction instructions and toolchain requirements |
| `PRIOR_ART.md` | 12-platform prior-art audit (2027-01-01 / 2027-01-02 UTC) and relationship to global Golomb–Welch literature |
| `AUTHORS.md`, `CITATION.cff`, `CHANGELOG.md`, `LICENSE` | Authorship, transparent AI-assistance disclosure, citation metadata, and MIT license |
| `SHA256SUMS` | Cryptographic SHA-256 manifest of all tracked artifacts |

---

## Scope Limits & Authorship Disclosure

- **Formal verification scope:** Lean 4.37.1 formally certifies `(4, 1)`, `(4, 2)`, and `(4, 3)` directly from verbatim Definition 1.1. The 5-dimensional pairs `(5, 2)` and `(5, 3)` are certified via independently audited 100% symmetry-free CNFs and `drat-trim` `s VERIFIED` pure-RUP proofs (`0 RAT lemmas`); `(5, 4)` follows analytically from Zhang–Zhou Lemma 4.2 + eq. (28) ($6 \cdot 170 = 1020 > 1002$); and $r \ge n$ is cited from Špacapan (2007) / Zhang–Zhou Corollary 2.6.
- **Open dimensions:** Dimension $n \ge 6$ in the sub-quadratic regime (starting at $(6, 2), (6, 3), (6, 4)$) remains open.
- **AI disclosure:** Mathematical search, refutation-tree construction, SAT/DRAT certification, Lean 4 formalization, scripting, and auditing were primarily performed autonomously by AI agents under human project organization and maintenance by Haotian Wang (`VyMath`); no external human mathematician peer review has been conducted. See [`AUTHORS.md`](AUTHORS.md) and [`lean/formalization.yaml`](lean/formalization.yaml).
