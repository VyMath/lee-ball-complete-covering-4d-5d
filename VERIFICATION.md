# Verification & Zero-Trust Audit Report

This archive enforces a **zero-trust, triple-redundant verification standard** separating theorem statements from proof synthesis and validating every mathematical claim through independent checkers.

---

## 1. Pure-`Init` Lean 4.37.1 & 6-Kernel Palomar Comparator Audit (`logs/lean_verify.log`)

### Toolchain & Build
- **Toolchain:** `leanprover/lean4:v4.37.1` (`Lean 4.37.1`, `Lake 5.0.0-src+6be762c`), pure `Init` only (zero Mathlib, zero third-party packages).
- **Clean-room `lake build`:** `25 jobs`, `wall_seconds = 55.38`, `exit_code = 0`.
  - `Challenge.lean` compiles with the 3 expected `sorry` stubs for the specification theorems (`exists_complete_covering_4_1`, `no_complete_covering_4_2`, `no_complete_covering_4_3`).
  - `Core.lean` (`11s`), `Sanity_4_1.lean` (`3.6s`), `Proof_4_3.lean` (`11s`), `Proof_4_2.lean` (`43s`), and `Solution.lean` (`314ms`) compile with **zero warnings** and **zero errors**.
- **Import & dependency audit (`lean --deps-json`):** `Challenge` and `Core` import only `Init`; `Sanity_4_1`, `Proof_4_2`, and `Proof_4_3` import only `Init` and `Core`; `Solution` re-exports `Core`, `Sanity_4_1`, `Proof_4_2`, `Proof_4_3`.
- **Forbidden-token scan:** `0` occurrences of `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `extern`, `partial`, `ofReduceBool`, or `trustCompiler` outside comments across `Core.lean`, `Sanity_4_1.lean`, `Proof_4_2.lean`, `Proof_4_3.lean`, `Solution.lean`, and `Proof.lean`.

### Exact Signatures & Axiom Audit (`lake env lean Proof.lean`)
```text
LeeCompleteCovering4.exists_complete_covering_4_1 : ∃ Ω, LeeCompleteCovering4.IsCompleteCovering4 1 Ω
LeeCompleteCovering4.no_complete_covering_4_2 : ¬∃ Ω, LeeCompleteCovering4.IsCompleteCovering4 2 Ω
LeeCompleteCovering4.no_complete_covering_4_3 : ¬∃ Ω, LeeCompleteCovering4.IsCompleteCovering4 3 Ω
'LeeCompleteCovering4.exists_complete_covering_4_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'LeeCompleteCovering4.no_complete_covering_4_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'LeeCompleteCovering4.no_complete_covering_4_3' depends on axioms: [propext, Classical.choice, Quot.sound]
```
Notice that **`Lean.ofReduceBool` / `Lean.trustCompiler` does NOT appear** — every decision proof (`by decide`) is reduced directly inside the kernel!

### Independent Multi-Kernel Replay (`leanchecker` & `lake comparator --paranoid`)
- `lake env leanchecker Solution`: `exit_code = 0`.
- `lake comparator --config comparator.json --paranoid --json` (`sandboxed: true`, `108.10s`, `exit_code = 0`):
  - **Overall judgement:** `"accepted"`
  - `compare_statements`: `"success"` (exact definitional and type parity between `Challenge` and `Solution` on all three theorems)
  - `check_axioms`: `"success"` (strict subset of `[propext, Quot.sound, Classical.choice]`)
  - **All 6 independent type-checking kernels succeeded:**

| Kernel | Implementation | Result | Notes |
|---|---|---|---|
| `Lean default` | Official Lean 4.37.1 C++ kernel | `success` | Default mode |
| `Lean paranoid` | Official Lean 4.37.1 paranoid kernel (`leanchecker-paranoid`) | `success` | Strict paranoid checking |
| `nanoda` | Independent Rust kernel (`nanoda_bin`) | `success` | Clean acceptance |
| `lean4lean` | Formally verified Lean-in-Lean kernel | `success` | `checked 2090 declarations` |
| `con-ron` | Independent Rust kernel (`--verified`) | `success` | `accepted 2093 declarations (--verified)` |
| `con-leche` | Independent parallel kernel (`--verified`) | `success` | `accepted 2093 declarations (--verified)` (`3.954s` wall) |

### Verbatim Definition Fidelity Audit (`Challenge.lean` & `Core.lean` vs `arXiv:2610.34805v1`)
Every symbol in `IsCompleteCovering4` matches Definition 1.1 of Zhang & Zhou (`arXiv:2610.34805v1`, Section I) verbatim:
- Lattice space: `Vec4 := Int × Int × Int × Int` $\leftrightarrow \mathbb{Z}^4$
- Subset predicate: arbitrary `Ω : Vec4 → Prop` (no finiteness, decidability, or symmetry restriction)
- Lee weight & distance: `wtL4`, `leeDist4` $\leftrightarrow \operatorname{wt}_{\mathrm{L}}$, $d_{\mathrm{L}}$
- Signed unit set: `isSignedUnit4` $\leftrightarrow \mathcal{E}_4 = \{\pm e_1, \pm e_2, \pm e_3, \pm e_4\}$
- Condition (i): `∀ z, Ω z → wtL4 z = 2 * r + 1`
- Condition (ii): `∀ y u, wtL4 y = r → isSignedUnit4 u → wtL4 (add4 y u) > r → ∃ z, Ω z ∧ leeDist4 (add4 y u) z ≤ r ∧ ∀ z', Ω z' → leeDist4 (add4 y u) z' ≤ r → z' = z`
- Non-vacuity: `exists_complete_covering_4_1` proves `∃ Ω, IsCompleteCovering4 1 Ω` on this **exact** predicate.

---

## 2. Symmetry-Free CNF Soundness & `drat-trim` Audit (`logs/drat_trim_verify.log`, `logs/independent_verify.log`)

### CNF Encoding Audit (`scripts/verify_all.py`, Stage 3)
The zero-dependency script `scripts/verify_all.py` uses an independent iterative shell generator and checks every single clause of all four CNFs (`sat/n4_r2_nosym.cnf`, `sat/n4_r3_nosym.cnf`, `sat/n5_r2_nosym.cnf`, `sat/n5_r3_nosym.cnf`) directly against raw $\ell_1$ distance $d_{\mathrm{L}}(x, z) \le r$:
1. Exact variable count $|S^n(2r+1)|$ matches both iterative enumeration and the closed formula eq. (10).
2. Every positive clause corresponds bijectively to $x \in S^n(r+1)$ and contains the exact set $\{j : d_{\mathrm{L}}(x, z_j) \le r\}$.
3. Every negative binary clause $(-u, -w)$ satisfies $d_{\mathrm{L}}(z_u, z_w) \le 2r$ **and** `verify_all.py` explicitly constructs a concrete lattice point $w \in S^n(r+1)$ satisfying $d_{\mathrm{L}}(w, z_u) \le r$ and $d_{\mathrm{L}}(w, z_w) \le r$, certifying that $(-u, -w)$ is logically forced by Definition 1.1(ii).
4. Zero other clauses exist (`other_clauses = 0`) — **100% symmetry-free**, no auxiliary variables.
5. Byte-for-byte regeneration via `sat/build_cnf.py` matches all four certified SHA-256 digests identically.

### Clean-Room `drat-trim` Verification (`logs/drat_trim_verify.log`)
All four compressed certificates in `certificates/*.drat.zst` were decompressed cleanly and verified by `drat-trim`:

| Pair | CNF SHA-256 | Compressed `.drat.zst` SHA-256 | Decompressed `.drat` SHA-256 | `drat-trim` Result |
|---|---|---|---|---|
| $(4, 2)$ | `4678438807608bacbe04d4b43acd9c768e38513e1f037dce6c120d33d3da2a48` | `9f542e6aac3d9c53b2b9f245483de51823259718d0dd8c7d6be89f30ce12caa6` | `ccc252eae66be26082e22988e9c5d8081507a1e38d0e2d741762ba9f3e92d8a0` | `s VERIFIED` (`0 RAT`, `0.195s`) |
| $(4, 3)$ | `7a16747cb5461100233ac0632175f3ff21e9d78908e30473d8f93d0958479c03` | `658d8576572c6e7a2b2f49ea60461f4e8cb6b404bc34bd62dd9e5e6d5c83485e` | `45b3e17953a19262b7f7af3b51bfe8639cfb3ed3a08e82114b9d76f601669b23` | `s VERIFIED` (`0 RAT`, `0.222s`) |
| $(5, 2)$ | `d6e8d557471ca5d0e4a2849f37a934429940d917fe10cf8a84cab601c57d5033` | `c2340b5df051cedf9bd3ded9c04c6a046e65db932817458e17995f35e2d3892e` | `59799ac7607e9e79d40bb7f190a0db06c79443f8908fbdd88d18b21b4b70cc6f` | `s VERIFIED` (`0 RAT`, `23.415s`) |
| $(5, 3)$ | `878aecc3c10645e32582afc3ac4d4c8a6b7d64fdbc573d5aac6982a537ca1d41` | `11baff53f5215f22efc5425c55228a19b0200e4a97e4caf485a808356c44d6b0` | `e753928c4efeeaacbecc6007fc130c95fd2d98df26a015e7088953ee383bba37` | `s VERIFIED` (`0 RAT`, `8.604s`) |

Because every core lemma in all four proofs is **pure RUP** (`0 RAT lemmas in core`), no soundness assumptions beyond basic reverse unit propagation / propositional resolution are needed.

---

## 3. Independent Raw OR-Tools CP-SAT Cross-Check (`logs/cpsat_crosscheck.log`)

As a completely independent solver family (OR-Tools `9.15.6755`, using exact cardinality constraints `sum(coverers) == 1` directly from $d_{\mathrm{L}}(x, z) \le r$ with zero symmetry breaking), CP-SAT confirmed:
- `(3, 2)` control: **`OPTIMAL`** in `0.024s` (`vars = 102`, `targets = 38`, `|Ω| = 10`, matching Zhang–Zhou Theorem 3.2)
- `(4, 1)` control: **`OPTIMAL`** in `0.026s` (`vars = 88`, `targets = 32`, `|Ω| = 14`, matching Golomb–Welch mod-9)
- `(4, 2)`: **`INFEASIBLE`** in `0.289s` (`vars = 360`, `targets = 88`)
- `(4, 3)`: **`INFEASIBLE`** in `0.599s` (`vars = 952`, `targets = 192`)
- `(5, 2)`: **`INFEASIBLE`** in `1.433s` (`vars = 1,002`, `targets = 170`)

---

## 4. Trusted Computing Base (TCB) Summary

| Claim | Trusted Computing Base |
|---|---|
| `exists_complete_covering_4_1`, `no_complete_covering_4_2`, `no_complete_covering_4_3` | Human inspection of the 60-line specification in `lean/Challenge.lean` + any one of the 6 independent Lean 4 kernels (`Lean default`, `Lean paranoid`, `nanoda`, `lean4lean`, `con-ron`, `con-leche`) |
| Nonexistence for `(4, 2)`, `(4, 3)`, `(5, 2)`, `(5, 3)` via DRAT | Human inspection of `scripts/verify_all.py` (CNF soundness from Def. 1.1) + `drat-trim` pure-RUP checker (0 RAT lemmas) |
| Full closure of all $r \ge 2$ in $\mathbb{Z}^4$ and $\mathbb{Z}^5$ | Above + external literature results: Špacapan (2007) / Zhang–Zhou Corollary 2.6 ($r \ge n$) and Zhang–Zhou Lemma 4.2 + eq. (28) for $(5, 4)$ ($6 \cdot 170 = 1020 > 1002$) |
