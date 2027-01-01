# Mathematical Results: Complete Coverings of Lee Balls $B^n(r)$ in $\mathbb{Z}^4$ and $\mathbb{Z}^5$

## 1. Problem Formulation (Verbatim Definition 1.1 of `arXiv:2610.34805v1`)

For $x = (x_1, \dots, x_n) \in \mathbb{Z}^n$, the **Lee weight** is $\operatorname{wt}_{\mathrm{L}}(x) = \sum_{i=1}^n |x_i|$ and the **Lee distance** is $d_{\mathrm{L}}(x, y) = \operatorname{wt}_{\mathrm{L}}(x - y)$. For $t \ge 0$, let
$$S^n(t) = \{x \in \mathbb{Z}^n : \operatorname{wt}_{\mathrm{L}}(x) = t\}, \qquad B^n(r) = \{x \in \mathbb{Z}^n : \operatorname{wt}_{\mathrm{L}}(x) \le r\},$$
and let $\mathcal{E}_n = \{\pm e_1, \dots, \pm e_n\}$ denote the set of signed Lee unit vectors. The shell cardinality $L_t = |S^n(t)|$ is given by eq. (10) of Jing Zhang & Yue Zhou ([`arXiv:2610.34805v1`](https://arxiv.org/abs/2610.34805), Oct 26, 2026):
$$L_t = |S^n(t)| = \sum_{j=1}^{\min(n, t)} 2^j \binom{n}{j} \binom{t - 1}{j - 1} = [q^t]\left(\frac{1 + q}{1 - q}\right)^n.$$

**Definition 1.1 (Zhang & Zhou, `arXiv:2610.34805v1`).** A subset $\Omega \subseteq \mathbb{Z}^n$ is a *complete covering of $B^n(r)$ by its translates* if:
1. $\operatorname{wt}_{\mathrm{L}}(z) = 2r + 1$ for every $z \in \Omega$;
2. for every $y \in S^n(r)$ and every $u \in \mathcal{E}_n$ with $y + u \notin B^n(r)$, there is **exactly one** $z \in \Omega$ such that $y + u \in B^n(r) + z$ (equivalently $d_{\mathrm{L}}(y + u, z) \le r$).

By **Lemma 2.1**, **Proposition 2.2**, and **Lemma 2.3** of `arXiv:2610.34805v1`, $\Omega \subseteq S^n(2r+1)$ is a complete covering of $B^n(r)$ if and only if its shadows $D(z) = S^n(r+1) \cap (B^n(r) + z) = \{x \in S^n(r+1) : x \preceq z\}$ form an exact partition of $S^n(r+1)$:
$$S^n(r+1) = \bigsqcup_{z \in \Omega} D(z),$$
equivalently every $x \in S^n(r+1)$ is covered by at least one $z \in \Omega$ and every pair of distinct centers $z, z' \in \Omega$ satisfies $d_{\mathrm{L}}(z, z') \ge 2r + 2$ (equivalently $\mu(z, z') := \sum_{i : z_i z'_i > 0} \min(|z_i|, |z'_i|) \le r$).

---

## 2. Main Theorems

### Theorem 1 (Complete Resolution in $\mathbb{Z}^4$ — Machine-Verified in Lean 4.37.1 for $r \in \{2, 3\}$)
*For every integer $r \ge 2$, no complete covering of the Lee ball $B^4(r)$ in $\mathbb{Z}^4$ exists.*

**Proof Breakdown:**
- **$r = 2$ (`LeeCompleteCovering4.no_complete_covering_4_2`):** Formally proved directly from verbatim Definition 1.1 in pure-`Init` Lean 4.37.1 (`lean/Proof_4_2.lean`), accepted by 6 independent kernels via `lake comparator --paranoid`, and independently certified by a 100% symmetry-free `drat-trim` `s VERIFIED` pure-RUP proof (`certificates/n4_r2_nosym.drat.zst`, `0 RAT lemmas`) and raw CP-SAT.
- **$r = 3$ (`LeeCompleteCovering4.no_complete_covering_4_3`):** Formally proved directly from verbatim Definition 1.1 in pure-`Init` Lean 4.37.1 (`lean/Proof_4_3.lean`), accepted by 6 independent kernels via `lake comparator --paranoid`, and independently certified by a 100% symmetry-free `drat-trim` `s VERIFIED` pure-RUP proof (`certificates/n4_r3_nosym.drat.zst`, `0 RAT lemmas`) and raw CP-SAT.
- **$r \ge 4$:** Excluded by Špacapan's theorem ($r \ge n$, Theorem 2.5 / Corollary 2.6 of `arXiv:2610.34805v1`).

*(Positive non-vacuity control at $r = 1$: `LeeCompleteCovering4.exists_complete_covering_4_1` in `lean/Sanity_4_1.lean` proves existence on the identical `IsCompleteCovering4` predicate via the 14-center Golomb–Welch mod-9 lattice $\{z \in S^4(3) : z_1 + 2 z_2 + 3 z_3 + 4 z_4 \equiv 0 \pmod 9\}$, whose shadows partition all 32 points of $S^4(2)$.)*

### Theorem 2 (Complete Resolution in $\mathbb{Z}^5$ — Symmetry-Free `drat-trim` Certified for $r \in \{2, 3\}$)
*For every integer $r \ge 2$, no complete covering of the Lee ball $B^5(r)$ in $\mathbb{Z}^5$ exists.*

**Proof Breakdown:**
- **$r = 2$:** Certified UNSAT by a 100% symmetry-free DIMACS CNF (`sat/n5_r2_nosym.cnf`, 1,002 variables, 59,570 clauses) audited clause-by-clause directly from Definition 1.1 and verified `s VERIFIED` with `0 RAT lemmas in core` by `drat-trim` (`certificates/n5_r2_nosym.drat.zst`), plus independent raw CP-SAT cross-check (`INFEASIBLE` without symmetry breaking).
- **$r = 3$:** Certified UNSAT by a 100% symmetry-free DIMACS CNF (`sat/n5_r3_nosym.cnf`, 3,530 variables, 777,890 clauses) audited clause-by-clause directly from Definition 1.1 and verified `s VERIFIED` with `0 RAT lemmas in core` by `drat-trim` (`certificates/n5_r3_nosym.drat.zst`).
- **$r = 4$:** Analytically excluded by **Lemma 4.2** (`lem:weak`) combined with **eq. (28)** (`eq:global-upper`) of `arXiv:2610.34805v1`: since $r = 4 < 5 = n$, every $a \in S^5(3)$ satisfies $|\Omega(a)| \ge n + 1 = 6$, yielding
  $$6 \cdot |S^5(3)| = 6 \cdot 170 = 1020 \le \sum_{a \in S^5(3)} |\Omega(a)| \le |S^5(5)| = 1002,$$
  a contradiction. (Verified in `scripts/verify_all.py`.)
- **$r \ge 5$:** Excluded by Špacapan's theorem ($r \ge n$, Corollary 2.6 of `arXiv:2610.34805v1`).

### Corollary 3 (Optimal Local Structures and First-Shell Proof of Golomb–Welch in $\mathbb{Z}^4$ and $\mathbb{Z}^5$)
*Let $n \in \{4, 5\}$ and $r \ge 2$. Then:*
1. *(Proposition 2.4(ii) of `arXiv:2610.34805v1`): For every tuple of cycle lengths $\ell_1, \dots, \ell_n \ge 4r + 3$, no radius-$r$ ball in $C_{\ell_1} \times \cdots \times C_{\ell_n}$ admits an optimal local structure.*
2. *No perfect $r$-error-correcting Lee code (translational tiling of $\mathbb{Z}^n$ by $B^n(r)$) exists in $\mathbb{Z}^4$ or $\mathbb{Z}^5$.*

*(Note: Global translational tiling nonexistence for all $n \ge 3, r \ge 2$ was independently addressed via global averaging methods by Chen, Huang, and Luo in `arXiv:2610.34291v1`, Oct 25, 2026; see `PRIOR_ART.md`. Corollary 3(1) and Theorems 1–2 establish the strictly stronger local nonexistence of complete coverings and optimal local structures, which global tiling nonexistence does not imply.)*

---

## 3. Architecture of the Pure-`Init` Lean 4.37.1 Formal Proofs (`lean/`)

All 4-dimensional proofs start directly from verbatim Definition 1.1 (`IsCompleteCovering4 r Ω` for an arbitrary predicate `Ω : Vec4 → Prop`):

1. **Shell Decomposition (`Core.shell_unique_cover`):** Proves that for any $x \in S^4(r+1)$, peeling one signed unit vector yields $y \in S^4(r)$ and $u \in \mathcal{E}_4$ with $y + u = x$, so Definition 1.1(ii) forces a unique $z \in \Omega$ with $\operatorname{wt}_{\mathrm{L}}(z) = 2r + 1$ and $d_{\mathrm{L}}(x, z) \le r$.
2. **Hyperoctahedral $B_4$ Invariance (`Core.cc_swap12`, `cc_swap23`, `cc_swap34`, `cc_neg4`):** Proves that coordinate transpositions and coordinate sign flips preserve `IsCompleteCovering4 r`.
3. **Canonical Root Reductions (`Core.canon_root_4_2`, `Core.canon_root_4_3`):**
   - For $(4, 2)$: Fix the outer-shell target $(1, 1, 1, 0) \in S^4(3)$. Any covering center $z = (a, b, c, d) \in S^4(5)$ with $d_{\mathrm{L}}((1,1,1,0), z) \le 2$ satisfies $a, b, c \ge 1$ and $a + b + c + |d| = 5$. Applying `neg4` (to make $d \ge 0$) and sorting $(a, b, c)$ via `swap12`, `swap23`, `swap12` reduces WLOG to exactly **4 canonical root centers**:
     $$(3, 1, 1, 0), \qquad (2, 2, 1, 0), \qquad (2, 1, 1, 1), \qquad (1, 1, 1, 2).$$
   - For $(4, 3)$: Fix the full-support target $(1, 1, 1, 1) \in S^4(4)$. Any covering center $z = (a, b, c, d) \in S^4(7)$ with $d_{\mathrm{L}}((1,1,1,1), z) \le 3$ satisfies $a, b, c, d \ge 1$ and $a + b + c + d = 7$. Sorting $(a, b, c, d)$ via a 6-swap network reduces WLOG to exactly **3 canonical root centers**:
     $$(4, 1, 1, 1), \qquad (3, 2, 1, 1), \qquad (2, 2, 2, 1).$$
4. **Exhaustive Enumeration (`Core.mem_shell4`, `Core.mem_coverers4`):** Proves mathematically that `shell4 t` contains every $v \in \mathbb{Z}^4$ of Lee weight $t$, and `coverers4 r (shell4 r) x` contains every $z \in S^4(2r+1)$ with $d_{\mathrm{L}}(x, z) \le r$.
5. **Verified Conflict-Witness Exact-Cover Refutation Checker (`Core.checkTree_sound`):**
   - Each refutation node `.mk x steps` selects an outer-shell point $x \in S^4(r+1)$ and walks `coverers4 r (shell4 r) x` in exact lockstep with `steps`:
     - `.p cIdx w` prunes candidate $z$ by exhibiting an explicit previously chosen center $c = \text{chosen}[\text{cIdx}] \in \Omega$ ($z \ne c$) and an explicit outer-shell collision witness $w \in S^4(r+1)$ satisfying $d_{\mathrm{L}}(w, z) \le r$ and $d_{\mathrm{L}}(w, c) \le r$, contradicting uniqueness in `shell_unique_cover`.
     - `.b sub` branches by assuming $z \in \Omega$, pushing $z$ onto `chosen`, and recursively refuting via `sub`.
   - Kernel reduction (`by decide`, zero `native_decide`) verifies `checkTree = true` for all 4 roots of $(4, 2)$ and all 3 roots of $(4, 3)$:

| Case | Canonical Root Center | Refutation Tree Nodes | Verified Conflict-Witness Prunes |
|---|---|---:|---:|
| $(4, 2)$ | `(3, 1, 1, 0)` (`tree_4_2_0`) | 87 | 1,277 |
| $(4, 2)$ | `(2, 2, 1, 0)` (`tree_4_2_1`) | 38 | 565 |
| $(4, 2)$ | `(2, 1, 1, 1)` (`tree_4_2_2`) | 223 | 3,390 |
| $(4, 2)$ | `(1, 1, 1, 2)` (`tree_4_2_3`) | 220 | 3,401 |
| **$(4, 2)$ Total** | **4 canonical roots** | **568** | **8,633** |
| $(4, 3)$ | `(4, 1, 1, 1)` (`tree_4_3_0`) | 43 | 1,274 |
| $(4, 3)$ | `(3, 2, 1, 1)` (`tree_4_3_1`) | 13 | 376 |
| $(4, 3)$ | `(2, 2, 2, 1)` (`tree_4_3_2`) | 10 | 309 |
| **$(4, 3)$ Total** | **3 canonical roots** | **66** | **1,959** |

---

## 4. Symmetry-Free SAT / DRAT Certification Table (All Four Open Pairs)

Every CNF in `sat/` contains **zero symmetry-breaking clauses** and **zero auxiliary variables**: variables $1, \dots, |S^n(2r+1)|$ bijectively index lexicographically sorted $S^n(2r+1)$, positive clauses encode covering every $x \in S^n(r+1)$, and binary negative clauses $(-u, -w)$ encode mutual exclusion whenever $D(z_u) \cap D(z_w) \ne \emptyset$ ($d_{\mathrm{L}}(z_u, z_w) \le 2r$).

| Pair | Vars | Pos Clauses | Neg Clauses | Total Clauses | Core Clauses | Core Lemmas | Resolution Steps | RAT Lemmas | `.drat.zst` Size | `.drat` Size | `drat-trim` Time | Verdict |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| $(4, 2)$ | 360 | 88 | 10,232 | 10,320 | 6,279 | 1,950 / 2,889 | 66,726 | **0** | 61,850 B | 367,540 B | 0.195 s | `s VERIFIED` |
| $(4, 3)$ | 952 | 192 | 74,616 | 74,808 | 8,592 | 571 / 1,324 | 29,539 | **0** | 13,301 B | 93,891 B | 0.222 s | `s VERIFIED` |
| $(5, 2)$ | 1,002 | 170 | 59,400 | 59,570 | 55,746 | 243,036 / 355,715 | 13,361,917 | **0** | 11,697,019 B | 90,444,352 B | 23.415 s | `s VERIFIED` |
| $(5, 3)$ | 3,530 | 450 | 777,440 | 777,890 | 296,998 | 47,609 / 79,218 | 4,523,976 | **0** | 3,864,872 B | 46,322,939 B | 8.604 s | `s VERIFIED` |

### Positive Control CNFs (`sat/`)

| Control Pair | Vars | Pos Clauses | Neg Clauses | Total Clauses | Witness Checked | Result |
|---|---:|---:|---:|---:|---|---|
| $(3, 2)$ (`n3_r2_nosym_ctrl.cnf`) | 102 | 38 | 1,092 | 1,130 | Zhang–Zhou Theorem 3.2 (10 centers) | **SAT** (all 1,130 clauses satisfied; CP-SAT `OPTIMAL`) |
| $(4, 1)$ (`n4_r1_nosym_ctrl.cnf`) | 88 | 32 | 528 | 560 | Golomb–Welch mod-9 lattice (14 centers) | **SAT** (all 560 clauses satisfied; CP-SAT `OPTIMAL`) |

---

## 5. Complete Classification Map for $n \le 5$

| Dimension $n$ | $r = 1$ | $r = 2$ | $r = 3$ | $r = 4$ | $r \ge 5$ |
|---|---|---|---|---|---|
| $n = 1$ | Exists | Exists | Exists | Exists | Exists |
| $n = 2$ | Exists (Thm 3.1) | Exists (Thm 3.1) | Exists (Thm 3.1) | Exists (Thm 3.1) | Exists (Thm 3.1) |
| $n = 3$ | Exists | Exists, non-extendable (Thm 3.2) | None (Cor. 2.6) | None (Cor. 2.6) | None (Cor. 2.6) |
| **$n = 4$** | **Exists (Lean 4)** | **None (Lean 4 + DRAT)** | **None (Lean 4 + DRAT)** | None (Cor. 2.6) | None (Cor. 2.6) |
| **$n = 5$** | Exists | **None (DRAT + CP-SAT)** | **None (DRAT)** | None (Lem. 4.2 + eq. (28)) | None (Cor. 2.6) |

Dimension $n \ge 6$ in the sub-quadratic regime (starting at $(6, 2), (6, 3), (6, 4)$) remains open.
