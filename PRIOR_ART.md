# Prior-Art Audit and Originality Record

Audit date: **2027-01-01 / 2027-01-02 UTC**.

## Primary Literature Target & Exact Definition Audit

1. **Jing Zhang & Yue Zhou (2026) — Complete Coverings of Lee Spheres (`arXiv:2610.34805v1`):**
   - Jing Zhang and Yue Zhou, *"On the Existence of Complete Coverings of Lee Spheres"*, [`arXiv:2610.34805v1`](https://arxiv.org/abs/2610.34805) [cs.IT / math.CO], submitted **2026-10-26** (`2026-10-26T03:44:38Z`).
   - **Verbatim Definition 1.1 (`def:complete-covering`):** A set $\Omega \subseteq \mathbb{Z}^n$ is a *complete covering of $B^n(r)$ by its translates* if:
     1. $\operatorname{wt}_{\mathrm{L}}(z) = 2r + 1$ for every $z \in \Omega$;
     2. for every $y \in S^n(r)$ and every $u \in \mathcal{E}_n = \{\pm e_1, \dots, \pm e_n\}$ such that $y + u \notin B^n(r)$, there is **exactly one** $z \in \Omega$ for which $y + u \in B^n(r) + z$.
   - **Exact published status in `arXiv:2610.34805v1` (audited directly from TeX source):**
     - **Dimension $n = 2$ (Theorem 3.1):** Exact classification — exactly two complete coverings exist for every $r \ge 1$, both extending to lattice tilings.
     - **Pair $(n, r) = (3, 2)$ (Theorem 3.2):** Explicit 10-center complete covering exists, yet cannot be extended to a tiling of $\mathbb{Z}^3$ (already obstructed at $x = (-2, -1, -1) \in S^3(4)$).
     - **Radius $r = 1$ (Golomb–Welch 1970):** Complete coverings exist in every dimension $n \ge 1$ (induced by the classical perfect $1$-error-correcting Lee lattice $\sum_{i=1}^n i x_i \equiv 0 \pmod{2n + 1}$).
     - **Range $r \ge n \ge 3$ (Špacapan 2007, Theorem 2.5 / Corollary 2.6):** No complete covering of $B^n(r)$ exists.
     - **Large-dimension range $n \ge 8$ with $r^2 + \lfloor 25r/34 \rfloor - 3 \ge 2n$ (Theorem 1.3), plus asymptotic $r^2 + (2/\mathrm{e} - \varepsilon)r \ge 2n$ (Theorem 1.4):** No complete covering exists.
     - **Pair $(5, 4)$ (implied by Lemma 4.2 + eq. (28)):** For $r < n$, Lemma 4.2 (`lem:weak`) yields $|\Omega(a)| \ge n + 1$ for every $a \in S^n(r-1)$, while eq. (28) (`eq:global-upper`) gives $\sum_{a \in S^n(r-1)} |\Omega(a)| \le L_{r+1}$. At $(n, r) = (5, 4)$, $6 L_3 = 6 \cdot 170 = 1020 > 1002 = L_5$, ruling out $(5, 4)$.
     - **Remaining low-dimensional open pairs in $\mathbb{Z}^4$ and $\mathbb{Z}^5$:** **$(4, 2)$, $(4, 3)$, $(5, 2)$, and $(5, 3)$ were completely open** (not excluded by Corollary 2.6, Theorem 1.3, Lemma 4.2, Lemma 4.3, or Theorem 4.7; explicitly confirmed in `scripts/verify_all.py`).

2. **Simon Špacapan (2007) — Optimal Local Structures in Products of Cycles:**
   - S. Špacapan, *"Optimal Lee-type local structures in Cartesian products of cycles and paths"*, *SIAM J. Discrete Math.* **21**(3) (2007), 750–762, DOI [`10.1137/050642348`](https://doi.org/10.1137/050642348).
   - Rules out optimal local structures for $r \ge n \ge 3$ ($\ell_i \ge 2r + 1$). Combined with Zhang–Zhou **Proposition 2.4(ii)** (`prop:cycle-lifting`), our nonexistence theorems for $(4,2),(4,3),(5,2),(5,3)$ immediately rule out optimal local structures in $C_{\ell_1} \times \cdots \times C_{\ell_n}$ whenever $n \in \{4, 5\}$, $r \ge 2$, and $\ell_i \ge 4r + 3$.

3. **Distinct Related Literature on Global Translational Tilings (Golomb–Welch Conjecture):**
   - **Bocong Chen, Jing Huang, Gaojun Luo (2026):** *"The Golomb–Welch conjecture for lattice tilings"* ([`arXiv:2610.33983v1`](https://arxiv.org/abs/2610.33983), 2026-10-25) and *"The Golomb–Welch conjecture for arbitrary centre sets"* ([`arXiv:2610.34291v1`](https://arxiv.org/abs/2610.34291), 2026-10-25), accompanied by Lean 4.35.0 formalization [`tfyf103/golomb-welch-lean`](https://github.com/tfyf103/golomb-welch-lean) (pushed 2026-11-17).
   - **Deep Bhattacharjee & Ushashi Bhattacharya (2026):** *"No lattice tiling of $\mathbb{Z}^{35}$ or $\mathbb{Z}^{805}$ by Lee balls of radius three"* (Zenodo [`10.5281/zenodo.23540940`](https://doi.org/10.5281/zenodo.23540940), 2026-10-21; also indexed on Hexagon).
   - **Why global Golomb–Welch nonexistence does NOT supersede complete coverings:** A complete covering is a **strictly weaker local first-shell condition** around a single Lee ball $B^n(r)$; therefore, **nonexistence of complete coverings is strictly stronger than global tiling nonexistence**. Concretely, global Golomb–Welch nonexistence in $\mathbb{Z}^3$ has been known since Gravier–Mollard–Payan (1998), yet Zhang & Zhou (Theorem 3.2) prove that a 10-center **complete covering** of $B^3(2)$ **does exist**. Thus neither `arXiv:2610.34291v1` nor any global tiling result implies nonexistence of complete coverings (or nonexistence of optimal local structures in $C_{\ell_1} \times \cdots \times C_{\ell_n}$) for $(4,2)$, $(4,3)$, $(5,2)$, or $(5,3)$. Conversely, our local nonexistence theorems provide an independent, purely first-shell local proof of Golomb–Welch nonexistence for all $r \ge 2$ in $\mathbb{Z}^4$ and $\mathbb{Z}^5$.

---

## Originality Classification Table

| Result / Claim | Category | Closest Prior Work | Source URL & Earliest Verifiable Date | Our Actual Incremental Contribution | Remaining Priority Risk |
|---|---|---|---|---|---|
| **Nonexistence of complete coverings of $B^4(2)$ and $B^4(3)$ in $\mathbb{Z}^4$ (closing all $r \ge 2$ in $\mathbb{Z}^4$ alongside Špacapan Corollary 2.6)** | **A** (Original resolution + first pure-`Init` Lean 4.37.1 formal proof + first symmetry-free DRAT proofs) | Zhang & Zhou (`arXiv:2610.34805v1`, Oct 26, 2026); Špacapan (2007, $r \ge 4$ only) | https://arxiv.org/abs/2610.34805 (`2026-10-26`); https://doi.org/10.1137/050642348 (`2007`) | Formally proved in pure-`Init` Lean 4.37.1 directly from verbatim Definition 1.1 (`no_complete_covering_4_2`, `no_complete_covering_4_3`, plus positive `exists_complete_covering_4_1` non-vacuity check), accepted by 6-kernel Lake Comparator (`--paranoid`), and independently certified by symmetry-free `drat-trim` (`s VERIFIED`, 0 RAT) and raw CP-SAT | Low residual risk of unindexed private notes |
| **Nonexistence of complete coverings of $B^5(2)$ and $B^5(3)$ in $\mathbb{Z}^5$ (closing all $r \ge 2$ in $\mathbb{Z}^5$ alongside Lemma 4.2 for $(5, 4)$ and Špacapan Corollary 2.6 for $r \ge 5$)** | **A** (Original resolution + first symmetry-free DRAT certificates) | Zhang & Zhou (`arXiv:2610.34805v1`, Oct 26, 2026); Špacapan (2007, $r \ge 5$ only) | https://arxiv.org/abs/2610.34805 (`2026-10-26`) | Certified by 100% symmetry-free DIMACS CNFs audited clause-by-clause from Definition 1.1 and `drat-trim` `s VERIFIED` pure-RUP DRAT proofs (`0 RAT lemmas in core`), plus raw CP-SAT cross-check for $(5, 2)$ | Low residual risk of unindexed private notes |
| **Nonexistence for $(5, 4)$ ($6 L_3 = 1020 > 1002 = L_5$) and $r \ge n$** | **External / Implied Prior Results** (Cited, independently verified) | Zhang & Zhou (`arXiv:2610.34805v1`, Lemma 4.2 + eq. (28) and Corollary 2.6 from Špacapan 2007) | https://arxiv.org/abs/2610.34805 (`2026-10-26`); https://doi.org/10.1137/050642348 (`2007`) | Explicitly verified numerically in `scripts/verify_all.py` (and SAT UNSAT check for $(5, 4)$); combined with our four new cases to complete all $r \ge 2$ in $\mathbb{Z}^4$ and $\mathbb{Z}^5$ | N/A — external results credited explicitly |
| **Global Golomb–Welch nonexistence in $\mathbb{Z}^4, \mathbb{Z}^5$ ($r \ge 2$)** | **Corroborating Local Proof** (Global conjecture addressed earlier by `arXiv:2610.34291v1`, Oct 25, 2026) | Chen, Huang & Luo (`arXiv:2610.34291v1`, 2026-10-25; `tfyf103/golomb-welch-lean`) | https://arxiv.org/abs/2610.34291 (`2026-10-25`) | Independent, strictly stronger first-shell local proof (ruling out complete coverings and optimal local structures in $C_{\ell_1} \times \cdots \times C_{\ell_n}$, $\ell_i \ge 4r+3$) with pure-`Init` Lean 4.37.1 certification in $\mathbb{Z}^4$ | Global tiling priority credited explicitly |

---

## 12-Platform Prior-Art Search Coverage (2027-01-01 / 2027-01-02 UTC)

All 12 platforms below were audited for `"2610.34805"`, `"complete covering"` + `"Lee"`, `"Lee sphere"` / `"Lee ball"`, `"optimal local structure"` + `"Lee"`, `"Zhang"` + `"Zhou"` + `"Lee"`, and `"Golomb-Welch"` through **2027-01-02 UTC**:

| # | Platform / Source | Query / Method | Result (2027-01-01 / 2027-01-02 UTC) |
|---|---|---|---|
| 1 | **arXiv API** (`export.arxiv.org`) | `id_list=2610.34805,2610.34291,2610.33983`; `all:"complete covering" AND all:Lee`; `all:"optimal local structure" AND all:Lee`; `all:"Lee sphere" AND all:covering`; `all:"Golomb-Welch"` | Only `2610.34805v1` (`2026-10-26`, Zhang & Zhou) addresses complete coverings of Lee spheres; `2610.33983v1` and `2610.34291v1` (`2026-10-25`, Chen–Huang–Luo) address global Golomb–Welch tilings only. Zero follow-ups resolving $(4,2),(4,3),(5,2),(5,3)$ complete coverings. |
| 2 | **Zenodo API** (`zenodo.org/api/records`) | Strict Lucene AND queries: `"complete covering" AND "Lee"`, `"complete coverings" AND "Lee"`, `"Lee sphere" AND "covering"`, `"Lee ball" AND "covering"`, `"2610.34805"`, `"optimal local structure"`, `"Golomb-Welch"`, `"Lee ball"`, `"Lee balls"`, `"Lee sphere"`, `"Lee spheres"` | `0` hits for complete coverings / `2610.34805` / optimal local structures. Only distinct global/coding Lee records found (`23540940` for $\mathbb{Z}^{35},\mathbb{Z}^{805}$ radius-3 lattice tilings; `25605894` Turán bounds; `25712821` prolific permutations; `25771278` $\mathbb{F}_p$ linear covering codes; `25830065` MDPC-KEM). |
| 3 | **GitHub API** (`api.github.com/search/repositories`) | `"complete covering" Lee`, `2610.34805`, `Lee sphere covering`, `Golomb-Welch` | `0` repos for `2610.34805` or Lee complete coverings. Found `tfyf103/golomb-welch-lean` (`2026-11-17`), which formalizes Chen–Huang–Luo's global tiling theorem (`arXiv:2610.34291`), not local complete coverings. |
| 4 | **OpenAlex** | Direct REST API returned HTTP `429` rate limit from audit host; supplemented via live web search over scholarly metadata (`arxiv.org`, `semanticscholar.org`, `researchgate.net`) | Only `arXiv:2610.34805`, `arXiv:2610.34291`, `arXiv:2610.33983`, Špacapan (2007), and Horak–Kim (2018) appear; zero works resolving complete coverings in $\mathbb{Z}^4$ or $\mathbb{Z}^5$. |
| 5 | **Palomar Registry** (`palomar-registry.org` & `org:PalomarRegistry` on GitHub) | Queried `PalomarRegistry` organization repos and `palomar-registry.org` + web search | Zero registered formalizations addressing `arXiv:2610.34805` or Lee-ball complete coverings. |
| 6 | **Hexagon Math** (`hexagonmath.org`) | Live scan of `https://hexagonmath.org/search?q=Lee` (parsed all 50 matching records) | Only unrelated Lee-metric / Lee–Yang records (notably Bhattacharjee & Bhattacharya's $\mathbb{Z}^{35}/\mathbb{Z}^{805}$ lattice tiling deposit and prolific-permutation Lee-sphere tilings); zero entries on complete coverings or `2610.34805`. |
| 7 | **Left to Solve** (`lefttosolve.com`) | Live scan of `https://lefttosolve.com/` + web search (`"lefttosolve.com"` + `"Lee"` / `"2610.34805"` / `"complete covering"`) | Zero published solutions or formalizations of complete coverings of $B^4(2), B^4(3), B^5(2), B^5(3)$. |
| 8 | **Crossref API** (`api.crossref.org/works`) | `"complete coverings of Lee spheres"`, `"Golomb-Welch"` | Zero post-Oct-2026 journal/DOI publications resolving complete coverings of Lee balls. |
| 9 | **HAL Open Archive API** (`api.archives-ouvertes.fr`) | `"complete covering" AND Lee`, `"Golomb-Welch"` | `0` hits (`numFound = 0`). |
| 10 | **zbMATH Open API** (`api.zbmath.org`) | `complete covering Lee sphere` | Zero records resolving complete coverings in $\mathbb{Z}^4$ or $\mathbb{Z}^5$. |
| 11 | **EuropePMC API** (`ebi.ac.uk`) & **OEIS API** (`oeis.org`) | `"Golomb-Welch" OR ("complete covering" AND "Lee sphere")`; `"Lee sphere"` | Zero relevant mathematical records (`0` hits for complete coverings). |
| 12 | **Google Scholar / Semantic Scholar / MathOverflow** (via web search) | `"On the Existence of Complete Coverings of Lee Spheres"`, `"2610.34805"`, `"complete covering" "Lee" ("4,2" OR "4,3" OR "5,2" OR "5,3")` | Only Zhang & Zhou (`arXiv:2610.34805v1`, Oct 26, 2026) appears; zero citations, preprints, or forum posts resolving $(4,2),(4,3),(5,2),(5,3)$. |

## Remaining Open Problems
- Complete coverings of $B^n(r)$ for **$n \ge 6$** in the sub-quadratic regime $2 \le r < \sqrt{2n}$ — starting with **$(6, 2)$, $(6, 3)$, and $(6, 4)$** — remain **open** (bounded 30 s CP-SAT probes for $n = 6$ timed out).
- Pure-Lean 4 formalization of the 5-dimensional cases $(5, 2)$ and $(5, 3)$ (currently certified via symmetry-free `drat-trim` `s VERIFIED` pure-RUP proofs) and Špacapan's $r \ge n$ theorem remains future work.
