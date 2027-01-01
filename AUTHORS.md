# Authors, Maintainer Role, and AI-Assistance Disclosure

- **Project Organizer & Maintainer:** Haotian Wang (`VyMath`, `<215353709+Vvynot@users.noreply.github.com>`)
  - Role: project direction, repository organization, release maintenance, public archival, and workflow governance.

## Transparent Role & AI Disclosure
- **Mathematical search, exact-cover refutation tree construction, symmetry-free SAT/DRAT certification, Lean 4 formalization, independent verification scripting, and prior-art/technical auditing** in this repository were **primarily performed autonomously by AI agents** operating under human project organization and maintenance.
- Under the Leiden Declaration / Palomar human-responsibility convention, `Haotian Wang` is listed in human-only author/maintainer metadata fields (`CITATION.cff`, `lean/formalization.yaml`) as the responsible human maintainer; this listing does **not** claim manual human derivation of the proofs or domain-expert human mathematician peer review.
- **Human peer review status:** No external human mathematician peer review has been performed on this archive. Verification rests on:
  1. Pure-`Init` Lean 4.37.1 formal verification (`0 sorry`, `0 admit`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only) and independent multi-kernel Lake Comparator (`--paranoid`) replay for `(4, 1)`, `(4, 2)`, and `(4, 3)`;
  2. Clean-room `drat-trim` (`s VERIFIED`, `0 RAT lemmas in core`) replay on all four 100% symmetry-free DRAT UNSAT proofs `(4, 2)`, `(4, 3)`, `(5, 2)`, and `(5, 3)`;
  3. Independent zero-dependency Python 3 clause-by-clause soundness auditing directly from Definition 1.1 and independent raw OR-Tools CP-SAT cross-checks without symmetry breaking.
- No institutional endorsement, academic affiliation, or external co-authorship is claimed.
