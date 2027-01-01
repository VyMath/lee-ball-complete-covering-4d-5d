module

@[expose] public section

set_option autoImplicit false

/-!
# Challenge Specification: Complete Coverings of 4-Dimensional Lee Balls `B^4(r)`

Pure-`Init` (zero Mathlib) Palomar specification stating verbatim Definition 1.1 of
Jing Zhang and Yue Zhou, *"On the Existence of Complete Coverings of Lee Spheres"*
(`arXiv:2610.34805v1`, October 26, 2026), together with three headline theorems in `Z^4`:

1. `LeeCompleteCovering4.exists_complete_covering_4_1`:
   Positive non-vacuity control showing that a complete covering of `B^4(1)` exists
   (via the classical Golomb–Welch mod-9 lattice), verifying that `IsCompleteCovering4`
   faithfully models Definition 1.1 and is non-vacuous.
2. `LeeCompleteCovering4.no_complete_covering_4_2`:
   No complete covering of `B^4(2)` in `Z^4` exists (settling open case `(4, 2)`).
3. `LeeCompleteCovering4.no_complete_covering_4_3`:
   No complete covering of `B^4(3)` in `Z^4` exists (settling open case `(4, 3)`).

Combined with Špacapan's theorem (`r ≥ n`, Corollary 2.6 of `arXiv:2610.34805v1`),
`no_complete_covering_4_2` and `no_complete_covering_4_3` complete the proof that no
complete covering of `B^4(r)` exists for any `r ≥ 2`.
-/

namespace LeeCompleteCovering4

/-- A lattice point in `Z^4`. -/
abbrev Vec4 := Int × Int × Int × Int

/-- Lee weight `wt_L(x) = |x_1| + |x_2| + |x_3| + |x_4|`. -/
def wtL4 (x : Vec4) : Nat :=
  x.1.natAbs + x.2.1.natAbs + x.2.2.1.natAbs + x.2.2.2.natAbs

/-- Vector addition in `Z^4`. -/
def add4 (x y : Vec4) : Vec4 :=
  (x.1 + y.1, x.2.1 + y.2.1, x.2.2.1 + y.2.2.1, x.2.2.2 + y.2.2.2)

/-- Vector subtraction in `Z^4`. -/
def sub4 (x y : Vec4) : Vec4 :=
  (x.1 - y.1, x.2.1 - y.2.1, x.2.2.1 - y.2.2.1, x.2.2.2 - y.2.2.2)

/-- Lee distance `d_L(x, y) = wt_L(x - y)`. -/
def leeDist4 (x y : Vec4) : Nat :=
  wtL4 (sub4 x y)

/-- The set `E_4 = {±e_1, ±e_2, ±e_3, ±e_4}` of signed Lee unit vectors in `Z^4`. -/
def isSignedUnit4 (u : Vec4) : Prop :=
  u = (1, 0, 0, 0) ∨ u = (-1, 0, 0, 0) ∨
  u = (0, 1, 0, 0) ∨ u = (0, -1, 0, 0) ∨
  u = (0, 0, 1, 0) ∨ u = (0, 0, -1, 0) ∨
  u = (0, 0, 0, 1) ∨ u = (0, 0, 0, -1)

/-- Verbatim Definition 1.1 of Zhang & Zhou (`arXiv:2610.34805v1`):
    A set `Ω ⊆ Z^4` (represented as an arbitrary predicate `Ω : Vec4 → Prop`)
    is a complete covering of `B^4(r)` by its translates iff:
      (i)  `wt_L(z) = 2*r + 1` for every `z ∈ Ω`;
      (ii) for every `y ∈ S^4(r)` and every `u ∈ E_4` with `y + u ∉ B^4(r)`,
           there is a unique `z ∈ Ω` such that `y + u ∈ B^4(r) + z`. -/
def IsCompleteCovering4 (r : Nat) (Ω : Vec4 → Prop) : Prop :=
  (∀ z, Ω z → wtL4 z = 2 * r + 1) ∧
  (∀ y u, wtL4 y = r → isSignedUnit4 u → wtL4 (add4 y u) > r →
    ∃ z, Ω z ∧ leeDist4 (add4 y u) z ≤ r ∧
      ∀ z', Ω z' → leeDist4 (add4 y u) z' ≤ r → z' = z)

/-- Positive non-vacuity control for `(n, r) = (4, 1)`: a complete covering of `B^4(1)` exists. -/
theorem exists_complete_covering_4_1 : ∃ Ω : Vec4 → Prop, IsCompleteCovering4 1 Ω := by
  sorry

/-- Main Theorem for `(n, r) = (4, 2)`: no complete covering of `B^4(2)` in `Z^4` exists. -/
theorem no_complete_covering_4_2 : ¬ ∃ Ω : Vec4 → Prop, IsCompleteCovering4 2 Ω := by
  sorry

/-- Main Theorem for `(n, r) = (4, 3)`: no complete covering of `B^4(3)` in `Z^4` exists. -/
theorem no_complete_covering_4_3 : ¬ ∃ Ω : Vec4 → Prop, IsCompleteCovering4 3 Ω := by
  sorry

end LeeCompleteCovering4

end
