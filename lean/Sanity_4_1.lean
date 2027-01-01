module

public import Core

@[expose] public section

set_option autoImplicit false

namespace LeeCompleteCovering4

/-!
Non-vacuity sanity check: using the EXACT same `IsCompleteCovering4` definition from `Core.lean`,
we formally prove that a complete covering DOES exist for `(n, r) = (4, 1)` via the classical
Golomb-Welch perfect Lee lattice `x_1 + 2 x_2 + 3 x_3 + 4 x_4 ≡ 0 (mod 9)` restricted to `S^4(3)`.
This guarantees that `IsCompleteCovering4` is non-vacuous and faithfully models Definition 1.1.
-/

private def isGW41 (z : Vec4) : Bool :=
  (wtL4 z == 3) && ((z.1 + 2 * z.2.1 + 3 * z.2.2.1 + 4 * z.2.2.2) % 9 == 0)

private def Omega41 (z : Vec4) : Prop := isGW41 z = true

private def checkAllS42 : Bool :=
  (shell4 2).all fun x =>
    let covs := (coverers4 1 (shell4 1) x).filter isGW41
    covs.length == 1

private theorem hCheckAllS42 : checkAllS42 = true := by decide

private theorem exists_unique_in_S42 (x : Vec4) (hx : wtL4 x = 2) :
    ∃ z, Omega41 z ∧ leeDist4 x z ≤ 1 ∧ ∀ z', Omega41 z' → leeDist4 x z' ≤ 1 → z' = z := by
  have hxmem : x ∈ shell4 2 := mem_shell4 2 x hx
  have hall := List.all_eq_true.mp hCheckAllS42 x hxmem
  simp only [beq_iff_eq] at hall
  generalize hL : (coverers4 1 (shell4 1) x).filter isGW41 = L at hall
  match L with
  | [z] =>
    have hzmem : z ∈ (coverers4 1 (shell4 1) x).filter isGW41 := by rw [hL]; simp
    rw [List.mem_filter] at hzmem
    have hzGW : Omega41 z := hzmem.2
    have hzcov : z ∈ coverers4 1 (shell4 1) x := hzmem.1
    simp only [coverers4, List.mem_filterMap, beq_iff_eq] at hzcov
    obtain ⟨d, hdmem, hdok⟩ := hzcov
    split at hdok
    · next hwtz =>
      injection hdok with hadd
      have hzd : leeDist4 x z ≤ 1 := by
        have hwd : wtL4 d = 1 := by
          have hall1 : (shell4 1).all (fun v => wtL4 v == 1) = true := by decide
          have := List.all_eq_true.mp hall1 d hdmem
          simpa using this
        have hsub : sub4 x z = (-d.1, -d.2.1, -d.2.2.1, -d.2.2.2) := by
          rcases x with ⟨x1,x2,x3,x4⟩; rcases d with ⟨d1,d2,d3,d4⟩
          rw [← hadd]; simp [add4, sub4]; refine ⟨by omega, by omega, by omega, by omega⟩
        simp only [leeDist4, hsub]
        rcases d with ⟨d1,d2,d3,d4⟩
        simp only [wtL4] at hwd ⊢
        simp at hwd ⊢
        omega
      refine ⟨z, hzGW, hzd, ?_⟩
      intro z' hz' hzd'
      have hwtz' : wtL4 z' = 3 := by
        unfold Omega41 isGW41 at hz'
        simp only [Bool.and_eq_true, beq_iff_eq] at hz'
        exact hz'.1
      have hmem' : z' ∈ (coverers4 1 (shell4 1) x).filter isGW41 := by
        rw [List.mem_filter]
        exact ⟨mem_coverers4 1 x z' hx hwtz' hzd', hz'⟩
      rw [hL] at hmem'
      simpa using hmem'
    · cases hdok
  | [] => simp at hall
  | _ :: _ :: _ => simp at hall

theorem exists_complete_covering_4_1 : ∃ Ω : Vec4 → Prop, IsCompleteCovering4 1 Ω := by
  refine ⟨Omega41, ?_, ?_⟩
  · intro z hz
    unfold Omega41 isGW41 at hz
    simp only [Bool.and_eq_true, beq_iff_eq] at hz
    exact hz.1
  · intro y u hy hu hgt
    have hx2 : wtL4 (add4 y u) = 2 := by
      rcases y with ⟨a, b, c, d⟩
      rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        (simp only [wtL4, add4] at hy hgt ⊢; omega)
    exact exists_unique_in_S42 (add4 y u) hx2

end LeeCompleteCovering4

end
