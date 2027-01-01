module

@[expose] public section

set_option autoImplicit false

/-
Formal proof in pure-Init Lean 4.37.1 (zero external libraries, zero extra axioms)
of the nonexistence of complete coverings of the 4-dimensional Lee balls B^4(2) and B^4(3),
resolving the open question of Jing Zhang and Yue Zhou,
"On the Existence of Complete Coverings of Lee Spheres" (arXiv:2610.34805v1, Oct 2026).
-/

namespace LeeCompleteCovering4

/-- A lattice point in Z^4. -/
abbrev Vec4 := Int × Int × Int × Int

/-- Lee weight wt_L(x) = |x_1| + |x_2| + |x_3| + |x_4|. -/
def wtL4 (x : Vec4) : Nat :=
  x.1.natAbs + x.2.1.natAbs + x.2.2.1.natAbs + x.2.2.2.natAbs

/-- Vector addition in Z^4. -/
def add4 (x y : Vec4) : Vec4 :=
  (x.1 + y.1, x.2.1 + y.2.1, x.2.2.1 + y.2.2.1, x.2.2.2 + y.2.2.2)

/-- Vector subtraction in Z^4. -/
def sub4 (x y : Vec4) : Vec4 :=
  (x.1 - y.1, x.2.1 - y.2.1, x.2.2.1 - y.2.2.1, x.2.2.2 - y.2.2.2)

/-- Lee distance d_L(x, y) = wt_L(x - y). -/
def leeDist4 (x y : Vec4) : Nat :=
  wtL4 (sub4 x y)

/-- The set E_4 = {±e_1, ±e_2, ±e_3, ±e_4} of signed Lee unit vectors in Z^4. -/
def isSignedUnit4 (u : Vec4) : Prop :=
  u = (1, 0, 0, 0) ∨ u = (-1, 0, 0, 0) ∨
  u = (0, 1, 0, 0) ∨ u = (0, -1, 0, 0) ∨
  u = (0, 0, 1, 0) ∨ u = (0, 0, -1, 0) ∨
  u = (0, 0, 0, 1) ∨ u = (0, 0, 0, -1)

/-- Verbatim Definition 1.1 of Zhang & Zhou (arXiv:2610.34805v1):
    A set Omega subseteq Z^4 (represented as an arbitrary predicate `Ω : Vec4 → Prop`)
    is a complete covering of B^4(r) by its translates iff:
      (i)  wt_L(z) = 2*r + 1 for every z in Omega;
      (ii) for every y in S^4(r) and every u in E_4 with y + u not in B^4(r),
           there is a unique z in Omega such that y + u in B^4(r) + z. -/
def IsCompleteCovering4 (r : Nat) (Ω : Vec4 → Prop) : Prop :=
  (∀ z, Ω z → wtL4 z = 2 * r + 1) ∧
  (∀ y u, wtL4 y = r → isSignedUnit4 u → wtL4 (add4 y u) > r →
    ∃ z, Ω z ∧ leeDist4 (add4 y u) z ≤ r ∧
      ∀ z', Ω z' → leeDist4 (add4 y u) z' ≤ r → z' = z)

/-! ### Step 1: Shell equivalence (Proposition 2.2 direction needed) -/

private theorem shell_decompose4 (r : Nat) (x : Vec4) (hx : wtL4 x = r + 1) :
    ∃ y u, wtL4 y = r ∧ isSignedUnit4 u ∧ add4 y u = x := by
  rcases x with ⟨a, b, c, d⟩
  simp only [wtL4, add4, isSignedUnit4] at hx ⊢
  by_cases ha1 : a > 0
  · exact ⟨(a - 1, b, c, d), (1, 0, 0, 0), by simp; omega, Or.inl rfl, by simp⟩
  · by_cases ha2 : a < 0
    · exact ⟨(a + 1, b, c, d), (-1, 0, 0, 0), by simp; omega, Or.inr (Or.inl rfl), by simp; omega⟩
    · by_cases hb1 : b > 0
      · exact ⟨(a, b - 1, c, d), (0, 1, 0, 0), by simp; omega, Or.inr (Or.inr (Or.inl rfl)), by simp⟩
      · by_cases hb2 : b < 0
        · exact ⟨(a, b + 1, c, d), (0, -1, 0, 0), by simp; omega, Or.inr (Or.inr (Or.inr (Or.inl rfl))), by simp; omega⟩
        · by_cases hc1 : c > 0
          · exact ⟨(a, b, c - 1, d), (0, 0, 1, 0), by simp; omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by simp⟩
          · by_cases hc2 : c < 0
            · exact ⟨(a, b, c + 1, d), (0, 0, -1, 0), by simp; omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), by simp; omega⟩
            · by_cases hd1 : d > 0
              · exact ⟨(a, b, c, d - 1), (0, 0, 0, 1), by simp; omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), by simp⟩
              · exact ⟨(a, b, c, d + 1), (0, 0, 0, -1), by simp; omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))), by simp; omega⟩

theorem shell_unique_cover {r : Nat} {Ω : Vec4 → Prop} (hΩ : IsCompleteCovering4 r Ω)
    (x : Vec4) (hx : wtL4 x = r + 1) :
    ∃ z, Ω z ∧ wtL4 z = 2 * r + 1 ∧ leeDist4 x z ≤ r ∧
      ∀ z', Ω z' → leeDist4 x z' ≤ r → z' = z := by
  obtain ⟨y, u, hy, hu, hyu⟩ := shell_decompose4 r x hx
  have hgt : wtL4 (add4 y u) > r := by rw [hyu, hx]; omega
  obtain ⟨z, hzΩ, hzd, huniq⟩ := hΩ.2 y u hy hu hgt
  rw [hyu] at hzd huniq
  exact ⟨z, hzΩ, hΩ.1 z hzΩ, hzd, huniq⟩

/-! ### Step 2: B_4 coordinate-swap and sign-flip invariance -/

theorem completeCovering_of_iso {r : Nat} {Ω : Vec4 → Prop} (f : Vec4 → Vec4)
    (hinv : ∀ x, f (f x) = x)
    (hwt : ∀ x, wtL4 (f x) = wtL4 x)
    (hadd : ∀ x y, add4 (f x) (f y) = f (add4 x y))
    (hsub : ∀ x y, sub4 (f x) (f y) = f (sub4 x y))
    (hunit : ∀ u, isSignedUnit4 u → isSignedUnit4 (f u))
    (hΩ : IsCompleteCovering4 r Ω) :
    IsCompleteCovering4 r (fun z => Ω (f z)) := by
  constructor
  · intro z hz
    rw [← hwt z]
    exact hΩ.1 (f z) hz
  · intro y u hy hu hgt
    have hy' : wtL4 (f y) = r := by rw [hwt, hy]
    have hu' : isSignedUnit4 (f u) := hunit u hu
    have hgt' : wtL4 (add4 (f y) (f u)) > r := by rw [hadd, hwt]; exact hgt
    obtain ⟨z, hzΩ, hzd, huniq⟩ := hΩ.2 (f y) (f u) hy' hu' hgt'
    refine ⟨f z, ?_, ?_, ?_⟩
    · dsimp only; rw [hinv]; exact hzΩ
    · show wtL4 (sub4 (add4 y u) (f z)) ≤ r
      rw [← hwt (sub4 (add4 y u) (f z)), ← hsub, ← hadd, hinv]
      exact hzd
    · intro z' hz' hzd'
      have hzd'' : leeDist4 (add4 (f y) (f u)) (f z') ≤ r := by
        show wtL4 (sub4 (add4 (f y) (f u)) (f z')) ≤ r
        rw [hadd, hsub, hwt]
        exact hzd'
      have heq : f z' = z := huniq (f z') hz' hzd''
      calc z' = f (f z') := (hinv z').symm
           _  = f z      := by rw [heq]

def swap12 (x : Vec4) : Vec4 := (x.2.1, x.1, x.2.2.1, x.2.2.2)
def swap23 (x : Vec4) : Vec4 := (x.1, x.2.2.1, x.2.1, x.2.2.2)
def swap34 (x : Vec4) : Vec4 := (x.1, x.2.1, x.2.2.2, x.2.2.1)
def neg4   (x : Vec4) : Vec4 := (x.1, x.2.1, x.2.2.1, -x.2.2.2)

theorem cc_swap12 {r : Nat} {Ω : Vec4 → Prop} (hΩ : IsCompleteCovering4 r Ω) :
    IsCompleteCovering4 r (fun z => Ω (swap12 z)) :=
  completeCovering_of_iso swap12
    (fun ⟨_,_,_,_⟩ => rfl)
    (fun ⟨_,_,_,_⟩ => by simp [swap12, wtL4]; omega)
    (fun ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ => rfl)
    (fun ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ => rfl)
    (fun u hu => by rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [swap12, isSignedUnit4])
    hΩ

theorem cc_swap23 {r : Nat} {Ω : Vec4 → Prop} (hΩ : IsCompleteCovering4 r Ω) :
    IsCompleteCovering4 r (fun z => Ω (swap23 z)) :=
  completeCovering_of_iso swap23
    (fun ⟨_,_,_,_⟩ => rfl)
    (fun ⟨_,_,_,_⟩ => by simp [swap23, wtL4]; omega)
    (fun ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ => rfl)
    (fun ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ => rfl)
    (fun u hu => by rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [swap23, isSignedUnit4])
    hΩ

theorem cc_swap34 {r : Nat} {Ω : Vec4 → Prop} (hΩ : IsCompleteCovering4 r Ω) :
    IsCompleteCovering4 r (fun z => Ω (swap34 z)) :=
  completeCovering_of_iso swap34
    (fun ⟨_,_,_,_⟩ => rfl)
    (fun ⟨_,_,_,_⟩ => by simp [swap34, wtL4]; omega)
    (fun ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ => rfl)
    (fun ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ => rfl)
    (fun u hu => by rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [swap34, isSignedUnit4])
    hΩ

theorem cc_neg4 {r : Nat} {Ω : Vec4 → Prop} (hΩ : IsCompleteCovering4 r Ω) :
    IsCompleteCovering4 r (fun z => Ω (neg4 z)) :=
  completeCovering_of_iso neg4
    (fun ⟨a,b,c,d⟩ => by simp [neg4])
    (fun ⟨a,b,c,d⟩ => by simp [neg4, wtL4])
    (fun ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ => by simp [neg4, add4]; omega)
    (fun ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ => by simp [neg4, sub4]; omega)
    (fun u hu => by rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [neg4, isSignedUnit4])
    hΩ

/-! ### Step 3: Complete enumeration of S^4(t) and coverers of x in S^4(r+1) -/

def intRange (lo : Int) : Nat → List Int
  | 0 => []
  | n + 1 => lo :: intRange (lo + 1) n

theorem mem_intRange (lo : Int) : ∀ (n : Nat) (k : Int), lo ≤ k → k < lo + n → k ∈ intRange lo n
  | 0, k, h1, h2 => by omega
  | n + 1, k, h1, h2 => by
    simp only [intRange, List.mem_cons]
    by_cases heq : k = lo
    · exact Or.inl heq
    · exact Or.inr (mem_intRange (lo + 1) n k (by omega) (by omega))

def shell4 (t : Nat) : List Vec4 :=
  (intRange (-(t : Int)) (2 * t + 1)).flatMap fun a =>
    let r1 := t - a.natAbs
    (intRange (-(r1 : Int)) (2 * r1 + 1)).flatMap fun b =>
      let r2 := r1 - b.natAbs
      (intRange (-(r2 : Int)) (2 * r2 + 1)).flatMap fun c =>
        let r3 := r2 - c.natAbs
        if r3 = 0 then [(a, b, c, 0)]
        else [(a, b, c, -(r3 : Int)), (a, b, c, (r3 : Int))]

theorem mem_shell4 (t : Nat) (v : Vec4) (hv : wtL4 v = t) : v ∈ shell4 t := by
  rcases v with ⟨a, b, c, d⟩
  simp only [wtL4] at hv
  simp only [shell4, List.mem_flatMap]
  refine ⟨a, mem_intRange (-(t : Int)) (2 * t + 1) a (by omega) (by omega), ?_⟩
  refine ⟨b, mem_intRange (-((t - a.natAbs : Nat) : Int)) (2 * (t - a.natAbs) + 1) b (by omega) (by omega), ?_⟩
  refine ⟨c, mem_intRange (-((t - a.natAbs - b.natAbs : Nat) : Int)) (2 * (t - a.natAbs - b.natAbs) + 1) c (by omega) (by omega), ?_⟩
  by_cases h0 : t - a.natAbs - b.natAbs - c.natAbs = 0
  · simp [h0]; omega
  · simp only [h0, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
    by_cases hd : d < 0
    · left; simp; omega
    · right; simp; omega

def coverers4 (r : Nat) (sh : List Vec4) (x : Vec4) : List Vec4 :=
  sh.filterMap fun d =>
    let z := add4 x d
    if wtL4 z == 2 * r + 1 then some z else none

private theorem natAbs_tri (a b : Int) : b.natAbs ≤ a.natAbs + (b - a).natAbs := by omega
private theorem natAbs_sub_symm (a b : Int) : (b - a).natAbs = (a - b).natAbs := by omega

theorem mem_coverers4 (r : Nat) (x z : Vec4) (hx : wtL4 x = r + 1)
    (hz : wtL4 z = 2 * r + 1) (hd : leeDist4 x z ≤ r) :
    z ∈ coverers4 r (shell4 r) x := by
  let d := sub4 z x
  have hwd : wtL4 d = r := by
    rcases x with ⟨x1, x2, x3, x4⟩
    rcases z with ⟨z1, z2, z3, z4⟩
    simp only [d, sub4, wtL4, leeDist4] at hx hz hd ⊢
    have t1 := natAbs_tri x1 z1
    have t2 := natAbs_tri x2 z2
    have t3 := natAbs_tri x3 z3
    have t4 := natAbs_tri x4 z4
    have s1 := natAbs_sub_symm x1 z1
    have s2 := natAbs_sub_symm x2 z2
    have s3 := natAbs_sub_symm x3 z3
    have s4 := natAbs_sub_symm x4 z4
    omega
  have hadd : add4 x d = z := by
    rcases x with ⟨x1, x2, x3, x4⟩
    rcases z with ⟨z1, z2, z3, z4⟩
    simp only [d, sub4, add4, Prod.mk.injEq]
    refine ⟨by omega, by omega, by omega, by omega⟩
  simp only [coverers4, List.mem_filterMap]
  refine ⟨d, mem_shell4 r d hwd, ?_⟩
  simp [hadd, hz]

/-! ### Step 4: Verified exact-cover refutation tree checker -/

mutual
  inductive RefTree where
    | mk (x : Vec4) (steps : List RefStep) : RefTree

  inductive RefStep where
    | p (cIdx : Nat) (w : Vec4) : RefStep
    | b (sub : RefTree) : RefStep
end

def checkConflict (r : Nat) (chosen : List Vec4) (z : Vec4) (cIdx : Nat) (w : Vec4) : Bool :=
  match chosen[cIdx]? with
  | none => false
  | some c =>
    (z != c) && (wtL4 w == r + 1) && (leeDist4 w z ≤ r) && (leeDist4 w c ≤ r)

mutual
  def checkTree (r : Nat) (sh : List Vec4) (chosen : List Vec4) : RefTree → Bool
    | .mk x steps =>
      (wtL4 x == r + 1) && checkSteps r sh chosen (coverers4 r sh x) steps

  def checkSteps (r : Nat) (sh : List Vec4) (chosen : List Vec4) : List Vec4 → List RefStep → Bool
    | [], [] => true
    | z :: zs, .p cIdx w :: ss =>
      checkConflict r chosen z cIdx w && checkSteps r sh chosen zs ss
    | z :: zs, .b sub :: ss =>
      checkTree r sh (z :: chosen) sub && checkSteps r sh chosen zs ss
    | _, _ => false
end

theorem conflict_sound {r : Nat} {Ω : Vec4 → Prop} (hΩ : IsCompleteCovering4 r Ω)
    (chosen : List Vec4) (hch : ∀ c ∈ chosen, Ω c)
    (z : Vec4) (cIdx : Nat) (w : Vec4)
    (hok : checkConflict r chosen z cIdx w = true) :
    ¬ Ω z := by
  intro hzΩ
  unfold checkConflict at hok
  cases hc : chosen[cIdx]? with
  | none => simp [hc] at hok
  | some c =>
    simp [hc] at hok
    rcases hok with ⟨⟨⟨hne, hww⟩, hdz⟩, hdc⟩
    have hcΩ : Ω c := hch c (List.mem_of_getElem? hc)
    obtain ⟨u, _, _, _, huniq⟩ := shell_unique_cover hΩ w hww
    have h1 : z = u := huniq z hzΩ hdz
    have h2 : c = u := huniq c hcΩ hdc
    exact hne (h1.trans h2.symm)

mutual
  theorem checkTree_sound {r : Nat} {Ω : Vec4 → Prop} (hΩ : IsCompleteCovering4 r Ω)
      (chosen : List Vec4) (hch : ∀ c ∈ chosen, Ω c) :
      ∀ (t : RefTree), checkTree r (shell4 r) chosen t = true → False
    | .mk x steps, hok => by
      simp only [checkTree, Bool.and_eq_true, beq_iff_eq] at hok
      obtain ⟨hx, hsteps⟩ := hok
      obtain ⟨z, hzΩ, hzw, hzd, _⟩ := shell_unique_cover hΩ x hx
      have hmem : z ∈ coverers4 r (shell4 r) x := mem_coverers4 r x z hx hzw hzd
      exact checkSteps_sound hΩ chosen hch (coverers4 r (shell4 r) x) steps hsteps z hmem hzΩ

  theorem checkSteps_sound {r : Nat} {Ω : Vec4 → Prop} (hΩ : IsCompleteCovering4 r Ω)
      (chosen : List Vec4) (hch : ∀ c ∈ chosen, Ω c) :
      ∀ (zs : List Vec4) (ss : List RefStep),
        checkSteps r (shell4 r) chosen zs ss = true →
        ∀ z ∈ zs, ¬ Ω z
    | [], [], _, z, hmem, _ => by cases hmem
    | z0 :: zs, .p cIdx w :: ss, hok, z, hmem, hzΩ => by
      simp only [checkSteps, Bool.and_eq_true] at hok
      rcases List.mem_cons.mp hmem with rfl | htail
      · exact conflict_sound hΩ chosen hch z cIdx w hok.1 hzΩ
      · exact checkSteps_sound hΩ chosen hch zs ss hok.2 z htail hzΩ
    | z0 :: zs, .b sub :: ss, hok, z, hmem, hzΩ => by
      simp only [checkSteps, Bool.and_eq_true] at hok
      rcases List.mem_cons.mp hmem with rfl | htail
      · have hch' : ∀ c ∈ z :: chosen, Ω c := by
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc'
          · exact hzΩ
          · exact hch c hc'
        exact checkTree_sound hΩ (z :: chosen) hch' sub hok.1
      · exact checkSteps_sound hΩ chosen hch zs ss hok.2 z htail hzΩ
    | [], _ :: _, hok, _, _, _ => by simp [checkSteps] at hok
    | _ :: _, [], hok, _, _, _ => by simp [checkSteps] at hok
end

/-! ### Step 5: Canonical root reduction lemmas -/

theorem canon_root_4_2 {Ω : Vec4 → Prop} (hΩ : IsCompleteCovering4 2 Ω) :
    ∃ Ω', IsCompleteCovering4 2 Ω' ∧
      (Ω' (3, 1, 1, 0) ∨ Ω' (2, 2, 1, 0) ∨ Ω' (2, 1, 1, 1) ∨ Ω' (1, 1, 1, 2)) := by
  obtain ⟨⟨a, b, c, d⟩, hzΩ, hzw, hzd, _⟩ := shell_unique_cover hΩ (1, 1, 1, 0) (by decide)
  simp only [wtL4, leeDist4, sub4] at hzw hzd
  have ha0 : a ≥ 1 := by
    have t2 := natAbs_tri 1 b; have t3 := natAbs_tri 1 c; have t4 := natAbs_tri 0 d
    have s1 := natAbs_sub_symm 1 a; have s2 := natAbs_sub_symm 1 b; have s3 := natAbs_sub_symm 1 c; have s4 := natAbs_sub_symm 0 d
    omega
  have hb0 : b ≥ 1 := by
    have t1 := natAbs_tri 1 a; have t3 := natAbs_tri 1 c; have t4 := natAbs_tri 0 d
    have s1 := natAbs_sub_symm 1 a; have s2 := natAbs_sub_symm 1 b; have s3 := natAbs_sub_symm 1 c; have s4 := natAbs_sub_symm 0 d
    omega
  have hc0 : c ≥ 1 := by
    have t1 := natAbs_tri 1 a; have t2 := natAbs_tri 1 b; have t4 := natAbs_tri 0 d
    have s1 := natAbs_sub_symm 1 a; have s2 := natAbs_sub_symm 1 b; have s3 := natAbs_sub_symm 1 c; have s4 := natAbs_sub_symm 0 d
    omega
  -- Step A: make d >= 0 via neg4
  have hstep1 : ∃ Ω1, IsCompleteCovering4 2 Ω1 ∧ ∃ a1 b1 c1 d1,
      Ω1 (a1, b1, c1, d1) ∧ a1 ≥ 1 ∧ b1 ≥ 1 ∧ c1 ≥ 1 ∧ d1 ≥ 0 ∧ a1 + b1 + c1 + d1 = 5 := by
    by_cases hd0 : d ≥ 0
    · exact ⟨Ω, hΩ, a, b, c, d, hzΩ, by omega, by omega, by omega, hd0, by omega⟩
    · refine ⟨fun z => Ω (neg4 z), cc_neg4 hΩ, a, b, c, -d, ?_, by omega, by omega, by omega, by omega, by omega⟩
      simpa [neg4] using hzΩ
  obtain ⟨Ω1, hΩ1, a1, b1, c1, d1, hz1, ha1, hb1, hc1, hd1, hsum1⟩ := hstep1
  -- Step B: sort (a1, b1, c1) in descending order via swap12, swap23, swap12
  have hstep2 : ∃ Ω2, IsCompleteCovering4 2 Ω2 ∧ ∃ a2 b2 c2 d2,
      Ω2 (a2, b2, c2, d2) ∧ a2 ≥ b2 ∧ b2 ≥ 1 ∧ c2 ≥ 1 ∧ d2 ≥ 0 ∧ a2 + b2 + c2 + d2 = 5 := by
    by_cases h : a1 ≥ b1
    · exact ⟨Ω1, hΩ1, a1, b1, c1, d1, hz1, h, hb1, hc1, hd1, hsum1⟩
    · exact ⟨fun z => Ω1 (swap12 z), cc_swap12 hΩ1, b1, a1, c1, d1, hz1, by omega, ha1, hc1, hd1, by omega⟩
  obtain ⟨Ω2, hΩ2, a2, b2, c2, d2, hz2, hab2, hb2, hc2, hd2, hsum2⟩ := hstep2
  have hstep3 : ∃ Ω3, IsCompleteCovering4 2 Ω3 ∧ ∃ a3 b3 c3 d3,
      Ω3 (a3, b3, c3, d3) ∧ a3 ≥ 1 ∧ b3 ≥ c3 ∧ c3 ≥ 1 ∧ d3 ≥ 0 ∧ a3 + b3 + c3 + d3 = 5 ∧ (a3 ≥ b3 ∨ a3 ≥ c3) := by
    by_cases h : b2 ≥ c2
    · exact ⟨Ω2, hΩ2, a2, b2, c2, d2, hz2, by omega, h, hc2, hd2, hsum2, Or.inl hab2⟩
    · exact ⟨fun z => Ω2 (swap23 z), cc_swap23 hΩ2, a2, c2, b2, d2, hz2, by omega, by omega, hb2, hd2, by omega, Or.inr hab2⟩
  obtain ⟨Ω3, hΩ3, a3, b3, c3, d3, hz3, ha3, hbc3, hc3, hd3, hsum3, hor3⟩ := hstep3
  have hstep4 : ∃ Ω4, IsCompleteCovering4 2 Ω4 ∧ ∃ a4 b4 c4 d4,
      Ω4 (a4, b4, c4, d4) ∧ a4 ≥ b4 ∧ b4 ≥ c4 ∧ c4 ≥ 1 ∧ d4 ≥ 0 ∧ a4 + b4 + c4 + d4 = 5 := by
    by_cases h : a3 ≥ b3
    · exact ⟨Ω3, hΩ3, a3, b3, c3, d3, hz3, h, hbc3, hc3, hd3, hsum3⟩
    · exact ⟨fun z => Ω3 (swap12 z), cc_swap12 hΩ3, b3, a3, c3, d3, hz3, by omega, by omega, hc3, hd3, by omega⟩
  obtain ⟨Ω4, hΩ4, a4, b4, c4, d4, hz4, hab4, hbc4, hc4, hd4, hsum4⟩ := hstep4
  refine ⟨Ω4, hΩ4, ?_⟩
  have hcases : (a4, b4, c4, d4) = (3, 1, 1, 0) ∨ (a4, b4, c4, d4) = (2, 2, 1, 0) ∨
                (a4, b4, c4, d4) = (2, 1, 1, 1) ∨ (a4, b4, c4, d4) = (1, 1, 1, 2) := by
    have : (a4 = 3 ∧ b4 = 1 ∧ c4 = 1 ∧ d4 = 0) ∨
           (a4 = 2 ∧ b4 = 2 ∧ c4 = 1 ∧ d4 = 0) ∨
           (a4 = 2 ∧ b4 = 1 ∧ c4 = 1 ∧ d4 = 1) ∨
           (a4 = 1 ∧ b4 = 1 ∧ c4 = 1 ∧ d4 = 2) := by omega
    rcases this with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;> simp
  rcases hcases with h|h|h|h <;> rw [← h]
  · exact Or.inl hz4
  · exact Or.inr (Or.inl hz4)
  · exact Or.inr (Or.inr (Or.inl hz4))
  · exact Or.inr (Or.inr (Or.inr hz4))

theorem canon_root_4_3 {Ω : Vec4 → Prop} (hΩ : IsCompleteCovering4 3 Ω) :
    ∃ Ω', IsCompleteCovering4 3 Ω' ∧
      (Ω' (4, 1, 1, 1) ∨ Ω' (3, 2, 1, 1) ∨ Ω' (2, 2, 2, 1)) := by
  obtain ⟨⟨a, b, c, d⟩, hzΩ, hzw, hzd, _⟩ := shell_unique_cover hΩ (1, 1, 1, 1) (by decide)
  simp only [wtL4, leeDist4, sub4] at hzw hzd
  have hpos : a ≥ 1 ∧ b ≥ 1 ∧ c ≥ 1 ∧ d ≥ 1 ∧ a + b + c + d = 7 := by
    have t1 : a.natAbs ≤ 1 + (1 - a).natAbs := by omega
    have t2 : b.natAbs ≤ 1 + (1 - b).natAbs := by omega
    have t3 : c.natAbs ≤ 1 + (1 - c).natAbs := by omega
    have t4 : d.natAbs ≤ 1 + (1 - d).natAbs := by omega
    have e1 : a.natAbs = 1 + (1 - a).natAbs := by omega
    have e2 : b.natAbs = 1 + (1 - b).natAbs := by omega
    have e3 : c.natAbs = 1 + (1 - c).natAbs := by omega
    have e4 : d.natAbs = 1 + (1 - d).natAbs := by omega
    have p1 : a ≥ 1 := by omega
    have p2 : b ≥ 1 := by omega
    have p3 : c ≥ 1 := by omega
    have p4 : d ≥ 1 := by omega
    omega
  rcases hpos with ⟨ha0, hb0, hc0, hd0, hsum0⟩
  -- Sorting network for 4 elements: (1,2), (3,4), (1,3), (2,4), (2,3) -> using adjacent swaps:
  -- Bubble sort: pass 1: (1,2), (2,3), (3,4); pass 2: (1,2), (2,3); pass 3: (1,2)
  have s1 : ∃ Ω1, IsCompleteCovering4 3 Ω1 ∧ ∃ a1 b1 c1 d1,
      Ω1 (a1, b1, c1, d1) ∧ a1 ≥ b1 ∧ a1 ≥ 1 ∧ b1 ≥ 1 ∧ c1 ≥ 1 ∧ d1 ≥ 1 ∧ a1 + b1 + c1 + d1 = 7 := by
    by_cases h : a ≥ b
    · exact ⟨Ω, hΩ, a, b, c, d, hzΩ, h, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨fun z => Ω (swap12 z), cc_swap12 hΩ, b, a, c, d, hzΩ, by omega, by omega, by omega, by omega, by omega, by omega⟩
  obtain ⟨Ω1, hΩ1, a1, b1, c1, d1, hz1, _, ha1, hb1, hc1, hd1, hsum1⟩ := s1
  have s2 : ∃ Ω2, IsCompleteCovering4 3 Ω2 ∧ ∃ a2 b2 c2 d2,
      Ω2 (a2, b2, c2, d2) ∧ a2 ≥ c2 ∧ b2 ≥ c2 ∧ a2 ≥ 1 ∧ b2 ≥ 1 ∧ c2 ≥ 1 ∧ d2 ≥ 1 ∧ a2 + b2 + c2 + d2 = 7 := by
    by_cases h : b1 ≥ c1
    · exact ⟨Ω1, hΩ1, a1, b1, c1, d1, hz1, by omega, h, ha1, hb1, hc1, hd1, hsum1⟩
    · exact ⟨fun z => Ω1 (swap23 z), cc_swap23 hΩ1, a1, c1, b1, d1, hz1, by omega, by omega, ha1, hc1, hb1, hd1, by omega⟩
  obtain ⟨Ω2, hΩ2, a2, b2, c2, d2, hz2, hac2, hbc2, ha2, hb2, hc2, hd2, hsum2⟩ := s2
  have s3 : ∃ Ω3, IsCompleteCovering4 3 Ω3 ∧ ∃ a3 b3 c3 d3,
      Ω3 (a3, b3, c3, d3) ∧ a3 ≥ d3 ∧ b3 ≥ d3 ∧ c3 ≥ d3 ∧ a3 ≥ 1 ∧ b3 ≥ 1 ∧ c3 ≥ 1 ∧ d3 ≥ 1 ∧ a3 + b3 + c3 + d3 = 7 := by
    by_cases h : c2 ≥ d2
    · exact ⟨Ω2, hΩ2, a2, b2, c2, d2, hz2, by omega, by omega, h, ha2, hb2, hc2, hd2, hsum2⟩
    · exact ⟨fun z => Ω2 (swap34 z), cc_swap34 hΩ2, a2, b2, d2, c2, hz2, by omega, by omega, by omega, ha2, hb2, hd2, hc2, by omega⟩
  obtain ⟨Ω3, hΩ3, a3, b3, c3, d3, hz3, had3, hbd3, hcd3, ha3, hb3, hc3, hd3, hsum3⟩ := s3
  have s4 : ∃ Ω4, IsCompleteCovering4 3 Ω4 ∧ ∃ a4 b4 c4 d4,
      Ω4 (a4, b4, c4, d4) ∧ a4 ≥ b4 ∧ a4 ≥ d4 ∧ b4 ≥ d4 ∧ c4 ≥ d4 ∧ a4 ≥ 1 ∧ b4 ≥ 1 ∧ c4 ≥ 1 ∧ d4 ≥ 1 ∧ a4 + b4 + c4 + d4 = 7 := by
    by_cases h : a3 ≥ b3
    · exact ⟨Ω3, hΩ3, a3, b3, c3, d3, hz3, h, had3, hbd3, hcd3, ha3, hb3, hc3, hd3, hsum3⟩
    · exact ⟨fun z => Ω3 (swap12 z), cc_swap12 hΩ3, b3, a3, c3, d3, hz3, by omega, hbd3, had3, hcd3, hb3, ha3, hc3, hd3, by omega⟩
  obtain ⟨Ω4, hΩ4, a4, b4, c4, d4, hz4, hab4, had4, hbd4, hcd4, ha4, hb4, hc4, hd4, hsum4⟩ := s4
  have s5 : ∃ Ω5, IsCompleteCovering4 3 Ω5 ∧ ∃ a5 b5 c5 d5,
      Ω5 (a5, b5, c5, d5) ∧ b5 ≥ c5 ∧ (a5 ≥ b5 ∨ a5 ≥ c5) ∧ a5 ≥ d5 ∧ b5 ≥ d5 ∧ c5 ≥ d5 ∧ d5 ≥ 1 ∧ a5 + b5 + c5 + d5 = 7 := by
    by_cases h : b4 ≥ c4
    · exact ⟨Ω4, hΩ4, a4, b4, c4, d4, hz4, h, Or.inl hab4, had4, hbd4, hcd4, hd4, hsum4⟩
    · exact ⟨fun z => Ω4 (swap23 z), cc_swap23 hΩ4, a4, c4, b4, d4, hz4, by omega, Or.inr hab4, had4, hcd4, hbd4, hd4, by omega⟩
  obtain ⟨Ω5, hΩ5, a5, b5, c5, d5, hz5, hbc5, hor5, had5, hbd5, hcd5, hd5, hsum5⟩ := s5
  have s6 : ∃ Ω6, IsCompleteCovering4 3 Ω6 ∧ ∃ a6 b6 c6 d6,
      Ω6 (a6, b6, c6, d6) ∧ a6 ≥ b6 ∧ b6 ≥ c6 ∧ c6 ≥ d6 ∧ d6 ≥ 1 ∧ a6 + b6 + c6 + d6 = 7 := by
    by_cases h : a5 ≥ b5
    · exact ⟨Ω5, hΩ5, a5, b5, c5, d5, hz5, h, hbc5, hcd5, hd5, hsum5⟩
    · exact ⟨fun z => Ω5 (swap12 z), cc_swap12 hΩ5, b5, a5, c5, d5, hz5, by omega, by omega, by omega, hd5, by omega⟩
  obtain ⟨Ω6, hΩ6, a6, b6, c6, d6, hz6, hab6, hbc6, hcd6, hd6, hsum6⟩ := s6
  refine ⟨Ω6, hΩ6, ?_⟩
  have hcases : (a6, b6, c6, d6) = (4, 1, 1, 1) ∨ (a6, b6, c6, d6) = (3, 2, 1, 1) ∨
                (a6, b6, c6, d6) = (2, 2, 2, 1) := by
    have : (a6 = 4 ∧ b6 = 1 ∧ c6 = 1 ∧ d6 = 1) ∨
           (a6 = 3 ∧ b6 = 2 ∧ c6 = 1 ∧ d6 = 1) ∨
           (a6 = 2 ∧ b6 = 2 ∧ c6 = 2 ∧ d6 = 1) := by omega
    rcases this with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;> simp
  rcases hcases with h|h|h <;> rw [← h]
  · exact Or.inl hz6
  · exact Or.inr (Or.inl hz6)
  · exact Or.inr (Or.inr hz6)

end LeeCompleteCovering4

end
