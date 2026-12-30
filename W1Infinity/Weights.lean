module

public import VertexAlgebraTools.Basic.ConformalVectors
public import W1Infinity.Definition

import Mathlib.Tactic.Ring

/-!
# Conformal weights

The basis vector of a monomial `m` has weight `wMonWeight m = ∑ (s + r + 1)`. The space of weight
`d` is `W1Inf.wt d`, for `d : ℤ`. The products satisfy `V_a ₍ₙ₎ V_b ⊆ V_{a+b-n-1}`
(`W1Inf.prod_mem_wt`) and `T V_d ⊆ V_{d+1}`. The spaces of weight `0`, `1` and `2` are spanned by
the vacuum, by `J`, and by `TJ`, `J₍₋₁₎J`, `u₂`. The coefficient of the vacuum is the functional
`W1Inf.vacCoeff`; it vanishes on `T V`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools W1Infinity.Fock VertexSuperAlgebra

namespace W1Inf

variable {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₂ ψ : R}

theorem eq_sum_basis (x : W1Inf R ε₁ ε₂ ψ) :
    x = ∑ m ∈ x.coeff.support, x.coeff m • basis m := by
  have h := basis.linearCombination_repr x
  rw [Finsupp.linearCombination_apply] at h
  exact h.symm

variable (R ε₁ ε₂ ψ) in
/-- The space of conformal weight `d`. -/
def wt (d : ℤ) : Submodule R (W1Inf R ε₁ ε₂ ψ) where
  carrier := {x | ∀ m, x.coeff m ≠ 0 → (wMonWeight m : ℤ) = d}
  add_mem' {x y} hx hy m hm := by
    by_cases h : x.coeff m = 0
    · refine hy m fun h' => hm ?_
      change x.coeff m + y.coeff m = 0
      rw [h, h', add_zero]
    · exact hx m h
  zero_mem' m hm := absurd rfl hm
  smul_mem' c x hx m hm := hx m fun h => hm (by
    change c * x.coeff m = 0
    rw [h, mul_zero])

theorem mem_wt {d : ℤ} {x : W1Inf R ε₁ ε₂ ψ} :
    x ∈ wt R ε₁ ε₂ ψ d ↔ ∀ m, x.coeff m ≠ 0 → (wMonWeight m : ℤ) = d := Iff.rfl

theorem basis_mem_wt (m : WMonomial) : basis m ∈ wt R ε₁ ε₂ ψ (wMonWeight m) := by
  intro m' hm'
  rw [coeff_basis] at hm'
  by_cases h : m' = m
  · rw [h]
  · rw [Finsupp.single_eq_of_ne h] at hm'
    exact absurd rfl hm'

/-- Induction over the basis of a weight space. -/
theorem wt_induction {d : ℤ} {p : W1Inf R ε₁ ε₂ ψ → Prop} (h0 : p 0)
    (hadd : ∀ x y, p x → p y → p (x + y)) (hsmul : ∀ (c : R) x, p x → p (c • x))
    (hb : ∀ m : WMonomial, (wMonWeight m : ℤ) = d → p (basis m)) {x : W1Inf R ε₁ ε₂ ψ}
    (hx : x ∈ wt R ε₁ ε₂ ψ d) : p x := by
  rw [eq_sum_basis x]
  have key : ∀ s : Finset WMonomial, (∀ m ∈ s, (wMonWeight m : ℤ) = d) →
      p (∑ m ∈ s, x.coeff m • basis m) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; rw [Finset.sum_empty]; exact h0
    | insert a s ha ih =>
      intro hs
      rw [Finset.sum_insert ha]
      exact hadd _ _ (hsmul _ _ (hb a (hs a (Finset.mem_insert_self a s))))
        (ih fun m hm => hs m (Finset.mem_insert_of_mem hm))
  exact key _ fun m hm => hx m (Finsupp.mem_support_iff.mp hm)

theorem prod_basis_weight {n : ℤ} {m₁ m₂ m₃ : WMonomial}
    (h : (prod (𝕜 := R) n (basis m₁ : W1Inf R ε₁ ε₂ ψ) (basis m₂)).coeff m₃ ≠ 0) :
    (wMonWeight m₃ : ℤ) = wMonWeight m₁ + wMonWeight m₂ - n - 1 := by
  rw [prod_eq_product, product_basis, spec_coeff] at h
  exact latticeProd_weight fun h' => h (by rw [h', map_zero])

/-- The products add weights: `V_a ₍ₙ₎ V_b ⊆ V_{a+b-n-1}`. -/
theorem prod_mem_wt {a b : ℤ} {x y : W1Inf R ε₁ ε₂ ψ} (hx : x ∈ wt R ε₁ ε₂ ψ a)
    (hy : y ∈ wt R ε₁ ε₂ ψ b) (n : ℤ) : prod (𝕜 := R) n x y ∈ wt R ε₁ ε₂ ψ (a + b - n - 1) := by
  refine wt_induction (p := fun x => prod (𝕜 := R) n x y ∈ wt R ε₁ ε₂ ψ (a + b - n - 1))
    ?_ ?_ ?_ ?_ hx
  · rw [map_zero, LinearMap.zero_apply]; exact zero_mem _
  · intro u v hu hv; rw [map_add, LinearMap.add_apply]; exact add_mem hu hv
  · intro c u hu; rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ c hu
  · intro m hm
    refine wt_induction (p := fun y => prod (𝕜 := R) n (basis m) y ∈ wt R ε₁ ε₂ ψ (a + b - n - 1))
      ?_ ?_ ?_ ?_ hy
    · rw [map_zero]; exact zero_mem _
    · intro u v hu hv; rw [map_add]; exact add_mem hu hv
    · intro c u hu; rw [map_smul]; exact Submodule.smul_mem _ c hu
    · intro m' hm' m₃ h
      rw [prod_basis_weight h, hm, hm']

theorem wMonWeight_eq_zero {m : WMonomial} (h : wMonWeight m = 0) : m = 0 := by
  ext p
  have := apply_le_wMonWeight m p
  simpa using (by omega : m p = 0)

theorem eq_zero_of_wt_neg {d : ℤ} (hd : d < 0) {x : W1Inf R ε₁ ε₂ ψ} (hx : x ∈ wt R ε₁ ε₂ ψ d) :
    x = 0 := by
  apply W1Inf.ext
  ext m
  by_contra h
  have := hx m h
  omega

theorem prod_eq_zero_of_wt {a b n : ℤ} (h : a + b - n - 1 < 0) {x y : W1Inf R ε₁ ε₂ ψ}
    (hx : x ∈ wt R ε₁ ε₂ ψ a) (hy : y ∈ wt R ε₁ ε₂ ψ b) : prod (𝕜 := R) n x y = 0 :=
  eq_zero_of_wt_neg h (prod_mem_wt hx hy n)

theorem vac_mem_wt : vac (𝕜 := R) ∈ wt R ε₁ ε₂ ψ 0 := by
  rw [vac_eq_basis]
  have h := basis_mem_wt (R := R) (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ) 0
  rwa [wMonWeight_zero] at h

theorem T_mem_wt {d : ℤ} {x : W1Inf R ε₁ ε₂ ψ} (hx : x ∈ wt R ε₁ ε₂ ψ d) :
    T (𝕜 := R) x ∈ wt R ε₁ ε₂ ψ (d + 1) := by
  have h := prod_mem_wt hx vac_mem_wt (-2)
  rw [prod_neg_two_vac] at h
  have e : d + 0 - -2 - 1 = d + 1 := by ring
  rwa [e] at h

theorem gen_mem_wt (s : ℕ) : gen ε₁ ε₂ ψ s ∈ wt R ε₁ ε₂ ψ (s + 1) := by
  have h := basis_mem_wt (R := R) (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ) (Finsupp.single (s, 0) 1)
  rw [wMonWeight_single] at h
  have e : ((1 * (s + 0 + 1) : ℕ) : ℤ) = s + 1 := by push_cast; ring
  rwa [e] at h

/-! ### Homogeneous components -/

/-- The component of weight `d`. -/
def wtProj (d : ℤ) : W1Inf R ε₁ ε₂ ψ →ₗ[R] W1Inf R ε₁ ε₂ ψ where
  toFun x := ⟨x.coeff.filter fun m => (wMonWeight m : ℤ) = d⟩
  map_add' _ _ := W1Inf.ext Finsupp.filter_add
  map_smul' _ _ := W1Inf.ext Finsupp.filter_smul

theorem wtProj_coeff (d : ℤ) (x : W1Inf R ε₁ ε₂ ψ) (m : WMonomial) :
    (wtProj d x).coeff m = if (wMonWeight m : ℤ) = d then x.coeff m else 0 :=
  Finsupp.filter_apply _ _ _

theorem wtProj_mem (d : ℤ) (x : W1Inf R ε₁ ε₂ ψ) : wtProj d x ∈ wt R ε₁ ε₂ ψ d := by
  intro m hm
  rw [wtProj_coeff] at hm
  by_contra h
  exact hm (by rw [ite_eq_right h])

theorem wtProj_of_mem {d : ℤ} {x : W1Inf R ε₁ ε₂ ψ} (hx : x ∈ wt R ε₁ ε₂ ψ d) :
    wtProj d x = x := by
  apply W1Inf.ext
  ext m
  rw [wtProj_coeff]
  split
  · rfl
  · rename_i h
    by_contra h'
    exact h (hx m (Ne.symm h'))

theorem wtProj_of_mem_ne {d e : ℤ} (hde : d ≠ e) {x : W1Inf R ε₁ ε₂ ψ}
    (hx : x ∈ wt R ε₁ ε₂ ψ e) : wtProj d x = 0 := by
  apply W1Inf.ext
  ext m
  rw [wtProj_coeff]
  split
  · rename_i h
    by_contra h'
    exact hde (h.symm.trans (hx m h'))
  · rfl

/-- Every vector is a finite sum of homogeneous vectors. -/
theorem wt_decomp (x : W1Inf R ε₁ ε₂ ψ) :
    ∃ S : Finset ℤ, (∀ d ∉ S, wtProj d x = 0) ∧ x = ∑ d ∈ S, wtProj d x := by
  classical
  refine ⟨x.coeff.support.image fun m => (wMonWeight m : ℤ), fun d hd => ?_, ?_⟩
  · apply W1Inf.ext
    ext m
    rw [wtProj_coeff]
    split
    · rename_i h
      by_contra h'
      exact hd (Finset.mem_image.mpr ⟨m, Finsupp.mem_support_iff.mpr h', h⟩)
    · rfl
  · apply W1Inf.ext
    ext m
    have h1 : ∀ S : Finset ℤ, (∑ d ∈ S, wtProj d x).coeff m = ∑ d ∈ S, (wtProj d x).coeff m := by
      intro S
      have := map_sum (coeffLinear (R := R) (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ)) (fun d => wtProj d x) S
      have h2 := congrArg (fun f : WMonomial →₀ R => f m) this
      rw [Finsupp.finsetSum_apply] at h2
      exact h2
    rw [h1]
    simp only [wtProj_coeff]
    rw [Finset.sum_ite_eq]
    split
    · rfl
    · rename_i h
      by_contra h'
      exact h (Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.mpr h'))

/-- Induction over homogeneous vectors. -/
theorem homogeneous_induction {p : W1Inf R ε₁ ε₂ ψ → Prop} (h0 : p 0)
    (hadd : ∀ x y, p x → p y → p (x + y)) (hhom : ∀ (d : ℕ) x, x ∈ wt R ε₁ ε₂ ψ d → p x)
    (x : W1Inf R ε₁ ε₂ ψ) : p x := by
  classical
  obtain ⟨S, _, hS⟩ := wt_decomp x
  rw [hS]
  induction S using Finset.induction_on generalizing x with
  | empty => rw [Finset.sum_empty]; exact h0
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    refine hadd _ _ ?_ ?_
    · by_cases h : 0 ≤ a
      · obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le h
        exact hhom d _ (wtProj_mem _ _)
      · rw [eq_zero_of_wt_neg (by omega) (wtProj_mem a x)]; exact h0
    · have key : ∀ S : Finset ℤ, p (∑ d ∈ S, wtProj d x) := by
        intro S
        induction S using Finset.induction_on with
        | empty => rw [Finset.sum_empty]; exact h0
        | insert a S ha ih =>
          rw [Finset.sum_insert ha]
          refine hadd _ _ ?_ ih
          by_cases h : 0 ≤ a
          · obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le h
            exact hhom d _ (wtProj_mem _ _)
          · rw [eq_zero_of_wt_neg (by omega) (wtProj_mem a x)]; exact h0
      exact key S

/-- The grading in the sense of `ZGradedVA`: the degree is minus the conformal weight. -/
instance instZGradedVA : ZGradedVA R (W1Inf R ε₁ ε₂ ψ) where
  gradeProj d := wtProj (-d)
  gradeProj_comp d₁ d₂ a := by
    split
    · rename_i h; rw [h]; exact wtProj_of_mem (wtProj_mem _ _)
    · rename_i h; exact wtProj_of_mem_ne (by omega) (wtProj_mem _ _)
  grade_decomp a := by
    classical
    obtain ⟨S, h1, h2⟩ := wt_decomp a
    refine ⟨S.image fun d => -d, fun d hd => h1 _ fun h => hd ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨-d, h, neg_neg d⟩
    · rw [Finset.sum_image fun _ _ _ _ h => neg_injective h]
      simpa only [neg_neg] using h2
  gradeProj_proj d p a := by
    cases p
    · rw [VertexAlgebra.proj_even_eq, VertexAlgebra.proj_even_eq]
    · rw [VertexAlgebra.odd_eq_zero, VertexAlgebra.odd_eq_zero, map_zero]
  grade_vac := wtProj_of_mem (by rw [neg_zero]; exact vac_mem_wt)
  grade_T d a := wtProj_of_mem (by
    have h := T_mem_wt (wtProj_mem (-d) a)
    have e : -d + 1 = -(d - 1) := by ring
    rwa [e] at h)
  grade_prod d₁ d₂ n a b := wtProj_of_mem (by
    have h := prod_mem_wt (wtProj_mem (-d₁) a) (wtProj_mem (-d₂) b) n
    have e : -d₁ + -d₂ - n - 1 = -(d₁ + d₂ + n + 1) := by ring
    rwa [e] at h)

/-! ### The vacuum functional -/

variable (R ε₁ ε₂ ψ) in
/-- The coefficient of the vacuum. -/
def vacCoeff : W1Inf R ε₁ ε₂ ψ →ₗ[R] R where
  toFun x := x.coeff 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem vacCoeff_apply (x : W1Inf R ε₁ ε₂ ψ) : vacCoeff R ε₁ ε₂ ψ x = x.coeff 0 := rfl

@[simp] theorem vacCoeff_vac : vacCoeff R ε₁ ε₂ ψ (vac (𝕜 := R)) = 1 := by
  rw [vac_eq_basis, vacCoeff_apply, coeff_basis, Finsupp.single_eq_same]

theorem vacCoeff_of_wt {d : ℤ} (hd : d ≠ 0) {x : W1Inf R ε₁ ε₂ ψ} (hx : x ∈ wt R ε₁ ε₂ ψ d) :
    vacCoeff R ε₁ ε₂ ψ x = 0 := by
  by_contra h
  have := hx 0 h
  rw [wMonWeight_zero] at this
  exact hd (by simpa using this.symm)

theorem vacCoeff_T (x : W1Inf R ε₁ ε₂ ψ) : vacCoeff R ε₁ ε₂ ψ (T (𝕜 := R) x) = 0 := by
  induction x using homogeneous_induction with
  | h0 => rw [map_zero, map_zero]
  | hadd x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | hhom d x hx => exact vacCoeff_of_wt (by omega) (T_mem_wt hx)

/-- The space of weight zero is spanned by the vacuum. -/
theorem eq_smul_vac {x : W1Inf R ε₁ ε₂ ψ} (hx : x ∈ wt R ε₁ ε₂ ψ 0) :
    x = vacCoeff R ε₁ ε₂ ψ x • vac (𝕜 := R) := by
  refine wt_induction (p := fun x => x = vacCoeff R ε₁ ε₂ ψ x • vac (𝕜 := R)) ?_ ?_ ?_ ?_ hx
  · rw [map_zero, zero_smul]
  · intro x y hx hy; rw [map_add, add_smul, ← hx, ← hy]
  · intro c x hx; rw [map_smul, smul_eq_mul, mul_smul, ← hx]
  · intro m hm
    have h0 : m = 0 := wMonWeight_eq_zero (by omega)
    subst h0
    rw [← vac_eq_basis, vacCoeff_vac, one_smul]

/-! ### Weights one and two -/

theorem wMonWeight_eq_one {m : WMonomial} (h : wMonWeight m = 1) : m = Finsupp.single (0, 0) 1 := by
  have h1 : ∀ p : ℕ × ℕ, p ≠ (0, 0) → m p = 0 := by
    intro p hp
    by_contra h'
    have h2 := mem_support_wMonWeight_le (Finsupp.mem_support_iff.mpr h')
    have h3 : 1 ≤ m p := Nat.pos_of_ne_zero h'
    have h4 : 2 ≤ p.1 + p.2 + 1 := by
      rcases p with ⟨a, b⟩
      by_contra h5
      exact hp (by ext <;> simp <;> simp at h5 <;> omega)
    have h5 : 1 * 2 ≤ m p * (p.1 + p.2 + 1) := Nat.mul_le_mul h3 h4
    omega
  have h2 : m = Finsupp.single (0, 0) (m (0, 0)) := by
    ext p
    by_cases hp : p = (0, 0)
    · rw [hp, Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne hp, h1 p hp]
  rw [h2, wMonWeight_single] at h
  rw [h2]
  congr 1
  omega

variable (ε₁ ε₂ ψ) in
/-- The current `J = u₁`. -/
abbrev J : W1Inf R ε₁ ε₂ ψ := gen ε₁ ε₂ ψ 0

theorem J_mem_wt : J ε₁ ε₂ ψ ∈ wt R ε₁ ε₂ ψ 1 := by
  have h := gen_mem_wt (R := R) (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ) 0
  simpa using h

/-- The space of weight one is spanned by `J`. -/
theorem exists_smul_J {x : W1Inf R ε₁ ε₂ ψ} (hx : x ∈ wt R ε₁ ε₂ ψ 1) :
    ∃ c : R, x = c • J ε₁ ε₂ ψ := by
  refine wt_induction (p := fun x => ∃ c : R, x = c • J ε₁ ε₂ ψ) ?_ ?_ ?_ ?_ hx
  · exact ⟨0, by rw [zero_smul]⟩
  · rintro x y ⟨a, ha⟩ ⟨b, hb⟩; exact ⟨a + b, by rw [ha, hb, add_smul]⟩
  · rintro c x ⟨a, ha⟩; exact ⟨c * a, by rw [ha, mul_smul]⟩
  · intro m hm
    rw [wMonWeight_eq_one (by omega : wMonWeight m = 1)]
    exact ⟨1, by rw [one_smul]; rfl⟩

end W1Inf

end W1Infinity
