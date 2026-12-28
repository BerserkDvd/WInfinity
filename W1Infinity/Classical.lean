module

public import W1Infinity.Linear
public import W1Infinity.Scaling
public import W1Infinity.Counit

import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The classical limit: `w_{1+∞}`

At `ε₁ = ε₂ = 0` the operator products of the generators are, for every level `ψ`,

`u_s(z) u_t(w) ~ (s+t-2) u_{s+t-2}(w)/(z-w)² + (s-1) ∂u_{s+t-2}(w)/(z-w)`,

for `(s, t) ≠ (1, 1)` (`classical_zero`, `classical_one`, `classical_ge_two`), together with
`J(z)J(w) ~ ψ/(z-w)²` (`isCurrent_J`). This is the algebra `w_{1+∞}` of functions on the cylinder with the
Poisson bracket, with a central term in the `U(1)` current only.

By the linear degeneration only monomials with at most one letter occur. The rescaling of the
parameters fixes `ε₁ = ε₂ = 0` and multiplies `ψ`; this determines which derivatives and which powers
of `ψ` are possible. The remaining rational coefficients are found by commuting with `J₍₁₎`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.VOA W1Infinity.Fock VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact

namespace W1Inf

/-! ### Scaling weights over `ℚ[ψ]` -/

section Weights

open Polynomial (X)

/-- The unit `2` of `ℚ[ψ]`. -/
def twoUnit : (Polynomial ℚ)ˣ :=
  Units.map (algebraMap ℚ (Polynomial ℚ)).toMonoidHom (Units.mk0 (2 : ℚ) two_ne_zero)

theorem coe_twoUnit : (twoUnit : Polynomial ℚ) = Polynomial.C 2 := rfl

/-- `ψ ↦ 4ψ`. -/
def quadruple : Polynomial ℚ →+* Polynomial ℚ :=
  Polynomial.eval₂RingHom Polynomial.C (Polynomial.C 4 * X)

theorem quadruple_X : quadruple X = (twoUnit : Polynomial ℚ) ^ 2 * X := by
  unfold quadruple
  rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, coe_twoUnit, ← map_pow]
  norm_num

theorem coeff_quadruple (p : Polynomial ℚ) (j : ℕ) :
    (quadruple p).coeff j = p.coeff j * 4 ^ j := Polynomial.comp_C_mul_X_coeff

/-- The algebra at `ε₁ = ε₂ = 0` over `ℚ[ψ]`. -/
abbrev Cl : Type := W1Inf (Polynomial ℚ) 0 0 X

/-- The rescaling by `2` at `ε₁ = ε₂ = 0`. -/
def scaleTwo : VertexAlgHom (Polynomial ℚ) Cl
    (W1Inf (Polynomial ℚ) 0 0 ((twoUnit : Polynomial ℚ) ^ 2 * X)) :=
  (scaleHom 0 0 X twoUnit).comp (castParams (mul_zero _).symm (mul_zero _).symm rfl)

theorem scaleTwo_gen (s : ℕ) : scaleTwo (gen 0 0 X s) =
    ((twoUnit ^ s * twoUnit⁻¹ : (Polynomial ℚ)ˣ) : Polynomial ℚ) • gen 0 0 _ s := by
  unfold scaleTwo
  rw [hom_comp_apply, castParams_gen, scaleHom_gen]

/-- The scaling factor of a monomial. -/
def scaleFactor (m : WMonomial) : Polynomial ℚ :=
  ((wMonList m).map fun p => ((twoUnit ^ p.1 * twoUnit⁻¹ : (Polynomial ℚ)ˣ) : Polynomial ℚ)).prod

theorem scaleTwo_basis (m : WMonomial) :
    scaleTwo (basis m) = scaleFactor m • basis m := by
  rw [basis_eq_derivWord, basis_eq_derivWord]
  refine ((isVertexHom_of_hom scaleTwo).map_derivWord (gen 0 0 X) (wMonList m)).trans ?_
  have h : (fun s => scaleTwo.toLinearMap (gen 0 0 X s)) = fun s =>
      ((twoUnit ^ s * twoUnit⁻¹ : (Polynomial ℚ)ˣ) : Polynomial ℚ) •
        gen 0 0 ((twoUnit : Polynomial ℚ) ^ 2 * X) s := funext scaleTwo_gen
  rw [h, derivWord_smul fun s => ((twoUnit ^ s * twoUnit⁻¹ : (Polynomial ℚ)ˣ) : Polynomial ℚ)]
  rfl

/-- The structure constants are homogeneous under the rescaling. -/
theorem coeff_scaling (s t : ℕ) (n : ℤ) (m : WMonomial) :
    (prod (𝕜 := Polynomial ℚ) n (gen 0 0 X s : Cl) (gen 0 0 X t)).coeff m * scaleFactor m =
      ((twoUnit ^ s * twoUnit⁻¹ : (Polynomial ℚ)ˣ) : Polynomial ℚ) *
        ((twoUnit ^ t * twoUnit⁻¹ : (Polynomial ℚ)ˣ) : Polynomial ℚ) *
        quadruple ((prod (𝕜 := Polynomial ℚ) n (gen 0 0 X s : Cl) (gen 0 0 X t)).coeff m) := by
  classical
  set x := prod (𝕜 := Polynomial ℚ) n (gen 0 0 X s : Cl) (gen 0 0 X t) with hx
  -- the image under the rescaling, computed in two ways
  have h1 : scaleTwo x = (((twoUnit ^ s * twoUnit⁻¹ : (Polynomial ℚ)ˣ) : Polynomial ℚ) *
      ((twoUnit ^ t * twoUnit⁻¹ : (Polynomial ℚ)ˣ) : Polynomial ℚ)) •
      map quadruple (map_zero _) (map_zero _) quadruple_X x := by
    have h := (map_isVertexHom quadruple (map_zero _) (map_zero _) quadruple_X).map_prod n
      (gen 0 0 X s : Cl) (gen 0 0 X t)
    rw [map_gen, map_gen] at h
    rw [hx, h, VertexAlgHom.map_prod, scaleTwo_gen, scaleTwo_gen, map_smul, map_smul,
      LinearMap.smul_apply, smul_smul]
    congr 1
    exact mul_comm _ _
  have h2 : scaleTwo x = ∑ m ∈ x.coeff.support, (x.coeff m * scaleFactor m) •
      (basis m : W1Inf (Polynomial ℚ) 0 0 ((twoUnit : Polynomial ℚ) ^ 2 * X)) := by
    conv_lhs => rw [eq_sum_basis x, map_sum]
    exact Finset.sum_congr rfl fun m _ => by rw [map_smul, scaleTwo_basis, smul_smul]
  have h3 : (scaleTwo x).coeff m = x.coeff m * scaleFactor m := by
    rw [h2]
    have h4 := map_sum (coeffLinear (R := Polynomial ℚ) (ε₁ := 0) (ε₂ := 0)
      (ψ := (twoUnit : Polynomial ℚ) ^ 2 * X))
      (fun m => (x.coeff m * scaleFactor m) • basis m) x.coeff.support
    have h5 := congrArg (fun f : WMonomial →₀ Polynomial ℚ => f m) h4
    rw [Finsupp.finsetSum_apply] at h5
    refine h5.trans ?_
    have h6 : ∀ i ∈ x.coeff.support, (coeffLinear ((x.coeff i * scaleFactor i) •
        (basis i : W1Inf (Polynomial ℚ) 0 0 ((twoUnit : Polynomial ℚ) ^ 2 * X)))) m =
        if i = m then x.coeff m * scaleFactor m else 0 := by
      intro i _
      change (x.coeff i * scaleFactor i) * (Finsupp.single i (1 : Polynomial ℚ)) m = _
      by_cases hi : i = m
      · subst hi; rw [Finsupp.single_eq_same, mul_one, ite_eq_left rfl]
      · rw [Finsupp.single_eq_of_ne (Ne.symm hi), mul_zero, ite_eq_right hi]
    rw [Finset.sum_congr rfl h6, Finset.sum_ite_eq']
    split
    · rfl
    · rename_i h7; rw [Finsupp.notMem_support_iff.mp h7, zero_mul]
  rw [← h3, h1]
  rfl

end Weights

/-! ### The possible terms -/

section Terms

open Polynomial (X)

theorem twoUnit_mul_inv : (twoUnit : Polynomial ℚ) * ((twoUnit⁻¹ : (Polynomial ℚ)ˣ) : Polynomial ℚ) =
    1 := Units.mul_inv _

/-- A polynomial with `c(4ψ) 2^p = c(ψ) 2^q` contains `ψʲ` only for `2j + p = q`. -/
theorem exponent_eq {c : Polynomial ℚ} {p q : ℕ}
    (h : c * (twoUnit : Polynomial ℚ) ^ q = (twoUnit : Polynomial ℚ) ^ p * quadruple c) {j : ℕ}
    (hj : c.coeff j ≠ 0) : q = p + 2 * j := by
  have h1 := congrArg (fun f : Polynomial ℚ => f.coeff j) h
  simp only [coe_twoUnit, ← map_pow, Polynomial.coeff_mul_C, Polynomial.coeff_C_mul,
    coeff_quadruple] at h1
  have h2 : c.coeff j * (2 : ℚ) ^ q = c.coeff j * 2 ^ (p + 2 * j) := by
    rw [h1, pow_add, pow_mul]; ring
  exact Nat.pow_right_injective (le_refl 2) (by exact_mod_cast mul_left_cancel₀ hj h2)

/-- The coefficient of the vacuum has no constant term in `ψ`. -/
theorem vac_coeff_zero (s t n : ℕ) :
    ((prod (𝕜 := Polynomial ℚ) (n : ℤ) (gen 0 0 X s : Cl) (gen 0 0 X t)).coeff 0).coeff 0 = 0 := by
  have h := (map_isVertexHom (Polynomial.evalRingHom (0 : ℚ)) (map_zero _) (map_zero _)
    (show Polynomial.evalRingHom (0 : ℚ) X = 0 from Polynomial.eval_X)).map_prod n
      (gen 0 0 X s : Cl) (gen 0 0 X t)
  rw [map_gen, map_gen] at h
  have h1 := congrArg (fun y => y.coeff 0) h
  have h2 := vacCoeff_prod_gen (0 : ℚ) 0 s t n
  rw [Polynomial.coeff_zero_eq_eval_zero]
  exact h1.trans h2

/-- The terms of a singular product of two generators at `ε₁ = ε₂ = 0`. -/
theorem cl_terms {s t n : ℕ} {m : WMonomial}
    (hm : (prod (𝕜 := Polynomial ℚ) (n : ℤ) (gen 0 0 X s : Cl) (gen 0 0 X t)).coeff m ≠ 0) :
    (m = 0 ∧ n = 1 ∧ s = 0 ∧ t = 0) ∨
      ∃ v r, m = Finsupp.single (v, r) 1 ∧ n + r = 1 ∧ v + 1 = s + t ∧
        (prod (𝕜 := Polynomial ℚ) (n : ℤ) (gen 0 0 X s : Cl) (gen 0 0 X t)).coeff m =
          Polynomial.C (((prod (𝕜 := Polynomial ℚ) (n : ℤ) (gen 0 0 X s : Cl)
            (gen 0 0 X t)).coeff m).coeff 0) := by
  -- at most one letter
  have hcount : genCount m < 2 := by
    by_contra hc
    have h1 := pow_dvd_coeff (0 : Polynomial ℚ) 0 X (Int.natCast_nonneg n) s t m
    rw [mul_zero, zero_pow (by omega), zero_dvd_iff] at h1
    exact hm h1
  have hw := prod_mem_wt (gen_mem_wt (R := Polynomial ℚ) (ε₁ := 0) (ε₂ := 0) (ψ := X) s)
    (gen_mem_wt t) (n : ℤ) m hm
  have hscale := coeff_scaling s t n m
  set c := (prod (𝕜 := Polynomial ℚ) (n : ℤ) (gen 0 0 X s : Cl) (gen 0 0 X t)).coeff m with hc
  have hu := twoUnit_mul_inv
  obtain ⟨j, hj⟩ : ∃ j, c.coeff j ≠ 0 := by
    by_contra h
    push Not at h
    exact hm (by ext i; exact h i)
  rcases Nat.eq_zero_or_pos (genCount m) with h0 | hpos
  · -- the vacuum
    have hm0 := genCount_eq_zero h0
    left
    have hs : scaleFactor m = 1 := by
      unfold scaleFactor; rw [hm0, wMonList_zero, List.map_nil, List.prod_nil]
    have h2 : c * (twoUnit : Polynomial ℚ) ^ 2 =
        (twoUnit : Polynomial ℚ) ^ (s + t) * quadruple c := by
      rw [hs, mul_one, Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val,
        Units.val_pow_eq_pow_val] at hscale
      rw [pow_add]
      nth_rewrite 1 [hscale]
      linear_combination ((twoUnit : Polynomial ℚ) ^ s * (twoUnit : Polynomial ℚ) ^ t * quadruple c *
        ((twoUnit : Polynomial ℚ) * ((twoUnit⁻¹ : (Polynomial ℚ)ˣ) : Polynomial ℚ) + 1)) * hu
    have h3 := exponent_eq h2 hj
    rw [hm0, wMonWeight_zero] at hw
    push_cast at hw
    have hj0 : j ≠ 0 := by
      rintro rfl
      refine hj ?_
      rw [hc, hm0]; exact vac_coeff_zero s t n
    exact ⟨hm0, by omega, by omega, by omega⟩
  · -- one letter
    obtain ⟨⟨v, r⟩, hp⟩ := eq_single_of_genCount (by omega : genCount m = 1)
    right
    have hs : scaleFactor m =
        ((twoUnit ^ v * twoUnit⁻¹ : (Polynomial ℚ)ˣ) : Polynomial ℚ) := by
      unfold scaleFactor
      rw [hp, wMonList_single_one, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        mul_one]
    have h2 : c * (twoUnit : Polynomial ℚ) ^ (v + 1) =
        (twoUnit : Polynomial ℚ) ^ (s + t) * quadruple c := by
      rw [hs, Units.val_mul, Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val,
        Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val] at hscale
      rw [pow_add, pow_succ]
      linear_combination ((twoUnit : Polynomial ℚ) ^ 2) * hscale +
        ((twoUnit : Polynomial ℚ) ^ s * (twoUnit : Polynomial ℚ) ^ t * quadruple c *
          ((twoUnit : Polynomial ℚ) * ((twoUnit⁻¹ : (Polynomial ℚ)ˣ) : Polynomial ℚ) + 1) -
          c * (twoUnit : Polynomial ℚ) ^ (v + 1)) * hu
    have hwt : v + r + 1 + n = s + t + 1 := by
      rw [hp, wMonWeight_single] at hw
      push_cast at hw
      omega
    have h3 := exponent_eq h2 hj
    refine ⟨v, r, hp, by omega, by omega, ?_⟩
    -- the coefficient is constant
    ext i
    by_cases hi : c.coeff i = 0
    · rw [hi, Polynomial.coeff_C]
      split
      · rename_i h4; rw [← h4, hi]
      · rfl
    · have h4 := exponent_eq h2 hi
      have h5 : i = 0 := by omega
      rw [h5, Polynomial.coeff_C_zero]

end Terms

/-! ### The operator products over `ℚ[ψ]` -/

section Products

open Polynomial (X)

theorem coeff_ext {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₂ ψ : R} {x y : W1Inf R ε₁ ε₂ ψ}
    (h : ∀ m, x.coeff m = y.coeff m) : x = y := W1Inf.ext (Finsupp.ext h)

/-- No poles of order three or more. -/
theorem cl_ge_two (s t n : ℕ) (hn : 2 ≤ n) :
    prod (𝕜 := Polynomial ℚ) (n : ℤ) (gen 0 0 X s : Cl) (gen 0 0 X t) = 0 := by
  refine coeff_ext fun m => ?_
  by_contra hm
  rcases cl_terms hm with ⟨_, h, _⟩ | ⟨v, r, _, h, _⟩ <;> omega

/-- The product `u_{s+1}₍₁₎u_{t+1}` is a rational multiple of a generator, for `(s, t) ≠ (0, 0)`. -/
theorem exists_cl_one (s t : ℕ) (hst : 1 ≤ s + t) : ∃ α : ℚ,
    prod (𝕜 := Polynomial ℚ) 1 (gen 0 0 X s : Cl) (gen 0 0 X t) =
      Polynomial.C α • gen 0 0 X (s + t - 1) := by
  refine ⟨((prod (𝕜 := Polynomial ℚ) 1 (gen 0 0 X s : Cl) (gen 0 0 X t)).coeff
    (Finsupp.single (s + t - 1, 0) 1)).coeff 0, coeff_ext fun m => ?_⟩
  have key : ∀ m, (prod (𝕜 := Polynomial ℚ) 1 (gen 0 0 X s : Cl) (gen 0 0 X t)).coeff m ≠ 0 →
      m = Finsupp.single (s + t - 1, 0) 1 ∧
        (prod (𝕜 := Polynomial ℚ) 1 (gen 0 0 X s : Cl) (gen 0 0 X t)).coeff m = Polynomial.C
          (((prod (𝕜 := Polynomial ℚ) 1 (gen 0 0 X s : Cl) (gen 0 0 X t)).coeff m).coeff 0) := by
    intro m hm
    rcases cl_terms (n := 1) hm with ⟨_, _, h1, h2⟩ | ⟨v, r, h1, h2, h3, h4⟩
    · omega
    · have hr : r = 0 := by omega
      have hv : v = s + t - 1 := by omega
      exact ⟨by rw [h1, hr, hv], h4⟩
  rw [coeff_smul, gen_eq_basis (s + t - 1), coeff_basis, Finsupp.smul_apply, smul_eq_mul]
  by_cases hm : m = Finsupp.single (s + t - 1, 0) 1
  · rw [hm, Finsupp.single_eq_same, mul_one]
    by_cases h0 : (prod (𝕜 := Polynomial ℚ) 1 (gen 0 0 X s : Cl) (gen 0 0 X t)).coeff
        (Finsupp.single (s + t - 1, 0) 1) = 0
    · rw [h0]; simp
    · exact (key _ h0).2
  · rw [Finsupp.single_eq_of_ne hm, mul_zero]
    by_contra h0
    exact hm (key m h0).1

/-- The product `u₍₀₎u` is a rational multiple of the derivative of a generator. -/
theorem exists_cl_zero (s t : ℕ) (hst : 1 ≤ s + t) : ∃ β : ℚ,
    prod (𝕜 := Polynomial ℚ) 0 (gen 0 0 X s : Cl) (gen 0 0 X t) =
      Polynomial.C β • T (𝕜 := Polynomial ℚ) (gen 0 0 X (s + t - 1)) := by
  have hT : T (𝕜 := Polynomial ℚ) (gen 0 0 X (s + t - 1) : Cl) =
      basis (Finsupp.single (s + t - 1, 1) 1) := by
    rw [basis_eq_derivWord, wMonList_single_one, derivWord_cons, derivWord_nil, prod_neg_one_vac]
    rfl
  refine ⟨((prod (𝕜 := Polynomial ℚ) 0 (gen 0 0 X s : Cl) (gen 0 0 X t)).coeff
    (Finsupp.single (s + t - 1, 1) 1)).coeff 0, coeff_ext fun m => ?_⟩
  have key : ∀ m, (prod (𝕜 := Polynomial ℚ) 0 (gen 0 0 X s : Cl) (gen 0 0 X t)).coeff m ≠ 0 →
      m = Finsupp.single (s + t - 1, 1) 1 ∧
        (prod (𝕜 := Polynomial ℚ) 0 (gen 0 0 X s : Cl) (gen 0 0 X t)).coeff m = Polynomial.C
          (((prod (𝕜 := Polynomial ℚ) 0 (gen 0 0 X s : Cl) (gen 0 0 X t)).coeff m).coeff 0) := by
    intro m hm
    rcases cl_terms (n := 0) hm with ⟨_, h1, _⟩ | ⟨v, r, h1, h2, h3, h4⟩
    · omega
    · have hr : r = 1 := by omega
      have hv : v = s + t - 1 := by omega
      exact ⟨by rw [h1, hr, hv], h4⟩
  rw [hT, coeff_smul, coeff_basis, Finsupp.smul_apply, smul_eq_mul]
  by_cases hm : m = Finsupp.single (s + t - 1, 1) 1
  · rw [hm, Finsupp.single_eq_same, mul_one]
    by_cases h0 : (prod (𝕜 := Polynomial ℚ) 0 (gen 0 0 X s : Cl) (gen 0 0 X t)).coeff
        (Finsupp.single (s + t - 1, 1) 1) = 0
    · rw [h0]; simp
    · exact (key _ h0).2
  · rw [Finsupp.single_eq_of_ne hm, mul_zero]
    by_contra h0
    exact hm (key m h0).1

theorem smul_basis_eq_zero {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₂ ψ c : R} {m : WMonomial}
    (h : c • (basis m : W1Inf R ε₁ ε₂ ψ) = 0) : c = 0 := by
  have h1 := congrArg (fun y => y.coeff m) h
  change c * (Finsupp.single m (1 : R)) m = 0 at h1
  rwa [Finsupp.single_eq_same, mul_one] at h1

theorem C_smul_basis_inj {a b : ℚ} {m : WMonomial}
    (h : Polynomial.C a • (basis m : Cl) = Polynomial.C b • basis m) : a = b := by
  have h1 : Polynomial.C (a - b) • (basis m : Cl) = 0 := by
    rw [map_sub, sub_smul, h, sub_self]
  have h2 := smul_basis_eq_zero h1
  rw [Polynomial.C_eq_zero] at h2
  exact sub_eq_zero.mp h2

/-- `J₍₁₎u_{t+2} = (t+1) u_{t+1}`. -/
theorem cl_current_one (t : ℕ) : prod (𝕜 := Polynomial ℚ) 1 (gen 0 0 X 0 : Cl) (gen 0 0 X (t + 1)) =
    Polynomial.C ((t : ℚ) + 1) • gen 0 0 X t := by
  have h := current_gen (0 : Polynomial ℚ) 0 X (s := t + 1) (j := 0) (Nat.succ_pos t)
  rw [currCoeff_zero] at h
  simp only [Nat.cast_zero, zero_add, Nat.add_sub_cancel] at h
  refine h.trans ?_
  congr 1
  unfold lamOf
  rw [map_add, map_natCast, map_one]
  push_cast
  ring

/-- `J₍₁₎` acts on the products as a derivation. -/
theorem cl_current_prod (n s t : ℕ) :
    prod (𝕜 := Polynomial ℚ) 1 (gen 0 0 X 0 : Cl)
      (prod (𝕜 := Polynomial ℚ) (n : ℤ) (gen 0 0 X (s + 1)) (gen 0 0 X (t + 1))) =
      Polynomial.C ((t : ℚ) + 1) • prod (𝕜 := Polynomial ℚ) (n : ℤ) (gen 0 0 X (s + 1) : Cl)
        (gen 0 0 X t) +
      Polynomial.C ((s : ℚ) + 1) • prod (𝕜 := Polynomial ℚ) (n : ℤ) (gen 0 0 X s : Cl)
        (gen 0 0 X (t + 1)) := by
  have h := comm_formula_nat (R := Polynomial ℚ) (gen 0 0 X 0 : Cl) (gen 0 0 X (s + 1))
    (gen 0 0 X (t + 1)) 1 n
  have h0 : prod (𝕜 := Polynomial ℚ) ((0 : ℕ) : ℤ) (gen 0 0 X 0 : Cl) (gen 0 0 X (s + 1)) = 0 :=
    current_zero _ _ _ _
  have h1 : ∀ k : ℕ, prod (𝕜 := Polynomial ℚ) ((1 : ℕ) : ℤ) (gen 0 0 X 0 : Cl)
      (gen 0 0 X (k + 1)) = Polynomial.C ((k : ℚ) + 1) • gen 0 0 X k := cl_current_one
  have e : (1 : ℤ) + n - 1 = n := by ring
  rw [Finset.sum_range_succ, Finset.sum_range_one, h0, h1, h1, map_zero, LinearMap.zero_apply,
    smul_zero, zero_add, Nat.choose_self, Nat.cast_one, Nat.cast_one, one_smul, map_smul, map_smul,
    LinearMap.smul_apply, e] at h
  exact h

/-- `u₍₁₎u` is symmetric. -/
theorem cl_symm (s t : ℕ) : prod (𝕜 := Polynomial ℚ) 1 (gen 0 0 X s : Cl) (gen 0 0 X t) =
    prod (𝕜 := Polynomial ℚ) 1 (gen 0 0 X t : Cl) (gen 0 0 X s) := by
  rw [skew_formula]
  have hN : ∀ j : ℕ, 1 ≤ j → (intSign (Polynomial ℚ) (1 + 1 + j) * invFact (Polynomial ℚ) j) •
      ((T (𝕜 := Polynomial ℚ))^[j]) (prod (𝕜 := Polynomial ℚ) (1 + j) (gen 0 0 X t : Cl)
        (gen 0 0 X s)) = 0 := by
    intro j hj
    have e : (1 : ℤ) + j = ((1 + j : ℕ) : ℤ) := by push_cast; rfl
    have h0 : ∀ k : ℕ, ((T (𝕜 := Polynomial ℚ))^[k]) (0 : Cl) = 0 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, map_zero]
    rw [e, cl_ge_two t s (1 + j) (by omega), h0, smul_zero]
  rw [finiteSum_eq_sum_range hN, Finset.sum_range_one]
  have e : intSign (Polynomial ℚ) (1 + 1 + ((0 : ℕ) : ℤ)) = 1 := by simp [intSign]
  rw [e, invFact_zero, one_mul, one_smul, Function.iterate_zero_apply, Nat.cast_zero, add_zero]

/-- `u₍₁₎u` over `ℚ[ψ]`. -/
theorem cl_one (d : ℕ) : ∀ s t : ℕ, s + t = d + 1 →
    prod (𝕜 := Polynomial ℚ) 1 (gen 0 0 X s : Cl) (gen 0 0 X t) =
      Polynomial.C ((d : ℚ) + 1) • gen 0 0 X d := by
  induction d with
  | zero =>
    intro s t hst
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · obtain rfl : t = 0 + 1 := by omega
      exact cl_current_one 0
    · obtain rfl : s = 0 + 1 := by omega
      obtain rfl : t = 0 := by omega
      rw [cl_symm]; exact cl_current_one 0
  | succ d ih =>
    intro s t hst
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · obtain rfl : t = d + 1 + 1 := by omega
      exact cl_current_one (d + 1)
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · obtain rfl : s = d + 1 + 1 := by omega
      rw [cl_symm]; exact cl_current_one (d + 1)
    obtain ⟨s, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
    obtain ⟨t, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    obtain ⟨α, hα⟩ := exists_cl_one (s + 1) (t + 1) (by omega)
    have e : s + 1 + (t + 1) - 1 = d + 1 := by omega
    rw [e] at hα
    have h1 := cl_current_prod 1 s t
    rw [Nat.cast_one, hα, map_smul, cl_current_one, ih (s + 1) t (by omega),
      ih s (t + 1) (by omega), smul_smul, smul_smul, smul_smul, ← map_mul, ← map_mul, ← map_mul,
      ← add_smul, ← map_add] at h1
    have h2 := C_smul_basis_inj h1
    have h3 : ((s : ℚ) + t) = d := by exact_mod_cast (by omega : s + t = d)
    have h4 : α = (d : ℚ) + 1 + 1 := by
      have h5 : ((d : ℚ) + 1) ≠ 0 := by positivity
      refine mul_right_cancel₀ h5 (h2.trans ?_)
      rw [← h3]; ring
    rw [hα, h4]
    push_cast
    rfl

/-- `u₍₀₎u + (the exchanged product) = T(u₍₁₎u)`. -/
theorem cl_skew_zero (s t : ℕ) : prod (𝕜 := Polynomial ℚ) 0 (gen 0 0 X s : Cl) (gen 0 0 X t) =
    T (𝕜 := Polynomial ℚ) (prod (𝕜 := Polynomial ℚ) 1 (gen 0 0 X t : Cl) (gen 0 0 X s)) -
      prod (𝕜 := Polynomial ℚ) 0 (gen 0 0 X t : Cl) (gen 0 0 X s) := by
  rw [skew_formula]
  have hN : ∀ j : ℕ, 2 ≤ j → (intSign (Polynomial ℚ) (0 + 1 + j) * invFact (Polynomial ℚ) j) •
      ((T (𝕜 := Polynomial ℚ))^[j]) (prod (𝕜 := Polynomial ℚ) (0 + j) (gen 0 0 X t : Cl)
        (gen 0 0 X s)) = 0 := by
    intro j hj
    have h0 : ∀ k : ℕ, ((T (𝕜 := Polynomial ℚ))^[k]) (0 : Cl) = 0 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, map_zero]
    have e : (0 : ℤ) + j = ((j : ℕ) : ℤ) := by ring
    rw [e, cl_ge_two t s j hj, h0, smul_zero]
  rw [finiteSum_eq_sum_range hN, Finset.sum_range_succ, Finset.sum_range_one]
  have e0 : intSign (Polynomial ℚ) (0 + 1 + ((0 : ℕ) : ℤ)) = -1 := by simp [intSign]
  have e1 : intSign (Polynomial ℚ) (0 + 1 + ((1 : ℕ) : ℤ)) = 1 := by simp [intSign]
  have e2 : invFact (Polynomial ℚ) 1 = 1 := by unfold invFact; simp
  rw [e0, e1, invFact_zero, e2]
  simp only [Function.iterate_zero_apply, Function.iterate_one, Nat.cast_zero, Nat.cast_one,
    zero_add, mul_one, one_smul, neg_one_smul]
  abel

/-- `u₍₀₎u` over `ℚ[ψ]`. -/
theorem cl_zero (d : ℕ) : ∀ s t : ℕ, s + t = d + 1 →
    prod (𝕜 := Polynomial ℚ) 0 (gen 0 0 X s : Cl) (gen 0 0 X t) =
      Polynomial.C (s : ℚ) • T (𝕜 := Polynomial ℚ) (gen 0 0 X d) := by
  have hJ : ∀ t : ℕ, prod (𝕜 := Polynomial ℚ) 0 (gen 0 0 X 0 : Cl) (gen 0 0 X t) = 0 :=
    fun t => current_zero _ _ _ _
  have hJ' : ∀ d s : ℕ, s = d + 1 → prod (𝕜 := Polynomial ℚ) 0 (gen 0 0 X s : Cl) (gen 0 0 X 0) =
      Polynomial.C (s : ℚ) • T (𝕜 := Polynomial ℚ) (gen 0 0 X d) := by
    rintro d _ rfl
    rw [cl_skew_zero, hJ, sub_zero, cl_current_one, map_smul]
    push_cast; rfl
  induction d with
  | zero =>
    intro s t hst
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · rw [hJ, Nat.cast_zero, map_zero, zero_smul]
    · obtain rfl : t = 0 := by omega
      exact hJ' 0 s (by omega)
  | succ d ih =>
    intro s t hst
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · rw [hJ, Nat.cast_zero, map_zero, zero_smul]
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · exact hJ' (d + 1) s (by omega)
    obtain ⟨s, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
    obtain ⟨t, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    obtain ⟨β, hβ⟩ := exists_cl_zero (s + 1) (t + 1) (by omega)
    have e : s + 1 + (t + 1) - 1 = d + 1 := by omega
    rw [e] at hβ
    have h1 := cl_current_prod 0 s t
    have hJT : prod (𝕜 := Polynomial ℚ) 1 (gen 0 0 X 0 : Cl)
        (T (𝕜 := Polynomial ℚ) (gen 0 0 X (d + 1))) =
        Polynomial.C ((d : ℚ) + 1) • T (𝕜 := Polynomial ℚ) (gen 0 0 X d) := by
      rw [prod_T_right, cl_current_one, sub_self, hJ, smul_zero, add_zero, map_smul]
    have hT : T (𝕜 := Polynomial ℚ) (gen 0 0 X d : Cl) = basis (Finsupp.single (d, 1) 1) := by
      rw [basis_eq_derivWord, wMonList_single_one, derivWord_cons, derivWord_nil, prod_neg_one_vac]
      rfl
    rw [Nat.cast_zero, hβ, map_smul, hJT, ih (s + 1) t (by omega), ih s (t + 1) (by omega),
      smul_smul, smul_smul, smul_smul, ← map_mul, ← map_mul, ← map_mul, ← add_smul, ← map_add,
      hT] at h1
    have h2 := C_smul_basis_inj h1
    have h3 : ((s : ℚ) + t) = d := by exact_mod_cast (by omega : s + t = d)
    have h4 : β = ((s + 1 : ℕ) : ℚ) := by
      have h5 : ((d : ℚ) + 1) ≠ 0 := by positivity
      refine mul_right_cancel₀ h5 (h2.trans ?_)
      rw [← h3]; push_cast; ring
    rw [hβ, h4]

end Products

/-! ### The operator products over any base ring -/

section General

variable {R : Type*} [CommRing R] [Algebra ℚ R] (ψ : R)

/-- Specialization of `ψ`. -/
def clHom : Polynomial ℚ →+* R := Polynomial.eval₂RingHom (algebraMap ℚ R) ψ

theorem clHom_X : clHom ψ Polynomial.X = ψ := by
  unfold clHom; rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

theorem clHom_C (q : ℚ) : clHom ψ (Polynomial.C q) = algebraMap ℚ R q := by
  unfold clHom; rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]

/-- Transport of an identity from `ℚ[ψ]`. -/
theorem cl_transport (n : ℤ) (s t : ℕ) :
    map (clHom ψ) (map_zero _) (map_zero _) (clHom_X ψ)
      (prod (𝕜 := Polynomial ℚ) n (gen 0 0 Polynomial.X s) (gen 0 0 Polynomial.X t)) =
      prod (𝕜 := R) n (gen 0 0 ψ s) (gen 0 0 ψ t) := by
  rw [(map_isVertexHom _ _ _ _).map_prod, map_gen, map_gen]

/-- **Classical limit, double pole**: `u_{s+1}₍₁₎u_{t+1} = (s+t) u_{s+t}` at `ε₁ = ε₂ = 0`, for
`(s, t) ≠ (0, 0)`. -/
theorem classical_one {s t d : ℕ} (hst : s + t = d + 1) :
    prod (𝕜 := R) 1 (gen 0 0 ψ s) (gen 0 0 ψ t) = ((s : R) + t) • gen 0 0 ψ d := by
  rw [← cl_transport, cl_one d s t hst, map_smulₛₗ, map_gen, clHom_C, map_add, map_natCast, map_one]
  congr 1
  have h := congrArg (Nat.cast : ℕ → R) hst.symm
  push_cast at h
  exact h

/-- **Classical limit, simple pole**: `u_{s+1}₍₀₎u_{t+1} = s ∂u_{s+t}` at `ε₁ = ε₂ = 0`. -/
theorem classical_zero {s t d : ℕ} (hst : s + t = d + 1) :
    prod (𝕜 := R) 0 (gen 0 0 ψ s) (gen 0 0 ψ t) = (s : R) • T (𝕜 := R) (gen 0 0 ψ d) := by
  rw [← cl_transport, cl_zero d s t hst, map_smulₛₗ, (map_isVertexHom _ _ _ _).map_T, map_gen,
    clHom_C, map_natCast]

/-- **Classical limit**: there are no poles of order three or more. -/
theorem classical_ge_two (s t n : ℕ) (hn : 2 ≤ n) :
    prod (𝕜 := R) (n : ℤ) (gen 0 0 ψ s) (gen 0 0 ψ t) = 0 := by
  rw [← cl_transport, cl_ge_two s t n hn, map_zero]

end General

end W1Inf

end W1Infinity
