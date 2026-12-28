module

public import W1Infinity.UniquenessU1

import W1Infinity.VertexAlgebra.SymbolIdentity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Central charge `-2`: the field of weight four is composite

Let `τ` be a conformal vector of central charge `-2` in a vertex algebra, and let `w` be a primary vector of weight
three with `w₍₃₎w = 2μ τ`, `w₍₄₎w = 0`, `w₍₅₎w = -2μ/3`. Suppose that the field `w₍₁₎w` of weight four is a
combination of `ττ` and `∂²τ`, and that there is a relation of weight six:

    w₍₁₎w = μ ((8/3) ττ - ∂²τ/2),        8 τ ∂w - 12 ∂τ w = ∂³w.

Then `τ` and `w` have the operator products of `W_∞` with the central charge `-2`, the constant `μ` and every constant
`ρ` (`PrimaryThree.wInfinityOPE_of_composite`). Compare Linshaw, arXiv:1710.02275v5, (10.1) and Theorem 10.1(3).

*Proof.* The products of `w` with `ττ` and `∂²τ` follow from the products of `w` with `τ`. The constant `ρ` occurs in
`w₍₃₎(w₍₁₎w)` with the factor `c + 2 = 0`, and in `w₍₀₎(w₍₁₎w)` as a multiple of the relation of weight six.

The second part of this file is a form of the universal property of `W_{1+∞}` for vertex algebras that contain other
fields, for example fields that are charged under the current (`W1Inf.exists_hom_of_subalgebra`). It is enough that
the operator products hold in a subalgebra that commutes with the current `a`. One can take the vectors that commute
with `a` and on which the zero mode of the vector `τ` is the translation operator (`neutralPart`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.VOA VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V]

/-! ### The operator products -/

namespace PrimaryThree

variable {c : R} {τ w : V} (h : PrimaryThree R c τ w)
include h

/-- `w₍ₙ₎(ττ) = τ₍₋₁₎(w₍ₙ₎τ) + (n+2) w₍ₙ₋₂₎τ`. -/
private theorem w_ττ (n : ℤ) : prod (𝕜 := R) n w (prod (𝕜 := R) (-1) τ τ) =
    prod (𝕜 := R) (-1) τ (prod (𝕜 := R) n w τ) + ((n : R) + 2) • prod (𝕜 := R) (n - 2) w τ := by
  rw [h.mode_int, show n + -1 - 1 = n - 2 by ring]
  push_cast
  module

omit h in
/-- `w₍ₙ₎∂²τ = ∂²(w₍ₙ₎τ) + 2n ∂(w₍ₙ₋₁₎τ) + n(n-1) w₍ₙ₋₂₎τ`. -/
private theorem w_TTτ (n : ℤ) : prod (𝕜 := R) n w (T (𝕜 := R) (T (𝕜 := R) τ)) =
    T (𝕜 := R) (T (𝕜 := R) (prod (𝕜 := R) n w τ)) + (2 * (n : R)) • T (𝕜 := R) (prod (𝕜 := R) (n - 1) w τ) +
      ((n : R) * (n - 1)) • prod (𝕜 := R) (n - 2) w τ := by
  rw [prod_T_right, prod_T_right, prod_T_right, show n - 1 - 1 = n - 2 by ring, map_add, map_smul]
  push_cast
  module

/-- `w₍₋₁₎τ = τ₍₋₁₎w + ∂²w/2`. -/
private theorem w_mul_τ : prod (𝕜 := R) (-1) w τ =
    prod (𝕜 := R) (-1) τ w + half R • T (𝕜 := R) (T (𝕜 := R) w) := by
  have e := h.mode_int (-1) (-1) (vac (𝕜 := R))
  have e1 : T (𝕜 := R) (T (𝕜 := R) w) = (2 : R) • prod (𝕜 := R) (-3) w (vac (𝕜 := R)) := by
    rw [← prod_vac_neg_one (𝕜 := R) (T (𝕜 := R) (T (𝕜 := R) w)), prod_T_left, prod_T_left]
    norm_num
  rw [prod_vac_neg_one, prod_vac_neg_one, show (-1 + -1 - 1 : ℤ) = -3 by norm_num] at e
  rw [e, e1]
  push_cast
  match_scalars
  · ring
  · linear_combination -two_mul_half (R := R)

/-- `w₍₋₂₎τ = τ₍₋₁₎∂w`. -/
private theorem w_mul_τ' : prod (𝕜 := R) (-2) w τ = prod (𝕜 := R) (-1) τ (T (𝕜 := R) w) := by
  have e := h.mode_int (-2) (-1) (vac (𝕜 := R))
  rw [prod_vac_neg_one, prod_neg_two_vac] at e
  refine e.trans ?_
  push_cast
  module

/-- **A composite field of weight four.** Let `c = -2`. Suppose that `w₍₁₎w = μ ((8/3) ττ - ∂²τ/2)`, that the products
`w₍ₙ₎w`, `n ≥ 3`, are as expected, and that the relation `8 τ ∂w - 12 ∂τ w = ∂³w` holds. Then `τ` and `w` have the
operator products of `W_∞` with the constants `μ` and `ρ`, where `ρ` is arbitrary. -/
theorem wInfinityOPE_of_composite (hc : c = -2) {μ : R}
    (h1 : prod (𝕜 := R) 1 w w =
      μ • ((8 * third R) • prod (𝕜 := R) (-1) τ τ - half R • T (𝕜 := R) (T (𝕜 := R) τ)))
    (h3 : prod (𝕜 := R) 3 w w = (2 * μ) • τ) (h4 : prod (𝕜 := R) 4 w w = 0)
    (h5 : prod (𝕜 := R) 5 w w = (ratInv R 3 * (μ * c)) • vac (𝕜 := R))
    (h6 : ∀ n : ℕ, 6 ≤ n → prod (𝕜 := R) (n : ℤ) w w = 0)
    (hr : (8 : R) • prod (𝕜 := R) (-1) τ (T (𝕜 := R) w) - (12 : R) • prod (𝕜 := R) (-1) (T (𝕜 := R) τ) w =
      T (𝕜 := R) (T (𝕜 := R) (T (𝕜 := R) w))) (ρ : R) : WInfinityOPE R c μ ρ τ w := by
  have r2 := two_mul_half (R := R)
  have r3 := three_mul_third (R := R)
  have r5 := mul_ratInv R (n := 5) (by omega)
  have r15 := mul_ratInv R (n := 15) (by omega)
  push_cast at r5 r15
  have w1 := h.w_one
  have w0 := h.w_zero
  -- the products of `w` with `w₍₁₎w`
  have key : ∀ n : ℕ, prod (𝕜 := R) (n : ℤ) w (prod (𝕜 := R) 1 w w) =
      μ • ((8 * third R) • prod (𝕜 := R) (n : ℤ) w (prod (𝕜 := R) (-1) τ τ) -
        half R • prod (𝕜 := R) (n : ℤ) w (T (𝕜 := R) (T (𝕜 := R) τ))) := fun n => by
    rw [h1, map_smul, map_sub, map_smul, map_smul]
  have k3 : prod (𝕜 := R) 3 w (prod (𝕜 := R) 1 w w) = (31 * μ) • w := by
    have e := key 3
    have e1 : ((3 : ℕ) : ℤ) - 2 = 1 := by norm_num
    have e2 : ((3 : ℕ) : ℤ) - 1 = ((2 : ℕ) : ℤ) := by norm_num
    rw [h.w_ττ, w_TTτ, h.w_ge (n := 3) (by omega), e1, e2, h.w_ge (n := 2) le_rfl, w1] at e
    refine Eq.trans e ?_
    simp only [map_zero, smul_zero, zero_add]
    push_cast
    match_scalars
    linear_combination (40 * μ) * r3 - (9 * μ) * r2
  have k1 : prod (𝕜 := R) 1 w (prod (𝕜 := R) 1 w w) =
      μ • ((16 : R) • prod (𝕜 := R) (-1) τ w + half R • T (𝕜 := R) (T (𝕜 := R) w)) := by
    have e := key 1
    have e1 : ((1 : ℕ) : ℤ) - 2 = -1 := by norm_num
    have e2 : ((1 : ℕ) : ℤ) - 1 = 0 := by norm_num
    rw [h.w_ττ, w_TTτ, e1, e2] at e
    rw [Nat.cast_one, w1, w0, h.w_mul_τ] at e
    refine Eq.trans e ?_
    simp only [map_smul]
    push_cast
    match_scalars
    · linear_combination (16 * μ) * r3
    · linear_combination (8 * μ * half R) * r3
  have k0 : prod (𝕜 := R) 0 w (prod (𝕜 := R) 1 w w) =
      μ • ((32 * third R) • prod (𝕜 := R) (-1) τ (T (𝕜 := R) w) - T (𝕜 := R) (T (𝕜 := R) (T (𝕜 := R) w))) := by
    have e := key 0
    have e1 : ((0 : ℕ) : ℤ) - 2 = -2 := by norm_num
    rw [h.w_ττ, w_TTτ, e1, h.w_mul_τ', Nat.cast_zero, w0] at e
    refine Eq.trans e ?_
    simp only [map_smul]
    push_cast
    match_scalars
    · ring
    · linear_combination (-μ) * r2
    · ring
  refine ⟨h.T_zero, h.TT_one, h.TT_two, h.TT_three, h.TT_ge, h.TW_one, h.TW_ge, h3, h4, h5, h6, ?_, fun n hn => ?_, ?_⟩
  · rw [k3, hc]
    congr 1
    ring
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    have e1 : ((m + 4 : ℕ) : ℤ) - 2 = ((m + 2 : ℕ) : ℤ) := by push_cast; ring
    have e2 : ((m + 4 : ℕ) : ℤ) - 1 = ((m + 3 : ℕ) : ℤ) := by push_cast; ring
    rw [key, h.w_ττ, w_TTτ, e1, e2, h.w_ge (n := m + 4) (by omega), h.w_ge (n := m + 2) (by omega),
      h.w_ge (n := m + 3) (by omega)]
    simp only [map_zero, smul_zero, add_zero, sub_zero]
  · have t3 : third R = 5 * ratInv R 15 := by linear_combination (5 * ratInv R 15) * r3 - third R * r15
    have t5 : ratInv R 5 = 3 * ratInv R 15 := by linear_combination (3 * ratInv R 15) * r5 - ratInv R 5 * r15
    rw [k0, k1, hc, map_smul, map_add, map_smul, map_smul, T_prod, t3, t5]
    linear_combination (norm := skip) (8 * ratInv R 15 * μ - 12 * ratInv R 15 * ρ) • hr
    match_scalars
    · ring
    · linear_combination μ * r15 - (3 * ratInv R 15 * μ) * r2
    · ring

end PrimaryThree

/-! ### Homomorphisms from `W_{1+∞}` to algebras with charged fields -/

section Neutral

variable (R) in
/-- The vectors `v` that commute with `a` and on which the zero mode of `τ` is the translation operator: `a₍ₙ₎v = 0` for
`n ≥ 0`, and `τ₍₀₎v = ∂v`. -/
def neutralPart (a τ : V) : VertexSubalgebra R V where
  carrier := (commutantOf R a).carrier ⊓ LinearMap.eqLocus (prod (𝕜 := R) 0 τ) (T (𝕜 := R))
  proj_mem' p x hx := by
    cases p
    · rw [VertexAlgebra.proj_even_eq]; exact hx
    · rw [VertexAlgebra.odd_eq_zero]; exact zero_mem _
  vac_mem' := ⟨(commutantOf R a).vac_mem', by
    change prod (𝕜 := R) 0 τ (vac (𝕜 := R)) = T (𝕜 := R) (vac (𝕜 := R))
    rw [prod_vac_nonneg _ _ le_rfl, T_vac]⟩
  T_mem' {x} hx := ⟨(commutantOf R a).T_mem' hx.1, by
    have e : prod (𝕜 := R) 0 τ x = T (𝕜 := R) x := hx.2
    change prod (𝕜 := R) 0 τ (T (𝕜 := R) x) = T (𝕜 := R) (T (𝕜 := R) x)
    rw [prod_T_right, e, Int.cast_zero, zero_smul, add_zero]⟩
  prod_mem' n {x y} hx hy := ⟨(commutantOf R a).prod_mem' n hx.1 hy.1, by
    have e1 : prod (𝕜 := R) 0 τ x = T (𝕜 := R) x := hx.2
    have e2 : prod (𝕜 := R) 0 τ y = T (𝕜 := R) y := hy.2
    change prod (𝕜 := R) 0 τ (prod (𝕜 := R) n x y) = T (𝕜 := R) (prod (𝕜 := R) n x y)
    rw [prod_zero_leibniz, e1, e2, T_prod]⟩

/-- The definition of `neutralPart`. -/
theorem mem_neutralPart {a τ v : V} : v ∈ (neutralPart R a τ).carrier ↔
    (∀ n : ℕ, prod (𝕜 := R) (n : ℤ) a v = 0) ∧ prod (𝕜 := R) 0 τ v = T (𝕜 := R) v := Iff.rfl

/-- **Homomorphisms from `W_{1+∞}`.** Let `a` be a current of the invertible level `ψ` in a vertex algebra `V`, and
let `S` be a vertex subalgebra that commutes with `a`. If `S` contains vectors `τ`, `w` with the operator products of
`W_∞(ε₁, ε₂, ψ)`, then there is a homomorphism `W_{1+∞}(ε₁, ε₂, ψ) → V` that maps `J`, `T' = T - JJ/(2ψ)` and the
primary field `W` to `a`, `τ` and `w`. Other fields of `V` may be charged under `a`. -/
theorem W1Inf.exists_hom_of_subalgebra {ε₁ ε₂ : R} {ψ : Rˣ} {a : V} (ha : IsCurrent (R := R) a (ψ : R))
    {S : VertexSubalgebra R V} (hS : S.carrier ≤ (commutantOf R a).carrier) {τ w : S.carrier}
    (hO : WInfinityOPE R (centralCharge ε₁ ε₂ (ψ : R) - 1) (W1Inf.muOf ε₁ ε₂ ψ) (W1Inf.rhoOf ψ) τ w) :
    ∃ f : VertexAlgHom R (W1Inf R ε₁ ε₂ (ψ : R)) V, f (W1Inf.J ε₁ ε₂ (ψ : R)) = a ∧
      f (W1Inf.stressW ε₁ ε₂ ψ) = τ.1 ∧ f (W1Inf.primaryW ε₁ ε₂ ψ) = w.1 := by
  obtain ⟨g, ⟨e1, e2⟩, -⟩ := W1Inf.existsUnique_wInfty_hom hO
  let i : S.carrier →ₗ[R] (commutantOf R a).carrier := Submodule.inclusion hS
  have hi : IsVertexHom i := ⟨rfl, fun _ _ _ => rfl⟩
  refine ⟨W1Inf.homOfCommutant ha (hi.toHom.comp g), W1Inf.homOfCommutant_J ha _, ?_, ?_⟩
  · refine (W1Inf.homOfCommutant_coe ha _ (W1Inf.wT ε₁ ε₂ ψ)).trans ?_
    rw [hom_comp_apply, e1]
    rfl
  · refine (W1Inf.homOfCommutant_coe ha _ (W1Inf.wW ε₁ ε₂ ψ)).trans ?_
    rw [hom_comp_apply, e2]
    rfl

end Neutral

end W1Infinity
