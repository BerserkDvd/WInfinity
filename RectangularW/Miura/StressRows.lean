module

public import VertexAlgebraTools.Algebra.ConstantMatrices
public import VertexAlgebraTools.Basic.EvenAlgebras

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The products of a conformal vector with the coefficients of a Miura operator

This file has the operator products of conformal vectors with matrices of fields in two normalizations, and the relation
between them. The fields are vectors of a vertex superalgebra. No signs occur in the formulas, so they are used for
matrices without odd indices and in `RectangularW.Super`. Let `[x]ₖ = x(x-1)⋯(x-k+1)`.

**1. The coefficients of a Miura operator.** Let `U₀ = 1, U₁, U₂, …` be the matrices of the coefficients of a Miura
operator `∑ₛ (-1)ˢ Uₛ (α∂)^(l-s)` of the order `l`. The structure `StressRows α κ l μ P U` says that a vector `P` has
the following products with them:

* `P₍₀₎Uₛ = κ ∂Uₛ` and `P₍₁₎Uₛ = κ s Uₛ`. So if `κ` is invertible and `P/κ` is a conformal vector, then `Uₛ` has the
  conformal weight `s`.
* `P₍ₘ₊₂₎U_{t+m+1} = κ (-α)ᵐ [l - t]ₘ₊₁ (α (l - t - m - 1) - μ (m + 2)) U_t` for `m, t ≥ 0`. The number `μ` is a
  background charge.
* `P₍ₙ₎Uₛ = 0` for `n > s + 1`.

These products are determined by induction on the number of factors. The product of a factor `α∂ - J` with the operator
has the coefficients `Uₛ₊₁ + J Uₛ - α ∂Uₛ`. Let `J` be a matrix of fields that commute with the entries of the `Uₛ`, and
let `P` act on the entries of `J` as `κ` times a conformal vector for which they have the weight one, with
`P₍₂₎J^{ab} = 2κ(αl - μ) δ_{ab}|0⟩`. If `P` has the products `StressRows` with the `Uₛ`, then it has these products with
the coefficients of the new operator, which has the order `l + 1` (`StressRows.succ`). The operator without factors is
`StressRows.nil`.

**2. The generators of `W_{1+∞}` with matrix coefficients.** Let `u₀, u₁, u₂, …` be matrices of fields, and put
`λ = ε₁c`. The structure `StressOPE ε₁ ε₃ c ε₂ x P u` says that the vector `P` has the products of `ε₂T` with the
generators, where `T` is the conformal vector of `W_{1+∞}`:

* `P₍₀₎uₛ = ε₂ ∂uₛ` and `P₍₁₎uₛ = ε₂ (s + 1) uₛ`;
* `P₍ₘ₊₂₎u_{r+m+1} = ε₂ ½ (-ε₃)ᵐ⁺¹ [λ - (r + 1)]ₘ₊₁ (m(λ + 1) + 2(r + 1)) u_r` for `m, r ≥ 0`;
* `P₍ₛ₊₂₎uₛ^{ab} = ε₂ ½ (-ε₃)ˢ⁺¹ s(λ + 1) c [λ - 1]ₛ δ_{ab}|0⟩`, and `P₍ₙ₎uₛ = 0` for `n > s + 2`;
* `P₍₁₎P = 2ε₂ P`, `P₍₃₎P = ε₂ (x/2)|0⟩` and `P₍ₙ₎P = 0` for `n ≥ 4`. So `x` is `ε₂` times the central charge.

The numbers `ε₂` and `x` are parameters here. Their values, which depend on the number of matrix indices, are in
`RectangularW.Stress` and `RectangularW.Super.Stress`.

* `StressRows.stressOPE`: the products for a Miura operator with the background charge `μ = α(l - 1)/2` give the
  products of the normalized fields `uₛ = ε₁ˢ Uₛ₊₁` with the vector `-ε₁P`, if `ε₁α = ε₃` and `ε₁c = l`. Here
  `ε₂ = -ε₁κ`.
* `StressOPE.map`, `StressOPE.of_family`: homomorphisms preserve these products, and the products can be checked on the
  images under a family of homomorphisms that separates the vectors.
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V] {I : Type*}

/-- **The products of `κ` times a conformal vector with the coefficients `Uₛ` of a Miura operator** of the order `l`
with the parameter `α`. The number `μ` is the background charge of the conformal vector. -/
structure StressRows (α κ l μ : R) (P : V) (U : ℕ → I → I → V) : Prop where
  /-- The operator `P₍₀₎` is `κ ∂` on the coefficients. -/
  prod_zero : ∀ (s : ℕ) (a b : I), prod (𝕜 := R) 0 P (U s a b) = κ • T (𝕜 := R) (U s a b)
  /-- The coefficient `Uₛ` has the weight `s`. -/
  prod_one : ∀ (s : ℕ) (a b : I), prod (𝕜 := R) 1 P (U s a b) = (κ * s) • U s a b
  /-- The poles of order at least three. -/
  prod_succ_succ : ∀ (t m : ℕ) (a b : I), prod (𝕜 := R) ((m + 2 : ℕ) : ℤ) P (U (t + m + 1) a b) =
    (κ * ((-α) ^ m * descPoch (l - t) (m + 1) * (α * (l - t - (m + 1)) - μ * (m + 2)))) • U t a b
  /-- There are no poles of higher order. -/
  prod_of_lt : ∀ {s n : ℕ}, s + 1 < n → ∀ a b : I, prod (𝕜 := R) (n : ℤ) P (U s a b) = 0

namespace StressRows

variable {α κ l μ : R} {P P' : V} {U U' : ℕ → I → I → V}

/-- The statement depends only on the products `P₍ₙ₎Uₛ` with `n ≥ 0`. -/
theorem congr (H : StressRows α κ l μ P U) (h : ∀ (s n : ℕ) (a b : I),
    prod (𝕜 := R) (n : ℤ) P' (U s a b) = prod (𝕜 := R) (n : ℤ) P (U s a b)) : StressRows α κ l μ P' U where
  prod_zero s a b := (h s 0 a b).trans (H.prod_zero s a b)
  prod_one s a b := (h s 1 a b).trans (H.prod_one s a b)
  prod_succ_succ t m a b := (h _ _ a b).trans (H.prod_succ_succ t m a b)
  prod_of_lt hn a b := (h _ _ a b).trans (H.prod_of_lt hn a b)

variable [DecidableEq I]

/-- The operator without factors: `U₀ = 1`, all other coefficients vanish, and `P = 0`. -/
theorem nil (h0 : ∀ a b, U 0 a b = dl R a b • vac (𝕜 := R)) (h1 : ∀ s a b, U (s + 1) a b = 0) :
    StressRows α κ 0 μ 0 U where
  prod_zero s a b := by
    rw [map_zero, LinearMap.zero_apply]
    rcases s with _ | s
    · rw [h0, map_smul, T_vac, smul_zero, smul_zero]
    · rw [h1, map_zero, smul_zero]
  prod_one s a b := by
    rw [map_zero, LinearMap.zero_apply]
    rcases s with _ | s
    · rw [Nat.cast_zero, mul_zero, zero_smul]
    · rw [h1, smul_zero]
  prod_succ_succ t m a b := by
    rw [map_zero, LinearMap.zero_apply]
    rcases t with _ | t
    · rw [Nat.cast_zero, sub_zero, VertexAlgebraTools.descPoch_succ_left, zero_mul, mul_zero, zero_mul, mul_zero,
        zero_smul]
    · rw [h1, smul_zero]
  prod_of_lt _ a b := by rw [map_zero, LinearMap.zero_apply]

/-- **One more factor.** Let the matrices `Uₛ'` be the coefficients of the product of a factor `α∂ - J` with the
operator that has the coefficients `Uₛ`, where the entries of `J` commute with those of the `Uₛ`. Let the vector `P` act
on products with the entries of `J` by
`P₍ₙ₎(J^{ab}₍₋₁₎y) = J^{ab}₍₋₁₎(P₍ₙ₎y) + κ J^{ab}₍ₙ₋₂₎y + 2κ(αl - μ) δ_{ab} δ_{n,2} y`. If `P` has the products
`StressRows` with the `Uₛ` for the order `l`, then it has these products with the `Uₛ'` for the order `l + 1`. -/
theorem succ [Fintype I] {J : I → I → V} (H : StressRows α κ l μ P U) (h0 : ∀ a b, U 0 a b = dl R a b • vac (𝕜 := R))
    (h0' : ∀ a b, U' 0 a b = dl R a b • vac (𝕜 := R)) (h1 : ∀ s a b, U' (s + 1) a b =
      U (s + 1) a b + ∑ e, prod (𝕜 := R) (-1) (J a e) (U s e b) - α • T (𝕜 := R) (U s a b))
    (hJ : ∀ (s : ℕ) (a b c d : I) (n : ℕ), prod (𝕜 := R) (n : ℤ) (J a b) (U s c d) = 0)
    (hP : ∀ (a b : I) (n : ℤ) (y : V), prod (𝕜 := R) n P (prod (𝕜 := R) (-1) (J a b) y) =
      prod (𝕜 := R) (-1) (J a b) (prod (𝕜 := R) n P y) + κ • prod (𝕜 := R) (n - 2) (J a b) y +
        if n = 2 then (2 * (α * l - μ) * (κ * dl R a b)) • y else 0) :
    StressRows α κ (l + 1) μ P U' := by
  have step : ∀ (s : ℕ) (n : ℤ) (a b : I), prod (𝕜 := R) n P (U' (s + 1) a b) = prod (𝕜 := R) n P (U (s + 1) a b) +
      ∑ e, prod (𝕜 := R) (-1) (J a e) (prod (𝕜 := R) n P (U s e b)) +
      κ • ∑ e, prod (𝕜 := R) (n - 2) (J a e) (U s e b) +
      (if n = 2 then (2 * (α * l - μ) * κ) • U s a b else 0) -
      α • (T (𝕜 := R) (prod (𝕜 := R) n P (U s a b)) + (n : R) • prod (𝕜 := R) (n - 1) P (U s a b)) := by
    intro s n a b
    have h : ∑ e, (if n = 2 then (2 * (α * l - μ) * (κ * dl R a e)) • U s e b else 0) =
        if n = 2 then (2 * (α * l - μ) * κ) • U s a b else 0 := by
      split_ifs
      · simp only [mul_smul, ← Finset.smul_sum, sum_dl_smul]
      · exact Finset.sum_const_zero
    rw [h1, map_sub, map_add, map_smul, map_sum, prod_T_right]
    simp only [hP, Finset.sum_add_distrib, ← Finset.smul_sum, h]
    module
  constructor
  · intro s a b
    rcases s with _ | s
    · rw [h0', map_smul, map_smul, T_vac, prod_vac_nonneg _ _ le_rfl, smul_zero, smul_zero]
    · have hT : ∀ e, T (𝕜 := R) (prod (𝕜 := R) (-1) (J a e) (U s e b)) =
          prod (𝕜 := R) (0 - 2) (J a e) (U s e b) + prod (𝕜 := R) (-1) (J a e) (T (𝕜 := R) (U s e b)) := fun e => by
        rw [T_prod, prod_T_left, Int.cast_neg, Int.cast_one, neg_neg, one_smul]; rfl
      rw [step, h1, map_sub, map_add, map_sum, map_smul, ite_eq_right (by norm_num)]
      simp only [H.prod_zero, hT, map_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
      module
  · intro s a b
    rcases s with _ | s
    · rw [h0', map_smul, prod_vac_nonneg _ _ zero_le_one, smul_zero, Nat.cast_zero, mul_zero, zero_smul]
    · rw [step, h1, ite_eq_right (by norm_num), sub_self, H.prod_zero, show (1 : ℤ) - 2 = -1 by norm_num]
      simp only [H.prod_one, map_smul, ← Finset.smul_sum]
      push_cast
      module
  · intro t m a b
    -- the background charge of the new factor and the mode `m + 1`
    have h2 : (if ((m + 2 : ℕ) : ℤ) = 2 then (2 * (α * l - μ) * κ) • U (t + m) a b else 0) -
        (α * (m + 2)) • prod (𝕜 := R) ((m + 1 : ℕ) : ℤ) P (U (t + m) a b) =
        (κ * ((-α) ^ m * descPoch (l + 1 - t) (m + 1) * (α * (l + 1 - t - (m + 1)) - μ * (m + 2))) -
          κ * ((-α) ^ m * descPoch (l - t) (m + 1) * (α * (l - t - (m + 1)) - μ * (m + 2)))) • U t a b := by
      rw [show l + 1 - (t : R) = l - t + 1 by ring, descPoch_add_one_succ, descPoch_succ]
      rcases m with _ | m
      · rw [ite_eq_left (by norm_num), zero_add, add_zero, Nat.cast_one, H.prod_one, descPoch_zero]
        push_cast
        module
      · rw [ite_eq_right (by omega), ← add_assoc, H.prod_succ_succ]
        push_cast
        module
    -- the terms with `J` and with the derivative
    have h3 : ∑ e, prod (𝕜 := R) (-1) (J a e) (prod (𝕜 := R) ((m + 2 : ℕ) : ℤ) P (U (t + m) e b)) -
        α • T (𝕜 := R) (prod (𝕜 := R) ((m + 2 : ℕ) : ℤ) P (U (t + m) a b)) =
        (κ * ((-α) ^ m * descPoch (l + 1 - t) (m + 1) * (α * (l + 1 - t - (m + 1)) - μ * (m + 2)))) •
          (U' t a b - U t a b) := by
      rcases t with _ | t
      · simp only [H.prod_of_lt (by omega : 0 + m + 1 < m + 2), h0, h0', map_zero, smul_zero, sub_self,
          Finset.sum_const_zero]
      · simp only [show t + 1 + m = t + m + 1 by omega, H.prod_succ_succ, h1, map_smul, ← Finset.smul_sum]
        push_cast
        rw [add_sub_add_right_eq_sub]
        module
    rw [step, show ((m + 2 : ℕ) : ℤ) - 2 = (m : ℤ) by push_cast; ring,
      show ((m + 2 : ℕ) : ℤ) - 1 = ((m + 1 : ℕ) : ℤ) by push_cast; ring, H.prod_succ_succ]
    simp only [hJ, Finset.sum_const_zero, smul_zero, add_zero]
    push_cast at h2 h3 ⊢
    linear_combination (norm := module) h2 + h3
  · intro s n hn a b
    rcases s with _ | s
    · rw [h0', map_smul, prod_vac_nonneg _ _ (by omega), smul_zero]
    · obtain ⟨n, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      rw [step, show ((n + 2 : ℕ) : ℤ) - 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring,
        show ((n + 2 : ℕ) : ℤ) - 2 = (n : ℤ) by push_cast; ring, ite_eq_right (by omega)]
      simp only [H.prod_of_lt (by omega : s + 1 < n + 2), H.prod_of_lt (by omega : s + 1 < n + 1), H.prod_of_lt hn,
        hJ, map_zero, Finset.sum_const_zero, smul_zero, add_zero, sub_zero]

end StressRows

/-! ### The normalization of the generators of `W_{1+∞}` -/

section Coeff

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S] (f : R →+* S)

/-- The coefficient `½ (-ε₃)ᵐ⁺¹ [ε₁c - (r + 1)]ₘ₊₁ (m(ε₁c + 1) + 2(r + 1))` of `u_r` in the product
`T₍ₘ₊₂₎u_{r+m+1}`. -/
def stressCoeff (ε₁ ε₃ c : R) (r m : ℕ) : R :=
  ratHalf R * (-ε₃) ^ (m + 1) * descPoch (ε₁ * c - ((r + 1 : ℕ) : R)) (m + 1) * (m * (ε₁ * c + 1) + 2 * (r + 1))

/-- A ring homomorphism maps `stressCoeff` to the same expression in the images of the parameters. -/
theorem map_stressCoeff (ε₁ ε₃ c : R) (r m : ℕ) :
    f (stressCoeff ε₁ ε₃ c r m) = stressCoeff (f ε₁) (f ε₃) (f c) r m := by
  simp only [stressCoeff, map_mul, map_add, map_sub, map_neg, map_pow, map_natCast, map_one, map_ofNat, map_ratHalf,
    map_descPoch]

/-- The coefficient `½ (-ε₃)ˢ⁺¹ s(ε₁c + 1) c [ε₁c - 1]ₛ` of `δ_{ab}|0⟩` in the product `T₍ₛ₊₂₎uₛ^{ab}`. -/
def stressTop (ε₁ ε₃ c : R) (s : ℕ) : R :=
  ratHalf R * (-ε₃) ^ (s + 1) * (s * (ε₁ * c + 1)) * (c * descPoch (ε₁ * c - 1) s)

/-- A ring homomorphism maps `stressTop` to the same expression in the images of the parameters. -/
theorem map_stressTop (ε₁ ε₃ c : R) (s : ℕ) : f (stressTop ε₁ ε₃ c s) = stressTop (f ε₁) (f ε₃) (f c) s := by
  simp only [stressTop, map_mul, map_add, map_sub, map_neg, map_pow, map_natCast, map_one, map_ratHalf, map_descPoch]

end Coeff

section OPE

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V] {I : Type*}
  [DecidableEq I]

/-- **The products of `P = ε₂T` for the conformal vector `T` of `W_{1+∞}`** with matrix coefficients with the generators
`uₛ` and with itself. The number `x` is `ε₂` times the central charge. -/
structure StressOPE (ε₁ ε₃ c ε₂ x : R) (P : V) (u : ℕ → I → I → V) : Prop where
  /-- The operator `P₍₀₎` is `ε₂ ∂` on the generators. -/
  prod_zero : ∀ (s : ℕ) (a b : I), prod (𝕜 := R) 0 P (u s a b) = ε₂ • T (𝕜 := R) (u s a b)
  /-- The generator `uₛ` has the weight `s + 1`. -/
  prod_one : ∀ (s : ℕ) (a b : I), prod (𝕜 := R) 1 P (u s a b) = (ε₂ * ((s + 1 : ℕ) : R)) • u s a b
  /-- The poles of order at least three with a generator on the right side. -/
  prod_succ_succ : ∀ (r m : ℕ) (a b : I), prod (𝕜 := R) ((m + 2 : ℕ) : ℤ) P (u (r + m + 1) a b) =
    (ε₂ * stressCoeff ε₁ ε₃ c r m) • u r a b
  /-- The highest pole. -/
  prod_top : ∀ (s : ℕ) (a b : I), prod (𝕜 := R) ((s + 2 : ℕ) : ℤ) P (u s a b) =
    (ε₂ * (stressTop ε₁ ε₃ c s * dl R a b)) • vac (𝕜 := R)
  /-- There are no poles of higher order. -/
  prod_of_lt : ∀ {s n : ℕ}, s + 2 < n → ∀ a b : I, prod (𝕜 := R) (n : ℤ) P (u s a b) = 0
  /-- The vector `P` has the weight two. -/
  self_one : prod (𝕜 := R) 1 P P = (2 * ε₂) • P
  /-- The central charge. -/
  self_three : prod (𝕜 := R) 3 P P = (ε₂ * (ratHalf R * x)) • vac (𝕜 := R)
  /-- The product of `P` with itself has no poles of higher order. -/
  self_of_ge : ∀ {n : ℕ}, 4 ≤ n → prod (𝕜 := R) (n : ℤ) P P = 0

variable {ε₁ ε₃ c ε₂ x α κ l : R} {P : V} {u U : ℕ → I → I → V}

/-- The image of the operator products under a homomorphism. -/
theorem StressOPE.map {S W : Type*} [CommRing S] [Algebra ℚ S] [AddCommGroup W] [Module S W] [VertexSuperAlgebra S W]
    {σ : R →+* S} (H : StressOPE ε₁ ε₃ c ε₂ x P u) {φ : V →ₛₗ[σ] W} (h : IsVertexHom φ) :
    StressOPE (σ ε₁) (σ ε₃) (σ c) (σ ε₂) (σ x) (φ P) fun s a b => φ (u s a b) where
  prod_zero s a b := by rw [← h.map_prod, H.prod_zero, map_smulₛₗ, h.map_T]
  prod_one s a b := by rw [← h.map_prod, H.prod_one, map_smulₛₗ, map_mul, map_natCast]
  prod_succ_succ r m a b := by rw [← h.map_prod, H.prod_succ_succ, map_smulₛₗ, map_mul, map_stressCoeff]
  prod_top s a b := by rw [← h.map_prod, H.prod_top, map_smulₛₗ, h.map_vac, map_mul, map_mul, map_stressTop, map_dl]
  prod_of_lt hn a b := by rw [← h.map_prod, H.prod_of_lt hn, map_zero]
  self_one := by rw [← h.map_prod, H.self_one, map_smulₛₗ, map_mul, map_ofNat]
  self_three := by rw [← h.map_prod, H.self_three, map_smulₛₗ, h.map_vac, map_mul, map_mul, map_ratHalf]
  self_of_ge hn := by rw [← h.map_prod, H.self_of_ge hn, map_zero]

/-- The operator products can be checked on the images under homomorphisms that separate the vectors. -/
theorem StressOPE.of_family {J : Type*} {S : J → Type*} [∀ j, CommRing (S j)] [∀ j, Algebra ℚ (S j)]
    {σ : ∀ j, R →+* S j} {W : J → Type*} [∀ j, AddCommGroup (W j)] [∀ j, Module (S j) (W j)]
    [∀ j, VertexSuperAlgebra (S j) (W j)] {φ : ∀ j, V →ₛₗ[σ j] W j} (h : ∀ j, IsVertexHom (φ j))
    (hφ : ∀ x y : V, (∀ j, φ j x = φ j y) → x = y)
    (H : ∀ j, StressOPE (σ j ε₁) (σ j ε₃) (σ j c) (σ j ε₂) (σ j x) (φ j P) fun s a b => φ j (u s a b)) :
    StressOPE ε₁ ε₃ c ε₂ x P u where
  prod_zero s a b := hφ _ _ fun j => by rw [(h j).map_prod, (H j).prod_zero, map_smulₛₗ, (h j).map_T]
  prod_one s a b := hφ _ _ fun j => by rw [(h j).map_prod, (H j).prod_one, map_smulₛₗ, map_mul, map_natCast]
  prod_succ_succ r m a b := hφ _ _ fun j => by
    rw [(h j).map_prod, (H j).prod_succ_succ, map_smulₛₗ, map_mul, map_stressCoeff]
  prod_top s a b := hφ _ _ fun j => by
    rw [(h j).map_prod, (H j).prod_top, map_smulₛₗ, (h j).map_vac, map_mul, map_mul, map_stressTop, map_dl]
  prod_of_lt hn a b := hφ _ _ fun j => by rw [(h j).map_prod, (H j).prod_of_lt hn, map_zero]
  self_one := hφ _ _ fun j => by rw [(h j).map_prod, (H j).self_one, map_smulₛₗ, map_mul, map_ofNat]
  self_three := hφ _ _ fun j => by
    rw [(h j).map_prod, (H j).self_three, map_smulₛₗ, (h j).map_vac, map_mul, map_mul, map_ratHalf]
  self_of_ge hn := hφ _ _ fun j => by rw [(h j).map_prod, (H j).self_of_ge hn, map_zero]

/-- **The products of the normalized coefficients** `uₛ = ε₁ˢ Uₛ₊₁` of a Miura operator of the order `l` with the vector
`-ε₁P`, if `P` has the products `StressRows` with the background charge `α(l - 1)/2`, and if `ε₁α = ε₃` and `ε₁c = l`.
-/
theorem StressRows.stressOPE (H : StressRows α κ l (ratHalf R * (α * (l - 1))) P U)
    (h0 : ∀ a b, U 0 a b = dl R a b • vac (𝕜 := R)) (h1 : prod (𝕜 := R) 1 P P = (2 * κ) • P)
    (h3 : prod (𝕜 := R) 3 P P = (κ * (ratHalf R * x)) • vac (𝕜 := R))
    (h4 : ∀ n : ℕ, 4 ≤ n → prod (𝕜 := R) (n : ℤ) P P = 0) (hα : ε₁ * α = ε₃) (hc : ε₁ * c = l) :
    StressOPE ε₁ ε₃ c (-ε₁ * κ) (-ε₁ * x) (-ε₁ • P) fun s a b => ε₁ ^ s • U (s + 1) a b where
  prod_zero s a b := by simp only [map_smul, LinearMap.smul_apply, H.prod_zero]; module
  prod_one s a b := by simp only [map_smul, LinearMap.smul_apply, H.prod_one]; module
  prod_succ_succ r m a b := by
    have h := H.prod_succ_succ (r + 1) m a b
    rw [show r + 1 + m + 1 = r + m + 1 + 1 by omega] at h
    simp only [map_smul, LinearMap.smul_apply, h, stressCoeff, hc, ← hα, ← mul_neg, mul_pow]
    push_cast
    linear_combination (norm := module) (ε₁ * κ * ε₁ ^ (r + m + 1) * (-α) ^ m * descPoch (l - (r + 1)) (m + 1) * α *
      (l - r - m - 2)) • two_mul_ratHalf (R := R) • U (r + 1) a b
  prod_top s a b := by
    have h := H.prod_succ_succ 0 s a b
    rw [zero_add, h0, Nat.cast_zero, sub_zero, VertexAlgebraTools.descPoch_succ_left, ← hc] at h
    simp only [map_smul, LinearMap.smul_apply, h, stressTop, ← hα, ← mul_neg, mul_pow]
    linear_combination (norm := module) (ε₁ * κ * ε₁ ^ s * (-α) ^ s * (ε₁ * c * descPoch (ε₁ * c - 1) s) * α *
      (ε₁ * c - s - 1) * dl R a b) • two_mul_ratHalf (R := R) • vac (𝕜 := R) (V := V)
  prod_of_lt hn a b := by
    simp only [map_smul, LinearMap.smul_apply, H.prod_of_lt (by omega : _ + 1 + 1 < _), smul_zero]
  self_one := by simp only [map_smul, LinearMap.smul_apply, h1]; module
  self_three := by simp only [map_smul, LinearMap.smul_apply, h3]; module
  self_of_ge hn := by simp only [map_smul, LinearMap.smul_apply, h4 _ hn, smul_zero]

end OPE

end RectangularW
