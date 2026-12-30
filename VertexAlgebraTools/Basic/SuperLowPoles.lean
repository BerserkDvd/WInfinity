module

public import VertexAlgebraTools.Basic.Definition

import Mathlib.Tactic.Abel

/-!
# Fields with poles of low order in a vertex superalgebra

Let `u` and `v` be vectors of a vertex superalgebra that are even or odd. The commutator of the operators `u₍ₘ₎` and
`v₍ₙ₎` is a sum over the products `u₍ⱼ₎v` with `j ≥ 0`. This file writes out the cases with few terms:

* `comm_one`: if `u₍ⱼ₎v = 0` for `j ≥ 1`, the supercommutator is `(u₍₀₎v)₍ₘ₊ₙ₎`.
* `comm_two`: if `u₍ⱼ₎v = 0` for `j ≥ 2`, it is `(u₍₀₎v)₍ₘ₊ₙ₎ + m (u₍₁₎v)₍ₘ₊ₙ₋₁₎`.
* `normal_swap`, `simple_symm`: the products in the other order. `normal_of_killed`: if the modes `u₍ₙ₎` and `v₍ₙ₎` with
  `n ≥ 0` annihilate a vector, then so do those of the normally ordered product `u₍₋₁₎v`.
* `even_deriv`, `odd_deriv`: the zero mode `u₍₀₎` of an even vector is a derivation of all products, and that of an odd
  vector is an odd derivation.

All statements follow from the Borcherds identity, over any commutative `ℚ`-algebra.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra
open scoped BigOperators

section Modes

variable {𝕜 W : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] [AddCommGroup W] [Module 𝕜 W] [VertexSuperAlgebra 𝕜 W]
  {p q : Parity} {u v : W}

/-- The mode of a finite sum of vectors. -/
theorem prod_sum_left {ι : Type*} (s : Finset ι) (n : ℤ) (u : ι → W) (x : W) :
    prod (𝕜 := 𝕜) n (∑ i ∈ s, u i) x = ∑ i ∈ s, prod (𝕜 := 𝕜) n (u i) x := by
  rw [map_sum, LinearMap.sum_apply]

/-- The commutation relation of the modes of two fields whose operator product has no pole of order two or more. -/
theorem comm_one (hu : proj (𝕜 := 𝕜) p u = u) (hv : proj (𝕜 := 𝕜) q v = v)
    (h : ∀ j : ℕ, 1 ≤ j → prod (𝕜 := 𝕜) (j : ℤ) u v = 0) (m n : ℤ) (x : W) :
    prod (𝕜 := 𝕜) m u (prod (𝕜 := 𝕜) n v x) =
      Parity.koszulSign 𝕜 p q • prod (𝕜 := 𝕜) n v (prod (𝕜 := 𝕜) m u x) +
        prod (𝕜 := 𝕜) (m + n) (prod (𝕜 := 𝕜) 0 u v) x := by
  have e := borcherds_comm (𝕜 := 𝕜) x m n hu hv
  rw [finiteSum_eq_single 0 fun j hj => by
    rw [h j (Nat.one_le_iff_ne_zero.mpr hj), map_zero, LinearMap.zero_apply, smul_zero]] at e
  simp only [Nat.cast_zero, genChoose_zero_right, one_smul, sub_zero] at e
  rw [← e]; abel

/-- The commutation relation of the modes of two fields whose operator product has no pole of order three or more. -/
theorem comm_two (hu : proj (𝕜 := 𝕜) p u = u) (hv : proj (𝕜 := 𝕜) q v = v)
    (h : ∀ j : ℕ, 2 ≤ j → prod (𝕜 := 𝕜) (j : ℤ) u v = 0) (m n : ℤ) (x : W) :
    prod (𝕜 := 𝕜) m u (prod (𝕜 := 𝕜) n v x) =
      Parity.koszulSign 𝕜 p q • prod (𝕜 := 𝕜) n v (prod (𝕜 := 𝕜) m u x) +
        (prod (𝕜 := 𝕜) (m + n) (prod (𝕜 := 𝕜) 0 u v) x +
          (m : 𝕜) • prod (𝕜 := 𝕜) (m + n - 1) (prod (𝕜 := 𝕜) 1 u v) x) := by
  have e := borcherds_comm (𝕜 := 𝕜) x m n hu hv
  rw [finiteSum_eq_sum_range (N := 2) fun j hj => by
    rw [h j hj, map_zero, LinearMap.zero_apply, smul_zero]] at e
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one,
    genChoose_zero_right, genChoose_one_right, one_smul, sub_zero] at e
  rw [← e]; abel

/-- `u₍₋₁₎v = ± v₍₋₁₎u`, if the singular part of the operator product is a multiple of the vacuum in a simple pole. -/
theorem normal_swap (hu : proj (𝕜 := 𝕜) p u = u) (hv : proj (𝕜 := 𝕜) q v = v) {c : 𝕜}
    (h0 : prod (𝕜 := 𝕜) 0 v u = c • vac (𝕜 := 𝕜)) (h : ∀ j : ℕ, 1 ≤ j → prod (𝕜 := 𝕜) (j : ℤ) v u = 0) :
    prod (𝕜 := 𝕜) (-1) u v = Parity.koszulSign 𝕜 p q • prod (𝕜 := 𝕜) (-1) v u := by
  rw [skew_symmetry (𝕜 := 𝕜) (-1) hu hv, finiteSum_eq_single 0]
  · simp
  · intro j hj
    rcases Nat.lt_or_ge j 2 with h1 | h2
    · obtain rfl : j = 1 := by omega
      simp [h0, T_vac (𝕜 := 𝕜)]
    · rw [show (-1 : ℤ) + j = ((j - 1 : ℕ) : ℤ) by omega, h _ (by omega), Function.iterate_fixed (map_zero _),
        smul_zero]

/-- The products in the other order, if the operator product of `u` and `v` has no pole of order two or more. -/
theorem simple_symm (hu : proj (𝕜 := 𝕜) p u = u) (hv : proj (𝕜 := 𝕜) q v = v)
    (h : ∀ j : ℕ, 1 ≤ j → prod (𝕜 := 𝕜) (j : ℤ) u v = 0) (n : ℕ) :
    prod (𝕜 := 𝕜) (n : ℤ) v u = if n = 0 then -(Parity.koszulSign 𝕜 p q • prod (𝕜 := 𝕜) 0 u v) else 0 := by
  rw [skew_symmetry (𝕜 := 𝕜) _ hv hu, finiteSum_eq_single 0 fun j hj => by
    rw [← Nat.cast_add, h _ (by omega), Function.iterate_fixed (map_zero _), smul_zero]]
  split_ifs with hn
  · subst hn
    rw [Parity.koszulSign_comm 𝕜 q p]
    simp
  · rw [← Nat.cast_add, h _ (by omega), Function.iterate_fixed (map_zero _), smul_zero, smul_zero]

/-- If the modes `u₍ₙ₎`, `v₍ₙ₎` with `n ≥ 0` annihilate `x`, then so do the modes of the normally ordered product
`u₍₋₁₎v`. -/
theorem normal_of_killed (hu : proj (𝕜 := 𝕜) p u = u) (hv : proj (𝕜 := 𝕜) q v = v) {x : W}
    (hxu : ∀ j : ℕ, prod (𝕜 := 𝕜) (j : ℤ) u x = 0) (hxv : ∀ j : ℕ, prod (𝕜 := 𝕜) (j : ℤ) v x = 0) (n : ℕ) :
    prod (𝕜 := 𝕜) (n : ℤ) (prod (𝕜 := 𝕜) (-1) u v) x = 0 := by
  rw [borcherds_normal_order (𝕜 := 𝕜) x n hu hv]
  refine finiteSum_eq_zero fun j => ?_
  rw [← Nat.cast_add, hxv, hxu, map_zero, map_zero, smul_zero, add_zero]

/-- The zero mode of an even vector is a derivation of all products. -/
theorem even_deriv (hu : proj (𝕜 := 𝕜) Parity.even u = u) (n : ℤ) (x y : W) :
    prod (𝕜 := 𝕜) 0 u (prod (𝕜 := 𝕜) n x y) =
      prod (𝕜 := 𝕜) n (prod (𝕜 := 𝕜) 0 u x) y + prod (𝕜 := 𝕜) n x (prod (𝕜 := 𝕜) 0 u y) := by
  conv_lhs => rw [← proj_add (𝕜 := 𝕜) x]
  conv_rhs => rw [← proj_add (𝕜 := 𝕜) x]
  simp only [map_add, LinearMap.add_apply, prod_zero_deriv (𝕜 := 𝕜) y n hu (proj_self (𝕜 := 𝕜) _ x),
    Parity.koszulSign_even_left, one_smul]
  abel

/-- The zero mode of an odd vector is an odd derivation of all products. -/
theorem odd_deriv (hu : proj (𝕜 := 𝕜) Parity.odd u = u) (n : ℤ) (x y : W) :
    prod (𝕜 := 𝕜) 0 u (prod (𝕜 := 𝕜) n x y) = prod (𝕜 := 𝕜) n (prod (𝕜 := 𝕜) 0 u x) y +
      prod (𝕜 := 𝕜) n (proj (𝕜 := 𝕜) Parity.even x - proj (𝕜 := 𝕜) Parity.odd x) (prod (𝕜 := 𝕜) 0 u y) := by
  conv_lhs => rw [← proj_add (𝕜 := 𝕜) x]
  conv_rhs => arg 1; rw [← proj_add (𝕜 := 𝕜) x]
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
    prod_zero_deriv (𝕜 := 𝕜) y n hu (proj_self (𝕜 := 𝕜) _ x), Parity.koszulSign_even_right, Parity.koszulSign_odd_odd,
    one_smul, neg_smul]
  abel

end Modes

end VertexAlgebraTools
