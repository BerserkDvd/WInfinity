module

public import VertexAlgebraTools.Basic.Definition

import VertexAlgebraTools.Basic.EvenAlgebras
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Modes: poles of low order and normally ordered products

* `comm_double_pole`: the commutator of the modes of two fields whose operator product has at most a double pole.
* `prod_normal_of_left`, `prod_normal_of_right`: the operators `ω₍ₙ₎` on a normally ordered product `b₍₋₁₎y`, if the
  products of `ω` with `b` are those of a multiple of a conformal vector with a field of weight one. In the second
  statement the products `b₍ₙ₎ω` are given, and `b` can have a background charge.
* `prod_neg_one_comm`: for two currents, that is, if the double pole is a multiple of the vacuum, the normally ordered
  product depends on the order only by a derivative: `a₍₋₁₎b = b₍₋₁₎a + ∂(a₍₀₎b)`.
* `prod_neg_one_comm_of_regular`: the normally ordered product of commuting fields does not depend on the order.
* `normal_prod_zero`: the operator `(a₍₋₁₎b)₍₀₎` in terms of the modes of `a` and `b`.

These statements are for algebras without odd vectors. For vertex superalgebras there are the following versions.

* An even vector gives no signs, also if the other vector is odd or neither even nor odd: `comm_double_pole_of_even` for
  two vectors one of which is even, and `prod_normal_of_left_of_even`, `prod_normal_of_right_of_even` for an even
  vector `ω` and any vector `b`.
* If `a` and `b` are even or odd, their exchange gives the sign `(-1)^{|a||b|}`: `prod_neg_one_comm_of_homogeneous`
  and `normal_prod_zero_of_homogeneous`.

More rules with signs are in `VertexAlgebraTools.Basic.SuperLowPoles`.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra

/-! ### Even and odd vectors -/

section Super

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V]

/-- Let at least one of the vectors `y` and `b` be even, and let their operator product have at most a double pole. Then
the commutator of their modes is `y₍ₘ₎b₍ₙ₎v = b₍ₙ₎y₍ₘ₎v + (y₍₀₎b)₍ₘ₊ₙ₎v + m (y₍₁₎b)₍ₘ₊ₙ₋₁₎v`, without signs. -/
theorem comm_double_pole_of_even {y b : V} (hyb : proj (𝕜 := R) .even y = y ∨ proj (𝕜 := R) .even b = b)
    (h : ∀ k : ℕ, 2 ≤ k → prod (𝕜 := R) (k : ℤ) y b = 0) (m n : ℤ) (v : V) :
    prod (𝕜 := R) m y (prod (𝕜 := R) n b v) = prod (𝕜 := R) n b (prod (𝕜 := R) m y v) +
      prod (𝕜 := R) (m + n) (prod (𝕜 := R) 0 y b) v +
        (m : R) • prod (𝕜 := R) (m + n - 1) (prod (𝕜 := R) 1 y b) v := by
  rw [comm_formula_of_even hyb, finiteSum_eq_sum_range (N := 2) fun j hj => by
    rw [h j hj, map_zero, LinearMap.zero_apply, smul_zero], Finset.sum_range_succ, Finset.sum_range_one,
    genChoose_zero_right, genChoose_one_right, one_smul, Nat.cast_zero, Nat.cast_one, sub_zero, add_assoc]

/-- **The normally ordered product of two currents** depends on the order only by a sign and a derivative: if `a` and
`b` are even or odd, `a₍₁₎b` is a multiple of the vacuum and `a₍ₙ₎b = 0` for `n ≥ 2`, then
`a₍₋₁₎b = (-1)^{|a||b|} b₍₋₁₎a + ∂(a₍₀₎b)`. -/
theorem prod_neg_one_comm_of_homogeneous {p q : Parity} {a b : V} {r : R} (ha : proj (𝕜 := R) p a = a)
    (hb : proj (𝕜 := R) q b = b) (h1 : prod (𝕜 := R) 1 a b = r • vac (𝕜 := R))
    (h : ∀ n : ℕ, 2 ≤ n → prod (𝕜 := R) (n : ℤ) a b = 0) : prod (𝕜 := R) (-1) a b =
      Parity.koszulSign R p q • prod (𝕜 := R) (-1) b a + T (𝕜 := R) (prod (𝕜 := R) 0 a b) := by
  have e := borcherds_comm (𝕜 := R) (vac (𝕜 := R)) (-1) (-1) ha hb
  rw [prod_neg_one_vac, prod_neg_one_vac, finiteSum_eq_sum_range (N := 1) fun j hj => ?_, Finset.sum_range_one,
    sub_eq_iff_eq_add'] at e
  · rw [e, genChoose_zero_right, one_smul, Nat.cast_zero, show (-1 : ℤ) + -1 - 0 = -2 by norm_num, prod_neg_two_vac]
  · rcases eq_or_lt_of_le hj with rfl | hj
    · rw [Nat.cast_one, h1, map_smul, LinearMap.smul_apply, vac_prod_ne _ _ (by norm_num), smul_zero, smul_zero]
    · rw [h j hj, map_zero, LinearMap.zero_apply, smul_zero]

/-- Let `ω` be even. Let `b₍₁₎ω = κ b` and `b₍₂₎ω = -μ|0⟩`, and let the other products `b₍ₙ₎ω` with `n ≥ 0` vanish. Then
`ω₍ₙ₎(b₍₋₁₎y) = b₍₋₁₎(ω₍ₙ₎y) + κ b₍ₙ₋₂₎y + μ δ_{n,2} y` for all integers `n`. -/
theorem prod_normal_of_right_of_even {ω b : V} {κ μ : R} (hω : proj (𝕜 := R) .even ω = ω)
    (h : ∀ n : ℕ, prod (𝕜 := R) (n : ℤ) b ω =
      if n = 1 then κ • b else if n = 2 then -(μ • vac (𝕜 := R)) else 0) (n : ℤ) (y : V) :
    prod (𝕜 := R) n ω (prod (𝕜 := R) (-1) b y) = prod (𝕜 := R) (-1) b (prod (𝕜 := R) n ω y) +
      κ • prod (𝕜 := R) (n - 2) b y + if n = 2 then μ • y else 0 := by
  have hv : prod (𝕜 := R) (-1 + n - ((2 : ℕ) : ℤ)) (vac (𝕜 := R)) y = if n = 2 then y else 0 := by
    split_ifs with hn
    · rw [hn]; exact vac_neg_one y
    · exact vac_prod_ne _ _ (by omega)
  rw [comm_formula_of_even (.inr hω) y (-1) n, finiteSum_eq_sum_range (N := 3) fun j hj => by
    rw [h, ite_eq_right (by omega), ite_eq_right (by omega), map_zero, LinearMap.zero_apply, smul_zero],
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, h, h, h, ite_eq_right zero_ne_one,
    ite_eq_right (by norm_num), ite_eq_left rfl, ite_eq_right (by norm_num), ite_eq_left rfl, Int.cast_neg,
    Int.cast_one, genChoose_neg_one, genChoose_neg_one, genChoose_neg_one, map_zero, LinearMap.zero_apply, map_neg,
    LinearMap.neg_apply, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, hv,
    show -1 + n - ((1 : ℕ) : ℤ) = n - 2 by push_cast; ring]
  split_ifs <;> module

/-- Let `ω` be even. Let `ω₍₀₎b = κ ∂b` and `ω₍₁₎b = κ b`, and let `ω₍ₙ₎b = 0` for `n ≥ 2`. Then
`ω₍ₙ₎(b₍₋₁₎y) = b₍₋₁₎(ω₍ₙ₎y) + κ b₍ₙ₋₂₎y` for all integers `n`. -/
theorem prod_normal_of_left_of_even {ω b : V} {κ : R} (hω : proj (𝕜 := R) .even ω = ω)
    (h0 : prod (𝕜 := R) 0 ω b = κ • T (𝕜 := R) b) (h1 : prod (𝕜 := R) 1 ω b = κ • b)
    (h2 : ∀ n : ℕ, 2 ≤ n → prod (𝕜 := R) (n : ℤ) ω b = 0) (n : ℤ) (y : V) :
    prod (𝕜 := R) n ω (prod (𝕜 := R) (-1) b y) = prod (𝕜 := R) (-1) b (prod (𝕜 := R) n ω y) +
      κ • prod (𝕜 := R) (n - 2) b y := by
  rw [comm_double_pole_of_even (.inl hω) h2, h0, h1, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
    prod_T_left, show n + -1 - 1 = n - 2 by ring]
  push_cast
  module

/-- The operator `(a₍₋₁₎b)₍₀₎` of a normally ordered product of vectors that are even or odd:
`(a₍₋₁₎b)₍₀₎x = ∑ⱼ (a₍₋₁₋ⱼ₎b₍ⱼ₎x + (-1)^{|a||b|} b₍₋₁₋ⱼ₎a₍ⱼ₎x)`. The sum is over `j ≤ N`, if the higher modes
annihilate `x`. -/
theorem normal_prod_zero_of_homogeneous {p q : Parity} {a b : V} (ha : proj (𝕜 := R) p a = a)
    (hb : proj (𝕜 := R) q b = b) (x : V) (N : ℕ) (hax : ∀ n : ℕ, N < n → prod (𝕜 := R) (n : ℤ) a x = 0)
    (hbx : ∀ n : ℕ, N < n → prod (𝕜 := R) (n : ℤ) b x = 0) :
    prod (𝕜 := R) 0 (prod (𝕜 := R) (-1) a b) x = ∑ j ∈ Finset.range (N + 1),
      (prod (𝕜 := R) (-1 - (j : ℤ)) a (prod (𝕜 := R) (j : ℤ) b x) +
        Parity.koszulSign R p q • prod (𝕜 := R) (-1 - (j : ℤ)) b (prod (𝕜 := R) (j : ℤ) a x)) := by
  rw [borcherds_normal_order (𝕜 := R) x 0 ha hb]
  simp only [zero_add, zero_sub]
  exact finiteSum_eq_sum_range fun j hj => by rw [hax j hj, hbx j hj, map_zero, map_zero, smul_zero, add_zero]

end Super

/-! ### Algebras without odd vectors -/

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V]

/-- The commutator of the modes of `y` and of a field `b`, if their operator product has at most a double pole:
`y₍ₘ₎b₍ₙ₎v = b₍ₙ₎y₍ₘ₎v + (y₍₀₎b)₍ₘ₊ₙ₎v + m (y₍₁₎b)₍ₘ₊ₙ₋₁₎v`. -/
theorem comm_double_pole {y b : V} (h : ∀ k : ℕ, 2 ≤ k → prod (𝕜 := R) (k : ℤ) y b = 0) (m n : ℤ) (v : V) :
    prod (𝕜 := R) m y (prod (𝕜 := R) n b v) = prod (𝕜 := R) n b (prod (𝕜 := R) m y v) +
      prod (𝕜 := R) (m + n) (prod (𝕜 := R) 0 y b) v +
        (m : R) • prod (𝕜 := R) (m + n - 1) (prod (𝕜 := R) 1 y b) v :=
  comm_double_pole_of_even (.inl (VertexAlgebra.proj_even_eq y)) h m n v

/-- **The normally ordered product of two currents** depends on the order only by a derivative: if `a₍₁₎b` is a
multiple of the vacuum and `a₍ₙ₎b = 0` for `n ≥ 2`, then `a₍₋₁₎b = b₍₋₁₎a + ∂(a₍₀₎b)`. -/
theorem prod_neg_one_comm {a b : V} {r : R}
    (h1 : prod (𝕜 := R) 1 a b = r • vac (𝕜 := R)) (h : ∀ n : ℕ, 2 ≤ n → prod (𝕜 := R) (n : ℤ) a b = 0) :
    prod (𝕜 := R) (-1) a b = prod (𝕜 := R) (-1) b a + T (𝕜 := R) (prod (𝕜 := R) 0 a b) := by
  have e := prod_neg_one_comm_of_homogeneous (VertexAlgebra.proj_even_eq a) (VertexAlgebra.proj_even_eq b) h1 h
  rwa [Parity.koszulSign_even_left, one_smul] at e

/-- The normally ordered product of two commuting fields does not depend on the order. -/
theorem prod_neg_one_comm_of_regular {x y : V} (h : ∀ n : ℕ, prod (𝕜 := R) (n : ℤ) x y = 0) :
    prod (𝕜 := R) (-1) x y = prod (𝕜 := R) (-1) y x := by
  have h1 := modes_comm h (-1) (-1) (vac (𝕜 := R))
  rwa [prod_neg_one_vac, prod_neg_one_vac] at h1

/-- Let `b₍₁₎ω = κ b` and `b₍₂₎ω = -μ|0⟩`, and let the other products `b₍ₙ₎ω` with `n ≥ 0` vanish. Then
`ω₍ₙ₎(b₍₋₁₎y) = b₍₋₁₎(ω₍ₙ₎y) + κ b₍ₙ₋₂₎y + μ δ_{n,2} y` for all integers `n`. -/
theorem prod_normal_of_right {ω b : V} {κ μ : R} (h : ∀ n : ℕ, prod (𝕜 := R) (n : ℤ) b ω =
      if n = 1 then κ • b else if n = 2 then -(μ • vac (𝕜 := R)) else 0) (n : ℤ) (y : V) :
    prod (𝕜 := R) n ω (prod (𝕜 := R) (-1) b y) = prod (𝕜 := R) (-1) b (prod (𝕜 := R) n ω y) +
      κ • prod (𝕜 := R) (n - 2) b y + if n = 2 then μ • y else 0 :=
  prod_normal_of_right_of_even (VertexAlgebra.proj_even_eq ω) h n y

/-- Let `ω₍₀₎b = κ ∂b` and `ω₍₁₎b = κ b`, and let `ω₍ₙ₎b = 0` for `n ≥ 2`. Then
`ω₍ₙ₎(b₍₋₁₎y) = b₍₋₁₎(ω₍ₙ₎y) + κ b₍ₙ₋₂₎y` for all integers `n`. -/
theorem prod_normal_of_left {ω b : V} {κ : R} (h0 : prod (𝕜 := R) 0 ω b = κ • T (𝕜 := R) b)
    (h1 : prod (𝕜 := R) 1 ω b = κ • b) (h2 : ∀ n : ℕ, 2 ≤ n → prod (𝕜 := R) (n : ℤ) ω b = 0) (n : ℤ) (y : V) :
    prod (𝕜 := R) n ω (prod (𝕜 := R) (-1) b y) = prod (𝕜 := R) (-1) b (prod (𝕜 := R) n ω y) +
      κ • prod (𝕜 := R) (n - 2) b y :=
  prod_normal_of_left_of_even (VertexAlgebra.proj_even_eq ω) h0 h1 h2 n y

/-- The operator `(a₍₋₁₎b)₍₀₎` of a normally ordered product:
`(a₍₋₁₎b)₍₀₎x = ∑ⱼ (a₍₋₁₋ⱼ₎b₍ⱼ₎x + b₍₋₁₋ⱼ₎a₍ⱼ₎x)`. The sum is over `j ≤ N`, if the higher modes annihilate `x`. -/
theorem normal_prod_zero (a b x : V) (N : ℕ) (ha : ∀ n : ℕ, N < n → prod (𝕜 := R) (n : ℤ) a x = 0)
    (hb : ∀ n : ℕ, N < n → prod (𝕜 := R) (n : ℤ) b x = 0) :
    prod (𝕜 := R) 0 (prod (𝕜 := R) (-1) a b) x = ∑ j ∈ Finset.range (N + 1),
      (prod (𝕜 := R) (-1 - (j : ℤ)) a (prod (𝕜 := R) (j : ℤ) b x) +
        prod (𝕜 := R) (-1 - (j : ℤ)) b (prod (𝕜 := R) (j : ℤ) a x)) := by
  rw [normal_prod_zero_of_homogeneous (VertexAlgebra.proj_even_eq a) (VertexAlgebra.proj_even_eq b) x N ha hb]
  simp only [Parity.koszulSign_even_left, one_smul]

end VertexAlgebraTools
