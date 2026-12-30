module

public import VertexAlgebraTools.OperatorProducts.Commutants
public import VertexAlgebraTools.Constructions.SuperGenerators

import VertexAlgebraTools.Basic.EvenAlgebras
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Bilinears in free pairs with a contracted index

Let `y_a`, `x_a`, `a ∈ I`, be free pairs with the parities `p`: vectors in a vertex superalgebra with
`x_a(z)y_b(w) ~ δ_ab/(z-w)`. For integers `r`, `s` consider the operator

    B(r,s) = ∑_a y_a₍ᵣ₎x_a₍ₛ₎

(`biModes`). For `m, n ≥ 0` the vector `B(-1-m,-1-n)|0⟩` is `∑_a ∂ᵐy_a ∂ⁿx_a/(m!n!)`. For `r ≥ 0` the vector
`B(r,s)|0⟩` is a multiple of the vacuum.

* `prod_biModes`: the commutator of a mode of the vector `B(-1-m,-1-n)|0⟩` and an operator `B(r,s)` is a combination
  of two operators of the form `B(r',s')`.
* `spinThree_prod`: for the vector `v = ∑_a (∂²y_a x_a - 4 ∂y_a ∂x_a + y_a ∂²x_a)` (`spinThree`) one has
  `v₍₁₎B(r,s)|0⟩ = 6r² B(r-1,s)|0⟩ - 6s² B(r,s-1)|0⟩`.
* `biModes_mem`: let `N` be a subspace that contains the vacuum and is closed under all products. If `N` contains the
  vectors `∑_a y_a ∂ᵏx_a` for all `k ≥ n`, it is stable under the operators `B(r,-1-k)` for all integers `r` and all
  `k ≥ n`.
* `exchangePair_hasOPE`: the substitution `x_a ↦ y_a`, `y_a ↦ -(-1)^{|a|} x_a` preserves the operator products of free
  pairs. It maps `B(r,s)` to `-B(s,r)` if `r + s ≠ -1` (`biModes_exchangePair`).

*Proof of `biModes_mem`.* The derivative of `B(r,s)|0⟩` is `-r B(r-1,s)|0⟩ - s B(r,s-1)|0⟩` (`T_biModes`). So by
induction on `j ≥ 0` the subspace `N` contains `B(-1-j,-1-k)|0⟩` for all `k ≥ n`. For `r ≥ 0` the vector `B(r,s)|0⟩` is
a multiple of the vacuum. Hence `N` contains the vectors `∑_a y_a₍ᵣ₎(x_a₍₋₁₋ₙ₎|0⟩)` for all integers `r`. By
`sum_modes_mem` it is stable under the operators `∑_a y_a₍ᵣ₎(x_a₍₋₁₋ₙ₎|0⟩)₍ₗ₎` for all integers `r`, `l`. Finally
`(x_a₍₋₁₋ₙ₎|0⟩)₍ₗ₎` is a multiple of `x_a₍ₗ₋ₙ₎`. For `l = n-1-k` the factor is the binomial coefficient `C(k,n)`, which
is not zero.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.FreePairs

open VertexSuperAlgebra LinearOPE

variable {R W : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup W] [Module R W] [VertexSuperAlgebra R W]

/-- The modes of the vector `a₍₋₁₋ₘ₎|0⟩ = ∂ᵐa/m!`. -/
private theorem prod_creation (a v : W) (m : ℕ) (l : ℤ) : prod (𝕜 := R) l (prod (𝕜 := R) (-1 - m) a (vac (𝕜 := R))) v =
    ((-1 : R) ^ m * genChoose (l : R) m) • prod (𝕜 := R) (l - m) a v := by
  rw [prod_neg_succ_vac, map_smul, LinearMap.smul_apply, prod_iter_T_left, smul_smul]
  congr 1
  linear_combination (-1 : R) ^ m * genChoose (l : R) m * invFact_mul_fact (𝕜 := R) m

/-! ### The operators -/

variable {I : Type*} [Fintype I]

variable (R) in
/-- The operator `B(r,s) = ∑_a y_a₍ᵣ₎x_a₍ₛ₎` for a family `φ` with `y_a = φ (inr a)` and `x_a = φ (inl a)`. -/
def biModes (φ : I ⊕ I → W) (r s : ℤ) : W →ₗ[R] W :=
  ∑ a, (prod (𝕜 := R) r (φ (.inr a))).comp (prod (𝕜 := R) s (φ (.inl a)))

/-- The operator `B(r,s)` on a vector. -/
theorem biModes_apply (φ : I ⊕ I → W) (r s : ℤ) (v : W) :
    biModes R φ r s v = ∑ a, prod (𝕜 := R) r (φ (.inr a)) (prod (𝕜 := R) s (φ (.inl a)) v) := by
  rw [biModes, LinearMap.sum_apply]
  rfl

/-- Normal ordered products of derivatives: `∑_a ∂ᵐy_a ∂ⁿx_a = m! n! B(-1-m,-1-n)|0⟩`. -/
private theorem sum_iter_T (φ : I ⊕ I → W) (m n : ℕ) :
    ∑ a, prod (𝕜 := R) (-1) ((T (𝕜 := R))^[m] (φ (.inr a))) ((T (𝕜 := R))^[n] (φ (.inl a))) =
      ((m.factorial : R) * n.factorial) • biModes R φ (-1 - m) (-1 - n) (vac (𝕜 := R)) := by
  rw [biModes_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 : (-1 : R) ^ m * genChoose ((-1 : ℤ) : R) m = 1 := by
    rw [Int.cast_neg, Int.cast_one, genChoose_neg_one, ← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [prod_iter_T_left, prod_neg_succ_vac, map_smul, smul_smul]
  congr 1
  linear_combination (m.factorial : R) * h1 - (m.factorial : R) * fact_mul_invFact (𝕜 := R) n

/-- The commutator of the translation operator and `B(r,s)`. -/
theorem T_biModes (φ : I ⊕ I → W) (r s : ℤ) (v : W) : T (𝕜 := R) (biModes R φ r s v) =
    biModes R φ r s (T (𝕜 := R) v) - (r : R) • biModes R φ (r - 1) s v - (s : R) • biModes R φ r (s - 1) v := by
  simp only [biModes_apply, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [T_prod, T_prod, prod_T_left, prod_T_left, map_add, map_smul]
  module

variable (R) in
/-- The vector `∑_a (∂²y_a x_a - 4 ∂y_a ∂x_a + y_a ∂²x_a)`. -/
def spinThree (φ : I ⊕ I → W) : W := ∑ a, (prod (𝕜 := R) (-1) (T (𝕜 := R) (T (𝕜 := R) (φ (.inr a)))) (φ (.inl a)) -
  (4 : R) • prod (𝕜 := R) (-1) (T (𝕜 := R) (φ (.inr a))) (T (𝕜 := R) (φ (.inl a))) +
    prod (𝕜 := R) (-1) (φ (.inr a)) (T (𝕜 := R) (T (𝕜 := R) (φ (.inl a)))))

/-- `∑_a (∂²y_a x_a - 4 ∂y_a ∂x_a + y_a ∂²x_a) = 2 B(-3,-1)|0⟩ - 4 B(-2,-2)|0⟩ + 2 B(-1,-3)|0⟩`. -/
theorem spinThree_eq (φ : I ⊕ I → W) : spinThree R φ = (2 : R) • biModes R φ (-3) (-1) (vac (𝕜 := R)) -
    (4 : R) • biModes R φ (-2) (-2) (vac (𝕜 := R)) + (2 : R) • biModes R φ (-1) (-3) (vac (𝕜 := R)) := by
  have h1 := sum_iter_T (R := R) φ 2 0
  have h2 := sum_iter_T (R := R) φ 1 1
  have h3 := sum_iter_T (R := R) φ 0 2
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq] at h1 h2 h3
  rw [spinThree, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum, h1, h2, h3]
  norm_num [Nat.factorial]

/-! ### Commutators -/

variable [DecidableEq I] {p : I → Parity} {φ : I ⊕ I → W} (h : HasOPE (pairOPE R p) φ)

include h

omit [Fintype I] in
/-- The commutation relations of the modes of free pairs. -/
theorem pair_comm (g g' : I ⊕ I) (m n : ℤ) (w : W) : prod (𝕜 := R) m (φ g) (prod (𝕜 := R) n (φ g') w) =
    Parity.koszulSign R ((pairOPE R p).par g) ((pairOPE R p).par g') •
      prod (𝕜 := R) n (φ g') (prod (𝕜 := R) m (φ g) w) +
        if m + n = -1 then (pairOPE R p).simple g g' • w else 0 := by
  rw [h.comm, show (pairOPE R p).lin g g' = 0 from rfl, map_zero, add_zero, LinearOPE.const,
    show (pairOPE R p).double g g' = 0 from rfl, mul_zero, ite_self, add_zero]
  split_ifs
  · rfl
  · rw [zero_smul]

/-- The vectors `B(r,s)|0⟩` are even. -/
theorem biModes_even (r s : ℤ) :
    proj (𝕜 := R) Parity.even (biModes R φ r s (vac (𝕜 := R))) = biModes R φ r s (vac (𝕜 := R)) := by
  rw [biModes_apply, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 := isHomog_prod (𝕜 := R) r (h.homog (.inr a))
    (isHomog_prod (𝕜 := R) s (h.homog (.inl a)) (proj_vac (𝕜 := R) (V := W)))
  rwa [show (pairOPE R p).par (.inr a) + ((pairOPE R p).par (.inl a) + Parity.even) = Parity.even from
    (congrArg _ (Parity.add_even _)).trans (Parity.add_self _)] at h1

/-- For `r ≥ 0` the vector `B(r,s)|0⟩` is a multiple of the vacuum. -/
private theorem biModes_vac_of_nonneg {r : ℤ} (hr : 0 ≤ r) (s : ℤ) : biModes R φ r s (vac (𝕜 := R)) =
    (if r + s = -1 then -sdim R p else 0) • vac (𝕜 := R) := by
  have h1 : ∀ a, prod (𝕜 := R) r (φ (.inr a)) (prod (𝕜 := R) s (φ (.inl a)) (vac (𝕜 := R))) =
      (if r + s = -1 then -sgn R (p a) else 0) • vac (𝕜 := R) := fun a => by
    rw [pair_comm h, prod_vac_nonneg _ _ hr, map_zero, smul_zero, zero_add,
      show (pairOPE R p).simple (.inr a) (.inl a) = -sgn R (p a) from ite_eq_left rfl]
    split_ifs
    · rfl
    · rw [zero_smul]
  rw [biModes_apply, Finset.sum_congr rfl fun a _ => h1 a, ← Finset.sum_smul]
  congr 1
  split_ifs
  · rw [sdim, Finset.sum_neg_distrib]
  · exact Finset.sum_const_zero

/-- The products `y_b₍ⱼ₎(B(r,s)|0⟩)` for `j ≥ 0`: the field `y_b` is contracted with `x_b`. -/
private theorem y_biModes (b : I) (j : ℕ) (r s : ℤ) :
    prod (𝕜 := R) (j : ℤ) (φ (.inr b)) (biModes R φ r s (vac (𝕜 := R))) =
      if (j : ℤ) + s = -1 then -prod (𝕜 := R) r (φ (.inr b)) (vac (𝕜 := R)) else 0 := by
  have h1 : ∀ a, prod (𝕜 := R) (j : ℤ) (φ (.inr b))
      (prod (𝕜 := R) r (φ (.inr a)) (prod (𝕜 := R) s (φ (.inl a)) (vac (𝕜 := R)))) =
      if b = a then (if (j : ℤ) + s = -1 then -prod (𝕜 := R) r (φ (.inr b)) (vac (𝕜 := R)) else 0) else 0 := fun a => by
    rw [pair_comm h, pair_comm h (.inr b) (.inl a), prod_vac_nonneg _ _ (Int.natCast_nonneg j), map_zero, smul_zero,
      zero_add, show (pairOPE R p).simple (.inr b) (.inr a) = 0 from rfl, zero_smul, ite_self, add_zero,
      show (pairOPE R p).simple (.inr b) (.inl a) = if b = a then -sgn R (p b) else 0 from rfl]
    by_cases hb : b = a
    · subst hb
      rw [ite_eq_left rfl, ite_eq_left rfl]
      split_ifs
      · rw [map_smul, smul_smul, mul_neg, show Parity.koszulSign R ((pairOPE R p).par (.inr b))
          ((pairOPE R p).par (.inr b)) = sgn R (p b) from (sgn_eq _).symm, sgn_mul_self, neg_one_smul]
      · rw [map_zero, smul_zero]
    · rw [ite_eq_right hb, ite_eq_right hb, zero_smul, ite_self, map_zero, smul_zero]
  rw [biModes_apply, map_sum, Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]

/-- The products `x_b₍ⱼ₎(B(r,s)|0⟩)` for `j ≥ 0`: the field `x_b` is contracted with `y_b`. -/
private theorem x_biModes (b : I) (j : ℕ) (r s : ℤ) :
    prod (𝕜 := R) (j : ℤ) (φ (.inl b)) (biModes R φ r s (vac (𝕜 := R))) =
      if (j : ℤ) + r = -1 then prod (𝕜 := R) s (φ (.inl b)) (vac (𝕜 := R)) else 0 := by
  have h1 : ∀ a, prod (𝕜 := R) (j : ℤ) (φ (.inl b))
      (prod (𝕜 := R) r (φ (.inr a)) (prod (𝕜 := R) s (φ (.inl a)) (vac (𝕜 := R)))) =
      if b = a then (if (j : ℤ) + r = -1 then prod (𝕜 := R) s (φ (.inl b)) (vac (𝕜 := R)) else 0) else 0 := fun a => by
    rw [pair_comm h, pair_comm h (.inl b) (.inl a), prod_vac_nonneg _ _ (Int.natCast_nonneg j), map_zero, smul_zero,
      zero_add, show (pairOPE R p).simple (.inl b) (.inl a) = 0 from rfl, zero_smul, ite_self, map_zero, smul_zero,
      zero_add, show (pairOPE R p).simple (.inl b) (.inr a) = if b = a then 1 else 0 from rfl]
    by_cases hb : b = a
    · subst hb
      rw [ite_eq_left rfl, ite_eq_left rfl, one_smul]
    · rw [ite_eq_right hb, ite_eq_right hb, zero_smul, ite_self]
  rw [biModes_apply, map_sum, Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]

/-- The commutator of a mode of `B(-1-m,-1-n)|0⟩` and a mode of `y_b`. -/
private theorem prod_biModes_y (m n : ℕ) (k l : ℤ) (b : I) (v : W) :
    prod (𝕜 := R) k (biModes R φ (-1 - m) (-1 - n) (vac (𝕜 := R))) (prod (𝕜 := R) l (φ (.inr b)) v) =
      prod (𝕜 := R) l (φ (.inr b)) (prod (𝕜 := R) k (biModes R φ (-1 - m) (-1 - n) (vac (𝕜 := R))) v) +
        ((-1 : R) ^ m * (genChoose (l : R) n * genChoose ((l + k - n : ℤ) : R) m)) •
          prod (𝕜 := R) (l + k - n - m) (φ (.inr b)) v := by
  have e := borcherds_comm (𝕜 := R) v l k (h.homog (.inr b)) (biModes_even h (-1 - m) (-1 - n))
  rw [finiteSum_eq_single n fun j hj => by
      rw [y_biModes h, ite_eq_right (by omega), map_zero, LinearMap.zero_apply, smul_zero],
    y_biModes h, ite_eq_left (by omega), Parity.koszulSign_even_right, one_smul, map_neg, LinearMap.neg_apply,
    prod_creation] at e
  linear_combination (norm := module) -e

/-- The commutator of a mode of `B(-1-m,-1-n)|0⟩` and a mode of `x_b`. -/
private theorem prod_biModes_x (m n : ℕ) (k l : ℤ) (b : I) (v : W) :
    prod (𝕜 := R) k (biModes R φ (-1 - m) (-1 - n) (vac (𝕜 := R))) (prod (𝕜 := R) l (φ (.inl b)) v) =
      prod (𝕜 := R) l (φ (.inl b)) (prod (𝕜 := R) k (biModes R φ (-1 - m) (-1 - n) (vac (𝕜 := R))) v) -
        ((-1 : R) ^ n * (genChoose (l : R) m * genChoose ((l + k - m : ℤ) : R) n)) •
          prod (𝕜 := R) (l + k - m - n) (φ (.inl b)) v := by
  have e := borcherds_comm (𝕜 := R) v l k (h.homog (.inl b)) (biModes_even h (-1 - m) (-1 - n))
  rw [finiteSum_eq_single m fun j hj => by
      rw [x_biModes h, ite_eq_right (by omega), map_zero, LinearMap.zero_apply, smul_zero],
    x_biModes h, ite_eq_left (by omega), Parity.koszulSign_even_right, one_smul, prod_creation] at e
  linear_combination (norm := module) -e

/-- **The commutator of a mode of the vector `B(-1-m,-1-n)|0⟩` and an operator `B(r,s)`.** -/
theorem prod_biModes (m n : ℕ) (k r s : ℤ) (v : W) :
    prod (𝕜 := R) k (biModes R φ (-1 - m) (-1 - n) (vac (𝕜 := R))) (biModes R φ r s v) =
      biModes R φ r s (prod (𝕜 := R) k (biModes R φ (-1 - m) (-1 - n) (vac (𝕜 := R))) v) +
        ((-1 : R) ^ m * (genChoose (r : R) n * genChoose ((r + k - n : ℤ) : R) m)) •
          biModes R φ (r + k - n - m) s v -
        ((-1 : R) ^ n * (genChoose (s : R) m * genChoose ((s + k - m : ℤ) : R) n)) •
          biModes R φ r (s + k - m - n) v := by
  rw [biModes_apply φ r s v, map_sum, biModes_apply φ r s, biModes_apply φ _ s, biModes_apply φ r, Finset.smul_sum,
    Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [prod_biModes_y h, prod_biModes_x h, map_sub, map_smul]
  module

/-! ### The bilinear of spin three -/

/-- **The product of the bilinear of spin three with other bilinears.** For
`v = ∑_a (∂²y_a x_a - 4 ∂y_a ∂x_a + y_a ∂²x_a)` one has `v₍₁₎B(r,s)|0⟩ = 6r² B(r-1,s)|0⟩ - 6s² B(r,s-1)|0⟩`. -/
theorem spinThree_prod (r s : ℤ) : prod (𝕜 := R) 1 (spinThree R φ) (biModes R φ r s (vac (𝕜 := R))) =
    (6 * (r : R) ^ 2) • biModes R φ (r - 1) s (vac (𝕜 := R)) -
      (6 * (s : R) ^ 2) • biModes R φ r (s - 1) (vac (𝕜 := R)) := by
  have h1 := prod_biModes h 2 0 1 r s (vac (𝕜 := R))
  have h2 := prod_biModes h 1 1 1 r s (vac (𝕜 := R))
  have h3 := prod_biModes h 0 2 1 r s (vac (𝕜 := R))
  rw [prod_vac_nonneg _ _ (by norm_num), map_zero, zero_add] at h1 h2 h3
  have c2 : ∀ a : R, 2 * genChoose a 2 = a * (a - 1) := fun a => by
    rw [genChoose_two, ← mul_assoc, two_mul_ratHalf, one_mul]
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sub_zero, pow_zero, one_mul, mul_one, genChoose_zero_right,
    genChoose_one_right, show (-1 - 2 : ℤ) = -3 by norm_num, show (-1 - 1 : ℤ) = -2 by norm_num,
    show ∀ t : ℤ, t + 1 - 2 = t - 1 from fun t => by ring, add_sub_cancel_right, neg_one_sq, pow_one] at h1 h2 h3
  rw [spinThree_eq, map_add, map_sub, map_smul, map_smul, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, h1, h2, h3]
  push_cast
  match_scalars
  · linear_combination c2 ((r : R) + 1) + c2 (r : R)
  · linear_combination -c2 ((s : R) + 1) - c2 (s : R)

/-! ### Subspaces that are closed under products -/

/-- **Stability under bilinears.** Let `N` be a subspace that contains the vacuum and is closed under all products. If
it contains the vectors `B(-1,-1-k)|0⟩ = ∑_a y_a ∂ᵏx_a/k!` for all `k ≥ n`, it is stable under the operators
`B(r,-1-k)` for all integers `r` and all `k ≥ n`. -/
theorem biModes_mem {N : Submodule R W} (h0 : vac (𝕜 := R) ∈ N)
    (hN : ∀ (k : ℤ), ∀ x ∈ N, ∀ y ∈ N, prod (𝕜 := R) k x y ∈ N) {n : ℕ}
    (hn : ∀ k : ℕ, n ≤ k → biModes R φ (-1) (-1 - k) (vac (𝕜 := R)) ∈ N) (r : ℤ) {k : ℕ} (hk : n ≤ k) {v : W}
    (hv : v ∈ N) : biModes R φ r (-1 - k) v ∈ N := by
  -- the vectors `B(-1-j,-1-k)|0⟩`
  have h1 : ∀ j k : ℕ, n ≤ k → biModes R φ (-1 - j) (-1 - k) (vac (𝕜 := R)) ∈ N := fun j => by
    induction j with
    | zero => intro k hk; rw [Nat.cast_zero, sub_zero]; exact hn k hk
    | succ j ih =>
      intro k hk
      have h2 := T_biModes (R := R) φ (-1 - j) (-1 - k) (vac (𝕜 := R))
      rw [T_vac, map_zero, zero_sub, show (-1 - j - 1 : ℤ) = -1 - (j + 1 : ℕ) by push_cast; ring,
        show (-1 - k - 1 : ℤ) = -1 - (k + 1 : ℕ) by push_cast; ring] at h2
      refine mem_of_natCast_smul_mem (R := R) j.succ_ne_zero ?_
      rw [show ((j + 1 : ℕ) : R) • biModes R φ (-1 - (j + 1 : ℕ)) (-1 - k) (vac (𝕜 := R)) =
          T (𝕜 := R) (biModes R φ (-1 - j) (-1 - k) (vac (𝕜 := R))) -
            ((k + 1 : ℕ) : R) • biModes R φ (-1 - j) (-1 - (k + 1 : ℕ)) (vac (𝕜 := R)) by
        rw [h2]; push_cast; module]
      refine sub_mem ?_ (N.smul_mem _ (ih (k + 1) (by omega)))
      rw [← prod_neg_two_vac]
      exact hN _ _ (ih k hk) _ h0
  have h2 : ∀ r : ℤ, biModes R φ r (-1 - n) (vac (𝕜 := R)) ∈ N := fun r => by
    rcases le_or_gt 0 r with hr | hr
    · rw [biModes_vac_of_nonneg h hr]
      exact N.smul_mem _ h0
    · obtain ⟨j, rfl⟩ : ∃ j : ℕ, r = -1 - j := ⟨(-1 - r).toNat, by omega⟩
      exact h1 j n le_rfl
  -- the modes of `∂ⁿx_a/n!` are multiples of the modes of `x_a`
  have h3 := sum_modes_mem (R := R) (p := p) (q := p) (a := fun i => φ (.inr i))
    (b := fun i => prod (𝕜 := R) (-1 - n) (φ (.inl i)) (vac (𝕜 := R))) (N := N) (fun i => h.homog (.inr i))
    (fun i => by
      have h3 := isHomog_prod (𝕜 := R) (-1 - n) (h.homog (.inl i)) (proj_vac (𝕜 := R) (V := W))
      rwa [Parity.add_even] at h3)
    (fun j l v hv => by
      have h3 := hN l _ (h2 j) v hv
      rwa [biModes_apply, map_sum, LinearMap.sum_apply] at h3) r (n - 1 - k) hv
  have h4 : (-1 : R) ^ n * genChoose ((n - 1 - k : ℤ) : R) n = (Nat.choose k n : R) := by
    rw [genChoose_neg, ← genChoose_natCast]
    congr 1
    push_cast
    ring
  simp only [prod_creation, h4, map_smul, ← Finset.smul_sum, show (n - 1 - k : ℤ) - n = -1 - k by ring] at h3
  rw [biModes_apply]
  exact mem_of_natCast_smul_mem (Nat.choose_pos hk).ne' h3

/-! ### The exchange of the two fields of a pair -/

omit [Fintype I] [DecidableEq I] h in
variable (R p φ) in
/-- The exchange of the two fields of a pair: `x_a ↦ y_a`, `y_a ↦ -(-1)^{|a|} x_a`. -/
def exchangePair : I ⊕ I → W := Sum.elim (fun a => φ (.inr a)) fun a => (-sgn R (p a)) • φ (.inl a)

omit [Fintype I] in
/-- The exchange of the two fields preserves the operator products of free pairs. -/
theorem exchangePair_hasOPE : HasOPE (pairOPE R p) (exchangePair R p φ) := by
  have key : ∀ (a b : I ⊕ I) (n : ℕ), prod (𝕜 := R) (n : ℤ) (exchangePair R p φ a) (exchangePair R p φ b) =
      if n = 0 then (pairOPE R p).simple a b • vac (𝕜 := R) else 0 := by
    rintro (a | a) (b | b) n <;>
      simp only [exchangePair, Sum.elim_inl, Sum.elim_inr, map_smul, LinearMap.smul_apply, pair_xx h, pair_yy h,
        pair_xy h, pair_yx h, pairOPE]
    · simp
    · by_cases hn : n = 0
      · by_cases hab : a = b
        · subst hab
          simp only [hn, and_self, ite_true, smul_smul, neg_mul_neg, sgn_mul_self]
        · simp [hab]
      · simp [hn]
    · by_cases hn : n = 0 <;> by_cases hab : a = b <;> simp [hn, hab]
    · simp
  refine ⟨?_, fun a b => ?_, fun a b => ?_, fun a b n hn => ?_⟩
  · rintro (a | a)
    · exact h.homog (.inr a)
    · exact (map_smul _ _ _).trans (congrArg _ (h.homog (.inl a)))
  · have h1 := key a b 0
    rw [Nat.cast_zero, ite_eq_left rfl] at h1
    rw [h1, show (pairOPE R p).lin a b = 0 from rfl, map_zero, zero_add]
  · have h1 := key a b 1
    rw [Nat.cast_one, ite_eq_right one_ne_zero] at h1
    rw [h1]
    exact (zero_smul R _).symm
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n)
    rw [key, ite_eq_right (by omega)]

/-- The exchange maps the operator `B(r,s)` to `-B(s,r)`, if `r + s ≠ -1`. -/
theorem biModes_exchangePair {r s : ℤ} (hrs : r + s ≠ -1) (v : W) :
    biModes R (exchangePair R p φ) r s v = -biModes R φ s r v := by
  rw [biModes_apply, biModes_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [exchangePair, Sum.elim_inl, Sum.elim_inr, map_smul, LinearMap.smul_apply]
  rw [pair_comm h, ite_eq_right hrs, add_zero, smul_smul,
    show Parity.koszulSign R ((pairOPE R p).par (.inl a)) ((pairOPE R p).par (.inr a)) = sgn R (p a) from
      (sgn_eq _).symm, neg_mul, sgn_mul_self, neg_one_smul]

end VertexAlgebraTools.FreePairs
