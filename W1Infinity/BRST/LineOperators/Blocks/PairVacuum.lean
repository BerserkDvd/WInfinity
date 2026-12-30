module

public import W1Infinity.BRST.LineOperators.Blocks.EnergyOperators
public import W1Infinity.BRST.MatterStress
public import VertexAlgebraTools.FreePairs.Projection

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Free pairs in a tensor product: vectors without letters

Let `x_j`, `y_j` be free pairs with `x_i(z)y_j(w) ~ δ_ij/(z-w)`, and let `U` be a vertex superalgebra. This file
contains criteria for the vectors of `FreePairs ⊗ U` that contain no letters `x`, `y`, that is, for the vectors
`|0⟩ ⊗ u`.

* `pairStressX`, `pairStressY`: the vectors `∑ (-1)^{|j|} x_j ∂y_j` and `-∑ y_j ∂x_j`. Their modes `₍₁₎` are the
  operators of two conformal weights on the algebra of the free pairs: for the first one `x_j` has the weight one and
  `y_j` the weight zero (`two_pairStressX_one`), for the second one it is the other way round (`two_pairStressY_one`).
* `pairEnergy K q ψ`: **the energy of the pairs** `x_j = ψ (inl j)`, `y_j = ψ (inr j)` in an arbitrary vertex
  superalgebra `W`. It is the mode `₍₁₎` of the sum of the two vectors. The modes `x_j₍ₙ₎` and `y_j₍ₙ₎` lower it by
  `2n + 1` (`pairEnergy_prod`). For pairs in one factor of a tensor product it acts on this factor only
  (`pairEnergy_inl`, `pairEnergy_inr`).
* `exists_killed_pairs`: let `W` be spanned by eigenvectors of the energy of the pairs with the eigenvalues
  `0, 1, 2, …`. Then a nonzero subspace of `W` that is stable under a set of annihilation operators `x_j₍ₙ₎`, `y_j₍ₙ₎`,
  `n ≥ 0`, contains a vector different from zero that they annihilate.
* `eq_vac_tmul_of_killed`: a vector of `FreePairs ⊗ U` that is annihilated by all modes `x_j₍ₙ₎`, `y_j₍ₙ₎`, `n ≥ 0`, is
  `|0⟩ ⊗ u`.
* `eq_vac_tmul_of_energy`: the same conclusion holds if the modes `x_j₍ₙ₎`, `n ≥ 0`, annihilate the vector, and if its
  energy is zero for the weights one of `x_j` and zero of `y_j`.
* `exists_tmul_vac_mem`: a nonzero subspace of `U ⊗ FreePairs` that is stable under the modes `x_j₍ₙ₎`, `y_j₍ₙ₎`,
  `n ≥ 0`, contains a vector `u ⊗ |0⟩` with `u ≠ 0`.
* `killPairs_energy`: the projection along the pairs vanishes on the vectors of nonzero energy, for the weights one of
  `x_j` and zero of `y_j`.

*Proof.* If all modes `x_j₍ₙ₎`, `y_j₍ₙ₎`, `n ≥ 0`, annihilate `t`, then so do the modes `₍₁₎` of the two vectors above,
because in normal ordered products the annihilation operators stand on the right. The sum of the two operators is the
energy operator for which all letters have positive energies. So `t` has the energy zero, and it contains no letters.
For the criterion `eq_vac_tmul_of_energy` one uses that the modes `y_j₍ₙ₎`, `n ≥ 0`, lower the energy, and that there
are no negative energies.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open VertexAlgebraTools VertexSuperAlgebra LinearOPE
open Module.End (eigenspace mem_eigenspace_iff)
open scoped TensorProduct

/-! ### The conformal vectors -/

section Stress

variable (K : Type*) [CommRing K] [Algebra ℚ K] {J : Type*} [DecidableEq J] [Fintype J] (q : J → Parity) {W : Type*}
  [AddCommGroup W] [Module K W] [VertexSuperAlgebra K W]

/-- The vector `∑ (-1)^{|j|} x_j ∂y_j` for free pairs `x_j = ψ (inl j)`, `y_j = ψ (inr j)`. -/
def pairStressX (ψ : J ⊕ J → W) : W :=
  ∑ j, sgn K (q j) • prod (𝕜 := K) (-1) (ψ (.inl j)) (T (𝕜 := K) (ψ (.inr j)))

/-- The vector `-∑ y_j ∂x_j` for free pairs `x_j = ψ (inl j)`, `y_j = ψ (inr j)`. -/
def pairStressY (ψ : J ⊕ J → W) : W := -∑ j, prod (𝕜 := K) (-1) (ψ (.inr j)) (T (𝕜 := K) (ψ (.inl j)))

variable {K q} {ψ : J ⊕ J → W}

omit [DecidableEq J] in
/-- A homomorphism maps `∑ (-1)^{|j|} x_j ∂y_j` to the same expression in the images of the pairs. -/
theorem map_pairStressX {W' : Type*} [AddCommGroup W'] [Module K W'] [VertexSuperAlgebra K W']
    (f : VertexAlgHom K W W') : f (pairStressX K q ψ) = pairStressX K q fun a => f (ψ a) := by
  simp only [pairStressX, map_sum, map_smul, VertexAlgHom.map_prod, VertexAlgHom.map_T]

omit [DecidableEq J] in
/-- A homomorphism maps `-∑ y_j ∂x_j` to the same expression in the images of the pairs. -/
theorem map_pairStressY {W' : Type*} [AddCommGroup W'] [Module K W'] [VertexSuperAlgebra K W']
    (f : VertexAlgHom K W W') : f (pairStressY K ψ) = pairStressY K fun a => f (ψ a) := by
  simp only [pairStressY, map_neg, map_sum, VertexAlgHom.map_prod, VertexAlgHom.map_T]

variable (h : HasOPE (pairOPE K q) ψ)
include h

/-- If the modes `x_j₍ₙ₎`, `y_j₍ₙ₎` with `n ≥ 0` annihilate a vector, then so do the modes `₍ₙ₎`, `n ≥ 0`, of the two
conformal vectors. -/
private theorem pairStress_of_killed {t : W} (ht : ∀ a (n : ℕ), prod (𝕜 := K) (n : ℤ) (ψ a) t = 0) (n : ℕ) :
    prod (𝕜 := K) (n : ℤ) (pairStressX K q ψ) t = 0 ∧ prod (𝕜 := K) (n : ℤ) (pairStressY K ψ) t = 0 := by
  constructor
  · rw [pairStressX, VertexAlgebraTools.prod_sum_left]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_smul, LinearMap.smul_apply,
      VertexAlgebraTools.normal_of_killed (h.homog (.inl j)) (isHomog_T (h.homog (.inr j)))
      (ht _) (prod_T_left_of_killed (ht _)), smul_zero]
  · rw [pairStressY, map_neg, LinearMap.neg_apply, VertexAlgebraTools.prod_sum_left, neg_eq_zero]
    exact Finset.sum_eq_zero fun j _ =>
      VertexAlgebraTools.normal_of_killed (h.homog (.inr j)) (isHomog_T (h.homog (.inl j)))
      (ht _) (prod_T_left_of_killed (ht _)) n

omit [Fintype J] in
/-- The products of a field with the derivative of another field, for the free pairs. -/
private theorem T_prod_pair (a b : J ⊕ J) (n : ℕ) : prod (𝕜 := K) (n : ℤ) (T (𝕜 := K) (ψ a)) (ψ b) =
    if n = 1 then -(pairOPE K q).simple a b • vac (𝕜 := K) else 0 := by
  rw [prod_T_left]
  rcases n with _ | _ | n
  · simp
  · rw [zero_add, Nat.cast_one, sub_self, h.zero, show (pairOPE K q).lin a b = 0 from rfl, map_zero, zero_add,
      ite_eq_left rfl, smul_smul]
    push_cast
    rw [neg_one_mul]
  · rw [ite_eq_right (by omega), show ((n + 1 + 1 : ℕ) : ℤ) - 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring]
    rcases n with _ | n
    · rw [zero_add, Nat.cast_one, h.one, show (pairOPE K q).double a b = 0 from rfl, zero_smul, smul_zero]
    · rw [h.ge_two _ _ _ (by push_cast; omega), smul_zero]

omit [Fintype J] in
/-- The products of the normal ordered product `a ∂b` of two fields of the pairs with a third one. -/
private theorem normal_T_prod (a b c : J ⊕ J) (n : ℕ) :
    prod (𝕜 := K) (n : ℤ) (prod (𝕜 := K) (-1) (ψ a) (T (𝕜 := K) (ψ b))) (ψ c) =
      (if n = 0 then -(pairOPE K q).simple b c • T (𝕜 := K) (ψ a) else
        if n = 1 then -(pairOPE K q).simple b c • ψ a else 0) +
      if n = 0 then (Parity.koszulSign K ((pairOPE K q).par a) ((pairOPE K q).par b) * (pairOPE K q).simple a c) •
        T (𝕜 := K) (ψ b) else 0 := by
  rw [borcherds_normal_order (𝕜 := K) _ _ (h.homog a) (isHomog_T (h.homog b))]
  -- the terms of the sum
  have h1 : ∀ i : ℕ, prod (𝕜 := K) (-1 - (i : ℤ)) (ψ a) (prod (𝕜 := K) ((n : ℤ) + i) (T (𝕜 := K) (ψ b)) (ψ c)) =
      if n + i = 1 then -(pairOPE K q).simple b c • prod (𝕜 := K) (-1 - (i : ℤ)) (ψ a) (vac (𝕜 := K)) else 0 :=
    fun i => by
      rw [← Nat.cast_add, T_prod_pair h]
      split_ifs
      · rw [map_smul]
      · rw [map_zero]
  have h2 : ∀ i : ℕ, prod (𝕜 := K) ((n : ℤ) - 1 - i) (T (𝕜 := K) (ψ b)) (prod (𝕜 := K) (i : ℤ) (ψ a) (ψ c)) =
      if i = 0 ∧ n = 0 then (pairOPE K q).simple a c • T (𝕜 := K) (ψ b) else 0 := fun i => by
    rcases i with _ | i
    · rw [Nat.cast_zero, h.zero, show (pairOPE K q).lin a c = 0 from rfl, map_zero, zero_add, map_smul, sub_zero]
      rcases n with _ | n
      · rw [Nat.cast_zero, zero_sub, prod_vac_neg_one, ite_eq_left ⟨rfl, rfl⟩]
      · rw [prod_vac_nonneg _ _ (by push_cast; omega), smul_zero, ite_eq_right (by simp)]
    · have h3 : prod (𝕜 := K) ((i + 1 : ℕ) : ℤ) (ψ a) (ψ c) = 0 := by
        rcases i with _ | i
        · rw [zero_add, Nat.cast_one, h.one, show (pairOPE K q).double a c = 0 from rfl, zero_smul]
        · exact h.ge_two _ _ _ (by push_cast; omega)
      rw [h3, map_zero, ite_eq_right (by simp)]
  rw [finiteSum_eq_sum_range (N := 2) fun i hi => by
    rw [h1, h2, ite_eq_right (by omega), ite_eq_right (by omega), smul_zero, add_zero], Finset.sum_range_succ,
    Finset.sum_range_one, h1, h2, h1, h2]
  rcases n with _ | _ | n
  · simp [prod_neg_two_vac, smul_smul]
    exact add_comm _ _
  · simp [prod_vac_neg_one]
  · simp

/-- The two conformal vectors are even. -/
private theorem pairStressXY_even : proj (𝕜 := K) Parity.even (pairStressX K q ψ) = pairStressX K q ψ ∧
    proj (𝕜 := K) Parity.even (pairStressY K ψ) = pairStressY K ψ := by
  have h1 : ∀ a b : J ⊕ J, (pairOPE K q).par a = (pairOPE K q).par b → proj (𝕜 := K) Parity.even
      (prod (𝕜 := K) (-1) (ψ a) (T (𝕜 := K) (ψ b))) = prod (𝕜 := K) (-1) (ψ a) (T (𝕜 := K) (ψ b)) := fun a b hab => by
    have h2 := isHomog_prod (𝕜 := K) (-1) (h.homog a) (isHomog_T (h.homog b))
    rwa [hab, Parity.add_self] at h2
  constructor
  · rw [pairStressX, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, h1 (.inl j) (.inr j) rfl]
  · rw [pairStressY, map_neg, map_sum]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => h1 (.inr j) (.inl j) rfl)

/-- The products of the two conformal vectors with the pairs have no poles of an order higher than two. -/
private theorem pairStress_gen_of_two_le (a : J ⊕ J) {n : ℕ} (hn : 2 ≤ n) :
    prod (𝕜 := K) (n : ℤ) (pairStressX K q ψ) (ψ a) = 0 ∧ prod (𝕜 := K) (n : ℤ) (pairStressY K ψ) (ψ a) = 0 := by
  have h1 : ∀ b c, prod (𝕜 := K) (n : ℤ) (prod (𝕜 := K) (-1) (ψ b) (T (𝕜 := K) (ψ c))) (ψ a) = 0 := fun b c => by
    rw [normal_T_prod h, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
  constructor
  · rw [pairStressX, VertexAlgebraTools.prod_sum_left]
    exact Finset.sum_eq_zero fun j _ => by rw [map_smul, LinearMap.smul_apply, h1, smul_zero]
  · rw [pairStressY, map_neg, LinearMap.neg_apply, VertexAlgebraTools.prod_sum_left, neg_eq_zero]
    exact Finset.sum_eq_zero fun j _ => h1 _ _

/-- The products of `∑ (-1)^{|j|} x_j ∂y_j` with the pairs: `x_j` has the weight one and `y_j` the weight zero. -/
theorem pairStressX_gen (a : J ⊕ J) : prod (𝕜 := K) 0 (pairStressX K q ψ) (ψ a) = T (𝕜 := K) (ψ a) ∧
    prod (𝕜 := K) 1 (pairStressX K q ψ) (ψ a) = if a.isLeft then ψ a else 0 := by
  have h0 := fun j => normal_T_prod h (.inl j) (.inr j) a 0
  have h1 := fun j => normal_T_prod h (.inl j) (.inr j) a 1
  simp only [Nat.cast_zero, Nat.cast_one, ite_true, one_ne_zero, ite_false, add_zero] at h0 h1
  simp only [pairStressX, VertexAlgebraTools.prod_sum_left, map_smul, LinearMap.smul_apply, h0, h1]
  rcases a with k | k <;> simp only [pairOPE, Sum.elim_inl, Sum.elim_inr, zero_smul, _root_.neg_zero, add_zero,
    mul_zero, zero_add, ite_smul, smul_zero, neg_ite, neg_neg, smul_ite, smul_smul, sgn_mul_self, one_smul, mul_ite,
    mul_one, ← sgn_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero, Sum.isLeft_inl,
    Sum.isLeft_inr, Bool.false_eq_true, ite_false, and_self]

/-- The products of `-∑ y_j ∂x_j` with the pairs: `x_j` has the weight zero and `y_j` the weight one. -/
theorem pairStressY_gen (a : J ⊕ J) : prod (𝕜 := K) 0 (pairStressY K ψ) (ψ a) = T (𝕜 := K) (ψ a) ∧
    prod (𝕜 := K) 1 (pairStressY K ψ) (ψ a) = if a.isLeft then 0 else ψ a := by
  have h0 := fun j => normal_T_prod h (.inr j) (.inl j) a 0
  have h1 := fun j => normal_T_prod h (.inr j) (.inl j) a 1
  simp only [Nat.cast_zero, Nat.cast_one, ite_true, one_ne_zero, ite_false, add_zero] at h0 h1
  simp only [pairStressY, map_neg, LinearMap.neg_apply, VertexAlgebraTools.prod_sum_left, h0, h1]
  rcases a with k | k <;> simp only [pairOPE, Sum.elim_inl, Sum.elim_inr, neg_smul, zero_smul, _root_.neg_zero,
    add_zero, zero_add, ite_smul, one_smul, mul_ite, mul_neg, mul_zero, ← sgn_eq, sgn_mul_self, Finset.sum_neg_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, neg_neg, Finset.sum_const_zero, Sum.isLeft_inl, Sum.isLeft_inr,
    Bool.false_eq_true, ite_false, and_self]

end Stress

/-! ### The energy operators of the free pairs -/

section Energy

variable (K : Type*) [Field K] [Algebra ℚ K] {J : Type*} [DecidableEq J] (q : J → Parity)

/-- The conformal weights one of `x_j` and zero of `y_j`, in units of `1/2`. -/
def pairWeightX : Weight (pairOPE K q) where
  scale := 2
  wt := Sum.elim (fun _ => 2) fun _ => 0
  lin _ _ _ h := by simp [pairOPE] at h
  simple a b h := by rcases a with i | i <;> rcases b with j | j <;> simp_all [pairOPE]
  double _ _ _ := rfl

omit [Algebra ℚ K] in
/-- The fields `x_j` have the weight one, that is, the energy two. -/
theorem pairWeightX_energy_inl (j : J) : (pairWeightX K q).energy (Voa.gen (pairOPE K q) (.inl j)) =
    (2 : K) • Voa.gen (pairOPE K q) (.inl j) :=
  ((pairWeightX K q).energy_gen (.inl j)).trans
    (congrArg (fun c : K => c • Voa.gen (pairOPE K q) (.inl j)) (Nat.cast_ofNat (R := K)))

variable [Fintype J]

/-- The mode `₍₁₎` of `∑ (-1)^{|j|} x_j ∂y_j` is the operator of the conformal weight for which `x_j` has the weight one
and `y_j` the weight zero. (The operator `energy` gives twice the conformal weight.) -/
theorem two_pairStressX_one (v : FreePairs K q) :
    (2 : K) • prod (𝕜 := K) 1 (pairStressX K q (Voa.gen (pairOPE K q))) v =
    (pairWeightX K q).energy v := by
  have h := pairStressX_gen (gen_hasOPE (pairOPE K q))
  refine two_oneMode_eq_energy (f := VertexAlgHom.id _) (pairStressXY_even (gen_hasOPE (pairOPE K q))).1
    (fun a => (h a).1) (pairWeightX K q) rfl (fun a => (congrArg _ (h a).2).trans ?_) v
  rcases a with j | j
  · exact congrArg (· • Voa.gen (pairOPE K q) (.inl j)) (Nat.cast_ofNat (R := K)).symm
  · exact (smul_zero _).trans (by rw [show (pairWeightX K q).wt (.inr j) = 0 from rfl, Nat.cast_zero, zero_smul])

/-- The mode `₍₁₎` of `-∑ y_j ∂x_j` is the operator of the conformal weight for which `x_j` has the weight zero and
`y_j` the weight one. (The operator `energy` gives twice the conformal weight.) -/
theorem two_pairStressY_one (v : FreePairs K q) : (2 : K) • prod (𝕜 := K) 1 (pairStressY K (Voa.gen (pairOPE K q))) v =
    (ghostWeight q).energy v := by
  have h := pairStressY_gen (gen_hasOPE (pairOPE K q))
  refine two_oneMode_eq_energy (f := VertexAlgHom.id _) (pairStressXY_even (gen_hasOPE (pairOPE K q))).2
    (fun a => (h a).1) (ghostWeight q) rfl (fun a => (congrArg _ (h a).2).trans ?_) v
  rcases a with j | j
  · exact (smul_zero _).trans (by rw [show (ghostWeight (R := K) q).wt (.inl j) = 0 from rfl, Nat.cast_zero, zero_smul])
  · exact congrArg (· • Voa.gen (pairOPE K q) (.inr j)) (Nat.cast_ofNat (R := K)).symm

omit [Fintype J] in
/-- The sum of the two energy operators is twice the energy operator for the weights `1/2` of all letters. -/
private theorem energy_add (v : FreePairs K q) : (pairWeightX K q).energy v + (ghostWeight q).energy v =
    (2 : K) • (pairWeight q).energy v := by
  refine Voa.linearMap_ext (f := (pairWeightX K q).energy + (ghostWeight q).energy)
    (g := (2 : K) • (pairWeight q).energy) ?_ (fun a m v _ hv => ?_) v
  · change (pairWeightX K q).energy (Voa.vac _) + (ghostWeight q).energy (Voa.vac _) =
      (2 : K) • (pairWeight q).energy (Voa.vac _)
    rw [Weight.energy_vac, Weight.energy_vac, Weight.energy_vac, add_zero, smul_zero]
  · change (pairWeightX K q).energy v + (ghostWeight q).energy v = (2 : K) • (pairWeight q).energy v at hv
    change (pairWeightX K q).energy (Voa.op _ a m v) + (ghostWeight q).energy (Voa.op _ a m v) =
      (2 : K) • (pairWeight q).energy (Voa.op _ a m v)
    have h1 := congrArg (Voa.op (pairOPE K q) a m) hv
    rw [map_add, map_smul] at h1
    rw [Weight.energy_op, Weight.energy_op, Weight.energy_op]
    have h : ((pairWeightX K q).deg a m : K) + ((ghostWeight (R := K) q).deg a m : K) =
        2 * ((pairWeight (R := K) q).deg a m : K) := by
      rcases a with j | j <;> simp only [Weight.deg, pairWeightX, ghostWeight, pairWeight, Sum.elim_inl,
        Sum.elim_inr] <;> push_cast <;> ring
    linear_combination (norm := module) h1 + h • Voa.op (pairOPE K q) a m v

omit [Fintype J] in
/-- For the weights `1/2` of all letters the vectors of the energy zero are the multiples of the vacuum. -/
theorem ker_pairWeight_energy : LinearMap.ker (pairWeight (R := K) q).energy =
    Submodule.span K {vac (𝕜 := K) (V := FreePairs K q)} := by
  have : CharZero K := algebraRat.charZero K
  have h := (pairWeight (R := K) q).wtSpace_zero fun _ => Nat.one_pos
  rwa [Weight.wtSpace, Nat.cast_zero, Module.End.eigenspace_zero] at h

end Energy

/-! ### The energy of the pairs in a vertex superalgebra -/

section PairEnergy

variable {K : Type*} [Field K] [Algebra ℚ K] {J : Type*} [DecidableEq J] [Fintype J] {q : J → Parity} {W U : Type*}
  [AddCommGroup W] [Module K W] [VertexSuperAlgebra K W] [AddCommGroup U] [Module K U] [VertexSuperAlgebra K U]
  {ψ : J ⊕ J → W}

variable (K q) in
/-- **The energy of the pairs** `x_j = ψ (inl j)`, `y_j = ψ (inr j)` in a vertex superalgebra `W`: the mode `₍₁₎` of the
sum of the vectors `∑ (-1)^{|j|} x_j ∂y_j` and `-∑ y_j ∂x_j`. Every letter `x_j`, `y_j` has the energy one, a derivative
adds two, and the fields that commute with the pairs have the energy zero. -/
def pairEnergy (ψ : J ⊕ J → W) : Module.End K W := prod (𝕜 := K) 1 (pairStressX K q ψ + pairStressY K ψ)

/-- On the algebra of the free pairs this is the energy operator for the conformal weights `1/2` of all letters. -/
theorem pairEnergy_gen : pairEnergy K q (Voa.gen (pairOPE K q)) = (pairWeight q).energy := by
  have : CharZero K := algebraRat.charZero K
  refine LinearMap.ext fun v => smul_right_injective _ (two_ne_zero (α := K)) ?_
  change (2 : K) • prod (𝕜 := K) 1 (_ + _) v = (2 : K) • (pairWeight q).energy v
  rw [map_add, LinearMap.add_apply, smul_add, two_pairStressX_one, two_pairStressY_one, energy_add]

omit [DecidableEq J] in
/-- The energy of pairs in the first factor of a tensor product. -/
theorem pairEnergy_inl : pairEnergy K q (fun a => ψ a ⊗ₜ[K] vac (𝕜 := K) (V := U)) =
    tensorSum (pairEnergy K q ψ) (0 : Module.End K U) := by
  have h : pairStressX K q (fun a => ψ a ⊗ₜ[K] vac (𝕜 := K) (V := U)) +
      pairStressY K (fun a => ψ a ⊗ₜ[K] vac (𝕜 := K)) = (pairStressX K q ψ + pairStressY K ψ) ⊗ₜ[K] vac (𝕜 := K) := by
    refine Eq.trans ?_ (map_add (VertexAlgebraTools.tensorInlHom (𝕜 := K) (V := W) (W := U)) _ _).symm
    rw [map_pairStressX, map_pairStressY]
    rfl
  refine TensorProduct.ext' fun v t => ?_
  rw [pairEnergy, h, tensorSum_tmul, LinearMap.zero_apply, TensorProduct.tmul_zero, add_zero]
  exact VertexAlgebraTools.tensor_prod_vac_right_tmul 1 _ v t

variable (h : HasOPE (pairOPE K q) ψ)
include h

/-- The energy of pairs in the second factor of a tensor product. -/
theorem pairEnergy_inr : pairEnergy K q (fun a => vac (𝕜 := K) (V := U) ⊗ₜ[K] ψ a) =
    tensorSum (0 : Module.End K U) (pairEnergy K q ψ) := by
  have h1 : pairStressX K q (fun a => vac (𝕜 := K) (V := U) ⊗ₜ[K] ψ a) +
      pairStressY K (fun a => vac (𝕜 := K) ⊗ₜ[K] ψ a) = vac (𝕜 := K) ⊗ₜ[K] (pairStressX K q ψ + pairStressY K ψ) := by
    refine Eq.trans ?_ (map_add (VertexAlgebraTools.tensorInrHom (𝕜 := K) (V := U) (W := W)) _ _).symm
    rw [map_pairStressX, map_pairStressY]
    rfl
  have h2 : proj (𝕜 := K) Parity.even (pairStressX K q ψ + pairStressY K ψ) = pairStressX K q ψ + pairStressY K ψ := by
    rw [map_add, (pairStressXY_even h).1, (pairStressXY_even h).2]
  refine TensorProduct.ext' fun t v => ?_
  rw [pairEnergy, h1, tensorSum_tmul, LinearMap.zero_apply, TensorProduct.zero_tmul, zero_add]
  exact VertexAlgebraTools.tensor_prod_vac_left_even_tmul 1 h2 t v

/-- A vector that is annihilated by all modes `x_j₍ₙ₎`, `y_j₍ₙ₎`, `n ≥ 0`, has the energy zero. -/
theorem pairEnergy_eq_zero {t : W} (ht : ∀ a (n : ℕ), prod (𝕜 := K) (n : ℤ) (ψ a) t = 0) : pairEnergy K q ψ t = 0 := by
  have h1 := pairStress_of_killed h ht 1
  rw [Nat.cast_one] at h1
  rw [pairEnergy, map_add, LinearMap.add_apply, h1.1, h1.2, add_zero]

/-- **The modes of the pairs change the energy**: `x_j₍ₙ₎` and `y_j₍ₙ₎` lower it by `2n + 1`. -/
theorem pairEnergy_prod (a : J ⊕ J) (n : ℤ) (t : W) : pairEnergy K q ψ (prod (𝕜 := K) n (ψ a) t) =
    prod (𝕜 := K) n (ψ a) (pairEnergy K q ψ t) - ((2 * n + 1 : ℤ) : K) • prod (𝕜 := K) n (ψ a) t := by
  have h2 : proj (𝕜 := K) Parity.even (pairStressX K q ψ + pairStressY K ψ) = pairStressX K q ψ + pairStressY K ψ := by
    rw [map_add, (pairStressXY_even h).1, (pairStressXY_even h).2]
  have h3 : ∀ j : ℕ, 2 ≤ j → prod (𝕜 := K) (j : ℤ) (pairStressX K q ψ + pairStressY K ψ) (ψ a) = 0 := fun j hj => by
    rw [map_add, LinearMap.add_apply, (pairStress_gen_of_two_le h a hj).1, (pairStress_gen_of_two_le h a hj).2,
      add_zero]
  have h4 := VertexAlgebraTools.comm_two h2 (h.homog a) h3 1 n t
  have h5 : prod (𝕜 := K) 1 (pairStressX K q ψ + pairStressY K ψ) (ψ a) = ψ a := by
    rw [map_add, LinearMap.add_apply, (pairStressX_gen h a).2, (pairStressY_gen h a).2]
    cases a.isLeft <;> simp
  have h6 : prod (𝕜 := K) 0 (pairStressX K q ψ + pairStressY K ψ) (ψ a) = (2 : K) • T (𝕜 := K) (ψ a) := by
    rw [map_add, LinearMap.add_apply, (pairStressX_gen h a).1, (pairStressY_gen h a).1, two_smul]
  rw [h5, h6, map_smul, LinearMap.smul_apply, prod_T_left, Int.cast_one, one_smul, Parity.koszulSign_even_left,
    one_smul, show 1 + n - 1 = n by ring] at h4
  change prod (𝕜 := K) 1 (pairStressX K q ψ + pairStressY K ψ) _ = prod (𝕜 := K) n (ψ a)
    (prod (𝕜 := K) 1 (pairStressX K q ψ + pairStressY K ψ) t) - _
  rw [h4]
  push_cast
  module

/-- **Subspaces that are stable under annihilation operators.** Let `W` be spanned by eigenvectors of the energy of the
pairs with the eigenvalues `0, 1, 2, …`, and let `s` be a set of the annihilation operators `x_j₍ₙ₎`, `y_j₍ₙ₎`,
`n ≥ 0`. Every nonzero subspace that is stable under the operators in `s` contains a vector different from zero that
they annihilate. -/
theorem exists_killed_pairs (htop : ⨆ n : ℕ, eigenspace (pairEnergy K q ψ) (n : K) = ⊤) (s : Set ((J ⊕ J) × ℕ))
    {N : Submodule K W} (hN : ∀ a ∈ s, ∀ t ∈ N, prod (𝕜 := K) (a.2 : ℤ) (ψ a.1) t ∈ N) (h0 : N ≠ ⊥) :
    ∃ t ∈ N, t ≠ 0 ∧ ∀ a ∈ s, prod (𝕜 := K) (a.2 : ℤ) (ψ a.1) t = 0 := by
  have : CharZero K := algebraRat.charZero K
  obtain ⟨t, ht, ht0, h1⟩ := exists_killed (G := fun a : s => prod (𝕜 := K) (a.1.2 : ℤ) (ψ a.1.1)) htop
    (d := fun a => 2 * a.1.2 + 1) (fun _ => Nat.succ_ne_zero _) (fun a t => by
      rw [pairEnergy_prod h]; push_cast; rfl) (fun a t ht => hN a.1 a.2 t ht) h0
  exact ⟨t, ht, ht0, fun a ha => h1 ⟨a, ha⟩⟩

end PairEnergy

/-! ### Vectors without letters -/

section Vacuum

variable {K : Type*} [Field K] [Algebra ℚ K] {J : Type*} [DecidableEq J] [Fintype J] {q : J → Parity} {U : Type*}
  [AddCommGroup U] [Module K U]

omit [Fintype J] in
/-- The algebra of the free pairs is spanned by eigenvectors of the energy for the weights `1/2` of all letters. -/
theorem hasEnergies_pairWeight : HasEnergies (pairWeight (R := K) q).energy (⊤ : Submodule K (FreePairs K q)) :=
  hasEnergies_top (pairWeight q).iSup_wtSpace

variable [VertexSuperAlgebra K U]

/-- **Vectors without letters.** A vector of `FreePairs ⊗ U` that is annihilated by all modes `x_j₍ₙ₎`, `y_j₍ₙ₎`,
`n ≥ 0`, of the free pairs has the form `|0⟩ ⊗ u`. -/
theorem eq_vac_tmul_of_killed {t : FreePairs K q ⊗[K] U} (h : ∀ a (n : ℕ),
    prod (𝕜 := K) (n : ℤ) (Voa.gen (pairOPE K q) a ⊗ₜ vac (𝕜 := K)) t = 0) :
    t = vac (𝕜 := K) ⊗ₜ FreePairs.killPairs q t := by
  have : CharZero K := algebraRat.charZero K
  have h1 := pairEnergy_eq_zero ((gen_hasOPE (pairOPE K q)).map
    (VertexAlgebraTools.tensorInlHom (𝕜 := K) (V := FreePairs K q) (W := U))) h
  rw [show pairEnergy K q (fun a => VertexAlgebraTools.tensorInlHom (𝕜 := K) (W := U) (Voa.gen (pairOPE K q) a)) =
    _ from
    pairEnergy_inl, pairEnergy_gen] at h1
  have h2 := hasEnergies_pairWeight.mem_tmulSpan_zero (hasEnergies_top iSup_eigenspace_zero)
    (by rw [VertexAlgebraTools.tmulSpan_top]; exact Submodule.mem_top) h1
  rw [top_inf_eq, ker_pairWeight_energy] at h2
  refine (Submodule.span_le (p := LinearMap.eqLocus LinearMap.id
    (TensorProduct.mk K (FreePairs K q) U (vac (𝕜 := K)) ∘ₗ FreePairs.killPairs q))).mpr ?_ h2
  rintro _ ⟨u, hu, w, -, rfl⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
  change (c • vac (𝕜 := K)) ⊗ₜ[K] w = vac (𝕜 := K) ⊗ₜ[K] FreePairs.killPairs q ((c • vac (𝕜 := K)) ⊗ₜ[K] w)
  rw [← TensorProduct.smul_tmul', map_smul, FreePairs.killPairs_inr, TensorProduct.tmul_smul]

/-- **Vectors without letters**, criterion with the energy. Let `t ∈ FreePairs ⊗ U` be a vector that is annihilated by
the modes `x_j₍ₙ₎`, `n ≥ 0`, and that has the energy zero for the weights one of `x_j` and zero of `y_j`. Then
`t = |0⟩ ⊗ u`. The modes `y_j₍ₙ₎`, `n ≥ 0`, lower this energy, and there are no negative energies. -/
theorem eq_vac_tmul_of_energy {t : FreePairs K q ⊗[K] U} (h : ∀ j (n : ℕ),
    prod (𝕜 := K) (n : ℤ) (Voa.gen (pairOPE K q) (.inl j) ⊗ₜ vac (𝕜 := K)) t = 0)
    (h0 : tensorSum (pairWeightX K q).energy (0 : Module.End K U) t = 0) :
    t = vac (𝕜 := K) ⊗ₜ FreePairs.killPairs q t := by
  have : CharZero K := algebraRat.charZero K
  refine eq_vac_tmul_of_killed fun a n => ?_
  rcases a with j | j
  · exact h j n
  have h1 := tensorSum_prod_inl (E₂ := (0 : Module.End K U)) ((pairWeightX K q).isEnergy rfl) n
    (Voa.gen (pairOPE K q) (.inr j)) t
  rw [h0, map_zero, add_zero, Weight.energy_gen, show (pairWeightX K q).wt (.inr j) = 0 from rfl, Nat.cast_zero,
    zero_smul, TensorProduct.zero_tmul, map_zero, LinearMap.zero_apply, zero_sub, ← neg_smul, ← Int.cast_neg] at h1
  exact eq_zero_of_energy (iSup_eigenspace_tensorSum (pairWeightX K q).iSup_wtSpace iSup_eigenspace_zero) (by omega) h1

/-- **Subspaces that are stable under the annihilation operators.** A nonzero subspace of `U ⊗ FreePairs` that is stable
under the modes `x_j₍ₙ₎` and `y_j₍ₙ₎`, `n ≥ 0`, of the free pairs contains a vector `u ⊗ |0⟩` with `u ≠ 0`. -/
theorem exists_tmul_vac_mem {N : Submodule K (U ⊗[K] FreePairs K q)} (hN : ∀ a (n : ℕ), ∀ t ∈ N,
    prod (𝕜 := K) (n : ℤ) (vac (𝕜 := K) ⊗ₜ Voa.gen (pairOPE K q) a) t ∈ N) (h0 : N ≠ ⊥) :
    ∃ u : U, u ≠ 0 ∧ u ⊗ₜ vac (𝕜 := K) ∈ N := by
  have : CharZero K := algebraRat.charZero K
  have h := (gen_hasOPE (pairOPE K q)).map (VertexAlgebraTools.tensorInrHom (𝕜 := K) (V := U) (W := FreePairs K q))
  have hE : pairEnergy K q (fun a => VertexAlgebraTools.tensorInrHom (𝕜 := K) (V := U) (Voa.gen (pairOPE K q) a)) =
      tensorSum (0 : Module.End K U) (pairWeight q).energy := by
    rw [← pairEnergy_gen, ← pairEnergy_inr (gen_hasOPE (pairOPE K q))]
    rfl
  obtain ⟨t, ht, ht0, h1⟩ := exists_killed_pairs h (by
    rw [hE]; exact iSup_eigenspace_tensorSum iSup_eigenspace_zero (pairWeight q).iSup_wtSpace) Set.univ
    (fun a _ t ht => hN a.1 a.2 t ht) h0
  have h2 := pairEnergy_eq_zero h fun a n => h1 (a, n) trivial
  rw [hE] at h2
  have h3 := (hasEnergies_top iSup_eigenspace_zero).mem_tmulSpan_zero hasEnergies_pairWeight
    (by rw [VertexAlgebraTools.tmulSpan_top]; exact Submodule.mem_top) h2
  rw [top_inf_eq, top_inf_eq, ker_pairWeight_energy] at h3
  obtain ⟨u, rfl⟩ : t ∈ LinearMap.range ((TensorProduct.mk K U (FreePairs K q)).flip (vac (𝕜 := K))) := by
    refine Submodule.span_le.mpr ?_ h3
    rintro _ ⟨u, -, w, hw, rfl⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    exact ⟨c • u, TensorProduct.smul_tmul c u _⟩
  exact ⟨u, fun h => ht0 (by rw [h, map_zero]), ht⟩

omit [Fintype J] in
/-- **The projection along the pairs annihilates the image of the energy operator** for the weights one of `x_j` and
zero of `y_j`. So it vanishes on the vectors of nonzero energy. -/
theorem killPairs_energy (t : FreePairs K q ⊗[K] U) :
    FreePairs.killPairs q (tensorSum (pairWeightX K q).energy (0 : Module.End K U) t) = 0 := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | tmul v u =>
    rw [tensorSum_tmul, LinearMap.zero_apply, TensorProduct.tmul_zero, add_zero]
    have hv : v ∈ Submodule.span K {v | ∃ l : List ((J ⊕ J) × ℤ), (∀ x ∈ l, x.2 < 0) ∧ v = Voa.word (pairOPE K q) l} :=
      Voa.span_word (pairOPE K q) ▸ Submodule.mem_top
    induction hv using Submodule.span_induction with
    | zero => rw [map_zero, TensorProduct.zero_tmul, map_zero]
    | add x y _ _ hx hy => rw [map_add, TensorProduct.add_tmul, map_add, hx, hy, add_zero]
    | smul c x _ hx => rw [map_smul, ← TensorProduct.smul_tmul', map_smul, hx, smul_zero]
    | mem x hx =>
      obtain ⟨l, hl, rfl⟩ := hx
      rw [Weight.energy_word, ← TensorProduct.smul_tmul', map_smul]
      cases l with
      | nil => rw [show wordDeg (pairWeightX K q).deg [] = 0 from rfl, Int.cast_zero, zero_smul]
      | cons x l =>
        rw [Voa.word_cons, ← Voa.prod_gen, ← VertexAlgebraTools.tensor_prod_vac_right_tmul,
          FreePairs.killPairs_gen q _ (hl x List.mem_cons_self), smul_zero]

end Vacuum

end W1Infinity.BRST
