module

public import W1Infinity.Degenerate.LineComposition
import Mathlib.Tactic.Ring

/-!
# Leading term after a first order crossing

The simple pole of the scalar coefficient and the derivative of the
incoming power both contribute in degree minus one. Shifting this
coefficient back to index zero lowers the exponent by one.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Degenerate

open VertexAlgebraTools FormalCalculus GeneratingFunctions W1Infinity.W1Inf Filter
open scoped TensorProduct

variable {R : Type*} [CommRing R] [Algebra ℚ R]
  {M N S T : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup S] [Module R S] [AddCommGroup T] [Module R T]
  {φ : ℤ → M →ₗ[R] N}

/-- Reindexing the right field shifts the exponent in the insertion identity. -/
theorem isInsertion_right_reindex {a b z ε ε' t : R}
    [VertexModule R (W1Inf R a b z) M] [VertexModule R (W1Inf R a b z) N]
    (h : IsInsertion a b z (rightEnd ε ε' t) (fieldOp φ)) :
    IsInsertion a b z (rightEnd ε ε' (t-1)) (fieldOp fun i => φ (i-1)) := by
  obtain ⟨hc, he⟩ := isInsertion_rightEnd_iff.mp h
  refine isInsertion_rightEnd_iff.mpr ⟨fun m i v => ?_, fun i v => ?_⟩
  · rw [hc, show i-1-m = i-m-1 by omega]
  · filter_upwards [he (i-1) v] with l hl
    rw [hl, show i-1+2 = i+2-1 by omega]
    simp only [Int.cast_sub, Int.cast_one, show (i : R)-1+1+t = i+1+(t-1) by ring,
      show (i : R)-1+2+t = i+2+(t-1) by ring,
      show ∀ m : ℤ, i-1+m+2 = i+m+2-1 by intro; omega]

variable {C : ℤ × ℕ → S →ₗ[R] T} (ε t : R) (hφ : IsBoundedField φ)
  (hC : ∀ n, IsBoundedField fun i => C (i, n))

private theorem order_one_apply (i : ℤ) (v : M) (x : S) :
    let A := fieldComp LinearMap.id φ hφ v
    let B := crossComp LinearMap.id C hC x
    let P := laurentProduct (TensorProduct.mk R N T).flip
    composeRight ε t 1 φ hφ C hC i (v ⊗ₜ x) =
      (P (B.coeff 1) A).coeff i + ε • (((i : R)+1+t) • (P (B.coeff 0) A).coeff (i+1)) := by
  dsimp only
  rw [composeRight_tmul, transposeApply_eq _ _ _ _ (S := 0)
    (fun _ hs => coeff_crossComp_neg hC x hs) (J := 2) (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, one_apply_eq_self,
    Nat.cast_zero, sub_zero, Nat.cast_one, sub_self, pow_one, neg_neg, LinearMap.smul_apply,
    HahnSeries.coeff_add, HahnSeries.coeff_smul, coeff_derivX]

/-- The leading coefficient of the transposed first order operator. -/
theorem composeRight_ground {v : M} {x : S} {y : T} {β : R} (hv : ∀ i < 0, φ i v = 0)
    (h₀ : ∀ i < 0, C (i, 0) x = 0) (h₁ : ∀ i < -1, C (i, 1) x = 0)
    (hL : C (0, 0) x = y) (hP : C (-1, 1) x = β • y) :
    (∀ i < -1, composeRight ε t 1 φ hφ C hC i (v ⊗ₜ x) = 0) ∧
      composeRight ε t 1 φ hφ C hC (-1) (v ⊗ₜ x) = (β + ε * t) • (φ 0 v ⊗ₜ y) := by
  let A := fieldComp LinearMap.id φ hφ v
  let B := crossComp LinearMap.id C hC x
  have hA : ∀ j < 0, A.coeff j = 0 := hv
  have e (s : ℕ) (j : ℤ) : (B.coeff s).coeff j = C (j, s) x := coeff_crossComp hC x s j
  have hB : ∀ j < 0, (B.coeff 0).coeff j = 0 := fun j hj => (e 0 j).trans (h₀ j hj)
  have hB' : ∀ j < -1, (B.coeff 1).coeff j = 0 := fun j hj => (e 1 j).trans (h₁ j hj)
  constructor
  · intro i hi
    rw [order_one_apply]
    rw [coeff_laurentProduct _ hB' hA (k := 0) (by omega),
      coeff_laurentProduct _ hB hA (k := 0) (by omega), Finset.range_zero,
      Finset.sum_empty, Finset.sum_empty, smul_zero, smul_zero, add_zero]
  · rw [order_one_apply]
    rw [coeff_laurentProduct _ hB' hA (k := 1) (by decide),
      coeff_laurentProduct _ hB hA (k := 1) (by decide), Finset.sum_range_one, Finset.sum_range_one]
    have e₀ : (B.coeff 0).coeff 0 = y := (e 0 0).trans hL
    have e₁ : (B.coeff 1).coeff (-1) = β • y := (e 1 (-1)).trans hP
    change φ 0 v ⊗ₜ (B.coeff 1).coeff (-1) + ε • ((((-1 : ℤ) : R)+1+t) •
      (φ 0 v ⊗ₜ (B.coeff 0).coeff 0)) = _
    rw [e₀, e₁, TensorProduct.tmul_smul, Int.cast_neg, Int.cast_one, neg_add_cancel, zero_add,
      smul_smul, add_smul]

end W1Infinity.Degenerate
