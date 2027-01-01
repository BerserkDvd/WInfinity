module

public import W1Infinity.Degenerate.CrossSeries
public import W1Infinity.Degenerate.SurfaceLines
import Mathlib.Tactic.Module

/-!
# Composition of a right field with a crossing

For output index i take coefficient i of the product of the incident
field and the series of degree changes for that output. The uniform
lower bound gives a bounded field again. Ground coefficients multiply
and the intermediate current terms cancel.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Degenerate

open VertexAlgebraTools FormalCalculus GeneratingFunctions W1Infinity.W1Inf Filter
open scoped TensorProduct
open Finset (range)

variable {R : Type*} [Field R] [Algebra ℚ R] {a b z c ε ε' t u : R}
  {M N S T : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup S] [Module R S] [AddCommGroup T] [Module R T]
  [VertexModule R (W1Inf R a b z) M] [VertexModule R (W1Inf R a b z) N]
  [VertexModule R (W1Inf R a b c) S] [VertexModule R (W1Inf R a b c) T]
  {φ : ℤ → M →ₗ[R] N} (hφ : IsBoundedField φ)
  (hO : IsInsertion a b z (rightEnd ε ε' t) (fieldOp φ))
  {D : ℤ → ℤ → S →ₗ[R] T} (hD : IsCrossing a b c ε ε' t u D)

local notation "L" => HahnSeries ℤ

attribute [local instance] tensorModule

/-- Attach the crossing on the second tensor factor. -/
def crossed (i : ℤ) : M ⊗[R] S →ₗ[R] N ⊗[R] T :=
  coeffHom R _ i ∘ₗ TensorProduct.lift
    ((laurentProduct (TensorProduct.mk R N T)).compl₁₂ (laurentField φ hφ) (hD.series i))

/-- The crossed coefficient on a pure tensor is the bilinear crossing. -/
theorem crossed_tmul (i : ℤ) (v : M) (w : S) :
    crossed hφ hD i (v ⊗ₜ w) =
      (laurentProduct (TensorProduct.mk R N T) (laurentField φ hφ v) (hD.series i w)).coeff i := rfl

/-- The coefficients vanish below a fixed bound on each input. -/
theorem crossed_bounded : IsBoundedField (crossed hφ hD) := by
  refine isBoundedField_of_tmul fun v w => ?_
  obtain ⟨l, hl⟩ := hφ v
  obtain ⟨k, hk⟩ := hD.bounded w
  refine ⟨l+k, fun i hi => ?_⟩
  have e : ∀ j < l, (laurentField φ hφ v).coeff j = 0 := hl
  have f : ∀ j < k, (hD.series i w).coeff j = 0 := fun j hj => hk j i hj
  rw [crossed_tmul, coeff_laurentProduct _ e f (k := 0) (by omega), Finset.range_zero, Finset.sum_empty]

/-- The first coefficient on the tensor of ground states factors. -/
theorem crossed_ground {v : M} {w : S} (hv : ∀ j < 0, φ j v = 0)
    (hw : ∀ j < 0, ∀ d, D j d w = 0) :
    (∀ i < 0, crossed hφ hD i (v ⊗ₜ w) = 0) ∧
    crossed hφ hD 0 (v ⊗ₜ w) = φ 0 v ⊗ₜ D 0 0 w := by
  have e : ∀ j < 0, (laurentField φ hφ v).coeff j = 0 := hv
  have f : ∀ i, ∀ j < 0, (hD.series i w).coeff j = 0 := fun i j hj => hw j hj i
  constructor
  · intro i hi
    rw [crossed_tmul, coeff_laurentProduct _ e (f i) (k := 0) (by omega), Finset.range_zero, Finset.sum_empty]
  · rw [crossed_tmul, coeff_laurentProduct _ e (f 0) (k := 1) (by omega), Finset.sum_range_one]
    rfl

include hO in
/-- The current relation passes through the crossing. -/
theorem current_crossed (m i : ℤ) (x : M ⊗[R] S) :
    modeJ a b (z+c) (N ⊗[R] T) m (crossed hφ hD i x) =
      crossed hφ hD i (modeJ a b (z+c) (M ⊗[R] S) m x) + ε' • crossed hφ hD (i-m) x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]; module
  | tmul v w =>
    have e : ∀ x y, modeJ a b (z+c) (N ⊗[R] T) m (x ⊗ₜ y) =
        modeJ a b z N m x ⊗ₜ y + x ⊗ₜ modeJ a b c T m y := fun _ _ => modeJ_tmul a b z c _ _ m
    rw [modeJ_tmul, map_add, crossed_tmul, crossed_tmul, crossed_tmul, crossed_tmul,
      product_action (TensorProduct.mk R N T) e, current_right_series hφ hO, hD.current_series]
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      laurentProduct_mulX_left, laurentProduct_mulX_right, HahnSeries.coeff_add,
      HahnSeries.coeff_sub, HahnSeries.coeff_smul, coeff_mulX]
    module

end W1Infinity.Degenerate
