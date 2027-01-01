module

public import W1Infinity.Degenerate.CrossField
import W1Infinity.Degenerate.LineComposition
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Transport of a right endpoint across a spectator

In the tensor energy identity the second derivative moves to the
crossing row and cancels its incoming derivative. The two current
identities combine the potentials into the new right potential.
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

include hO

private theorem mixed_current (m : ℕ) (i : ℤ) (v : M) (w : S) :
    let X := laurentField φ hφ
    let Y := hD.series
    let B := laurentProduct (TensorProduct.mk R N T)
    let r := -(m : ℤ)-2
    let J := modeJ a b z M m
    let K := modeJ a b c T r
    ε' • (B (mulX (R := R) r (X (J v))) (Y i w)).coeff i +
      ε' • (B (X v) (mulX (R := R) r (Y (i+m+2) (modeJ a b c S m w)) -
        mulX (R := R) m (mapCoeff K (Y i w)))).coeff i +
      (B (mapCoeff (modeJ a b z N m) (X v)) (mapCoeff K (Y i w))).coeff i =
      crossed hφ hD i (J v ⊗ₜ modeJ a b c S r w) +
      ε' • crossed hφ hD (i+m+2) (modeJ a b (z+c) (M ⊗[R] S) m (v ⊗ₜ w)) := by
  dsimp only
  rw [modeJ_tmul, map_add, crossed_tmul, crossed_tmul, crossed_tmul, current_right_series hφ hO]
  simp only [map_sub, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
    laurentProduct_mulX_left, laurentProduct_mulX_right, HahnSeries.coeff_add, HahnSeries.coeff_sub,
    HahnSeries.coeff_smul, coeff_mulX, show i - (-(m : ℤ)-2) = i+m+2 by omega]
  rw [hD.current_series, show i - (-(m : ℤ)-2) = i+m+2 by omega]
  simp only [map_add, map_sub, map_smul, laurentProduct_mulX_right, HahnSeries.coeff_add,
    HahnSeries.coeff_sub, HahnSeries.coeff_smul, coeff_mulX, show i - (-(m : ℤ)-2) = i+m+2 by omega]
  module

/-- The crossed coefficient satisfies the energy identity for all sufficiently large cutoffs. -/
theorem energy_crossed (i : ℤ) (x : M ⊗[R] S) : ∀ᶠ k : ℕ in atTop,
    energyOp a b (z+c) (N ⊗[R] T) (crossed hφ hD i x) =
      crossed hφ hD i (energyOp a b (z+c) (M ⊗[R] S) x) +
        (ε * (((i : R) + 1 + u) * ((i : R) + 2 + u))) • crossed hφ hD (i+2) x + (2 * sigma₃ a b * ε') •
          ∑ m ∈ range k, ((m : R) + 1) • crossed hφ hD (i+m+2) (modeJ a b (z+c) (M ⊗[R] S) m x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    filter_upwards [hx, hy] with k hk hk'
    simp only [map_add, hk, hk', smul_add, Finset.sum_add_distrib]
    abel
  | tmul v w =>
    let X := laurentField φ hφ
    let Y := hD.series
    filter_upwards [energyOp_laurentProduct (ε₁ := a) (ε₂ := b) (ψ := z) (χ := c) (X v) (Y i w) i,
      eventually_energyOp_tmul (ε₁ := a) (ε₂ := b) (ψ := z) (χ := c) v w,
      energy_right_series hφ hO (Y i w) v i, hD.energy_series (X v) w i] with k he ht hx hy
    have hs := Finset.sum_congr (s₁ := range k) rfl fun m _ =>
      congrArg (fun r => ((m : R)+1) • r) (mixed_current hφ hO hD m i v w)
    simp only [smul_add, smul_comm _ ε', Finset.sum_add_distrib, ← Finset.smul_sum] at hs
    rw [ht, map_add, map_add, map_smul, map_sum, crossed_tmul, crossed_tmul, crossed_tmul, crossed_tmul, he, hx, hy]
    simp only [map_add, map_sub, map_sum, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.sum_apply, HahnSeries.coeff_add, HahnSeries.coeff_sub, HahnSeries.coeff_smul,
      HahnSeries.coeff_sum, laurentProduct_mulX_right, coeff_mulX, sub_neg_eq_add, product_deriv_sq,
      show (i : R)+1+u = i+u+1 by ring,
      show (i : R)+2+u = i+u+2 by ring] at hs ⊢
    linear_combination (norm := module) (2 * sigma₃ a b) • hs

/-- A right field remains a right field after a crossing. -/
theorem isInsertion_crossed :
    IsInsertion a b (z+c) (rightEnd ε ε' u) (fieldOp (crossed hφ hD)) :=
  isInsertion_rightEnd_iff.mpr ⟨current_crossed hφ hO hD, energy_crossed hφ hO hD⟩

end W1Infinity.Degenerate
