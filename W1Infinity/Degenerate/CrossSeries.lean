module

public import W1Infinity.Degenerate.WeightedCrossing
public import W1Infinity.FormalCalculus.LaurentStable
public import VertexAlgebraTools.DifferentialOperators.FiniteOrder
public import W1Infinity.Degenerate.Junctions
import Mathlib.Tactic.Ring

/-!
# Laurent series for an incident field and a crossing

A fixed output index selects one row of the crossing. Assemble its
coefficients into a Laurent series in the degree change. The identities
below hold inside a Laurent product in each fixed degree.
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

/-- The series of degree changes with output index i. -/
def IsCrossing.series (i : ℤ) : S →ₗ[R] L T :=
  laurentField (fun k => D k i) fun w => (hD.bounded w).imp fun _ h k hk => h k i hk

/-- The series of a crossing has the prescribed coefficients. -/
theorem IsCrossing.coeff_series (i k : ℤ) (w : S) : (hD.series i w).coeff k = D k i w := rfl

/-- The current acts on the series by the crossing rule. -/
theorem IsCrossing.current_series (m i : ℤ) (w : S) :
    mapCoeff (modeJ a b c T m) (hD.series i w) =
      hD.series i (modeJ a b c S m w) + ε' • mulX (R := R) m (hD.series (i-m) w) -
        ε' • mulX (R := R) m (hD.series i w) := by
  apply HahnSeries.ext
  funext k
  simp only [coeff_mapCoeff, HahnSeries.coeff_sub, HahnSeries.coeff_add, HahnSeries.coeff_smul,
    coeff_mulX, coeff_series, hD.current]

include hO in
/-- The current relation on the right holds coefficientwise. -/
theorem current_right_series (m : ℤ) (v : M) :
    mapCoeff (modeJ a b z N m) (laurentField φ hφ v) =
      laurentField φ hφ (modeJ a b z M m v) + ε' • mulX (R := R) m (laurentField φ hφ v) := by
  apply HahnSeries.ext
  funext i
  simp only [coeff_mapCoeff, HahnSeries.coeff_add, HahnSeries.coeff_smul, coeff_mulX]
  exact (isInsertion_rightEnd_iff.mp hO).1 _ _ _

include hO in
/-- The energy relation on the right holds coefficientwise. -/
theorem energy_right_series (A : L T) (v : M) (i : ℤ) :
    let X := laurentField φ hφ
    let B := laurentProduct (TensorProduct.mk R N T)
    ∀ᶠ l : ℕ in atTop,
      (B (mapCoeff (energyOp a b z N) (X v)) A).coeff i =
      (B (X (energyOp a b z M v) + ε • derivX t (derivX t (X v)) +
        (2 * sigma₃ a b * ε') • ∑ m ∈ range l, ((m : R)+1) •
          mulX (R := R) (-(m : ℤ)-2) (X (modeJ a b z M m v))) A).coeff i := by
  dsimp only
  simp only [← laurentProduct_flip (TensorProduct.mk R N T)]
  apply stable_product
  · intro j
    filter_upwards [(isInsertion_rightEnd_iff.mp hO).2 j v] with l hl
    simp only [coeff_mapCoeff, HahnSeries.coeff_add, HahnSeries.coeff_smul, HahnSeries.coeff_sum,
      coeff_derivX, coeff_mulX, Int.cast_add, Int.cast_one, smul_smul,
      show j+1+1 = j+2 by omega, show (j : R)+1+1 = j+2 by ring,
      show ∀ m : ℤ, j-(-m-2) = j+m+2 by intro; omega, mul_assoc]
    simpa only [mul_assoc] using! hl
  · intro b'
    obtain ⟨m, hm⟩ := smooth_modeJ a b z M v
    filter_upwards [eventually_ge_atTop m] with k hk
    intro j _
    rw [Finset.sum_range_succ, hm _ (Int.ofNat_le.mpr hk), map_zero, map_zero, smul_zero, add_zero]

/-- The series of the crossing satisfies the energy identity. -/
theorem IsCrossing.energy_series (A : L N) (w : S) (i : ℤ) :
    let Y := hD.series
    let B := laurentProduct (TensorProduct.mk R N T)
    let r := -(i : R)-t-1
    ∀ᶠ l : ℕ in atTop,
      (B A (mapCoeff (energyOp a b c T) (Y i w))).coeff i =
      (B A (Y i (energyOp a b c S w) -
        ε • (derivX r (derivX r (Y i w)) -
          (((i : R)+u+1)*(i+u+2)) • mulX (R := R) (-2) (Y (i+2) w)) +
        (2 * sigma₃ a b * ε') • ∑ m ∈ range l, ((m : R)+1) •
          (mulX (R := R) (-(m : ℤ)-2) (Y (i+m+2) (modeJ a b c S m w)) -
            mulX (R := R) m (mapCoeff (modeJ a b c T (-(m : ℤ)-2)) (Y i w))))).coeff i := by
  dsimp only
  apply stable_product
  · intro j
    filter_upwards [hD.energy j i w] with l hl
    simp only [coeff_mapCoeff, HahnSeries.coeff_add, HahnSeries.coeff_sub, HahnSeries.coeff_smul,
      HahnSeries.coeff_sum, coeff_derivX, coeff_mulX, coeff_series, Int.cast_add, Int.cast_one,
      show j+1+1 = j+2 by omega, show j-(-2) = j+2 by omega,
      show (j : R)+1+(-i-t-1) = j-i-t by ring,
      show (j : R)+1+1+(-i-t-1) = j+1-i-t by ring,
      show ∀ m : ℤ, j-(-m-2) = j+m+2 by intro; omega, smul_smul]
    simpa only [smul_smul] using hl
  · intro b'
    obtain ⟨m, hm⟩ := smooth_modeJ a b c S w
    obtain ⟨K, hK⟩ := hD.bounded w
    filter_upwards [eventually_ge_atTop m, eventually_ge_atTop ((b'-K+1).toNat)] with k hk hk'
    intro j hj
    rw [Finset.sum_range_succ, hm _ (Int.ofNat_le.mpr hk), map_zero, map_zero]
    simp only [HahnSeries.coeff_add, HahnSeries.coeff_smul, HahnSeries.coeff_sub, coeff_mulX, coeff_mapCoeff,
      coeff_series, hK (j-k) i (by omega), map_zero, HahnSeries.coeff_zero, sub_zero, smul_zero, add_zero]

end W1Infinity.Degenerate
