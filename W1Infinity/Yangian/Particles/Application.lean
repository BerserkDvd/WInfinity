module

public import W1Infinity.FormalCalculus.SymbolAction
public import W1Infinity.FormalCalculus.SymbolTranspose
public import W1Infinity.Yangian.Particles.Symbols

import Mathlib.Tactic.LinearCombination

/-!
# The two actions on a symbol, after the application to a function

Let `O = ∑ c_{i,s} xⁱ (-ε∂)^(n-s)` be a differential operator of finite order whose coefficients are functions with
values in a module, and let `Ψ(x)` be a function with values in a module. The operators `crossLeftEnergy`,
`crossLeftCurrent` and `crossRightEnergy`, `crossRightCurrent` act on `O` from the left and from the right. This file
computes the result of the application of `O` to `Ψ` (`symbolApply`), and of the transposed operator
(`transposeApply`):

* the operators from the left contain the position `x` of the value,
* those from the right, without a current, become the derivatives and the powers of `x` of the function.

For the transposed operator the two sides are exchanged.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.Particles

open FormalCalculus
open Finset (range)

/-! ### The operator itself -/

section Application

variable {R : Type*} [CommRing R] [Algebra ℚ R] {M N L : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [AddCommGroup L] [Module R L] (B : M →ₗ[R] N →ₗ[R] L) {ε ε' : R} (τ s₀ : R) (n : ℕ)
  (C : HahnSeries ℤ (HahnSeries ℤ M)) (Ψ : HahnSeries ℤ N)

omit [Algebra ℚ R] in
/-- The current that acts from the left on a symbol, after the application to a function. -/
theorem symbolApply_crossLeftCurrent (J : ℤ → Module.End R M) (m : ℤ) :
    symbolApply B (-ε) s₀ n (crossLeftCurrent ε' J m C) Ψ =
      symbolApply B (-ε) s₀ n (mapCoeff (mapCoeff (J m)) C) Ψ + ε' • mulX (R := R) m (symbolApply B (-ε) s₀ n C Ψ) := by
  rw [crossLeftCurrent, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, symbolApply_mulX_left]

/-- The current of a line that crosses the surface, acting from the right: it becomes the multiplication of the
function. -/
theorem symbolApply_crossRightCurrent (m : ℤ) :
    symbolApply B (-ε) s₀ n (crossRightCurrent ε ε' (n : R) (fun _ => 0) m C) Ψ =
      ε' • symbolApply B (-ε) s₀ n C (mulX (R := R) m Ψ) := by
  rw [crossRightCurrent, mapCoeff_zero, mapCoeff_zero, zero_add, LinearMap.smul_apply, map_smul, LinearMap.smul_apply,
    symbolApply_mulX_right]

omit [Algebra ℚ R] in
/-- Without a current there are no creation operators. -/
theorem creation_fun_zero (r m : ℕ) : creation (fun _ => (0 : Module.End R M)) r m = 0 := by
  induction r generalizing m with
  | zero => rfl
  | succ r ih => rw [creation, ih, smul_zero]

variable {C} (hC : ∀ s : ℤ, (n : ℤ) < s → C.coeff s = 0) (hε : ε' * ε = 1)
include hC hε

omit [Algebra ℚ R] in
/-- The energy operator that acts from the left on a symbol, after the application to a function. -/
theorem symbolApply_crossLeftEnergy (E : Module.End R M) (J : ℤ → Module.End R M) :
    symbolApply B (-ε) s₀ n (crossLeftEnergy ε ε' τ E J C) Ψ =
      symbolApply B (-ε) s₀ n (mapCoeff (mapCoeff E) C) Ψ + ε • derivX s₀ (derivX s₀ (symbolApply B (-ε) s₀ n C Ψ)) +
        (2 * τ) • symbolApply B (-ε) s₀ n (mapCoeff (seriesOp (creation J 1)) C) Ψ := by
  have ha : -ε' * -ε = 1 := by rw [neg_mul_neg, hε]
  have hD : ∀ s : ℤ, (n : ℤ) < s →
      ((mapCoeff (derivX (0 : R)) + (-ε') • mulX (-1) : Module.End R (HahnSeries ℤ (HahnSeries ℤ M))) C).coeff s = 0 :=
    fun s hs => by
      rw [LinearMap.add_apply, LinearMap.smul_apply, HahnSeries.coeff_add, HahnSeries.coeff_smul, coeff_mapCoeff,
        coeff_mulX, hC s hs, hC _ (by omega), map_zero, smul_zero, add_zero]
  rw [← symbolApply_deriv_left B (-ε) s₀ n hC Ψ ha, ← symbolApply_deriv_left B (-ε) s₀ n hD Ψ ha, crossLeftEnergy, addE,
    LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, mul_apply_eq_comp, map_add,
    map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply]

/-- The energy operator of a line that crosses the surface, acting from the right: it becomes the second derivative of
the function. -/
theorem symbolApply_crossRightEnergy :
    symbolApply B (-ε) s₀ n (crossRightEnergy ε ε' τ (n : R) 0 (fun _ => 0) C) Ψ =
      ε • symbolApply B (-ε) s₀ n C (derivX s₀ (derivX s₀ Ψ)) := by
  have hD : ∀ s : ℤ, (n : ℤ) < s → (mulX (R := R) (-1) C).coeff s = 0 := fun s hs => by
    rw [coeff_mulX, hC _ (by omega)]
  have e0 : seriesOp (creation (fun _ => (0 : Module.End R M)) 1) = 0 := by
    rw [show creation (fun _ => (0 : Module.End R M)) 1 = 0 from funext fun m => creation_fun_zero 1 m, map_zero]
  rw [crossRightEnergy, addE, e0, map_zero, mapCoeff_zero, mapCoeff_zero, smul_zero, add_zero, zero_add,
    LinearMap.smul_apply, mul_apply_eq_comp, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, map_smul, map_smul,
    map_smul, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, symbolApply_deriv_right B (-ε) s₀ n hD,
    symbolApply_deriv_right B (-ε) s₀ n hC, smul_smul, smul_smul, smul_smul, smul_smul]
  congr 1
  linear_combination (ε * (ε' * ε) + ε) * hε

end Application

/-! ### The transposed operator -/

section Transposed

variable {R : Type*} [CommRing R] [Algebra ℚ R] {M N L : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [AddCommGroup L] [Module R L] (B : M →ₗ[R] N →ₗ[R] L) {ε ε' : R} (τ s₀ : R) (n : ℕ)
  (C : HahnSeries ℤ (HahnSeries ℤ M)) (Ψ : HahnSeries ℤ N)

omit [Algebra ℚ R] in
/-- The current that acts from the left on a symbol, after the application of the transposed operator. -/
theorem transposeApply_crossLeftCurrent (J : ℤ → Module.End R M) (m : ℤ) :
    transposeApply B (-ε) s₀ n (crossLeftCurrent ε' J m C) Ψ =
      transposeApply B (-ε) s₀ n (mapCoeff (mapCoeff (J m)) C) Ψ +
        ε' • transposeApply B (-ε) s₀ n C (mulX (R := R) m Ψ) := by
  rw [crossLeftCurrent, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, transposeApply_mulX_left]

/-- The current of a line that crosses the surface, acting from the right: it multiplies the value. -/
theorem transposeApply_crossRightCurrent (m : ℤ) :
    transposeApply B (-ε) s₀ n (crossRightCurrent ε ε' (n : R) (fun _ => 0) m C) Ψ =
      ε' • mulX (R := R) m (transposeApply B (-ε) s₀ n C Ψ) := by
  rw [crossRightCurrent, mapCoeff_zero, mapCoeff_zero, zero_add, LinearMap.smul_apply, map_smul, LinearMap.smul_apply,
    transposeApply_mulX_right]

variable {C} (hC : ∀ s : ℤ, (n : ℤ) < s → C.coeff s = 0) (hε : ε' * ε = 1)
include hC hε

omit [Algebra ℚ R] in
/-- The energy operator that acts from the left on a symbol, after the application of the transposed operator. -/
theorem transposeApply_crossLeftEnergy (E : Module.End R M) (J : ℤ → Module.End R M) :
    transposeApply B (-ε) s₀ n (crossLeftEnergy ε ε' τ E J C) Ψ =
      transposeApply B (-ε) s₀ n (mapCoeff (mapCoeff E) C) Ψ +
        ε • transposeApply B (-ε) s₀ n C (derivX s₀ (derivX s₀ Ψ)) +
          (2 * τ) • transposeApply B (-ε) s₀ n (mapCoeff (seriesOp (creation J 1)) C) Ψ := by
  have ha : -ε' * -ε = 1 := by rw [neg_mul_neg, hε]
  have hD : ∀ s : ℤ, (n : ℤ) < s →
      ((mapCoeff (derivX (0 : R)) + (-ε') • mulX (-1) : Module.End R (HahnSeries ℤ (HahnSeries ℤ M))) C).coeff s = 0 :=
    fun s hs => by
      rw [LinearMap.add_apply, LinearMap.smul_apply, HahnSeries.coeff_add, HahnSeries.coeff_smul, coeff_mapCoeff,
        coeff_mulX, hC s hs, hC _ (by omega), map_zero, smul_zero, add_zero]
  rw [← neg_neg (transposeApply B (-ε) s₀ n C (derivX s₀ (derivX s₀ Ψ))),
    ← transposeApply_deriv_left B (-ε) s₀ n hC (derivX s₀ Ψ) ha, ← transposeApply_deriv_left B (-ε) s₀ n hD Ψ ha,
    crossLeftEnergy, addE, LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    mul_apply_eq_comp, map_add, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.smul_apply]

/-- The energy operator of a line that crosses the surface, acting from the right: it becomes the second derivative of
the value. -/
theorem transposeApply_crossRightEnergy :
    transposeApply B (-ε) s₀ n (crossRightEnergy ε ε' τ (n : R) 0 (fun _ => 0) C) Ψ =
      ε • derivX s₀ (derivX s₀ (transposeApply B (-ε) s₀ n C Ψ)) := by
  have hD : ∀ s : ℤ, (n : ℤ) < s → (mulX (R := R) (-1) C).coeff s = 0 := fun s hs => by
    rw [coeff_mulX, hC _ (by omega)]
  have e0 : seriesOp (creation (fun _ => (0 : Module.End R M)) 1) = 0 := by
    rw [show creation (fun _ => (0 : Module.End R M)) 1 = 0 from funext fun m => creation_fun_zero 1 m, map_zero]
  rw [crossRightEnergy, addE, e0, map_zero, mapCoeff_zero, mapCoeff_zero, smul_zero, add_zero, zero_add,
    LinearMap.smul_apply, mul_apply_eq_comp, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, map_smul, map_smul,
    map_smul, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    transposeApply_deriv_right B (-ε) s₀ n hD, transposeApply_deriv_right B (-ε) s₀ n hC, map_smul, smul_smul,
    smul_smul, smul_smul, smul_smul]
  congr 1
  linear_combination (ε * (ε' * ε) + ε) * hε

end Transposed

end W1Infinity.Yangian.Particles
