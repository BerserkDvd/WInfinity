module

public import W1Infinity.Yangian.Commutator
public import Mathlib.LinearAlgebra.Matrix.Notation

import Mathlib.Tactic.FinCases

/-!
# Dual numbers over a noncommutative ring and iterated commutators

Let `A` be an associative algebra. The dual numbers `x + ε y` over `A` (with `ε² = 0` and `ε` central) are realized
as the matrices `[[x, y], [0, x]]` (`dualNum x y`). Their products and commutators are computed on the two
components: `[x + ε x', y + ε y'] = [x, y] + ε ([x, y'] + [x', y])` (`dualNum_lie`). So the `ε`-part of an identity
between commutators of dual numbers is its derivative.

This is used in `W1Infinity.Yangian.Shifted.SerreSequence`: an identity proved for every sequence with the Serre
relations, applied to the sequence `a_j + ε a_{j+1}`, gives the image of the identity under the derivation
`a_j ↦ a_{j+1}`.

## Main statements

* `dualNum_lie`: the commutator of two dual numbers.
* `adIter_dualNum`: the iterated commutator `ad_{x + ε x'}^k (y + ε y') = ad_x^k y + ε adIterD x x' k y y'`, where
  `adIterD` is defined by the recursion `adIterD x x' (k + 1) y y' = [x, adIterD x x' k y y'] + [x', ad_x^k y]`.
* `adIter_succ_lie_of`: in any ring, `[F_i, F_j] = 0` for `F_m = ad_x^m y` implies `[F_{i+1}, F_j] = -[F_i, F_{j+1}]`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.Shifted

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A]

/-- **The dual number `x + ε y`** over `A`, with `ε² = 0` and `ε` commuting with `A`, realized as the matrix
`[[x, y], [0, x]]`. -/
def dualNum (x y : A) : Matrix (Fin 2) (Fin 2) A := !![x, y; 0, x]

/-- Dual numbers are added componentwise. -/
theorem dualNum_add (x x' y y' : A) : dualNum x x' + dualNum y y' = dualNum (x + y) (x' + y') := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dualNum]

/-- Dual numbers are subtracted componentwise. -/
theorem dualNum_sub (x x' y y' : A) : dualNum x x' - dualNum y y' = dualNum (x - y) (x' - y') := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dualNum]

/-- A scalar multiplies both components of a dual number. -/
theorem dualNum_smul (c : R) (x y : A) : c • dualNum x y = dualNum (c • x) (c • y) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dualNum]

/-- `0 + ε 0 = 0`. -/
theorem dualNum_zero : dualNum (0 : A) 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dualNum]

/-- `(x + ε x') (y + ε y') = x y + ε (x y' + x' y)`. -/
theorem dualNum_mul (x x' y y' : A) : dualNum x x' * dualNum y y' = dualNum (x * y) (x * y' + x' * y) := by
  simp [dualNum]

/-- **The commutator of two dual numbers**: `[x + ε x', y + ε y'] = [x, y] + ε ([x, y'] + [x', y])`. -/
theorem dualNum_lie (x x' y y' : A) :
    ⁅dualNum x x', dualNum y y'⁆ = dualNum ⁅x, y⁆ (⁅x, y'⁆ + ⁅x', y⁆) := by
  rw [Ring.lie_def, dualNum_mul, dualNum_mul, dualNum_sub, Ring.lie_def, Ring.lie_def, Ring.lie_def]
  congr 1
  abel

/-- Two equal dual numbers have equal `ε`-parts. -/
theorem snd_eq_of_dualNum_eq {x x' y y' : A} (h : dualNum x x' = dualNum y y') : x' = y' := by
  simpa [dualNum] using congrFun (congrFun h 0) 1

/-- The `ε`-part of the iterated commutator `ad_{x + ε x'}^k (y + ε y')` (`adIter_dualNum`): `adIterD x x' 0 y y' = y'`
and `adIterD x x' (k + 1) y y' = [x, adIterD x x' k y y'] + [x', ad_x^k y]`. -/
def adIterD (x x' : A) : ℕ → A → A → A
  | 0, _, y' => y'
  | k + 1, y, y' => ⁅x, adIterD x x' k y y'⁆ + ⁅x', adIter x k y⁆

/-- **The iterated commutator of dual numbers**: `ad_{x + ε x'}^k (y + ε y') = ad_x^k y + ε adIterD x x' k y y'`. -/
theorem adIter_dualNum (x x' y y' : A) (k : ℕ) :
    adIter (dualNum x x') k (dualNum y y') = dualNum (adIter x k y) (adIterD x x' k y y') := by
  induction k with
  | zero => rfl
  | succ k ih => rw [adIter, ih, dualNum_lie]; rfl

/-- In any ring, if `[F_i, F_j] = 0` for `F_m = ad_x^m y`, then `[F_{i+1}, F_j] = -[F_i, F_{j+1}]`: this is the
bracket of `[F_i, F_j] = 0` with `x`. -/
theorem adIter_succ_lie_of {B : Type*} [Ring B] (x y : B) (i j : ℕ)
    (h0 : ⁅adIter x i y, adIter x j y⁆ = 0) :
    ⁅adIter x (i + 1) y, adIter x j y⁆ = -⁅adIter x i y, adIter x (j + 1) y⁆ := by
  have h1 : ⁅x, ⁅adIter x i y, adIter x j y⁆⁆ = 0 := by rw [h0, lie_zero]
  rw [leibniz_lie] at h1
  exact eq_neg_of_add_eq_zero_left h1

end W1Infinity.Yangian.Shifted
