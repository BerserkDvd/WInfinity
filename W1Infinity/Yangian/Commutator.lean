module

public import Mathlib.Algebra.Lie.OfAssociative

import Mathlib.Tactic.Abel

/-!
# Derivations and iterated commutators in associative algebras
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### The commutator as a derivation -/

section Derivation

variable {A : Type*} [Ring A]

/-- `[d, xy] = [d, x]y + x[d, y]`. -/
theorem lie_mul_eq (d x y : A) : ⁅d, x * y⁆ = ⁅d, x⁆ * y + x * ⁅d, y⁆ := by
  simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc]
  abel

/-- `[xy, z] = x[y, z] + [x, z]y`. -/
theorem mul_lie_eq (x y z : A) : ⁅x * y, z⁆ = x * ⁅y, z⁆ + ⁅x, z⁆ * y := by
  simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc]
  abel

end Derivation

/-- The iterated commutator `ad_x^m y = [x, [x, … [x, y] …]]` (`m` commutators). -/
def adIter {B : Type*} [Ring B] (x : B) : ℕ → B → B
  | 0, y => y
  | m + 1, y => ⁅x, adIter x m y⁆

/-- A homomorphism of algebras maps iterated commutators to iterated commutators. -/
theorem map_adIter {R A B : Type*} [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B)
    (x y : A) (m : ℕ) : φ (adIter x m y) = adIter (φ x) m (φ y) := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [adIter, Ring.lie_def, map_sub, map_mul, ih]

/-- The iterated commutator changes its sign with its last argument: `ad_x^m (-y) = -ad_x^m y`. -/
theorem adIter_neg {B : Type*} [Ring B] (x y : B) (m : ℕ) : adIter x m (-y) = -adIter x m y := by
  induction m with
  | zero => rfl
  | succ m ih => rw [adIter, adIter, ih, lie_neg]

end W1Infinity.Yangian
