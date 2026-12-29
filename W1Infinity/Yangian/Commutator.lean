module

public import Mathlib.Algebra.Lie.OfAssociative

import Mathlib.Tactic.Abel

/-!
# Derivations and iterated commutators in associative algebras

The iterated commutators `ad_x^m y = [x, [x, … [x, y] …]]` in an associative ring (`adIter`), with the rules for sums,
multiples and compositions and the Leibniz rule `ad_x^k (y z) = ∑_i C(k, i) (ad_x^i y)(ad_x^{k-i} z)` (`adIter_mul`).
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

/-! ### Linearity, composition and the Leibniz rule -/

section Iterates

variable {A : Type*} [Ring A]

/-- `ad_x^m` is additive. -/
theorem adIter_add (x y z : A) (m : ℕ) : adIter x m (y + z) = adIter x m y + adIter x m z := by
  induction m with
  | zero => rfl
  | succ m ih => rw [adIter, adIter, adIter, ih, lie_add]

/-- `ad_x^m` commutes with subtraction. -/
theorem adIter_sub (x y z : A) (m : ℕ) : adIter x m (y - z) = adIter x m y - adIter x m z := by
  induction m with
  | zero => rfl
  | succ m ih => rw [adIter, adIter, adIter, ih, lie_sub]

/-- `ad_x^m` is linear: `ad_x^m (c y) = c ad_x^m y`. -/
theorem adIter_smul {R : Type*} [CommRing R] [Algebra R A] (x y : A) (c : R) (m : ℕ) :
    adIter x m (c • y) = c • adIter x m y := by
  induction m with
  | zero => rfl
  | succ m ih => rw [adIter, adIter, ih, lie_smul]

/-- `ad_x^m 0 = 0`. -/
theorem adIter_zero_right (x : A) (m : ℕ) : adIter x m (0 : A) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [adIter, ih, lie_zero]

/-- `ad_x^{m+1} y = ad_x^m [x, y]`. -/
theorem adIter_succ' (x y : A) (m : ℕ) : adIter x (m + 1) y = adIter x m ⁅x, y⁆ := by
  induction m with
  | zero => rfl
  | succ m ih => rw [adIter, ih, adIter]

/-- `ad_x^i ad_x^j y = ad_x^{i+j} y`. -/
theorem adIter_adIter (x y : A) (i j : ℕ) : adIter x i (adIter x j y) = adIter x (i + j) y := by
  induction i with
  | zero => simp [adIter]
  | succ i ih => rw [adIter, ih, show i + 1 + j = (i + j) + 1 by omega, adIter]

/-- If `[x, z] = 0`, then `[z, ad_x^m y] = ad_x^m [z, y]`. -/
theorem lie_adIter_of_commute (x y z : A) (hz : ⁅x, z⁆ = 0) (m : ℕ) : ⁅z, adIter x m y⁆ = adIter x m ⁅z, y⁆ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [adIter, adIter, ← ih, leibniz_lie z x, ← lie_skew z x, hz, neg_zero, zero_lie, zero_add]

/-- **The Leibniz rule for `ad_x^k` on products**: `ad_x^k (y z) = ∑_i C(k, i) (ad_x^i y) (ad_x^{k-i} z)`. -/
theorem adIter_mul (x y z : A) (k : ℕ) : adIter x k (y * z) =
    ∑ i ∈ Finset.range (k + 1), k.choose i • (adIter x i y * adIter x (k - i) z) := by
  induction k with
  | zero => simp [adIter]
  | succ k ih =>
    rw [Finset.sum_choose_succ_nsmul (fun i j => adIter x i y * adIter x j z), adIter, ih, lie_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := by simpa [Nat.lt_succ_iff] using hi
    rw [lie_nsmul, lie_mul_eq, show k + 1 - i = (k - i) + 1 by omega, adIter, adIter, smul_add, add_comm]

end Iterates

end W1Infinity.Yangian
