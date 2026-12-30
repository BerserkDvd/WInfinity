module

public import Mathlib.Algebra.Lie.OfAssociative

import Mathlib.Tactic.Abel

/-!
# Derivations and iterated commutators in associative algebras

The iterated commutators `ad_x^m y = [x, [x, … [x, y] …]]` in an associative ring (`adIter`), with the rules for sums,
multiples and compositions and the Leibniz rule `ad_x^k (y z) = ∑_i C(k, i) (ad_x^i y)(ad_x^{k-i} z)` (`adIter_mul`).
So if powers of `ad_x` annihilate `y` and `z`, then a power of `ad_x` annihilates `y z` (`adIter_mul_eq_zero`).
Iterated commutators appear when a power of `x` is moved to the other side of `y`:
`x^l y = ∑_i C(l, i) (ad_x^i y) x^{l-i}` (`pow_mul_eq_sum_adIter`), and similarly for `y x^l`
(`mul_pow_eq_sum_adIter`).
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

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

/-- If `ad_x^k y = 0`, then `ad_x^l y = 0` for all `l ≥ k`. -/
theorem adIter_eq_zero_of_le {x y : A} {k l : ℕ} (h : adIter x k y = 0) (hkl : k ≤ l) : adIter x l y = 0 := by
  rw [← Nat.sub_add_cancel hkl, ← adIter_adIter, h, adIter_zero_right]

/-- If `ad_x^k y = 0` and `ad_x^l z = 0`, then `ad_x^{k+l} (y z) = 0`. -/
theorem adIter_mul_eq_zero {x y z : A} {k l : ℕ} (hy : adIter x k y = 0) (hz : adIter x l z = 0) :
    adIter x (k + l) (y * z) = 0 := by
  rw [adIter_mul]
  refine Finset.sum_eq_zero fun i _ => ?_
  obtain h | h := le_or_gt k i
  · rw [adIter_eq_zero_of_le hy h, zero_mul, smul_zero]
  · rw [adIter_eq_zero_of_le hz (show l ≤ k + l - i by omega), mul_zero, smul_zero]

/-- **Moving powers of `x` to the right**: `x^l y = ∑_i C(l, i) (ad_x^i y) x^{l-i}`. -/
theorem pow_mul_eq_sum_adIter (x y : A) (l : ℕ) :
    x ^ l * y = ∑ i ∈ Finset.range (l + 1), l.choose i • (adIter x i y * x ^ (l - i)) := by
  induction l with
  | zero => simp [adIter]
  | succ l ih =>
    rw [Finset.sum_choose_succ_nsmul (fun i j => adIter x i y * x ^ j), pow_succ', mul_assoc, ih, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [mul_smul_comm, ← smul_add, Nat.succ_sub hi', pow_succ', adIter, Ring.lie_def]
    congr 1
    simp only [mul_assoc, sub_mul]
    abel

/-- **Moving powers of `x` to the left**: `y x^l = ∑_i (-1)^i C(l, i) x^{l-i} (ad_x^i y)`. -/
theorem mul_pow_eq_sum_adIter (x y : A) (l : ℕ) :
    y * x ^ l = ∑ i ∈ Finset.range (l + 1), l.choose i • ((-1) ^ i * (x ^ (l - i) * adIter x i y)) := by
  induction l with
  | zero => simp [adIter]
  | succ l ih =>
    rw [Finset.sum_choose_succ_nsmul (fun i j => (-1) ^ i * (x ^ j * adIter x i y)), pow_succ, ← mul_assoc, ih,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [smul_mul_assoc, ← smul_add, Nat.succ_sub hi', pow_succ, pow_succ, adIter, Ring.lie_def]
    congr 1
    simp only [mul_assoc, mul_sub, neg_mul, one_mul, mul_neg]
    abel

end Iterates

end VertexAlgebraTools
