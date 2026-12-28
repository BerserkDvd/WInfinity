module

public import W1Infinity.Yangian.Shifted.Horizontal

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Brackets of the letters `a₂`, `a₃` with the iterated commutators of a sequence with the Serre relations

Let `a₀, a₁, a₂, …` satisfy the Serre relations (`W1Infinity.Yangian.Shifted.IsSerre`), write `φ = ad a₁` and
`F_m = φ^m a₀`. This file computes the brackets of `a₂` and `a₃` with `F_m` as iterates of `φ` on a few fixed
elements. These closed forms enter the bracket of `ψ₄` with the vertical modes
(`W1Infinity.Yangian.Shifted.PsiFour`). It also contains general facts on the iterates `ad_x^m`, among them the
Leibniz rule for products.

## Main statements

* `adIter_mul`: `ad_x^k (y z) = ∑_i C(k, i) (ad_x^i y)(ad_x^{k-i} z)` in every ring.
* `IsSerre.lie_two_adIter_eq`: `[a₂, F_k] = (k + 1) φ^k [a₂, a₀]`.
* `IsSerre.lie_two_adIter_succ`: `[a₂, φ^{m+1} y] = φ^{m+1} [a₂, y] - (m + 1) φ^m [[a₁, a₂], y]` for every `y`.
* `IsSerre.lie_lie_one_three_adIter`: `[[a₁, a₃], F_k] = -φ^{k+1} [a₃, a₀] - (k + 1) φ^k [a₂, [a₂, a₀]]`.
* `IsSerre.two_lie_three_adIter`:
  `2 [a₃, F_{k+1}] = 2(k + 2) φ^{k+1} [a₃, a₀] + (k + 1)(k + 2) φ^k [a₂, [a₂, a₀]]`.

## Proof

Four Serre relations are used: at `(1, 1, 1)`, `[a₁, [a₁, a₂]] = 0`, so `ad [a₁, a₂]` commutes with `φ`; at
`(1, 1, 2)`, `[a₁, [a₁, a₃]] = [[a₁, a₂], a₂]`, so `φ³ a₃ = 0` and `ad φ²a₃` commutes with `φ`; at `(0, 1, 2)`,
`[[a₁, a₃], a₀] = -φ [a₃, a₀] - [a₂, [a₂, a₀]]`; and at `(0, 1, 1)`, `[a₀, [a₁, a₂]] = -[a₁, [a₀, a₂]]`. Together
they give `[φ² a₃, a₀] = φ [a₂, [a₂, a₀]]`. The bracket of `x = a₂, a₃, [a₁, a₃]` with `F_{k+1} = [a₁, F_k]` is
`[[x, a₁], F_k] + [a₁, [x, F_k]]`, and each closed form follows by induction on `k`. The formula for `a₂` comes from
`W1Infinity.Yangian.Shifted.IsSerre.lie_one_lie_two_adIter`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.Shifted

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type*} [CommRing R] [Algebra ℚ R] {A : Type*} [Ring A] [Algebra R A]

section Iterates

omit [Algebra ℚ R]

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

section Letters

variable {a : ℕ → A}

/-- `[a₁, [a₁, a₂]] = 0`: the Serre relation at `(1, 1, 1)`. -/
theorem IsSerre.lie_one_lie_one_two (h : IsSerre R a) : ⁅a 1, ⁅a 1, a 2⁆⁆ = 0 := by
  simpa using h.shift.lie_lie_zero

/-- **`[a₂, F_k] = (k+1) ad_{a₁}^k [a₂, a₀]`** for `F_m = ad_{a₁}^m a₀`. -/
theorem IsSerre.lie_two_adIter_eq (h : IsSerre R a) (k : ℕ) :
    ⁅a 2, adIter (a 1) k (a 0)⁆ = ((k : R) + 1) • adIter (a 1) k ⁅a 2, a 0⁆ := by
  induction k with
  | zero => simp [adIter]
  | succ k ih =>
    have hs := h.lie_one_lie_two_adIter k
    rw [ih, lie_smul, smul_smul, show ⁅a 1, adIter (a 1) k ⁅a 2, a 0⁆⁆ = adIter (a 1) (k + 1) ⁅a 2, a 0⁆ from rfl]
      at hs
    refine eq_of_natCast_smul_eq (R := R) (n := k + 1) (by omega) ?_
    push_cast
    rw [← hs, smul_smul]
    congr 1
    ring

/-- `[b, ad_{a₁}^m y] = ad_{a₁}^m [b, y]` for `b = [a₁, a₂]`. -/
theorem IsSerre.lie_one_two_adIter (h : IsSerre R a) (y : A) (m : ℕ) :
    ⁅⁅a 1, a 2⁆, adIter (a 1) m y⁆ = adIter (a 1) m ⁅⁅a 1, a 2⁆, y⁆ :=
  lie_adIter_of_commute _ _ _ h.lie_one_lie_one_two m

/-- `[a₂, ad_{a₁}^{m+1} y] = ad_{a₁}^{m+1} [a₂, y] - (m+1) ad_{a₁}^m [[a₁, a₂], y]`. -/
theorem IsSerre.lie_two_adIter_succ (h : IsSerre R a) (y : A) (m : ℕ) :
    ⁅a 2, adIter (a 1) (m + 1) y⁆ =
      adIter (a 1) (m + 1) ⁅a 2, y⁆ - ((m : R) + 1) • adIter (a 1) m ⁅⁅a 1, a 2⁆, y⁆ := by
  induction m with
  | zero =>
    simp only [adIter, Nat.cast_zero, zero_add, one_smul]
    rw [leibniz_lie, ← lie_skew (a 2) (a 1), neg_lie]
    abel
  | succ m ih =>
    rw [adIter, leibniz_lie, ← lie_skew (a 2) (a 1), neg_lie, ih, h.lie_one_two_adIter, lie_sub, lie_smul,
      adIter, adIter, show adIter (a 1) (m + 1 + 1) ⁅a 2, y⁆ = ⁅a 1, ⁅a 1, adIter (a 1) m ⁅a 2, y⁆⁆⁆ from rfl]
    push_cast
    module

/-- `[a₁, [a₁, a₃]] = [[a₁, a₂], a₂]`: the Serre relation at `(1, 1, 2)`. -/
theorem IsSerre.lie_one_lie_one_three (h : IsSerre R a) : ⁅a 1, ⁅a 1, a 3⁆⁆ = ⁅⁅a 1, a 2⁆, a 2⁆ := by
  have h0 := h 1 1 2
  simp only [sym3, Nat.reduceAdd, lie_self, lie_zero, add_zero] at h0
  have e : ⁅a 2, ⁅a 1, a 2⁆⁆ = -⁅⁅a 1, a 2⁆, a 2⁆ := by rw [← lie_skew]
  rw [e] at h0
  have h2 : ((2 : ℕ) : R) • (⁅a 1, ⁅a 1, a 3⁆⁆ - ⁅⁅a 1, a 2⁆, a 2⁆) = 0 := by
    rw [← h0]
    push_cast
    module
  exact sub_eq_zero.mp (eq_zero_of_natCast_smul (R := R) (by norm_num) h2)

/-- `ad_{a₁}³ a₃ = 0`. -/
theorem IsSerre.lie_one_lie_one_lie_one_three (h : IsSerre R a) : ⁅a 1, ⁅a 1, ⁅a 1, a 3⁆⁆⁆ = 0 := by
  rw [h.lie_one_lie_one_three, leibniz_lie, h.lie_one_lie_one_two, zero_lie, zero_add, lie_self]

/-- `[[a₁, a₃], a₀] = -[a₁, [a₃, a₀]] - [a₂, [a₂, a₀]]`: the Serre relation at `(0, 1, 2)`. -/
theorem IsSerre.lie_lie_one_three_zero (h : IsSerre R a) :
    ⁅⁅a 1, a 3⁆, a 0⁆ = -⁅a 1, ⁅a 3, a 0⁆⁆ - ⁅a 2, ⁅a 2, a 0⁆⁆ := by
  have h0 := h 0 1 2
  simp only [sym3, Nat.reduceAdd, lie_self, lie_zero, add_zero] at h0
  have e1 : ⁅⁅a 1, a 3⁆, a 0⁆ = -⁅a 0, ⁅a 1, a 3⁆⁆ := by rw [← lie_skew]
  have e2 : ⁅a 1, ⁅a 0, a 3⁆⁆ = -⁅a 1, ⁅a 3, a 0⁆⁆ := by rw [← lie_skew (a 3) (a 0), lie_neg, neg_neg]
  have e3 : ⁅a 1, ⁅a 2, a 1⁆⁆ = 0 := by rw [← lie_skew (a 2) (a 1), lie_neg, h.lie_one_lie_one_two, neg_zero]
  have e4 : ⁅a 2, ⁅a 0, a 2⁆⁆ = -⁅a 2, ⁅a 2, a 0⁆⁆ := by rw [← lie_skew (a 2) (a 0), lie_neg, neg_neg]
  rw [e2, e3, e4] at h0
  rw [e1]
  linear_combination (norm := module) (-1 : R) • h0

/-- `[ad_{a₁}² a₃, a₀] = [a₁, [a₂, [a₂, a₀]]]`. -/
theorem IsSerre.lie_lie_one_lie_one_three_zero (h : IsSerre R a) :
    ⁅⁅a 1, ⁅a 1, a 3⁆⁆, a 0⁆ = ⁅a 1, ⁅a 2, ⁅a 2, a 0⁆⁆⁆ := by
  have hb : ⁅⁅a 1, a 2⁆, a 0⁆ = -⁅a 1, ⁅a 2, a 0⁆⁆ := by
    rw [← lie_skew, h.lie_zero_one_two, neg_neg, ← lie_skew (a 2) (a 0), lie_neg, neg_neg]
  have h2 := h.lie_two_adIter_succ ⁅a 2, a 0⁆ 0
  simp only [adIter, Nat.cast_zero, zero_add, one_smul] at h2
  rw [h.lie_one_lie_one_three, lie_lie, hb, lie_neg, h2]
  abel

/-- **`[[a₁, a₃], F_k] = -ad_{a₁}^{k+1} [a₃, a₀] - (k+1) ad_{a₁}^k [a₂, [a₂, a₀]]`** for `F_m = ad_{a₁}^m a₀`. -/
theorem IsSerre.lie_lie_one_three_adIter (h : IsSerre R a) (k : ℕ) :
    ⁅⁅a 1, a 3⁆, adIter (a 1) k (a 0)⁆ =
      -adIter (a 1) (k + 1) ⁅a 3, a 0⁆ - ((k : R) + 1) • adIter (a 1) k ⁅a 2, ⁅a 2, a 0⁆⁆ := by
  induction k with
  | zero =>
    simp only [adIter, Nat.cast_zero, zero_add, one_smul]
    exact h.lie_lie_one_three_zero
  | succ k ih =>
    have hc : ⁅⁅a 1, ⁅a 1, a 3⁆⁆, adIter (a 1) k (a 0)⁆ = adIter (a 1) (k + 1) ⁅a 2, ⁅a 2, a 0⁆⁆ := by
      rw [lie_adIter_of_commute _ _ _ h.lie_one_lie_one_lie_one_three, h.lie_lie_one_lie_one_three_zero,
        adIter_succ']
    rw [show adIter (a 1) (k + 1) (a 0) = ⁅a 1, adIter (a 1) k (a 0)⁆ from rfl, leibniz_lie,
      ← lie_skew ⁅a 1, a 3⁆ (a 1), neg_lie, hc, ih, lie_sub, lie_neg, lie_smul,
      show ⁅a 1, adIter (a 1) (k + 1) ⁅a 3, a 0⁆⁆ = adIter (a 1) (k + 1 + 1) ⁅a 3, a 0⁆ from rfl,
      show ⁅a 1, adIter (a 1) k ⁅a 2, ⁅a 2, a 0⁆⁆⁆ = adIter (a 1) (k + 1) ⁅a 2, ⁅a 2, a 0⁆⁆ from rfl]
    push_cast
    module

/-- **`2[a₃, F_{k+1}] = 2(k+2) ad_{a₁}^{k+1} [a₃, a₀] + (k+1)(k+2) ad_{a₁}^k [a₂, [a₂, a₀]]`** for
`F_m = ad_{a₁}^m a₀`. -/
theorem IsSerre.two_lie_three_adIter (h : IsSerre R a) (k : ℕ) :
    (2 : R) • ⁅a 3, adIter (a 1) (k + 1) (a 0)⁆ = (2 * ((k : R) + 2)) • adIter (a 1) (k + 1) ⁅a 3, a 0⁆ +
      (((k : R) + 1) * ((k : R) + 2)) • adIter (a 1) k ⁅a 2, ⁅a 2, a 0⁆⁆ := by
  induction k with
  | zero =>
    have hc := h.lie_lie_one_three_zero
    simp only [adIter, Nat.cast_zero, zero_add]
    rw [leibniz_lie, ← lie_skew (a 3) (a 1), neg_lie, hc]
    module
  | succ k ih =>
    have hc := h.lie_lie_one_three_adIter (k + 1)
    rw [show adIter (a 1) (k + 1 + 1) (a 0) = ⁅a 1, adIter (a 1) (k + 1) (a 0)⁆ from rfl, leibniz_lie,
      ← lie_skew (a 3) (a 1), neg_lie, hc, smul_add, ← lie_smul, ih, lie_add, lie_smul, lie_smul,
      show ⁅a 1, adIter (a 1) (k + 1) ⁅a 3, a 0⁆⁆ = adIter (a 1) (k + 1 + 1) ⁅a 3, a 0⁆ from rfl,
      show ⁅a 1, adIter (a 1) k ⁅a 2, ⁅a 2, a 0⁆⁆⁆ = adIter (a 1) (k + 1) ⁅a 2, ⁅a 2, a 0⁆⁆ from rfl]
    push_cast
    module

end Letters

end W1Infinity.Yangian.Shifted
