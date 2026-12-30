module

public import VertexAlgebraTools.DifferentialOperators.ArbitraryExponents

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Derivatives of the powers of `(xᵢ - xⱼ)⁻¹`

This file contains formulas for the derivatives of the functions `(xᵢ - xⱼ)^(-m)` of `n` distinct points, and for the
sums in which they occur. The potential of a Calogero Hamiltonian is a linear combination of these functions with
`m = 2`.

* `iterMulti_invDiff_pow`: `∂ᵢᴬ ∂ⱼᴮ (xᵢ - xⱼ)^(-m) = (-1)ᴬ m(m+1)⋯(m+A+B-1) (xᵢ - xⱼ)^(-m-A-B)` for `i ≠ j`. For
  `m = 2` this is `iterMulti_pair`: `∂ᵢᴬ ∂ⱼᴮ (xᵢ - xⱼ)⁻² = (-1)ᴬ (A+B+1)! (xᵢ - xⱼ)^(-A-B-2)`. A derivative at a third
  point gives zero (`iterMulti_invDiff_pow_eq_zero`).
* `sum_iterMulti_invDiff_pow`: a sum over all multi-indices `r ≤ s` with the factor `∂ʳ(xᵢ - xⱼ)^(-m)` is a sum over the
  entries of `r` at `i` and `j`. This follows from `sum_multiIdx_pair`, on terms that vanish if `r` has a nonzero entry
  at a third point. For `m = 2` the sum over `r ≠ 0` is in `sum_iterMulti_pair`.
* `sum_antisymm`: a sum over all pairs of points `i`, `j` and over the orders `A ≤ sᵢ`, `B ≤ sⱼ` of derivatives
  vanishes, if its terms change the sign under the exchange of `(i, A)` and `(j, B)`.
* `invPow a s`: the number `∏ᵢ aᵢ^(-sᵢ)` for invertible elements `aᵢ` of the base ring.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.Calogero

open PsiDS
open Finset (range)

universe u v

variable {R : Type u} [CommRing R] {n : ℕ}

/-! ### Derivatives of the powers of an inverse difference -/

/-- If `D f = c f²` for a derivation `D` and an integer `c`, then `Dᴬ(fᵐ) = cᴬ m(m+1)⋯(m+A-1) fᵐ⁺ᴬ`. -/
private theorem iter_pow_of_eq_smul_sq {S : Type*} [CommRing S] [Algebra R S] (D : AlgDeriv R S) {f : S} {c : ℤ}
    (h : D f = c • f ^ 2) (m A : ℕ) : D.iter A (f ^ m) = (c ^ A * m.ascFactorial A) • f ^ (m + A) := by
  have hpow (m : ℕ) : D (f ^ m) = (c * m) • f ^ (m + 1) := by
    simp only [zsmul_eq_mul] at h ⊢
    induction m with
    | zero => rw [pow_zero, D.map_one]; simp
    | succ m ih => rw [pow_succ, D.leibniz, ih, h]; push_cast; ring
  induction A with
  | zero => simp
  | succ A ih =>
    rw [AlgDeriv.iter_succ, ih, map_zsmul, hpow, smul_smul, Nat.ascFactorial_succ, ← add_assoc]
    congr 1
    push_cast
    ring

/-- `∂ᵢᴬ ∂ⱼᴮ (xᵢ - xⱼ)^(-m) = (-1)ᴬ m(m+1)⋯(m+A+B-1) (xᵢ - xⱼ)^(-m-A-B)`. -/
theorem iterMulti_invDiff_pow {i j : Fin n} (h : i ≠ j) (m A B : ℕ) :
    (CommDerivFamily.configRing n R).iterMulti (Pi.single i A + Pi.single j B) (ConfigRing.invDiff0 i j ^ m) =
      ((-1) ^ A * (m.ascFactorial (A + B) : ConfigRing n R)) * ConfigRing.invDiff0 i j ^ (m + (A + B)) := by
  rw [CommDerivFamily.iterMulti_add, CommDerivFamily.iterMulti_single, CommDerivFamily.iterMulti_single,
    CommDerivFamily.configRing, iter_pow_of_eq_smul_sq (c := 1) _ (by
      rw [ConfigRing.pderiv_invDiff0, ite_eq_right h.symm, ite_eq_left rfl, one_smul]), map_zsmul,
    iter_pow_of_eq_smul_sq (c := -1) _ (by rw [ConfigRing.pderiv_invDiff0, ite_eq_left rfl, neg_one_smul]),
    add_comm A, ← Nat.ascFactorial_mul_ascFactorial, add_assoc, zsmul_eq_mul, zsmul_eq_mul]
  push_cast
  ring

/-- A derivative at a third point annihilates the powers of `(xᵢ - xⱼ)⁻¹`. -/
theorem iterMulti_invDiff_pow_eq_zero {i j k : Fin n} (hi : k ≠ i) (hj : k ≠ j) {r : Fin n → ℕ} (hr : r k ≠ 0)
    {m : ℕ} : (CommDerivFamily.configRing n R).iterMulti r (ConfigRing.invDiff0 i j ^ m) = 0 := by
  have h1 : r = (r - Pi.single k (r k)) + Pi.single k (r k) := funext fun l => by
    by_cases hl : l = k
    · subst hl; simp
    · simp [Pi.single_eq_of_ne hl]
  rw [h1, CommDerivFamily.iterMulti_add, CommDerivFamily.iterMulti_single, CommDerivFamily.configRing,
    iter_pow_of_eq_smul_sq (c := 0) _ (by
      rw [ConfigRing.pderiv_invDiff0, ite_eq_right hi, ite_eq_right hj, zero_smul]), zero_pow hr, zero_mul, zero_smul,
    map_zero]

private theorem two_ascFactorial (k : ℕ) : Nat.ascFactorial 2 k = (k + 1).factorial := by
  simpa [add_comm] using Nat.factorial_mul_ascFactorial 1 k

/-- `∂ᵢᴬ ∂ⱼᴮ (xᵢ - xⱼ)⁻² = (-1)ᴬ (A+B+1)! (xᵢ - xⱼ)^(-A-B-2)`. -/
theorem iterMulti_pair {i j : Fin n} (h : i ≠ j) (A B : ℕ) :
    (CommDerivFamily.configRing n R).iterMulti (Pi.single i A + Pi.single j B) (ConfigRing.invDiff0 i j ^ 2) =
      ((-1) ^ A * ((A + B + 1).factorial : ConfigRing n R)) * ConfigRing.invDiff0 i j ^ (A + B + 2) := by
  rw [iterMulti_invDiff_pow h, two_ascFactorial, add_comm 2]

/-! ### Sums over pairs -/

/-- The multi-index `s - A 1ᵢ - B 1ⱼ` in terms of its entries. -/
theorem sub_pair {i j : Fin n} (h : i ≠ j) (s : Fin n → ℕ) (A B : ℕ) : s - (Pi.single i A + Pi.single j B) =
    Function.update (Function.update s i (s i - A)) j (s j - B) := funext fun k => by
  rw [Pi.sub_apply, Pi.add_apply]
  by_cases hj : k = j
  · subst hj; rw [Function.update_self, Pi.single_eq_same, Pi.single_eq_of_ne h.symm, zero_add]
  · rw [Function.update_of_ne hj, Pi.single_eq_of_ne hj, add_zero]
    by_cases hi : k = i
    · subst hi; rw [Function.update_self, Pi.single_eq_same]
    · rw [Function.update_of_ne hi, Pi.single_eq_of_ne hi, Nat.sub_zero]

/-- A sum over the multi-indices `r ≤ s` is a sum over the entries at the points `i` and `j`, if all terms with a
nonzero entry at another point vanish. -/
theorem sum_multiIdx_pair {M : Type*} [AddCommMonoid M] {i j : Fin n} (h : i ≠ j) (s : Fin n → ℕ)
    (g : (Fin n → ℕ) → M) (hg : ∀ r k, k ≠ i → k ≠ j → r k ≠ 0 → g r = 0) :
    ∑ r ∈ multiIdxLeCoord s, g r =
      ∑ k ∈ range (s i + 1), ∑ l ∈ range (s j + 1), g (Pi.single i k + Pi.single j l) := by
  let e (p : ℕ × ℕ) : Fin n → ℕ := Pi.single i p.1 + Pi.single j p.2
  have hei (p : ℕ × ℕ) : e p i = p.1 := by simp [e, Pi.single_eq_of_ne h]
  have hej (p : ℕ × ℕ) : e p j = p.2 := by simp [e, Pi.single_eq_of_ne h.symm]
  have hek (p : ℕ × ℕ) {k : Fin n} (hi : k ≠ i) (hj : k ≠ j) : e p k = 0 := by
    simp [e, Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hj]
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_of_injOn e (fun p _ q _ hpq => ?_) (fun p hp => ?_) (fun r hr hr' => ?_) fun p _ => rfl
  · exact Prod.ext (by rw [← hei p, ← hei q, hpq]) (by rw [← hej p, ← hej q, hpq])
  · obtain ⟨hk, hl⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp)
    rw [Finset.mem_range, Nat.lt_succ_iff] at hk hl
    refine Finset.mem_coe.mpr (mem_multiIdxLeCoord.mpr fun k => ?_)
    by_cases hi : k = i
    · rw [hi, hei]; exact hk
    · by_cases hj : k = j
      · rw [hj, hej]; exact hl
      · rw [hek p hi hj]; exact Nat.zero_le _
  · by_contra hne
    have h0 (k : Fin n) (hi : k ≠ i) (hj : k ≠ j) : r k = 0 := by_contra fun h => hne (hg r k hi hj h)
    have hr1 := mem_multiIdxLeCoord.mp hr
    refine hr' ⟨(r i, r j), Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le (hr1 i)), Finset.mem_range.mpr (Nat.lt_succ_of_le (hr1 j))⟩), funext fun k => ?_⟩
    by_cases hi : k = i
    · rw [hi, hei]
    · by_cases hj : k = j
      · rw [hj, hej]
      · rw [hek _ hi hj, h0 k hi hj]

/-- A sum over the derivatives of `(xᵢ - xⱼ)^(-m)`, with any coefficients, is a sum over the derivatives in `xᵢ` and
`xⱼ`. -/
theorem sum_iterMulti_invDiff_pow {i j : Fin n} (h : i ≠ j) (m : ℕ) (w : (Fin n → ℕ) → R)
    (G : (Fin n → ℕ) → ConfigRing n R) (s : Fin n → ℕ) : ∑ r ∈ multiIdxLeCoord s, w r •
        (G (s - r) * (CommDerivFamily.configRing n R).iterMulti r (ConfigRing.invDiff0 i j ^ m)) =
      ∑ A ∈ range (s i + 1), ∑ B ∈ range (s j + 1),
        (w (Pi.single i A + Pi.single j B) * ((-1) ^ A * m.ascFactorial (A + B))) •
          (ConfigRing.invDiff0 i j ^ (m + (A + B)) *
            G (Function.update (Function.update s i (s i - A)) j (s j - B))) := by
  rw [sum_multiIdx_pair h s _ fun r k hi hj hr => by
    rw [iterMulti_invDiff_pow_eq_zero hi hj hr, mul_zero, smul_zero]]
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
  rw [iterMulti_invDiff_pow h, sub_pair h]
  simp only [Algebra.smul_def, map_mul, map_pow, map_neg, map_one, map_natCast]
  ring

variable [Algebra ℚ R]

/-- The product of binomial coefficients for a multi-index with the entries `A` at `i` and `B` at `j`. -/
theorem multiGenChooseVec_pair {i j : Fin n} (h : i ≠ j) (x : Fin n → R) (A B : ℕ) :
    multiGenChooseVec (fun k => x k + ((Pi.single i A + Pi.single j B : Fin n → ℕ) k : R))
      (Pi.single i A + Pi.single j B) = genChoose (x i + A) A * genChoose (x j + B) B := by
  have hi : (Pi.single i A + Pi.single j B : Fin n → ℕ) i = A := by simp [Pi.single_eq_of_ne h]
  have hj : (Pi.single i A + Pi.single j B : Fin n → ℕ) j = B := by simp [Pi.single_eq_of_ne h.symm]
  unfold multiGenChooseVec
  rw [Finset.prod_eq_mul i j h]
  · simp only [hi, hj]
  · rintro k - ⟨h1, h2⟩
    have hk : (Pi.single i A + Pi.single j B : Fin n → ℕ) k = 0 := by
      simp [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]
    rw [hk, genChoose_zero_right]
  · exact fun h => absurd (Finset.mem_univ i) h
  · exact fun h => absurd (Finset.mem_univ j) h

/-- A sum over the derivatives of `(xᵢ - xⱼ)⁻²` is a sum over the derivatives in `xᵢ` and `xⱼ`. -/
theorem sum_iterMulti_pair {i j : Fin n} (h : i ≠ j) (x : Fin n → R) (G : (Fin n → ℕ) → ConfigRing n R)
    (s : Fin n → ℕ) : ∑ r ∈ (multiIdxLeCoord s).erase 0, multiGenChooseVec (fun k => x k + r k) r •
        (G (s - r) * (CommDerivFamily.configRing n R).iterMulti r (ConfigRing.invDiff0 i j ^ 2)) =
      ∑ A ∈ range (s i + 1), ∑ B ∈ range (s j + 1), if A = 0 ∧ B = 0 then 0 else
        ((genChoose (x i + A) A * genChoose (x j + B) B) * ((-1) ^ A * (A + B + 1).factorial)) •
          (ConfigRing.invDiff0 i j ^ (A + B + 2) *
            G (Function.update (Function.update s i (s i - A)) j (s j - B))) := by
  have h1 := sum_iterMulti_invDiff_pow h 2 (fun r => if r = 0 then 0 else multiGenChooseVec (fun k => x k + r k) r) G s
  rw [← Finset.sum_erase _ (by rw [ite_eq_left rfl, zero_smul])] at h1
  refine (Finset.sum_congr rfl fun r hr => by rw [ite_eq_right (Finset.ne_of_mem_erase hr)]).trans (h1.trans ?_)
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
  have h2 : (Pi.single i A + Pi.single j B : Fin n → ℕ) = 0 ↔ A = 0 ∧ B = 0 :=
    ⟨fun h0 => ⟨by simpa [Pi.single_eq_of_ne h] using congrFun h0 i,
      by simpa [Pi.single_eq_of_ne h.symm] using congrFun h0 j⟩, fun h0 => by simp [h0.1, h0.2]⟩
  by_cases h0 : A = 0 ∧ B = 0
  · rw [ite_eq_left h0, ite_eq_left (h2.mpr h0), zero_mul, zero_smul]
  · rw [ite_eq_right h0, ite_eq_right (mt h2.mp h0), multiGenChooseVec_pair h, two_ascFactorial, add_comm 2]

/-- An expression that is antisymmetric under the exchange of `(i, A)` and `(j, B)` has the sum zero. -/
theorem sum_antisymm (s : Fin n → ℕ) (T : Fin n → Fin n → ℕ → ℕ → ConfigRing n R)
    (h : ∀ i j A B, T i j A B = -T j i B A) :
    ∑ i, ∑ j, ∑ A ∈ range (s i + 1), ∑ B ∈ range (s j + 1), T i j A B = 0 := by
  have h1 : ∑ i, ∑ j, ∑ A ∈ range (s i + 1), ∑ B ∈ range (s j + 1), T i j A B =
      -∑ i, ∑ j, ∑ A ∈ range (s i + 1), ∑ B ∈ range (s j + 1), T i j A B := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => h _ _ _ _
  have h2 : algebraMap ℚ (ConfigRing n R) (1 / 2) * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℚ (ConfigRing n R)) 2, ← map_mul]; norm_num
  generalize ∑ i, ∑ j, ∑ A ∈ range (s i + 1), ∑ B ∈ range (s j + 1), T i j A B = S at h1
  linear_combination (algebraMap ℚ (ConfigRing n R) (1 / 2)) * h1 - S * h2

/-! ### Powers of the coefficients -/

omit [Algebra ℚ R] in
/-- The number `∏ aᵢ^(-sᵢ)`. -/
def invPow (a : Fin n → Rˣ) (s : Fin n → ℕ) : R := ∏ i, (((a i)⁻¹ : Rˣ) : R) ^ s i

omit [Algebra ℚ R] in
/-- `∏ aᵢ^0 = 1`. -/
theorem invPow_zero (a : Fin n → Rˣ) : invPow a 0 = 1 := by simp [invPow]

omit [Algebra ℚ R] in
/-- Raising one exponent by one divides the number `∏ aᵢ^(-sᵢ)` by `aᵢ`. -/
theorem mul_invPow (a : Fin n → Rˣ) (s : Fin n → ℕ) (i : Fin n) :
    (a i : R) * invPow a (s + Pi.single i 1) = invPow a s := by
  unfold invPow
  have h : ∏ k ∈ Finset.univ.erase i, (((a k)⁻¹ : Rˣ) : R) ^ (s + Pi.single i 1 : Fin n → ℕ) k =
      ∏ k ∈ Finset.univ.erase i, (((a k)⁻¹ : Rˣ) : R) ^ s k := Finset.prod_congr rfl fun k hk => by
    rw [Pi.add_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hk), add_zero]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase Finset.univ (fun k => _ ^ s k)
    (Finset.mem_univ i), h, Pi.add_apply, Pi.single_eq_same, pow_succ]
  linear_combination ((((a i)⁻¹ : Rˣ) : R) ^ s i * ∏ k ∈ Finset.univ.erase i, (((a k)⁻¹ : Rˣ) : R) ^ s k) *
    (a i).mul_inv

omit [Algebra ℚ R] in
/-- Lowering one exponent by `A` multiplies the number `∏ aᵢ^(-sᵢ)` by `aᵢᴬ`. -/
theorem invPow_update (a : Fin n → Rˣ) (s : Fin n → ℕ) (i : Fin n) {A : ℕ} (hA : A ≤ s i) :
    invPow a (Function.update s i (s i - A)) = invPow a s * (a i : R) ^ A := by
  unfold invPow
  have h : ∏ k ∈ Finset.univ.erase i, (((a k)⁻¹ : Rˣ) : R) ^ Function.update s i (s i - A) k =
      ∏ k ∈ Finset.univ.erase i, (((a k)⁻¹ : Rˣ) : R) ^ s k := Finset.prod_congr rfl fun k hk => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase Finset.univ (fun k => _ ^ s k)
    (Finset.mem_univ i), h, Function.update_self]
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hA
  have h1 : (((a i)⁻¹ : Rˣ) : R) ^ A * (a i : R) ^ A = 1 := by rw [← mul_pow, (a i).inv_mul, one_pow]
  rw [hm, Nat.add_sub_cancel_left, pow_add]
  linear_combination (-((((a i)⁻¹ : Rˣ) : R) ^ m * ∏ k ∈ Finset.univ.erase i, (((a k)⁻¹ : Rˣ) : R) ^ s k)) * h1

end VertexAlgebraTools.Calogero
