module

public import W1Infinity.Calogero.WardIdentity

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Correlators of Miura operators commute with a Calogero Hamiltonian

Take `n` Miura operators `Mᵢ(xᵢ) = ∑ₛ t⁽ⁱ⁾ₛ(xᵢ) (aᵢ ∂ᵢ)^(λᵢ-s)` with invertible `aᵢ`. The operators may belong to
different Miura families for the same current `J` and the same field `X`. Divide their correlator by `∏ aᵢ^λᵢ`. The
functional `ω` that defines the correlator vanishes on the images of the creation modes of `J` and on the image of
`X₍₀₎`. If the products `aᵢbᵢ = -σ` are equal for all points, the resulting operator `∑ₛ Jₛ(x) ∏ ∂ᵢ^(λᵢ-sᵢ)` commutes
with

`H = ∑ᵢ aᵢ ∂ᵢ² - ∑_{i≠j} σ/(aᵢaⱼ) (xᵢ - xⱼ)⁻²`

(`commutesWith_of_isMiura`). This is the Ward identity `ward_rational`. Its right side is a sum over pairs of points
and over the numbers `A`, `B` of derivatives of `(xᵢ - xⱼ)⁻²` with respect to `xᵢ` and `xⱼ`. The commutator with the
potential is the same sum with other weights, and the difference is antisymmetric under the exchange of `(i, A)` and
`(j, B)`.

For one boson, that the correlator commutes with `H` follows from (8.10) in Gaiotto, Rapčák and Zhou,
arXiv:2309.16929v3.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Calogero

open W1Infinity.VOA VertexSuperAlgebra W1Infinity.Configuration Ser
open W1Infinity.Algebra hiding invFact
open PsiDS
open Finset (range)

universe u v

variable {R : Type u} [CommRing R] {n : ℕ}

/-! ### Derivatives of the potential -/

/-- `∂ⱼᴮ (xᵢ - xⱼ)⁻² = (B+1)! (xᵢ - xⱼ)^(-B-2)`. -/
theorem iter_pderiv_right {i j : Fin n} (h : i ≠ j) (B : ℕ) : (ConfigRing.pderiv (𝕜 := R) j).iter B
    (ConfigRing.invDiff0 i j ^ 2) = ((B + 1).factorial : ConfigRing n R) * ConfigRing.invDiff0 i j ^ (B + 2) := by
  have hpow (m : ℕ) : ConfigRing.pderiv (𝕜 := R) j (ConfigRing.invDiff0 i j ^ m) =
      (m : ConfigRing n R) * ConfigRing.invDiff0 i j ^ (m + 1) := by
    induction m with
    | zero => rw [pow_zero, AlgDeriv.map_one, Nat.cast_zero, zero_mul]
    | succ m ih =>
      rw [pow_succ, AlgDeriv.leibniz, ih, ConfigRing.pderiv_invDiff0, ite_eq_right h.symm, ite_eq_left rfl]
      push_cast
      ring
  induction B with
  | zero => rw [AlgDeriv.iter_zero]; simp
  | succ B ih =>
    rw [AlgDeriv.iter_succ, ih, AlgDeriv.map_mul_of_left_eq_zero _ (AlgDeriv.map_natCast _ _), hpow,
      Nat.factorial_succ (B + 1)]
    push_cast
    ring

/-- `∂ᵢᴬ ∂ⱼᴮ (xᵢ - xⱼ)⁻² = (-1)ᴬ (A+B+1)! (xᵢ - xⱼ)^(-A-B-2)`. -/
theorem iterMulti_pair {i j : Fin n} (h : i ≠ j) (A B : ℕ) :
    (CommDerivFamily.configRing n R).iterMulti (Pi.single i A + Pi.single j B) (ConfigRing.invDiff0 i j ^ 2) =
      ((-1) ^ A * ((A + B + 1).factorial : ConfigRing n R)) * ConfigRing.invDiff0 i j ^ (A + B + 2) := by
  have hpow (m : ℕ) : ConfigRing.pderiv (𝕜 := R) i (ConfigRing.invDiff0 i j ^ m) =
      -((m : ConfigRing n R) * ConfigRing.invDiff0 i j ^ (m + 1)) := by
    induction m with
    | zero => rw [pow_zero, AlgDeriv.map_one, Nat.cast_zero, zero_mul, neg_zero]
    | succ m ih =>
      rw [pow_succ, AlgDeriv.leibniz, ih, ConfigRing.pderiv_invDiff0, ite_eq_left rfl]
      push_cast
      ring
  rw [CommDerivFamily.iterMulti_add, CommDerivFamily.iterMulti_single, CommDerivFamily.iterMulti_single]
  change (ConfigRing.pderiv i).iter A ((ConfigRing.pderiv j).iter B _) = _
  rw [iter_pderiv_right h]
  induction A with
  | zero => rw [AlgDeriv.iter_zero]; simp
  | succ A ih =>
    have hc : ConfigRing.pderiv (𝕜 := R) i ((-1) ^ A * ((A + B + 1).factorial : ConfigRing n R)) = 0 := by
      have h1 : ((-1) ^ A * ((A + B + 1).factorial : ConfigRing n R)) =
          (((-1) ^ A * ((A + B + 1).factorial : ℤ) : ℤ) : ConfigRing n R) := by push_cast; rfl
      rw [h1, AlgDeriv.map_intCast]
    rw [AlgDeriv.iter_succ, ih, AlgDeriv.map_mul_of_left_eq_zero _ hc, hpow, show A + 1 + B + 1 = A + B + 1 + 1 by ring,
      Nat.factorial_succ (A + B + 1)]
    push_cast
    ring

/-- A derivative at a third point annihilates `(xᵢ - xⱼ)⁻²`. -/
theorem iterMulti_eq_zero {i j k : Fin n} (hi : k ≠ i) (hj : k ≠ j) {r : Fin n → ℕ} (hr : r k ≠ 0) :
    (CommDerivFamily.configRing n R).iterMulti r (ConfigRing.invDiff0 i j ^ 2) = 0 := by
  have h1 : r = (r - Pi.single k 1) + Pi.single k 1 := funext fun l => by
    by_cases hl : l = k
    · subst hl; simp; omega
    · simp [Pi.single_eq_of_ne hl]
  rw [h1, CommDerivFamily.iterMulti_add, CommDerivFamily.iterMulti_single_one]
  change (CommDerivFamily.configRing n R).iterMulti _ (ConfigRing.pderiv k _) = 0
  rw [ConfigRing.pderiv_invDiff0_sq, ite_eq_right hi, ite_eq_right hj, map_zero]

/-! ### Sums over pairs -/

variable [Algebra ℚ R]

omit [Algebra ℚ R] in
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
  let g (r : Fin n → ℕ) : ConfigRing n R := if r = 0 then 0 else multiGenChooseVec (fun k => x k + r k) r •
    (G (s - r) * (CommDerivFamily.configRing n R).iterMulti r (ConfigRing.invDiff0 i j ^ 2))
  let e (p : ℕ × ℕ) : Fin n → ℕ := Pi.single i p.1 + Pi.single j p.2
  have hei (p : ℕ × ℕ) : e p i = p.1 := by simp [e, Pi.single_eq_of_ne h]
  have hej (p : ℕ × ℕ) : e p j = p.2 := by simp [e, Pi.single_eq_of_ne h.symm]
  have h1 : ∑ r ∈ (multiIdxLeCoord s).erase 0, multiGenChooseVec (fun k => x k + r k) r •
        (G (s - r) * (CommDerivFamily.configRing n R).iterMulti r (ConfigRing.invDiff0 i j ^ 2)) =
      ∑ r ∈ multiIdxLeCoord s, g r := by
    rw [← Finset.add_sum_erase _ g (mem_multiIdxLeCoord.mpr fun i => Nat.zero_le _ : 0 ∈ multiIdxLeCoord s)]
    simp only [g, ite_true, zero_add]
    exact Finset.sum_congr rfl fun r hr => (ite_eq_right (Finset.ne_of_mem_erase hr)).symm
  rw [h1, ← Finset.sum_product']
  symm
  refine Finset.sum_of_injOn e (fun p _ q _ hpq => ?_) (fun p hp => ?_) (fun r hr hr' => ?_) fun p hp => ?_
  · exact Prod.ext (by rw [← hei p, ← hei q, hpq]) (by rw [← hej p, ← hej q, hpq])
  · obtain ⟨hA, hB⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp)
    rw [Finset.mem_range] at hA hB
    refine Finset.mem_coe.mpr (mem_multiIdxLeCoord.mpr fun k => ?_)
    by_cases hi : k = i
    · rw [hi, hei]; omega
    · by_cases hj : k = j
      · rw [hj, hej]; omega
      · simp [e, Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hj]
  · -- a derivative at a third point occurs
    simp only [g]
    split
    · rfl
    obtain ⟨k, hki, hkj, hk⟩ : ∃ k, k ≠ i ∧ k ≠ j ∧ r k ≠ 0 := by
      by_contra! hall
      refine hr' ⟨(r i, r j), ?_, funext fun k => ?_⟩
      · have := mem_multiIdxLeCoord.mp hr
        exact Finset.mem_coe.mpr (Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (this i)), Finset.mem_range.mpr (Nat.lt_succ_of_le (this j))⟩)
      · by_cases hi : k = i
        · rw [hi, hei]
        · by_cases hj : k = j
          · rw [hj, hej]
          · rw [hall k hi hj]; simp [e, Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hj]
    rw [iterMulti_eq_zero hki hkj hk, mul_zero, smul_zero]
  · obtain ⟨A, B⟩ := p
    simp only [g]
    have h2 : (A = 0 ∧ B = 0) ↔ e (A, B) = 0 := by
      refine ⟨fun h0 => by rw [h0.1, h0.2]; simp [e], fun h0 => ⟨?_, ?_⟩⟩
      · exact (hei (A, B)).symm.trans (by rw [h0]; rfl)
      · exact (hej (A, B)).symm.trans (by rw [h0]; rfl)
    refine if_congr h2 rfl ?_
    simp only [e]
    rw [multiGenChooseVec_pair h, iterMulti_pair h, sub_pair h]
    have h3 : ((-1) ^ A * ((A + B + 1).factorial : ConfigRing n R)) =
        algebraMap R (ConfigRing n R) ((-1) ^ A * (A + B + 1).factorial) := by
      rw [map_mul, map_pow, map_neg, map_one, map_natCast]
    rw [h3, Algebra.smul_def, Algebra.smul_def, map_mul]
    ring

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

/-! ### The theorem -/

variable {V : Type v} [AddCommGroup V] [Module R V] [VertexAlgebra R V] {ω : V →ₗ[R] R} {J X : V}

/-- The numbers in the Ward identity. For `b₁ = -σ/a₁` they are the numbers in the commutator with the potential, up to
the weights of the terms with `A = 0` or `B = 0`. -/
theorem ward_coeff {a₁ a₂ : Rˣ} {b₁ σ : R} (hσ : a₁ * b₁ = -σ) (g lam : R) (s A B : ℕ) :
    (if A = 0 then 2 else 1) * b₁ * ((a₁ : R) ^ A * g) * insertCoeff (a₂ : R) lam s (A + 1) B =
      -((if B = 0 then 0 else if A = 0 then 2 else 1) * (σ * ((a₁ * a₂)⁻¹ : Rˣ)) * ((a₁ : R) ^ A * (a₂ : R) ^ B) *
        ((g * genChoose (lam - s + B) B) * ((-1) ^ A * (A + B + 1).factorial))) := by
  rcases B with _ | B
  · simp [insertCoeff]
  have h1 : (a₁ : R) * ((a₁⁻¹ : Rˣ) : R) = 1 := a₁.mul_inv
  have h2 : (a₂ : R) * ((a₂⁻¹ : Rˣ) : R) = 1 := a₂.mul_inv
  have hb : b₁ = -(σ * ((a₁⁻¹ : Rˣ) : R)) := by linear_combination ((a₁⁻¹ : Rˣ) : R) * hσ - b₁ * h1
  have hf : ((A + 1).factorial : R) * ((A + 1 + (B + 1)).choose (A + 1) : R) * ((B + 1).factorial : R) =
      ((A + (B + 1) + 1).factorial : R) := by
    have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (A + 1) (B + 1))
    rw [Nat.add_sub_cancel_left] at this
    rw [show A + (B + 1) + 1 = A + 1 + (B + 1) by ring, ← this]
    push_cast
    ring
  have hg : descPoch (lam - s + ((B + 1 : ℕ) : R)) (B + 1) =
      ((B + 1).factorial : R) * genChoose (lam - s + ((B + 1 : ℕ) : R)) (B + 1) := by
    rw [← invFact_mul_descPoch, ← mul_assoc, fact_mul_invFact, one_mul]
  rw [insertCoeff, ite_eq_right (Nat.succ_ne_zero B), ite_eq_right (Nat.succ_ne_zero B), hg, Nat.add_sub_cancel, ← hf,
    hb, mul_inv, Units.val_mul]
  generalize ((A + 1).factorial : R) = f₁
  generalize ((A + 1 + (B + 1)).choose (A + 1) : R) = f₂
  generalize ((B + 1).factorial : R) = f₃
  generalize genChoose (lam - s + ((B + 1 : ℕ) : R)) (B + 1) = g₂
  generalize (if A = 0 then (2 : R) else 1) = v
  linear_combination (v * σ * ((a₁⁻¹ : Rˣ) : R) * (a₁ : R) ^ A * (a₂ : R) ^ B * g * g₂ * (-1) ^ A * f₁ * f₂ * f₃) * h2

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

/-- **Correlators of Miura operators commute with a Calogero Hamiltonian.** Take `n` Miura families for the same current
`J` and the same field `X`, with the parameters `aᵢ` (invertible), `bᵢ`, `λᵢ`, such that all products `aᵢbᵢ` are equal
to `-σ`. Let the functional `ω` vanish on the images of the creation modes of `J` and on the image of `X₍₀₎`, and let
`F s` be the rational functions whose expansions are the correlators `⟨t⁽¹⁾_{s₁}(x₁) ⋯ t⁽ⁿ⁾_{sₙ}(xₙ)⟩`. Then the
operator `∑ₛ (∏ aᵢ^(-sᵢ)) F s ∏ ∂ᵢ^(λᵢ-sᵢ)` commutes with `∑ᵢ aᵢ ∂ᵢ² - ∑_{i≠j} σ/(aᵢaⱼ) (xᵢ - xⱼ)⁻²`. -/
theorem commutesWith_of_isMiura {a : Fin n → Rˣ} {b lam : Fin n → R} {t : Fin n → ℕ → V}
    (ht : ∀ i, IsMiura J X (a i : R) (b i) (lam i) (t i)) {σ : R} (hσ : ∀ i, a i * b i = -σ) (hJ : KillsCreation ω J)
    (hX : ∀ v, ω (prod (𝕜 := R) 0 X v) = 0) {F : (Fin n → ℕ) → ConfigRing n R}
    (hF : ∀ s, expand R n (F s) = cor ω (fun i => t i (s i)) (vac (𝕜 := R))) :
    CommutesWith (hamiltonian (fun i => (a i : R)) fun i j => σ * ((a i * a j)⁻¹ : Rˣ)) lam
      (ofFam fun s => invPow a s • F s) := by
  rw [commutesWith_hamiltonian_iff (nonPos_ofFam _)]
  simp only [coeffFam_ofFam]
  refine ⟨fun s => ?_, fun s i hi => ?_⟩
  swap
  · -- the correlator does not depend on `xᵢ` if `sᵢ = 0`
    have h1 : ConfigRing.pderiv i (F s) = 0 := expand_injective (by
      rw [expand_pderiv, hF, map_zero]; exact D_corFam ht hi)
    rw [map_smul, h1, smul_zero, smul_zero]
  -- the terms for the points `xᵢ` and `xⱼ`, up to numbers
  let c (i j : Fin n) : R := σ * ((a i * a j)⁻¹ : Rˣ)
  let g (i : Fin n) (A : ℕ) : R := genChoose (lam i - s i + A) A
  let W (i j : Fin n) (A B : ℕ) : ConfigRing n R := ConfigRing.invDiff0 i j ^ (A + B + 2) *
    F (Function.update (Function.update s i (s i - A)) j (s j - B))
  let q (i j : Fin n) (A B : ℕ) : R := c i j * ((a i : R) ^ A * (a j : R) ^ B) *
    ((g i A * g j B) * ((-1) ^ A * (A + B + 1).factorial))
  -- the kinetic terms are given by the Ward identity
  have h1 : ∑ i, (a i : R) • (2 * ConfigRing.pderiv i (invPow a (s + Pi.single i 1) • F (s + Pi.single i 1)) +
      ConfigRing.pderiv i (ConfigRing.pderiv i (invPow a s • F s))) = invPow a s • ∑ i, ∑ j, ∑ A ∈ range (s i + 1),
        ∑ B ∈ range (s j + 1), (-((if B = 0 then 0 else if A = 0 then 2 else 1) * q i j A B)) • W i j A B := by
    have hs (i : Fin n) : s + Pi.single i 1 = Function.update s i (s i + 1) := funext fun k => by
      by_cases hk : k = i
      · subst hk; rw [Pi.add_apply, Pi.single_eq_same, Function.update_self]
      · rw [Pi.add_apply, Pi.single_eq_of_ne hk, Function.update_of_ne hk, add_zero]
    have h2 : ∑ i, (a i : R) • (2 * ConfigRing.pderiv i (invPow a (s + Pi.single i 1) • F (s + Pi.single i 1)) +
        ConfigRing.pderiv i (ConfigRing.pderiv i (invPow a s • F s))) =
          invPow a s • ∑ i, (2 * ConfigRing.pderiv i (F (Function.update s i (s i + 1))) +
            (a i : R) • ConfigRing.pderiv i (ConfigRing.pderiv i (F s))) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, map_smul, map_smul, smul_add, smul_add, mul_smul_comm, smul_smul, mul_invPow, hs,
        smul_comm (invPow a s)]
    rw [h2, ward_rational ht hJ hX hF s]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun A _ =>
      Finset.sum_congr rfl fun B _ => ?_)
    rw [ward_coeff (hσ i)]
    simp only [q, c, g, W]
    congr 2
    ring
  -- the terms with the derivatives of the potential
  have h2 : ∑ r ∈ (multiIdxLeCoord s).erase 0, multiGenChooseVec (fun i => lam i - s i + r i) r •
      (invPow a (s - r) • F (s - r) * (CommDerivFamily.configRing n R).iterMulti r
        (potential fun i j => σ * ((a i * a j)⁻¹ : Rˣ))) = invPow a s • ∑ i, ∑ j, ∑ A ∈ range (s i + 1),
          ∑ B ∈ range (s j + 1), ((if A = 0 ∧ B = 0 then 0 else 1) * q i j A B) • W i j A B := by
    have h3 (r : Fin n → ℕ) : multiGenChooseVec (fun i => lam i - s i + r i) r •
        (invPow a (s - r) • F (s - r) * (CommDerivFamily.configRing n R).iterMulti r
          (potential fun i j => σ * ((a i * a j)⁻¹ : Rˣ))) =
        ∑ i, ∑ j, c i j • (multiGenChooseVec (fun i => lam i - s i + r i) r • (invPow a (s - r) • F (s - r) *
          (CommDerivFamily.configRing n R).iterMulti r (ConfigRing.invDiff0 i j ^ 2))) := by
      unfold potential
      simp only [map_sum, map_smul, Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [mul_smul_comm, smul_comm]
    rw [Finset.sum_congr rfl fun r _ => h3 r, Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst hij
      have hW (A B : ℕ) : W i i A B = 0 := by
        simp only [W]
        rw [ConfigRing.invDiff0_self, zero_pow (by omega), zero_mul]
      simp only [hW, ConfigRing.invDiff0_self, zero_pow two_ne_zero, map_zero, mul_zero, smul_zero,
        Finset.sum_const_zero]
    rw [← Finset.smul_sum, sum_iterMulti_pair hij (fun i => lam i - s i) (fun s => invPow a s • F s), Finset.smul_sum,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun B hB => ?_
    rw [Finset.mem_range] at hA hB
    by_cases h0 : A = 0 ∧ B = 0
    · rw [ite_eq_left h0, ite_eq_left h0, zero_mul, zero_smul, smul_zero, smul_zero]
    have h4 : invPow a (Function.update (Function.update s i (s i - A)) j (s j - B)) =
        invPow a s * (a i : R) ^ A * (a j : R) ^ B := by
      have h5 : s j = Function.update s i (s i - A) j := (Function.update_of_ne (Ne.symm hij) _ _).symm
      rw [← invPow_update a s i (by omega)]
      conv_lhs => rw [h5]
      exact invPow_update a _ j (by omega)
    rw [ite_eq_right h0, ite_eq_right h0, one_mul, h4, mul_smul_comm, smul_smul, smul_smul, smul_smul]
    simp only [q, c, g, W]
    congr 1
    ring
  rw [h1, h2, ← smul_add]
  -- the sum is antisymmetric under the exchange of the two points
  let T (i j : Fin n) (A B : ℕ) : ConfigRing n R :=
    (((if A = 0 ∧ B = 0 then 0 else 1) - (if B = 0 then 0 else if A = 0 then 2 else 1)) * q i j A B) • W i j A B
  have h3 : ∑ i, ∑ j, ∑ A ∈ range (s i + 1), ∑ B ∈ range (s j + 1),
        (-((if B = 0 then 0 else if A = 0 then 2 else 1) * q i j A B)) • W i j A B +
      ∑ i, ∑ j, ∑ A ∈ range (s i + 1), ∑ B ∈ range (s j + 1),
        ((if A = 0 ∧ B = 0 then 0 else 1) * q i j A B) • W i j A B =
      ∑ i, ∑ j, ∑ A ∈ range (s i + 1), ∑ B ∈ range (s j + 1), T i j A B := by
    simp only [← Finset.sum_add_distrib, ← add_smul, T]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun A _ =>
      Finset.sum_congr rfl fun B _ => ?_
    congr 1
    ring
  rw [h3, sum_antisymm s T, smul_zero]
  intro i j A B
  simp only [T]
  by_cases hij : i = j
  · subst hij
    have hW (A B : ℕ) : W i i A B = 0 := by
      simp only [W]
      rw [ConfigRing.invDiff0_self, zero_pow (by omega), zero_mul]
    rw [hW, hW, smul_zero, smul_zero, neg_zero]
  have hW : W j i B A = ((-1 : R) ^ (A + B)) • W i j A B := by
    simp only [W]
    rw [Function.update_comm hij, ConfigRing.invDiff0_swap i j, neg_pow, show B + A + 2 = A + B + 2 by ring,
      pow_add (-1) (A + B), neg_one_sq, mul_one, Algebra.smul_def, map_pow, map_neg, map_one]
    ring
  have hu : (((if A = 0 ∧ B = 0 then 0 else 1) - (if B = 0 then 0 else if A = 0 then 2 else 1)) : R) =
      -((if B = 0 ∧ A = 0 then 0 else 1) - (if A = 0 then 0 else if B = 0 then 2 else 1)) := by
    by_cases hA : A = 0 <;> by_cases hB : B = 0 <;> simp [hA, hB] <;> norm_num
  have hq : q i j A B = q j i B A * (-1) ^ (A + B) := by
    have h5 : (-1 : R) ^ B * (-1) ^ (A + B) = (-1) ^ A := by
      rw [pow_add, mul_comm, mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, mul_one]
    simp only [q, c]
    rw [mul_comm (a j) (a i), show B + A + 1 = A + B + 1 by ring]
    linear_combination (-(σ * ((a i * a j)⁻¹ : Rˣ) * ((a i : R) ^ A * (a j : R) ^ B) *
      ((g i A * g j B) * (A + B + 1).factorial))) * h5
  rw [hW, hu, hq, smul_smul, ← neg_smul]
  congr 1
  ring

end W1Infinity.Calogero
