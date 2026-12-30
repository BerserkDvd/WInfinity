module

public import VertexAlgebraTools.Series.VacuumChannel

import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Kernels with a given expansion at `x' = x`

Let `W_d(x) = ∑ᵢ W_{d,i} xⁱ`, `d ≥ 0`, be fields whose coefficients are linear maps from a module `M` to a module `G`
over a commutative `ℚ`-algebra, and let `μ`, `κ` be numbers. This file is about the kernel

`K(x, x') = (x - x')^{-μ} ∑_{d ≥ 0} (x' - x)^d W_d(x)`

as a series in the powers of `x` and `x'`, expanded for `|x| > |x'|`. For the product `φ(x)χ(x')` of two fields the file
`VertexAlgebraTools.Series.VacuumChannel` obtains the fields `W_d` from the product. Here the `W_d` are given, and the
kernel and two fields with this product are constructed.

* `HasExpansion μ κ w Φ`: **arrays with a given expansion.** On a vector `v` the kernel is an array `Φᵢⱼ` of vectors of
  `G`, which stands for `∑ Φᵢⱼ x^{s+i} x'^{κ+j}` with `s + κ + μ = 0`. The product with `(x - x')^μ` contains only
  powers of `x` and `x'` that are bounded below, and its Taylor coefficients at `x' = x` are the given coefficients
  `w_{d,i}` of `W_d(x)v`. There is at most one such array (`HasExpansion.unique`).
* `exists_hasExpansion`: for `κ = 0` it exists if the powers of `x` in the series `W_d(x)v` have a lower bound that does
  not depend on `d`. For the fields of a vertex algebra this holds if `v` is the vacuum.
* `HasExpansion.of_mode`, `HasExpansion.of_translation`, `HasExpansion.exists_of_deriv`: **commutators.** Let `A` be an
  operator whose commutators with the fields `W_d` are those of `IsVacuumChannel.map_fusion_of_mode` or
  `IsVacuumChannel.map_fusion_of_deriv`. If the kernel exists on a vector `v`, then it exists on `Av`, and the
  commutator of `A` with the kernel contains multiplications with `xⁿ` and `x'ⁿ`, first derivatives and infinite sums of
  such terms. So the vectors on which the kernel exists, a subspace (`expansionSpace`), are stable under such operators.
* `expansionKernel`: the kernel as a linear map, if it exists on all vectors.
* `exists_isVacuumChannel`: if the product of two fields is the kernel, then it is in the channel of the vacuum with the
  fields `W_d`. Conversely, every product in the channel of the vacuum is the kernel of the fields `W_d` in this product
  (`IsVacuumChannel.hasExpansion`).
* `factorSpace`: **factorization.** Every family of linear maps `K(x, y) : M → M'` is a product `K(x, y) = l_x r_y` of
  maps `r_y : M → N` and `l_x : N → M'`, where `N` is spanned by the columns `x ↦ K(x, y)v`. The maps `l_x` separate the
  vectors of `N` (`factorSpace_ext`), and the images of the `r_y` span `N` (`factorSpace_eq_top`). A family of linear
  maps `T_x : N → M'` comes from an operator on `N` if the functions `x ↦ T_x(r_y v)` are in `N`
  (`exists_factorSpace_end`).

*Proof.* The operations on arrays are inverse to the ones in `VertexAlgebraTools.Series.VacuumChannel`. For the
derivatives one needs in addition that `(x - x')^μ (∂ₓΦ + ∂ₓ'Φ')` contains only powers that are bounded below
(`HasRegularPart.deriv`): with `F = (x - x')^μ Φ` and `F' = (x - x')^μ Φ'` it is `∂ₓF + ∂ₓ'F' - μ (F - F')/(x - x')`,
and a series that vanishes at `x' = x` is a multiple of `x - x'` (`exists_mul_sub`). For the existence the coefficients
of `(x - x')^μ K(x, x')v` in the powers of `x` and `x'` are obtained from the inverse of the matrix of binomial
coefficients.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open FormalCalculus Filter
open Finset (range)

variable {R : Type*} [CommRing R] [Algebra ℚ R] {G G' : Type*} [AddCommGroup G] [Module R G] [AddCommGroup G']
  [Module R G']

/-! ### Arrays with a regular part -/

section Arrays

/-- The product with `(1 - x'/x)^μ (1 - x'/x)^ν` is the product with `(1 - x'/x)^{μ+ν}`. -/
theorem mulPower_mulPower (μ ν : R) {Φ : ℤ → ℤ → G} {K : ℤ} (h : ∀ i j, j < K → Φ i j = 0) (p q : ℤ) :
    mulPower μ (mulPower ν Φ) p q = mulPower (μ + ν) Φ p q := by
  obtain ⟨L, hL⟩ : ∃ L : ℕ, q < K + L := ⟨(q - K).toNat + 1, by omega⟩
  rw [mulPower_eq_sum μ (L := L) fun l hl => mulPower_eq_zero_of_right ν h _ (by omega),
    mulPower_eq_sum (μ + ν) (L := L) fun l hl => h _ _ (by omega)]
  have h1 : ∀ l ∈ range L, powerCoeff μ l • mulPower ν Φ (p + l) (q - l) = ∑ m ∈ range (L - l),
      (powerCoeff μ l * powerCoeff ν m) • Φ (p + (l + m : ℕ)) (q - (l + m : ℕ)) := fun l hl => by
    have hl' := Finset.mem_range.mp hl
    rw [mulPower_eq_sum ν (L := L - l) fun m hm => h _ _ (by omega), Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [smul_smul, show p + (l : ℤ) + m = p + (l + m : ℕ) by push_cast; ring,
      show q - (l : ℤ) - m = q - (l + m : ℕ) by push_cast; ring]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_range_diag_flip L fun l m =>
    (powerCoeff μ l * powerCoeff ν m) • Φ (p + (l + m : ℕ)) (q - (l + m : ℕ))]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [powerCoeff, ite_eq_left (Int.natCast_nonneg n), Int.toNat_natCast, ← genChoose_add, Finset.mul_sum,
    Finset.sum_smul]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' := Finset.mem_range.mp hl
  rw [powerCoeff, powerCoeff, ite_eq_left (Int.natCast_nonneg _), ite_eq_left (Int.natCast_nonneg _),
    Int.toNat_natCast, Int.toNat_natCast, Nat.add_sub_cancel' (by omega : l ≤ n)]
  congr 1
  rw [show (-1 : R) ^ n = (-1) ^ l * (-1) ^ (n - l) by rw [← pow_add, Nat.add_sub_cancel' (by omega : l ≤ n)]]
  ring

/-- Multiplication by `(1 - x'/x)⁰ = 1`. -/
theorem mulPower_zero (Φ : ℤ → ℤ → G) (p q : ℤ) : mulPower (0 : R) Φ p q = Φ p q := by
  rw [mulPower, finsum_eq_single _ 0 fun l hl => ?_]
  · simp [powerCoeff, genChoose_zero_right]
  · rcases lt_or_ge l 0 with h | h
    · rw [powerCoeff_neg _ h, zero_smul]
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [powerCoeff, ite_eq_left h, Int.toNat_natCast, genChoose_zero_succ, mul_zero, zero_smul]

/-- An array with a regular part vanishes for `p + q < -2K`: for every power of `x'` the powers of `x` are bounded
below. -/
theorem HasRegularPart.eq_zero_of_add_lt {μ : R} {K : ℕ} {Φ : ℤ → ℤ → G} (h : HasRegularPart μ K Φ) {p q : ℤ}
    (hpq : p + q < -(2 * K)) : Φ p q = 0 := by
  have key : ∀ (n : ℕ) (p q : ℤ), q < -K + n → p + q < -(2 * K) → Φ p q = 0 := fun n => by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro p q hq hpq
      by_cases hq' : q < -K
      · exact h.right p q hq'
      have h1 := h.left p q (by omega)
      rw [mulPower_eq_sum μ (L := (q + K).toNat + 1) fun l hl => h.right _ _ (by omega), Finset.sum_range_succ',
        Finset.sum_eq_zero fun l hl => by
          have hl' := Finset.mem_range.mp hl
          rw [ih (n - (l + 1)) (by omega) _ _ (by push_cast; omega) (by push_cast; omega), smul_zero], zero_add] at h1
      simpa [powerCoeff, genChoose_zero_right] using h1
  exact key (q + K).toNat.succ p q (by push_cast; omega) hpq

omit [Algebra ℚ R] [Module R G] in
/-- Multiplication by `x - x'` is injective on the arrays that are bounded below in the powers of `x'`. -/
theorem eq_zero_of_mul_sub {T : ℤ → ℤ → G} {K : ℤ} (hT : ∀ p q, q < K → T p q = 0)
    (h : ∀ p q, T (p - 1) q = T p (q - 1)) (p q : ℤ) : T p q = 0 := by
  have h1 : ∀ n : ℕ, T p q = T (p + n) (q - n) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have h2 := h (p + n + 1) (q - n)
      rw [add_sub_cancel_right] at h2
      rw [ih, h2, show p + ((n + 1 : ℕ) : ℤ) = p + n + 1 by push_cast; ring,
        show q - ((n + 1 : ℕ) : ℤ) = q - n - 1 by push_cast; ring]
  rw [h1 ((q - K).toNat + 1), hT _ _ (by omega)]

/-- **Division by `x - x'`.** A bounded array whose value at `x' = x` vanishes is the product of `x - x'` and a bounded
array. -/
theorem exists_mul_sub {κ : R} {H : ℤ → ℤ → G} (hH : IsBounded H) (h0 : ∀ i, taylorCoeff κ H 0 i = 0) :
    ∃ H' : ℤ → ℤ → G, IsBounded H' ∧ ∀ p q, H p q = H' (p - 1) q - H' p (q - 1) := by
  obtain ⟨K, hK⟩ := hH
  let H' : ℤ → ℤ → G := fun p q => ∑ r ∈ Finset.Icc (-(K : ℤ)) q, H (p + q + 1 - r) r
  refine ⟨H', ⟨K + 1, fun p q hpq => ?_⟩, fun p q => ?_⟩
  · by_cases hq : q < -K
    · simp only [H']
      rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    · -- the sum contains all terms of the antidiagonal that are not zero
      have h1 := h0 (p + q + 1)
      rw [taylorCoeff, antiSum_eq_sum _ hK] at h1
      simp only [genChoose_zero_right, one_smul, Nat.cast_zero, add_zero] at h1
      refine (Finset.sum_subset (fun r hr => ?_) fun r _ hr => ?_).symm.trans h1
      · rw [Finset.mem_Icc] at hr ⊢
        push_cast at hpq
        omega
      · rw [Finset.mem_Icc] at hr
        exact hK _ _ (by omega)
  · simp only [H']
    rw [show p - 1 + q + 1 = p + q by ring, show p + (q - 1) + 1 = p + q by ring]
    by_cases hq : q < -K
    · rw [Finset.Icc_eq_empty (by omega), Finset.Icc_eq_empty (by omega), Finset.sum_empty, sub_zero, hK _ _ (.inr hq)]
    · have h1 : Finset.Icc (-(K : ℤ)) q = insert q (Finset.Icc (-(K : ℤ)) (q - 1)) := by
        ext r
        rw [Finset.mem_insert, Finset.mem_Icc, Finset.mem_Icc]
        omega
      rw [h1, Finset.sum_insert (by rw [Finset.mem_Icc]; omega), add_sub_cancel_right, add_sub_cancel_right]

/-- **The derivatives of an array with a regular part.** Let `Φ` and `Φ'` be two arrays with a regular part, which
belong to the powers `x^{s+i} x'^{κ+j}` with `s + κ + μ = 0`, and let their regular parts agree for `x' = x`. Then the
array of `∂ₓΦ + ∂ₓ'Φ'` has a regular part. -/
theorem HasRegularPart.deriv {μ s κ : R} (hs : s + κ + μ = 0) {K : ℕ} {Φ Φ' : ℤ → ℤ → G} (h : HasRegularPart μ K Φ)
    (h' : HasRegularPart μ K Φ')
    (h0 : ∀ i, taylorCoeff κ (mulPower μ Φ) 0 i = taylorCoeff κ (mulPower μ Φ') 0 i) :
    ∃ K' : ℕ, HasRegularPart μ K' fun i j => ((i : R) + 1 + s) • Φ (i + 1) j + ((j : R) + 1 + κ) • Φ' i (j + 1) := by
  -- the difference of the regular parts is a multiple of `x - x'`
  obtain ⟨H, ⟨L, hL⟩, hH⟩ := exists_mul_sub (κ := κ) (h.isBounded.add_smul h'.isBounded (-1 : R)) fun i => by
    rw [VertexAlgebraTools.taylorCoeff_add_smul κ _ h.isBounded h'.isBounded, h0]
    module
  let T := mulPower μ fun i j => ((i : R) + 1 + s) • Φ (i + 1) j + ((j : R) + 1 + κ) • Φ' i (j + 1)
  let U : ℤ → ℤ → G := fun p q => ((p : R) + 1 - κ) • mulPower μ Φ (p + 1) q +
    ((q : R) + 1 + κ) • mulPower μ Φ' p (q + 1) - μ • H p q
  have hr : ∀ i j : ℤ, j < -(K + 1) → ((i : R) + 1 + s) • Φ (i + 1) j + ((j : R) + 1 + κ) • Φ' i (j + 1) = 0 :=
    fun i j hj => by rw [h.right _ _ (by omega), h'.right _ _ (by omega), smul_zero, smul_zero, add_zero]
  have hU : ∀ p q : ℤ, p < -(K + L + 1) ∨ q < -(K + L + 1) → U p q = 0 := fun p q hpq => by
    simp only [U]
    rw [h.eq_zero (by omega), h'.eq_zero (by omega), hL _ _ (by omega), smul_zero, smul_zero, smul_zero, sub_zero,
      add_zero]
  have key : ∀ p q, T p q = U p q := fun p q => by
    refine sub_eq_zero.mp (eq_zero_of_mul_sub (T := fun p q => T p q - U p q) (K := -(K + L + 1)) (fun p q hq => ?_)
      (fun p q => ?_) p q)
    · rw [hU p q (.inr hq), sub_zero]
      exact mulPower_eq_zero_of_right μ (K := -(K + 1)) hr p (by omega)
    · have e := mulPower_deriv hs h.right h'.right p q
      have e2 := hH p q
      simp only [U, sub_add_cancel] at e2 ⊢
      push_cast
      linear_combination (norm := module) e - μ • e2
  refine ⟨K + L + 1, fun i j hj => hr i j (by push_cast at hj; omega), fun p q hp => ?_⟩
  exact (key p q).trans (hU p q (.inl (by push_cast at hp; omega)))

end Arrays

/-! ### Arrays with a given expansion -/

/-- **Arrays with a given expansion at `x' = x`.** Let `W_d(x) = ∑ᵢ w_{d,i} xⁱ`, `d ≥ 0`, be series with coefficients in
a module. The array `Φᵢⱼ`, which belongs to the powers `xⁱ x'^{κ+j}`, has the expansion `W_d` if `Φᵢⱼ = 0` for small
`j`, if the product with `(1 - x'/x)^μ` contains only powers of `x` and `x'` that are bounded below, and if
`x^{-κ} (1 - x'/x)^μ ∑ Φᵢⱼ xⁱ x'^{κ+j} = ∑_d (x' - x)^d W_d(x)`. -/
structure HasExpansion (μ κ : R) (w : ℕ → ℤ → G) (Φ : ℤ → ℤ → G) : Prop where
  /-- The product with `(1 - x'/x)^μ` is bounded below in the powers of `x` and `x'`. -/
  exists_regular : ∃ K, HasRegularPart μ K Φ
  /-- The coefficients of the expansion. -/
  taylorCoeff_eq : ∀ (d : ℕ) (i : ℤ), taylorCoeff κ (mulPower μ Φ) d i = w d i

namespace HasExpansion

variable {μ κ : R} {w w' : ℕ → ℤ → G} {Φ Φ' : ℤ → ℤ → G}

/-- **Uniqueness**: the expansion determines the array. -/
theorem unique (h : HasExpansion μ κ w Φ) (h' : HasExpansion μ κ w Φ') : Φ = Φ' := by
  obtain ⟨K, hK⟩ := h.exists_regular
  obtain ⟨K', hK'⟩ := h'.exists_regular
  have h1 := hK.mono (le_max_left K K')
  have h2 := hK'.mono (le_max_right K K')
  have h3 := h1.add_smul h2 (-1)
  funext i j
  have h4 := eq_zero_of_mulPower μ h3.right (eq_zero_of_taylorCoeff κ h3.isBounded fun d i => by
    rw [h1.taylorCoeff_add_smul h2, h.taylorCoeff_eq, h'.taylorCoeff_eq]
    module) i j
  rwa [neg_one_smul, add_neg_eq_zero] at h4

/-- The array zero. -/
theorem zero : HasExpansion μ κ (fun _ _ => 0) fun _ _ => (0 : G) :=
  ⟨⟨0, .zero⟩, fun d i => by simp [taylorCoeff, antiSum, mulPower]⟩

/-- The array `Φ + c Φ'`. -/
theorem add_smul (h : HasExpansion μ κ w Φ) (h' : HasExpansion μ κ w' Φ') (c : R) :
    HasExpansion μ κ (fun d i => w d i + c • w' d i) fun i j => Φ i j + c • Φ' i j := by
  obtain ⟨K, hK⟩ := h.exists_regular
  obtain ⟨K', hK'⟩ := h'.exists_regular
  have h1 := hK.mono (le_max_left K K')
  have h2 := hK'.mono (le_max_right K K')
  exact ⟨⟨_, h1.add_smul h2 c⟩, fun d i => by
    rw [h1.taylorCoeff_add_smul h2, h.taylorCoeff_eq, h'.taylorCoeff_eq]⟩

/-- The image under a linear map. -/
theorem map (h : HasExpansion μ κ w Φ) (A : G →ₗ[R] G') :
    HasExpansion μ κ (fun d i => A (w d i)) fun i j => A (Φ i j) := by
  obtain ⟨K, hK⟩ := h.exists_regular
  exact ⟨⟨K, hK.map A⟩, fun d i => by rw [hK.taylorCoeff_map, h.taylorCoeff_eq]⟩

/-- The product with `xⁿ`. -/
theorem moveLeft (h : HasExpansion μ κ w Φ) (n : ℤ) :
    HasExpansion μ κ (fun d i => w d (i - n)) fun i j => Φ (i - n) j := by
  obtain ⟨K, hK⟩ := h.exists_regular
  exact ⟨⟨K + n.natAbs, hK.moveLeft (by omega) (by omega)⟩, fun d i => by
    rw [HasRegularPart.taylorCoeff_moveLeft, h.taylorCoeff_eq]⟩

/-- The product with `x'ⁿ = (x + u)ⁿ`. -/
theorem moveRight (h : HasExpansion μ κ w Φ) (n : ℤ) :
    HasExpansion μ κ (fun d i => ∑ k ∈ range (d + 1), genChoose (n : R) k • w (d - k) (i - n + k))
      fun i j => Φ i (j - n) := by
  obtain ⟨K, hK⟩ := h.exists_regular
  exact ⟨⟨K + n.natAbs, hK.moveRight (by omega) (by omega)⟩, fun d i => by
    rw [hK.taylorCoeff_moveRight]
    exact Finset.sum_congr rfl fun k _ => by rw [h.taylorCoeff_eq]⟩

/-- **The derivatives** `∂ₓΦ + ∂ₓ'Φ'`, for two arrays whose expansions have the same leading term `W₀`. The arrays
belong to the powers `x^{s+i} x'^{κ+j}` with `s + κ + μ = 0`. -/
theorem deriv (h : HasExpansion μ κ w Φ) (h' : HasExpansion μ κ w' Φ') (h0 : ∀ i, w 0 i = w' 0 i) {s : R}
    (hs : s + κ + μ = 0) :
    HasExpansion μ κ (fun d i => ((i : R) + 1) • w d (i + 1) + (μ - 1 - d) • (w (d + 1) i - w' (d + 1) i))
      fun i j => ((i : R) + 1 + s) • Φ (i + 1) j + ((j : R) + 1 + κ) • Φ' i (j + 1) := by
  obtain ⟨K, hK⟩ := h.exists_regular
  obtain ⟨K', hK'⟩ := h'.exists_regular
  have h1 := hK.mono (le_max_left K K')
  have h2 := hK'.mono (le_max_right K K')
  obtain ⟨L, hL⟩ := h1.deriv hs h2 fun i => by rw [h.taylorCoeff_eq, h'.taylorCoeff_eq, h0]
  refine ⟨⟨L, hL⟩, fun d i => ?_⟩
  rw [(taylorCoeff_deriv hs h1.right h2.right h1.isBounded h2.isBounded hL.isBounded).2]
  simp only [h.taylorCoeff_eq, h'.taylorCoeff_eq]

/-- **Infinite sums.** Let the array `X` have the expansion `x`, and let the arrays `Z_m`, `m ≥ 0`, have the expansions
`z_m`, with a common bound for the powers. For all `i, j` let only finitely many of the `Z_{m,i,j}` be different from
zero. If the coefficients of a series `y` are `y_{d,i} = x_{d,i} - ∑_m z_{m,d,i}`, with finite sums, then `y` is the
expansion of the array `X - ∑_m Z_m`. -/
theorem sub_sum {x y : ℕ → ℤ → G} {X : ℤ → ℤ → G} (h : HasExpansion μ κ x X) {K : ℕ} {Z : ℕ → ℤ → ℤ → G}
    {z : ℕ → ℕ → ℤ → G} (hK : ∀ m, HasRegularPart μ K (Z m)) (hz : ∀ m, HasExpansion μ κ (z m) (Z m))
    (h0 : ∀ i j, ∀ᶠ m : ℕ in atTop, Z m i j = 0)
    (hy : ∀ d i, ∀ᶠ k : ℕ in atTop, x d i = y d i + ∑ m ∈ range k, z m d i) :
    ∃ Y, HasExpansion μ κ y Y ∧ ∀ i j, ∀ᶠ k : ℕ in atTop, X i j = Y i j + ∑ m ∈ range k, Z m i j := by
  obtain ⟨K', hK'⟩ := h.exists_regular
  let Y : ℤ → ℤ → G := fun i j => X i j - finiteSum fun m => Z m i j
  have hY : ∀ i j, ∀ᶠ k : ℕ in atTop, X i j = Y i j + ∑ m ∈ range k, Z m i j := fun i j => by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h0 i j)
    filter_upwards [eventually_ge_atTop N] with k hk
    simp only [Y]
    rw [finiteSum_eq_sum_range fun m hm => hN m (hk.trans hm), sub_add_cancel]
  obtain ⟨h1, h2⟩ := (hK'.mono (le_max_left K' K)).expand (fun m => (hK m).mono (le_max_right K' K)) hY
  refine ⟨Y, ⟨⟨_, h1⟩, fun d i => ?_⟩, hY⟩
  obtain ⟨k, hk, hk'⟩ := ((h2 κ d i).and (hy d i)).exists
  simp only [h.taylorCoeff_eq, (hz _).taylorCoeff_eq] at hk
  exact add_right_cancel (hk.symm.trans hk')

/-- The expansion and the array can be replaced by equal ones. -/
theorem congr (h : HasExpansion μ κ w Φ) (hw : ∀ d i, w d i = w' d i) (hΦ : ∀ i j, Φ i j = Φ' i j) :
    HasExpansion μ κ w' Φ' := by
  rwa [← show w = w' from funext₂ hw, ← show Φ = Φ' from funext₂ hΦ]

/-- **Commutators with the modes of a current, from the expansion to the array.** Let `V_d(x)`, `d ≥ 0`, be series with
`A W_d(x) = V_d(x) + xⁿ L W_d(x) - ∑_{k ≤ d} C(n, k) x^{n-k} L' W_{d-k}(x)` for linear maps `A`, `L`, `L'`. If the
`W_d` are the expansion of `Φ(x, x')`, then the `V_d` are the expansion of the array
`A Φ(x, x') - xⁿ L Φ(x, x') + x'ⁿ L' Φ(x, x')`. -/
theorem of_mode (h : HasExpansion μ κ w Φ) {A L L' : G →ₗ[R] G'} {n : ℤ} {w₀ : ℕ → ℤ → G'}
    (hw : ∀ d i, A (w d i) = w₀ d i + (L (w d (i - n)) -
      L' (∑ k ∈ range (d + 1), genChoose (n : R) k • w (d - k) (i - n + k)))) :
    HasExpansion μ κ w₀ fun i j => A (Φ i j) - (L (Φ (i - n) j) - L' (Φ i (j - n))) := by
  refine (((h.map A).add_smul ((h.moveLeft n).map L) (-1)).add_smul ((h.moveRight n).map L') 1).congr
    (fun d i => ?_) fun i j => ?_
  · rw [hw]
    module
  · module

/-- **Translations, from the expansion to the array.** Let `A W_d(x) = V_d(x) + c ∂W_d(x)` for a linear map `A` and a
number `c`. If the `W_d` are the expansion of `Φ(x, x')`, then the `V_d` are the expansion of the array
`A Φ - c (∂ₓΦ + ∂ₓ'Φ)`. The arrays belong to the powers `x^{s+i} x'^{κ+j}` with `s + κ + μ = 0`. -/
theorem of_translation {s : R} (hs : s + κ + μ = 0) (h : HasExpansion μ κ w Φ) {A : G →ₗ[R] G} {c : R}
    {w₀ : ℕ → ℤ → G} (hw : ∀ d i, A (w d i) = w₀ d i + (c * ((i : R) + 1)) • w d (i + 1)) :
    HasExpansion μ κ w₀ fun i j => A (Φ i j) -
      c • (((i : R) + 1 + s) • Φ (i + 1) j + ((j : R) + 1 + κ) • Φ i (j + 1)) := by
  refine ((h.map A).add_smul (h.deriv h (fun _ => rfl) hs) (-c)).congr (fun d i => ?_) fun i j => ?_
  · rw [hw]
    module
  · module

/-- **Commutators with operators of first order, from the expansion to the array.** Let `V_d(x)`, `d ≥ 0`, be series
with

`A W_d(x) = V_d(x) + L ∂W_d(x) + (μ - 1 - d) (L - L') W_{d+1}(x)`
`  + ∑_{m ≥ 0} (xᵐ D_m W_d(x) + ∑_t E_{m,t} ∑_{r ≤ d} C(-m-p, r) x^{-m-p-r} U_{m,t,d-r}(x))`,

where `A`, `L`, `L'`, `D_m`, `E_{m,t}` are linear maps with `L W₀(x) = L' W₀(x)`, and where the series `U_{m,t,d}`,
`d ≥ 0`, vanish for large `m`. If the `W_d` are the expansion of `Φ(x, x')` and the `U_{m,t,d}` are the expansion of
`Ψ_{m,t}(x, x')`, then the `V_d` are the expansion of the array

`A Φ - (L ∂ₓΦ + L' ∂ₓ'Φ) - ∑_{m ≥ 0} (xᵐ D_m Φ + x'^{-m-p} ∑_t E_{m,t} Ψ_{m,t})`.

The arrays belong to the powers `x^{s+i} x'^{κ+j}` with `s + κ + μ = 0`. -/
theorem exists_of_deriv {s : R} (hs : s + κ + μ = 0) {S : Type*} [Fintype S] {A L L' : G →ₗ[R] G'}
    {D : ℕ → G →ₗ[R] G'} {E : ℕ → S → G →ₗ[R] G'} (h : HasExpansion μ κ w Φ) {Ψ : ℕ → S → ℤ → ℤ → G}
    {u : ℕ → S → ℕ → ℤ → G} (hΨ : ∀ m t, HasExpansion μ κ (u m t) (Ψ m t))
    (hΨ₀ : ∀ᶠ m : ℕ in atTop, ∀ t i j, Ψ m t i j = 0) {p : ℕ} {w₀ : ℕ → ℤ → G'} (h0 : ∀ i, L (w 0 i) = L' (w 0 i))
    (hw : ∀ d i, ∀ᶠ k : ℕ in atTop, A (w d i) = w₀ d i +
      (((i : R) + 1) • L (w d (i + 1)) + (μ - 1 - d) • (L (w (d + 1) i) - L' (w (d + 1) i))) +
        ∑ m ∈ range k, (D m (w d (i - m)) + ∑ t, E m t (∑ r ∈ range (d + 1),
          genChoose ((-(m : ℤ) - p : ℤ) : R) r • u m t (d - r) (i + m + p + r)))) :
    ∃ Φ₀, HasExpansion μ κ w₀ Φ₀ ∧ ∀ i j, ∀ᶠ k : ℕ in atTop, A (Φ i j) = Φ₀ i j +
      (((i : R) + 1 + s) • L (Φ (i + 1) j) + ((j : R) + 1 + κ) • L' (Φ i (j + 1))) +
        ∑ m ∈ range k, (D m (Φ (i - m) j) + ∑ t, E m t (Ψ m t i (j + m + p))) := by
  obtain ⟨K, hK⟩ := h.exists_regular
  -- a common bound for the arrays in the sum
  have e (j : ℤ) (m : ℕ) : j - (-(m : ℤ) - p) = j + m + p := by ring
  have hM (m : ℕ) (t : S) := (hΨ m t).moveRight (-(m : ℤ) - p)
  simp only [e] at hM
  obtain ⟨K', hK', hKK⟩ : ∃ K' : ℕ, (∀ m t, HasRegularPart μ K' fun i j => Ψ m t i (j + m + p)) ∧ K ≤ K' := by
    obtain ⟨m₀, hm⟩ := eventually_atTop.mp hΨ₀
    have b1 (m : ℕ) (t : S) : ∀ᶠ K : ℕ in atTop, HasRegularPart μ K fun i j => Ψ m t i (j + m + p) := by
      obtain ⟨K, hK⟩ := (hM m t).exists_regular
      filter_upwards [eventually_ge_atTop K] with K' hK' using hK.mono hK'
    obtain ⟨K', h1, h2⟩ := (((Finset.eventually_all (range m₀)).mpr fun m _ => eventually_all.mpr (b1 m)).and
      (eventually_ge_atTop K)).exists
    refine ⟨K', fun m t => ?_, h2⟩
    by_cases hm' : m < m₀
    · exact h1 m (Finset.mem_range.mpr hm') t
    · simpa only [hm m (by omega) t] using HasRegularPart.zero
  have hD (m : ℕ) : HasRegularPart μ K' fun i j => Φ (i - m) j := hK.moveLeft hKK (by omega)
  have hZ (m : ℕ) := ((hD m).map (D m)).add_smul (HasRegularPart.sum Finset.univ fun t => (hK' m t).map (E m t)) 1
  have hz (m : ℕ) : HasExpansion μ κ (fun d i => D m (w d (i - m)) + (1 : R) • ∑ t, E m t (∑ r ∈ range (d + 1),
      genChoose ((-(m : ℤ) - p : ℤ) : R) r • u m t (d - r) (i + m + p + r)))
        fun i j => D m (Φ (i - m) j) + (1 : R) • ∑ t, E m t (Ψ m t i (j + m + p)) := by
    refine ((h.moveLeft m).map (D m)).add_smul ⟨⟨K', .sum Finset.univ fun t => (hK' m t).map (E m t)⟩, fun d i => ?_⟩ 1
    rw [HasRegularPart.taylorCoeff_sum _ fun t => (hK' m t).map (E m t)]
    exact Finset.sum_congr rfl fun t _ => by rw [(hK' m t).taylorCoeff_map, (hM m t).taylorCoeff_eq]
  -- only finitely many terms are not zero
  have h1 (i j : ℤ) : ∀ᶠ m : ℕ in atTop, D m (Φ (i - m) j) + (1 : R) • ∑ t, E m t (Ψ m t i (j + m + p)) = 0 := by
    filter_upwards [hΨ₀, eventually_ge_atTop (i + j + 2 * K + 1).toNat] with m hm hm'
    rw [hK.eq_zero_of_add_lt (by omega), map_zero, Finset.sum_eq_zero fun t _ => by rw [hm, map_zero], smul_zero,
      add_zero]
  obtain ⟨Y, hY, hY'⟩ := ((h.map A).add_smul (((h.map L).deriv (h.map L') h0) hs) (-1)).sub_sum (y := w₀) hZ hz h1
    fun d i => by
      filter_upwards [hw d i] with k hk
      simp only [one_smul]
      linear_combination (norm := module) hk
  refine ⟨Y, hY, fun i j => ?_⟩
  filter_upwards [hY' i j] with k hk
  simp only [one_smul] at hk
  linear_combination (norm := module) hk

end HasExpansion

/-! ### Existence -/

section Existence

omit [Algebra ℚ R] in
/-- A sum over the integers whose terms vanish for negative and for large numbers. -/
private theorem finsum_int_eq_sum {f : ℤ → G} {L : ℕ} (h0 : ∀ q < 0, f q = 0) (h : ∀ q : ℕ, L ≤ q → f q = 0) :
    ∑ᶠ q, f q = ∑ q ∈ range L, f q := by
  have e : f.support ⊆ ((range L).map Nat.castEmbedding : Finset ℤ) := fun q hq => by
    rcases lt_or_ge q 0 with hq' | hq'
    · exact absurd (h0 q hq') hq
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hq'
      have hn : n < L := not_le.mp fun hn => hq (h n hn)
      simpa using hn
  rw [finsum_eq_sum_of_support_subset _ e, Finset.sum_map]
  rfl

omit [Algebra ℚ R] in
/-- The inverse of the matrix of binomial coefficients: `∑_q (-1)^{e-q} C(e, q) C(q, d) = δ_{de}`. -/
private theorem sum_choose_mul_choose (e d : ℕ) : ∑ q ∈ range (e + 1), ((-1 : R) ^ (e - q) * (e.choose q : R)) *
    (q.choose d : R) = if d = e then 1 else 0 := by
  rcases lt_or_ge e d with h | h
  · rw [ite_eq_right h.ne', Finset.sum_eq_zero fun q hq => by
      rw [Nat.choose_eq_zero_of_lt (show q < d by have := Finset.mem_range.mp hq; omega), Nat.cast_zero, mul_zero]]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_assoc, Finset.sum_range_add, Finset.sum_eq_zero fun q hq => by
    rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hq), Nat.cast_zero, mul_zero], zero_add]
  have h1 : ∀ r ∈ range (n + 1), ((-1 : R) ^ (d + n - (d + r)) * ((d + n).choose (d + r) : R)) *
      ((d + r).choose d : R) = ((d + n).choose d * (-1) ^ n : R) * ((((-1) ^ r * (n.choose r : ℤ) : ℤ)) : R) :=
    fun r hr => by
    have h2 := congrArg (Nat.cast (R := R)) (Nat.choose_mul (n := d + n) (Nat.le_add_right d r))
    rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, Nat.cast_mul, Nat.cast_mul] at h2
    have h3 : (-1 : R) ^ (d + n - (d + r)) = (-1) ^ n * (-1) ^ r := by
      rw [← pow_add, show n + r = 2 * r + (d + n - (d + r)) by have := Finset.mem_range.mp hr; omega, pow_add, pow_mul,
        neg_one_sq, one_pow, one_mul]
    rw [h3]
    push_cast
    linear_combination ((-1) ^ n * (-1) ^ r) * h2
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, ← Int.cast_sum, Int.alternating_sum_range_choose]
  by_cases hn : n = 0
  · subst hn
    simp
  · rw [ite_eq_right hn, ite_eq_right (by omega), Int.cast_zero, mul_zero]

/-- **Existence.** Let the powers of `x` in the series `W_d(x) = ∑ᵢ w_{d,i} xⁱ` be bounded below, with a bound that does
not depend on `d`. Then there is an array with the expansion `W_d`, for every `μ` and for `κ = 0`. The same number is a
bound for its regular part. -/
theorem exists_hasExpansion (μ : R) {w : ℕ → ℤ → G} {K : ℕ} (hw : ∀ d i, i < -(K : ℤ) → w d i = 0) :
    ∃ Φ, HasRegularPart μ K Φ ∧ HasExpansion μ 0 w Φ := by
  let F : ℤ → ℤ → G := fun p q => if 0 ≤ q then ∑ e ∈ range (p + q + K + 1).toNat,
    ((-1 : R) ^ (e - q.toNat) * (e.choose q.toNat : R)) • w e (p + q - e) else 0
  have hF : ∀ p q : ℤ, p < -K ∨ q < 0 → F p q = 0 := fun p q hpq => by
    simp only [F]
    split_ifs with hq
    · refine Finset.sum_eq_zero fun e he => ?_
      have he' := Finset.mem_range.mp he
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero, zero_smul]
    · rfl
  have hr : ∀ p q : ℤ, q < -K → F p q = 0 := fun p q hq => hF p q (.inr (by omega))
  have h1 : mulPower μ (mulPower (-μ) F) = F := funext₂ fun p q => by
    rw [mulPower_mulPower μ (-μ) hr, add_neg_cancel, mulPower_zero]
  have h2 : HasRegularPart μ K (mulPower (-μ) F) := ⟨fun i j hj => mulPower_eq_zero_of_right (-μ) hr i hj,
    fun p q hp => by rw [h1, hF p q (.inl hp)]⟩
  refine ⟨mulPower (-μ) F, h2, ⟨K, h2⟩, fun d i => ?_⟩
  rw [h1, taylorCoeff, antiSum]
  -- the coefficients of the expansion of `F`
  let L := (i + d + K + 1).toNat
  rw [finsum_int_eq_sum (L := L) (fun q hq => by rw [hF _ _ (.inr hq), smul_zero]) fun q hq => by
    rw [hF _ _ (.inl (by omega)), smul_zero]]
  have h2 : ∀ q ∈ range L, genChoose (((q : ℤ) : R) + 0) d • F (i + d - q) q = ∑ e ∈ range L,
      (((-1 : R) ^ (e - q) * (e.choose q : R)) * (q.choose d : R)) • w e (i + d - e) := fun q _ => by
    simp only [F]
    rw [ite_eq_left (Int.natCast_nonneg q), Int.toNat_natCast, sub_add_cancel, add_zero, Int.cast_natCast,
      genChoose_natCast, Finset.smul_sum]
    exact Finset.sum_congr rfl fun e _ => by rw [smul_smul, mul_comm]
  rw [Finset.sum_congr rfl h2, Finset.sum_comm]
  have h3 : ∀ e ∈ range L, ∑ q ∈ range L, (((-1 : R) ^ (e - q) * (e.choose q : R)) * (q.choose d : R)) •
      w e (i + d - e) = if d = e then w d i else 0 := fun e he => by
    have he' := Finset.mem_range.mp he
    rw [← Finset.sum_smul, ← Finset.sum_subset (Finset.range_mono he' : range (e + 1) ⊆ range L) fun q _ hq => by
      rw [Nat.choose_eq_zero_of_lt (by simpa using hq), Nat.cast_zero, mul_zero, zero_mul], sum_choose_mul_choose]
    split_ifs with h
    · rw [one_smul, ← h, add_sub_cancel_right]
    · rw [zero_smul]
  rw [Finset.sum_congr rfl h3, Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Finset.mem_range, not_lt] at h
    exact (hw d i (by omega)).symm

end Existence

/-! ### The kernel of a family of fields -/

section Kernel

variable {M : Type*} [AddCommGroup M] [Module R M] {μ κ : R} {W : ℤ × ℕ → M →ₗ[R] G}

variable (μ κ W) in
/-- **The vectors with an expansion.** Let `W_d(x) = ∑ᵢ W_{d,i} xⁱ` be series of linear maps from `M` to `G`. The
vectors `v` for which the series `W_d(x)v` are the expansion of an array form a subspace of `M`. -/
def expansionSpace : Submodule R M where
  carrier := {v | ∃ Φ, HasExpansion μ κ (fun d i => W (i, d) v) Φ}
  add_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, (h.add_smul h' 1).congr (fun d i => by rw [one_smul, map_add]) fun _ _ => rfl⟩
  zero_mem' := ⟨_, HasExpansion.zero.congr (fun d i => (map_zero _).symm) fun _ _ => rfl⟩
  smul_mem' := fun c _ ⟨_, h⟩ => ⟨_, (HasExpansion.zero.add_smul h c).congr
    (fun d i => by rw [zero_add, map_smul]) fun _ _ => rfl⟩

/-- The definition of the space of vectors with an expansion. -/
theorem mem_expansionSpace {v : M} :
    v ∈ expansionSpace μ κ W ↔ ∃ Φ, HasExpansion μ κ (fun d i => W (i, d) v) Φ := Iff.rfl

variable (h : expansionSpace μ κ W = ⊤)

/-- **The kernel** `K(x, x')` of a family of fields `W_d(x)`, if all vectors have an expansion: the array of linear maps
with `K(x, x') = (x - x')^{-μ} ∑_d (x' - x)^d W_d(x)`, up to the powers of `x` and `x'`. Its value on a vector `v` is
the array with the expansion `W_d(x)v`. -/
def expansionKernel : M →ₗ[R] ℤ → ℤ → G where
  toFun v := (mem_expansionSpace.mp (h ▸ Submodule.mem_top : v ∈ expansionSpace μ κ W)).choose
  map_add' v v' := by
    have h1 (v : M) := (mem_expansionSpace.mp (h ▸ Submodule.mem_top : v ∈ expansionSpace μ κ W)).choose_spec
    exact (h1 _).unique (((h1 v).add_smul (h1 v') 1).congr (fun d i => by rw [one_smul, map_add]) fun i j => by
      rw [one_smul]; rfl)
  map_smul' c v := by
    have h1 (v : M) := (mem_expansionSpace.mp (h ▸ Submodule.mem_top : v ∈ expansionSpace μ κ W)).choose_spec
    exact (h1 _).unique ((HasExpansion.zero.add_smul (h1 v) c).congr (fun d i => by rw [zero_add, map_smul])
      fun i j => zero_add _)

/-- The expansion of the kernel. -/
theorem hasExpansion_expansionKernel (v : M) :
    HasExpansion μ κ (fun d i => W (i, d) v) (expansionKernel h v) :=
  (mem_expansionSpace.mp (h ▸ Submodule.mem_top : v ∈ expansionSpace μ κ W)).choose_spec

/-- An array with the expansion `W_d(x)v` is the value of the kernel on `v`. -/
theorem HasExpansion.eq_kernel {v : M} {Φ : ℤ → ℤ → G} (hΦ : HasExpansion μ κ (fun d i => W (i, d) v) Φ) :
    Φ = expansionKernel h v := hΦ.unique (hasExpansion_expansionKernel h v)

end Kernel

/-! ### Products of two fields -/

section Products

variable {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {μ κ : R} {φ : ℤ → N →ₗ[R] G}
  {χ : ℤ → M →ₗ[R] N}

/-- **The expansion of a product of two fields.** If the product `φ(x)χ(x')` is in the channel of the vacuum, then the
array `φ(x)χ(x')v` has the expansion `W_d(x)v`, where the `W_d` are the fields in this product. -/
theorem IsVacuumChannel.hasExpansion (h : IsVacuumChannel φ χ μ) (κ : R) (v : M) :
    HasExpansion μ κ (fun d i => fusion h κ (i, d) v) fun i j => φ i (χ j v) :=
  ⟨(h.eventually_hasRegularPart v).exists, fun _ _ => rfl⟩

/-- **Products of two fields with a given expansion.** Let `φ(x)` and `χ(x')` be fields, and let the powers of `x'` in
`χ(x')v` be bounded below for every `v`. If the array `φ(x)χ(x')v` has the expansion `W_d(x)v` for every `v`, then the
product `φ(x)χ(x')` is in the channel of the vacuum, and the `W_d` are the fields in this product. -/
theorem exists_isVacuumChannel {W : ℤ × ℕ → M →ₗ[R] G} (hχ : ∀ v, ∃ K : ℕ, ∀ j : ℤ, j < -K → χ j v = 0)
    (h : ∀ v, HasExpansion μ κ (fun d i => W (i, d) v) fun i j => φ i (χ j v)) :
    ∃ hc : IsVacuumChannel φ χ μ, ∀ x, fusion hc κ x = W x := by
  refine ⟨⟨hχ, fun v => ?_⟩, fun x => LinearMap.ext fun v => (h v).taylorCoeff_eq x.2 x.1⟩
  obtain ⟨K, hK⟩ := (h v).exists_regular
  exact ⟨K, hK.left⟩

end Products

/-! ### Factorization of a kernel -/

section Factorization

variable {X Y M M' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] (K : X → Y → M →ₗ[R] M')

omit [Algebra ℚ R]

/-- **The space of the columns of a kernel.** Let `K(x, y) : M → M'` be a family of linear maps. The space consists of
the finite sums of the functions `x ↦ K(x, y)v`, with `y ∈ Y` and `v ∈ M`. The kernel is a product `K(x, y) = l_x r_y`
of maps `r_y : M → N` and `l_x : N → M'` through this space `N` (`factorLeft_factorRight`). -/
def factorSpace : Submodule R (X → M') := ⨆ y, LinearMap.range (LinearMap.pi fun x => K x y)

/-- The map `r_y : M → N`, which maps `v` to the function `x ↦ K(x, y)v`. -/
def factorRight (y : Y) : M →ₗ[R] factorSpace K := (LinearMap.pi fun x => K x y).codRestrict _ fun v =>
  Submodule.mem_iSup_of_mem y (LinearMap.mem_range_self (LinearMap.pi fun x => K x y) v)

/-- The map `l_x : N → M'`, the value of a function at `x`. -/
def factorLeft (x : X) : factorSpace K →ₗ[R] M' := LinearMap.proj x ∘ₗ (factorSpace K).subtype

variable {K}

/-- The factorization `l_x r_y = K(x, y)`. -/
@[simp] theorem factorLeft_factorRight (x : X) (y : Y) (v : M) : factorLeft K x (factorRight K y v) = K x y v := rfl

/-- The maps `l_x` separate the vectors of the space. -/
theorem factorSpace_ext {s t : factorSpace K} (h : ∀ x, factorLeft K x s = factorLeft K x t) : s = t :=
  Subtype.ext (funext h)

/-- The images of the maps `r_y` span the space. -/
theorem factorSpace_eq_top {S : Submodule R (factorSpace K)} (h : ∀ y v, factorRight K y v ∈ S) : S = ⊤ := by
  have h1 : factorSpace K ≤ S.map (factorSpace K).subtype := iSup_le fun y => by
    rintro _ ⟨v, rfl⟩
    exact ⟨_, h y v, rfl⟩
  refine eq_top_iff.mpr fun s _ => ?_
  obtain ⟨t, ht, hts⟩ := h1 s.2
  rwa [← show t = s from Subtype.ext hts]

/-- Two linear maps on the space agree if they agree on the images of the maps `r_y`. -/
theorem factorSpace_hom_ext {P : Type*} [AddCommGroup P] [Module R P] {f g : factorSpace K →ₗ[R] P}
    (h : ∀ y v, f (factorRight K y v) = g (factorRight K y v)) : f = g :=
  LinearMap.eqLocus_eq_top.mp (factorSpace_eq_top h)

/-- **Operators on the space of the columns.** Let `T_x : N → M'` be a family of linear maps, and for all `y`, `v` let
`t(y, v)` be a vector of `N` with `l_x t(y, v) = T_x r_y v` for all `x`. Then there is an operator `D` on `N` with
`l_x D = T_x` for all `x`, and `D r_y v = t(y, v)`. -/
theorem exists_factorSpace_end {T : X → factorSpace K →ₗ[R] M'} {t : Y → M → factorSpace K}
    (h : ∀ x y v, factorLeft K x (t y v) = T x (factorRight K y v)) :
    ∃ D : Module.End R (factorSpace K), (∀ x s, factorLeft K x (D s) = T x s) ∧
      ∀ y v, D (factorRight K y v) = t y v := by
  have h1 : (factorSpace K).comap (LinearMap.pi T) = ⊤ := factorSpace_eq_top fun y v => by
    rw [Submodule.mem_comap, ← show (t y v).1 = LinearMap.pi T (factorRight K y v) from funext fun x => h x y v]
    exact (t y v).2
  exact ⟨(LinearMap.pi T).codRestrict _ fun s => Submodule.mem_comap.mp (h1 ▸ Submodule.mem_top), fun _ _ => rfl,
    fun y v => factorSpace_ext fun x => (h x y v).symm⟩

end Factorization

end VertexAlgebraTools
