module

public import VertexAlgebraTools.Series.VacuumChannel
public import VertexAlgebraTools.Basic.EvenAlgebras

import Mathlib.Tactic.Ring

/-!
# Two fields with a simple pole are in the channel of the vacuum

Let `A` and `B` be homogeneous vectors of a vertex superalgebra over a commutative `ℚ`-algebra, even or odd, with the
operator product

`A(x) B(x') ~ t/(x - x')`,

where `t` is a number. Then the product of the two fields has the form

`A(x) B(x') = (x - x')⁻¹ (t + O(x - x'))`

in the sense of `VertexAlgebraTools.Series.VacuumChannel`: it is in the channel of the vacuum with the exponent `1`
(`isVacuumChannel_simplePole`), and the leading field is the number `t` (`fusion_simplePole`). Examples are free
fermions and symplectic bosons.

*Proof.* The commutator of the modes of `A` and `B` is a number. So on every vector the coefficients of the series
`(x - x') A(x) B(x')` vanish for small powers of `x`. The sum of these coefficients that gives the value at `x' = x` is
telescoping.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra FormalCalculus

variable {R W : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup W] [Module R W]

/-- The multiplication by `1 - x'/x`. -/
private theorem mulPower_one (Φ : ℤ → ℤ → W) (i j : ℤ) : mulPower (1 : R) Φ i j = Φ i j - Φ (i + 1) (j - 1) := by
  have h2 : ∀ l : ℤ, l ≠ 0 → l ≠ 1 → powerCoeff (1 : R) l = 0 := fun l h0 h1 => by
    rcases lt_or_ge l 0 with hl | hl
    · exact powerCoeff_neg _ hl
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hl
      rw [powerCoeff, ite_eq_left hl, Int.toNat_natCast, ← Nat.cast_one, genChoose_natCast,
        Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
  have h3 : powerCoeff (1 : R) 0 = 1 := by simp [powerCoeff, genChoose_zero_right]
  have h4 : powerCoeff (1 : R) 1 = -1 := by simp [powerCoeff, genChoose_one_right]
  rw [mulPower, finsum_eq_sum_of_support_subset (s := {0, 1}) _ fun l hl => by
    by_contra hc
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hc
    exact hl (by dsimp only; rw [h2 l hc.1 hc.2, zero_smul]), Finset.sum_pair zero_ne_one, h3, h4]
  rw [add_zero, sub_zero, one_smul, neg_smul, one_smul, ← sub_eq_add_neg]

variable [VertexSuperAlgebra R W] {A B : W} {p r : Parity} (hA : proj (𝕜 := R) p A = A) (hB : proj (𝕜 := R) r B = B)
  {t : R} (h : ∀ n : ℕ, prod (𝕜 := R) (n : ℤ) A B = if n = 0 then t • vac (𝕜 := R) else 0)
include hA hB h

/-- The commutator of the modes of `A` and `B`. -/
private theorem comm_simplePole (m n : ℤ) (v : W) : prod (𝕜 := R) m A (prod (𝕜 := R) n B v) =
    Parity.koszulSign R p r • prod (𝕜 := R) n B (prod (𝕜 := R) m A v) + if m + n = -1 then t • v else 0 := by
  have h1 := borcherds_comm (𝕜 := R) v m n hA hB
  rw [finiteSum_eq_single 0 fun k hk => by rw [h, ite_eq_right hk, map_zero, LinearMap.zero_apply, smul_zero],
    h, ite_eq_left rfl, genChoose_zero_right, one_smul, Nat.cast_zero, sub_zero, map_smul, LinearMap.smul_apply,
    sub_eq_iff_eq_add'] at h1
  rw [h1]
  split_ifs with hmn
  · rw [hmn, vac_neg_one]
  · rw [vac_prod_ne _ _ hmn, smul_zero]

/-- **Two fields with a simple pole.** Let `A` and `B` be vectors of a vertex superalgebra with the operator product
`A(x)B(x') ~ t/(x - x')`, where `t` is a number. The product of the two fields is in the channel of the vacuum: it is
`(x - x')⁻¹` times a series in `x' - x`. The fields are written with the powers `x^k` and `x'^(-1-k)`, for any integer
`k`. -/
theorem isVacuumChannel_simplePole (k : ℤ) : IsVacuumChannel (fun i => prod (𝕜 := R) (-1 - k - i) A)
    (fun j => prod (𝕜 := R) (-1 - (-1 - k) - j) B) (1 : R) where
  right v := by
    obtain ⟨N, hN⟩ := VertexSuperAlgebra.truncation (𝕜 := R) B v
    exact ⟨N + k.natAbs, fun j hj => hN _ (by omega)⟩
  left v := by
    obtain ⟨N, hN⟩ := VertexSuperAlgebra.truncation (𝕜 := R) A v
    refine ⟨N + k.natAbs + 1, fun i j hi => ?_⟩
    rw [mulPower_one, comm_simplePole hA hB h, comm_simplePole hA hB h, hN _ (by omega), hN _ (by omega), map_zero,
      map_zero, smul_zero, zero_add, zero_add]
    simp only [show -1 - k - (i + 1) + (-1 - (-1 - k) - (j - 1)) = -1 - k - i + (-1 - (-1 - k) - j) by ring, sub_self]

/-- **The leading term** of the product of two fields with a simple pole is the residue `t`: at `x' = x` the series
`(x - x') A(x) B(x') v` is the vector `t v`. -/
theorem fusion_simplePole (k : ℤ) (κ : R) (i : ℤ) : fusion (isVacuumChannel_simplePole hA hB h k) κ (i, 0) =
    if i = 0 then t • LinearMap.id else 0 := LinearMap.ext fun v => by
  obtain ⟨N₁, h₁⟩ := VertexSuperAlgebra.truncation (𝕜 := R) A v
  obtain ⟨N₂, h₂⟩ := VertexSuperAlgebra.truncation (𝕜 := R) B v
  -- the sum over the antidiagonal is telescoping
  let Φ : ℤ → ℤ → W := fun i j => prod (𝕜 := R) (-1 - k - i) A (prod (𝕜 := R) (-1 - (-1 - k) - j) B v)
  let S : ℤ → W := fun j => Φ (i - j) j
  let M : ℕ := N₁ + N₂ + i.natAbs + k.natAbs + 2
  have h3 : ∀ j, S j - S (j - 1) = mulPower (1 : R) Φ (i - j) j := fun j => by
    rw [mulPower_one]
    simp only [S, show i - (j - 1) = i - j + 1 by ring]
  have h4 : ∀ j < -(M : ℤ), S j = 0 := fun j hj => by
    simp only [S, Φ]
    rw [h₂ _ (by omega), map_zero]
  have h5 : ∀ j, (M : ℤ) - 1 ≤ j → S j = if i = 0 then t • v else 0 := fun j hj => by
    simp only [S, Φ]
    rw [comm_simplePole hA hB h, h₁ _ (by omega), map_zero, smul_zero, zero_add]
    simp only [show -1 - k - (i - j) + (-1 - (-1 - k) - j) = -1 ↔ i = 0 by omega]
  have h6 : taylorCoeff κ (mulPower (1 : R) Φ) 0 i = ∑ᶠ j : ℤ, (S j - S (j - 1)) := by
    rw [taylorCoeff, antiSum]
    refine finsum_congr fun j => ?_
    rw [genChoose_zero_right, one_smul, Nat.cast_zero, add_zero, h3]
  have h7 : (fun j : ℤ => S j - S (j - 1)).support ⊆
      (Finset.range (2 * M + 1)).image fun m : ℕ => (m : ℤ) - M := fun j hj => by
    rw [Finset.coe_image, Set.mem_image]
    by_contra hc
    refine hj ?_
    dsimp only
    rcases lt_or_ge j (-(M : ℤ)) with hj' | hj'
    · rw [h4 j hj', h4 _ (by omega), sub_zero]
    · have : (M : ℤ) < j := by
        by_contra hj2
        exact hc ⟨(j + M).toNat, by rw [Finset.coe_range, Set.mem_Iio]; omega, by omega⟩
      rw [h5 j (by omega), h5 _ (by omega), sub_self]
  have h8 := Finset.sum_range_sub (fun m : ℕ => S ((m : ℤ) - M - 1)) (2 * M + 1)
  simp only [show ∀ m : ℕ, (((m + 1 : ℕ) : ℤ) - M - 1) = m - M by intro m; push_cast; ring] at h8
  rw [fusion_apply]
  refine h6.trans ?_
  rw [finsum_eq_sum_of_support_subset _ h7, Finset.sum_image fun _ _ _ _ e => by simpa using e, h8,
    h5 _ (by push_cast; omega), h4 _ (by push_cast; omega), sub_zero]
  split_ifs <;> rfl

end VertexAlgebraTools
