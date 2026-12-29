module

public import W1Infinity.FormalCalculus.LaurentProducts
public import W1Infinity.FormalCalculus.Symbols

import W1Infinity.FormalCalculus.SymbolAction
import W1Infinity.Foundation.FiniteSums
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Transposed differential operators

Let `O = ∑ c_{i,s} xⁱ (a∂)^(n-s)` be a differential operator of finite order `n ∈ ℕ`, whose coefficients are functions
with values in a module `M`, and let `x^{s₀}Ψ(x)` be a function with values in a module `N`. If `O` acts on the
function from the right, then `x` acts by multiplication and `∂` by `-∂`, in the opposite order. This is the
transposed operator, with the value `∑ⱼ (-a∂)ʲ B(c_{n-j}(x), x^{s₀}Ψ(x))` for a bilinear map `B` between the
coefficients (`transposeApply`).

* `transposeApply_mulX_left`, `transposeApply_deriv_left`: `x` and `∂`, multiplied with `O` from the left, act on the
  function by `x` and `-∂`.
* `transposeApply_mulX_right`, `transposeApply_deriv_right`: `x` and `∂`, multiplied with `O` from the right, act on the
  value by `x` and `-∂`.
* `mapCoeff_transposeApply`: linear maps on the coefficients.
* `transposeApply_seriesOp_left`: a power series of operators on the coefficients of the operator, as a finite sum over
  its terms.

*Proof.* As for the operator itself, now with the commutator formula `xeˡ = ∑ₖ (-1)ᵏ C(l, k) eˡ⁻ᵏ (ad e)ᵏ(x)`
(`mul_pow_eq_sum_adIter`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.FormalCalculus

open Yangian
open W1Infinity.VOA
open W1Infinity.Algebra hiding invFact
open Finset (range)

attribute [local instance 100] LieRing.ofAssociativeRing

/-- `x eˡ = ∑ₖ (-1)ᵏ C(l, k) eˡ⁻ᵏ (ad e)ᵏ(x)`. -/
theorem mul_pow_eq_sum_adIter {A : Type*} [Ring A] (e x : A) (l : ℕ) :
    x * e ^ l = ∑ k ∈ range (l + 1), l.choose k • ((-1) ^ k * (e ^ (l - k) * adIter e k x)) := by
  induction l with
  | zero => simp [adIter]
  | succ l ih =>
    rw [Finset.sum_choose_succ_nsmul (fun i j => (-1) ^ i * (e ^ j * adIter e i x)), pow_succ, ← mul_assoc, ih,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [smul_mul_assoc, ← smul_add, Nat.succ_sub hk', pow_succ, pow_succ, adIter, Ring.lie_def]
    congr 1
    simp only [mul_assoc, mul_sub, neg_mul, one_mul, mul_neg]
    abel

section Apply

variable {R : Type*} [CommRing R] [Algebra ℚ R] {M N L : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [AddCommGroup L] [Module R L] (B : M →ₗ[R] N →ₗ[R] L) (a s₀ : R) (n : ℕ)

/-- The transposed operator of a symbol `∑ c_{i,s} xⁱ (a∂)^(n-s)`, applied to a function `x^{s₀}Ψ`, for a bilinear map
`B` between the coefficients: `∑ⱼ (-a∂)ʲ B(c_{n-j}(x), Ψ(x))`. The terms with a negative power of `∂` are left out. -/
def transposeValue (C : HahnSeries ℤ (HahnSeries ℤ M)) (Ψ : HahnSeries ℤ N) : HahnSeries ℤ L :=
  ∑ᶠ j : ℕ, ((-a • derivX s₀ : Module.End R (HahnSeries ℤ L)) ^ j) (laurentProduct B (C.coeff ((n : ℤ) - j)) Ψ)

omit [Algebra ℚ R] in
/-- The sum in `transposeValue` can be cut off. -/
theorem transposeValue_eq {C : HahnSeries ℤ (HahnSeries ℤ M)} {S : ℤ} (hS : ∀ s < S, C.coeff s = 0) {J : ℕ}
    (hJ : (n : ℤ) < S + J) (Ψ : HahnSeries ℤ N) : transposeValue B a s₀ n C Ψ = ∑ j ∈ range J,
      ((-a • derivX s₀ : Module.End R (HahnSeries ℤ L)) ^ j) (laurentProduct B (C.coeff ((n : ℤ) - j)) Ψ) :=
  finsum_eq_sum_range J fun j hj => by rw [hS _ (by omega), map_zero, LinearMap.zero_apply, map_zero]

/-- `transposeValue` as a bilinear map. -/
def transposeApply : HahnSeries ℤ (HahnSeries ℤ M) →ₗ[R] HahnSeries ℤ N →ₗ[R] HahnSeries ℤ L :=
  LinearMap.mk₂ R (transposeValue B a s₀ n)
    (fun C D Ψ => by
      obtain ⟨S, J, hS, hJ⟩ := exists_cutoff n C
      obtain ⟨S', J', hS', hJ'⟩ := exists_cutoff n D
      have h1 : (n : ℤ) < min S S' + (max J J' : ℕ) := by omega
      rw [transposeValue_eq B a s₀ n (S := min S S') (fun s hs => by
          rw [HahnSeries.coeff_add, hS s (by omega), hS' s (by omega), add_zero]) h1,
        transposeValue_eq B a s₀ n (S := min S S') (fun s hs => hS s (by omega)) h1,
        transposeValue_eq B a s₀ n (S := min S S') (fun s hs => hS' s (by omega)) h1, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [HahnSeries.coeff_add, map_add, LinearMap.add_apply, map_add])
    (fun c C Ψ => by
      obtain ⟨S, J, hS, hJ⟩ := exists_cutoff n C
      rw [transposeValue_eq B a s₀ n (S := S) (fun s hs => by rw [HahnSeries.coeff_smul, hS s hs, smul_zero]) hJ,
        transposeValue_eq B a s₀ n hS hJ, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [HahnSeries.coeff_smul, map_smul, LinearMap.smul_apply, map_smul])
    (fun C Ψ Φ => by
      obtain ⟨S, J, hS, hJ⟩ := exists_cutoff n C
      rw [transposeValue_eq B a s₀ n hS hJ, transposeValue_eq B a s₀ n hS hJ, transposeValue_eq B a s₀ n hS hJ,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [map_add, map_add])
    (fun c C Ψ => by
      obtain ⟨S, J, hS, hJ⟩ := exists_cutoff n C
      rw [transposeValue_eq B a s₀ n hS hJ, transposeValue_eq B a s₀ n hS hJ, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul, map_smul])

omit [Algebra ℚ R] in
/-- The value of a transposed operator as a finite sum. -/
theorem transposeApply_eq {C : HahnSeries ℤ (HahnSeries ℤ M)} {S : ℤ} (hS : ∀ s < S, C.coeff s = 0) {J : ℕ}
    (hJ : (n : ℤ) < S + J) (Ψ : HahnSeries ℤ N) : transposeApply B a s₀ n C Ψ = ∑ j ∈ range J,
      ((-a • derivX s₀ : Module.End R (HahnSeries ℤ L)) ^ j) (laurentProduct B (C.coeff ((n : ℤ) - j)) Ψ) :=
  transposeValue_eq B a s₀ n hS hJ Ψ

omit [Algebra ℚ R] in
/-- Powers of `x` from the left of the operator act on the function. -/
theorem transposeApply_mulX_left (m : ℤ) (C : HahnSeries ℤ (HahnSeries ℤ M)) (Ψ : HahnSeries ℤ N) :
    transposeApply B a s₀ n (mapCoeff (mulX (R := R) m) C) Ψ = transposeApply B a s₀ n C (mulX (R := R) m Ψ) := by
  obtain ⟨S, J, hS, hJ⟩ := exists_cutoff n C
  rw [transposeApply_eq B a s₀ n (S := S) (fun s hs => by rw [coeff_mapCoeff, hS s hs, map_zero]) hJ,
    transposeApply_eq B a s₀ n hS hJ]
  exact Finset.sum_congr rfl fun j _ => by rw [coeff_mapCoeff, laurentProduct_mulX_left, laurentProduct_mulX_right]

variable {B} in
omit [Algebra ℚ R] in
/-- Linear maps on the coefficients of the value of a transposed operator. -/
theorem mapCoeff_transposeApply {M' N' L' : Type*} [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']
    [AddCommGroup L'] [Module R L'] {B' : M' →ₗ[R] N' →ₗ[R] L'} {f : M →ₗ[R] M'} {g : N →ₗ[R] N'} {h : L →ₗ[R] L'}
    (hB : ∀ x y, h (B x y) = B' (f x) (g y)) (C : HahnSeries ℤ (HahnSeries ℤ M)) (Ψ : HahnSeries ℤ N) :
    mapCoeff h (transposeApply B a s₀ n C Ψ) = transposeApply B' a s₀ n (mapCoeff (mapCoeff f) C) (mapCoeff g Ψ) := by
  obtain ⟨S, J, hS, hJ⟩ := exists_cutoff n C
  rw [transposeApply_eq B a s₀ n hS hJ,
    transposeApply_eq B' a s₀ n (S := S) (fun s hs => by rw [coeff_mapCoeff, hS s hs, map_zero]) hJ, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [mapCoeff_pow_derivX, mapCoeff_laurentProduct hB, coeff_mapCoeff]

variable {C : HahnSeries ℤ (HahnSeries ℤ M)} (hC : ∀ s : ℤ, (n : ℤ) < s → C.coeff s = 0) (Ψ : HahnSeries ℤ N)
include hC

omit [Algebra ℚ R] in
/-- The derivative from the right of the operator is the derivative of the value, with a sign. -/
theorem transposeApply_deriv_right :
    transposeApply B a s₀ n (mulX (R := R) (-1) C) Ψ = -a • derivX s₀ (transposeApply B a s₀ n C Ψ) := by
  obtain ⟨S, J, hS, hJ⟩ := exists_cutoff n C
  rw [transposeApply_eq B a s₀ n (S := S - 1) (fun s hs => by rw [coeff_mulX, hS _ (by omega)]) (J := J + 1)
      (by push_cast; omega), transposeApply_eq B a s₀ n hS hJ, Finset.sum_range_succ', coeff_mulX,
    hC _ (show (n : ℤ) < n - ((0 : ℕ) : ℤ) - -1 by simp), map_zero, LinearMap.zero_apply, map_zero, add_zero, map_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_mulX, show (n : ℤ) - ((j + 1 : ℕ) : ℤ) - -1 = n - j by push_cast; ring, pow_succ', mul_apply_eq_comp,
    LinearMap.smul_apply]

omit [Algebra ℚ R] in
/-- The derivative from the left of the operator is the derivative of the function, with a sign. -/
theorem transposeApply_deriv_left {a' : R} (ha : a' * a = 1) : transposeApply B a s₀ n
    ((mapCoeff (derivX (0 : R)) + a' • mulX (-1) : Module.End R (HahnSeries ℤ (HahnSeries ℤ M))) C) Ψ =
      -transposeApply B a s₀ n C (derivX s₀ Ψ) := by
  rw [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    transposeApply_deriv_right B a s₀ n hC, smul_smul, mul_neg, ha, neg_one_smul, ← sub_eq_add_neg, sub_eq_iff_eq_add,
    neg_add_eq_sub, eq_sub_iff_add_eq]
  obtain ⟨S, J, hS, hJ⟩ := exists_cutoff n C
  have hc : Commute (derivX s₀) (-a • derivX s₀ : Module.End R (HahnSeries ℤ L)) := Commute.smul_right rfl (-a)
  rw [transposeApply_eq B a s₀ n (S := S) (fun s hs => by rw [coeff_mapCoeff, hS s hs, map_zero]) hJ,
    transposeApply_eq B a s₀ n hS hJ, transposeApply_eq B a s₀ n hS hJ, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h2 := derivX_laurentProduct B (0 : R) s₀ (C.coeff ((n : ℤ) - j)) Ψ
  rw [zero_add] at h2
  rw [coeff_mapCoeff, ← map_add, ← h2]
  exact (LinearMap.congr_fun (hc.pow_right j).eq _).symm

omit hC in
/-- **Powers of `x` from the right** of the operator are multiplied with the value. -/
theorem transposeApply_mulX_right (m : ℤ) : transposeApply B a s₀ n (symbolHom a (n : R) (derivX 0) (mulX m) C) Ψ =
    mulX (R := R) m (transposeApply B a s₀ n C Ψ) := by
  obtain ⟨S, J, hS, hJ⟩ := exists_cutoff n C
  have hS' : ∀ s < S, (symbolHom a (n : R) (derivX 0) (mulX m) C).coeff s = 0 := fun s hs =>
    coeff_triangularOp_eq_zero _ hS hs
  rw [transposeApply_eq B a s₀ n hS' hJ, transposeApply_eq B a s₀ n hS hJ, map_sum]
  -- both sides as sums over the number of derivatives and the index of the coefficient
  let F : ℕ → ℕ → HahnSeries ℤ L := fun j k => ((j + k).choose k * a ^ k * descPoch (m : R) k : R) •
    ((-a • derivX s₀ : Module.End R (HahnSeries ℤ L)) ^ j)
      (mulX (R := R) (m - k) (laurentProduct B (C.coeff ((n : ℤ) - (j + k : ℕ))) Ψ))
  have e1 : ∀ j ∈ range J, ((-a • derivX s₀ : Module.End R (HahnSeries ℤ L)) ^ j) (laurentProduct B
      ((symbolHom a (n : R) (derivX 0) (mulX m) C).coeff ((n : ℤ) - j)) Ψ) =
        ∑ k ∈ range (J - j), F j k := fun j hj => by
    have hj' := Finset.mem_range.mp hj
    rw [symbolHom_apply, coeff_triangularOp _ hS (k := J - j) (by omega), map_sum, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [symbolCoeff, adIter_derivX_mulX, smul_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply, map_smul,
      laurentProduct_mulX_left, show (n : ℤ) - j - k = n - (j + k : ℕ) by push_cast; ring,
      show (n : R) - (((n : ℤ) - j : ℤ) : R) + k = ((j + k : ℕ) : R) by push_cast; ring, genChoose_natCast]
    simp only [F]
    congr 1
    ring
  have e2 : ∀ i ∈ range J, mulX (R := R) m (((-a • derivX s₀ : Module.End R (HahnSeries ℤ L)) ^ i)
      (laurentProduct B (C.coeff ((n : ℤ) - i)) Ψ)) = ∑ j ∈ range (i + 1), F j (i - j) := fun i _ => by
    have h1 := LinearMap.congr_fun (mul_pow_eq_sum_adIter (-a • derivX s₀ : Module.End R (HahnSeries ℤ L)) (mulX m) i)
      (laurentProduct B (C.coeff ((n : ℤ) - i)) Ψ)
    rw [mul_apply_eq_comp, LinearMap.sum_apply] at h1
    rw [h1, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h2 : ((-1) ^ (i - j) : Module.End R (HahnSeries ℤ L)) = ((-1) ^ (i - j) : R) • 1 := by
      rw [← neg_one_smul R (1 : Module.End R (HahnSeries ℤ L)), smul_pow, one_pow]
    rw [show i + 1 - 1 - j = i - j by omega, adIter_smul_derivX_mulX, ← Nat.cast_smul_eq_nsmul R,
      show i - (i - j) = j by omega, h2, smul_mul_assoc, one_mul, mul_smul_comm, smul_smul, smul_smul,
      LinearMap.smul_apply, mul_apply_eq_comp]
    simp only [F]
    rw [show j + (i - j) = i by omega, show (-a) ^ (i - j) = (-1) ^ (i - j) * a ^ (i - j) by rw [neg_pow]]
    congr 1
    have h3 : ((-1 : R) ^ (i - j)) * (-1) ^ (i - j) = 1 := by rw [← mul_pow]; norm_num
    linear_combination ((i.choose (i - j) : R) * a ^ (i - j) * descPoch (m : R) (i - j)) * h3
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2]
  exact (Finset.sum_range_diag_flip J F).symm

omit hC [Algebra ℚ R] in
/-- A power series of operators on the coefficients of the symbol, as a sum over its terms. -/
theorem transposeApply_seriesOp_left (C : HahnSeries ℤ (HahnSeries ℤ M)) (b : ℕ → Module.End R M) (i : ℤ) :
    ∀ᶠ k : ℕ in Filter.atTop, (transposeApply B a s₀ n (mapCoeff (seriesOp b) C) Ψ).coeff i = ∑ m ∈ range k,
      (transposeApply B a s₀ n (mapCoeff (mulX (R := R) m) (mapCoeff (mapCoeff (b m)) C)) Ψ).coeff i := by
  refine eventually_eq_sum_seriesOp (coeffHom R L i ∘ₗ (transposeApply B a s₀ n).flip Ψ) n (fun S => ?_) C b
  obtain ⟨K, hK⟩ := exists_coeff_eq_zero Ψ
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, (n : ℤ) < S + J := ⟨((n : ℤ) - S + 1).toNat, by omega⟩
  refine ⟨i - K + J + 1, fun C hS hC => ?_⟩
  change (transposeApply B a s₀ n C Ψ).coeff i = 0
  rw [transposeApply_eq B a s₀ n hS hJ, HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  refine coeff_pow_derivX_eq_zero (-a) s₀ _ (K := i - K + J + 1 + K) (fun l hl => ?_) j (by omega)
  rw [coeff_laurentProduct B (hC _ (by omega)) hK (k := 0) (by push_cast; omega), Finset.sum_range_zero]

end Apply

end W1Infinity.FormalCalculus
