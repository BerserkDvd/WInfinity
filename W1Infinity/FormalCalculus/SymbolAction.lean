module

public import W1Infinity.FormalCalculus.LaurentProducts
public import W1Infinity.FormalCalculus.Symbols

import W1Infinity.Foundation.FiniteSums
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Differential operators acting on functions with values in a module

Let `O = ∑ c_{i,s} xⁱ (a∂)^(n-s)` be a differential operator of finite order `n ∈ ℕ`, whose coefficients are functions
with values in a module `M`, and let `x^{s₀}Ψ(x)` be a function with values in a module `N`. For a bilinear map `B`
from `M × N` to a module `L` the value of `O` on the function is `∑ⱼ B(c_{n-j}(x), (a∂)ʲ x^{s₀}Ψ(x))`, a function with
values in `L` (`symbolApply`). The operator is given by its symbol, a Laurent series in `(a∂)⁻¹`. The terms with a
negative power of `∂` are left out, so the formulas below hold for symbols without coefficients beyond the order `n`.

* `symbolApply_mulX_left`, `symbolApply_deriv_left`: `x` and `∂`, multiplied with the operator from the left, act on the
  value.
* `symbolApply_mulX_right`, `symbolApply_deriv_right`: `x` and `∂`, multiplied with the operator from the right, act on
  the function.
* `mapCoeff_symbolApply`: linear maps on the coefficients.
* `symbolApply_seriesOp_left`, `symbolApply_seriesOp_right`: a power series of operators on the coefficients of the
  operator or of the function, as a finite sum over its terms.

*Proof.* `x^m` from the right is `∑ₖ C(n-s, k) aᵏ m(m-1)⋯(m-k+1) x^{m-k} (a∂)^(n-s-k)` in every term (`symbolHom`),
and this is the commutator formula `eˡx = ∑ₖ C(l, k) (ad e)ᵏ(x) eˡ⁻ᵏ` for `e = a∂` (`pow_mul_eq_sum_adIter`). -/

@[expose] public section

noncomputable section

namespace W1Infinity.FormalCalculus

open Yangian
open W1Infinity.VOA
open W1Infinity.Algebra hiding invFact
open Finset (range)

attribute [local instance 100] LieRing.ofAssociativeRing

/-- `eˡ x = ∑ₖ C(l, k) (ad e)ᵏ(x) eˡ⁻ᵏ`. -/
theorem pow_mul_eq_sum_adIter {A : Type*} [Ring A] (e x : A) (l : ℕ) :
    e ^ l * x = ∑ k ∈ range (l + 1), l.choose k • (adIter e k x * e ^ (l - k)) := by
  induction l with
  | zero => simp [adIter]
  | succ l ih =>
    rw [Finset.sum_choose_succ_nsmul (fun i j => adIter e i x * e ^ j), pow_succ', mul_assoc, ih, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [mul_smul_comm, ← smul_add, Nat.succ_sub hk', pow_succ', adIter, Ring.lie_def]
    congr 1
    simp only [mul_assoc, sub_mul]
    abel

/-- A power of the derivative shifts the coefficients and multiplies them by numbers. -/
theorem exists_coeff_pow_derivX (R N : Type*) [CommRing R] [AddCommGroup N] [Module R N] (a s₀ : R) (j : ℕ) (i : ℤ) :
    ∃ r : R, ∀ Ψ : HahnSeries ℤ N,
      (((a • derivX s₀ : Module.End R (HahnSeries ℤ N)) ^ j) Ψ).coeff i = r • Ψ.coeff (i + j) := by
  induction j generalizing i with
  | zero => exact ⟨1, fun Ψ => by rw [one_smul, Nat.cast_zero, add_zero]; rfl⟩
  | succ j ih =>
    obtain ⟨r, hr⟩ := ih (i + 1)
    refine ⟨a * ((i : R) + 1 + s₀) * r, fun Ψ => ?_⟩
    rw [pow_succ', mul_apply_eq_comp, LinearMap.smul_apply, HahnSeries.coeff_smul, coeff_derivX, hr, smul_smul,
      smul_smul, show i + 1 + (j : ℤ) = i + (j + 1 : ℕ) by push_cast; ring]

/-- Linear maps on the coefficients commute with the powers of the derivative. -/
theorem mapCoeff_pow_derivX {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (a s₀ : R) (j : ℕ) (Ψ : HahnSeries ℤ M) :
    mapCoeff f (((a • derivX s₀ : Module.End R (HahnSeries ℤ M)) ^ j) Ψ) =
      ((a • derivX s₀ : Module.End R (HahnSeries ℤ N)) ^ j) (mapCoeff f Ψ) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.smul_apply, LinearMap.smul_apply,
      map_smul, mapCoeff_derivX, ih]

/-- `(ad a∂)ᵏ(xᵐ) = aᵏ m(m-1)⋯(m-k+1) xᵐ⁻ᵏ`. -/
theorem adIter_smul_derivX_mulX {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N] (a s₀ : R) (m : ℤ) (k : ℕ) :
    adIter (a • derivX s₀ : Module.End R (HahnSeries ℤ N)) k (mulX m) =
      (a ^ k * descPoch (m : R) k) • mulX (m - k) := by
  induction k with
  | zero => rw [adIter, pow_zero, descPoch_zero, one_mul, one_smul, Nat.cast_zero, sub_zero]
  | succ k ih =>
    rw [adIter, ih, laurent_lie_smul, laurent_smul_lie, Ring.lie_def, derivX_mul_mulX, add_sub_cancel_left,
      descPoch_succ, Nat.cast_succ, sub_sub, pow_succ]
    push_cast
    module

/-- A power series of operators on the coefficients of a symbol, as a sum over its terms, for every linear map `P` that
depends only on finitely many coefficients. -/
theorem eventually_eq_sum_seriesOp {R M L : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup L]
    [Module R L] (P : HahnSeries ℤ (HahnSeries ℤ M) →ₗ[R] L) (n : ℤ) (hP : ∀ S : ℤ, ∃ K : ℤ, ∀ C,
      (∀ s < S, C.coeff s = 0) → (∀ s ≤ n, ∀ l < K, (C.coeff s).coeff l = 0) → P C = 0)
    (C : HahnSeries ℤ (HahnSeries ℤ M)) (b : ℕ → Module.End R M) : ∀ᶠ k : ℕ in Filter.atTop,
      P (mapCoeff (seriesOp b) C) = ∑ m ∈ range k, P (mapCoeff (mulX (R := R) m) (mapCoeff (mapCoeff (b m)) C)) := by
  obtain ⟨S, hS⟩ := exists_coeff_eq_zero C
  obtain ⟨T, hT⟩ := hP S
  choose K hK using fun s => exists_coeff_eq_zero (C.coeff s)
  obtain ⟨T', hT'⟩ := ((Finset.Icc S n).image fun s => -K s).exists_le
  filter_upwards [Filter.eventually_ge_atTop (T + T').toNat] with k hk
  have e : ∀ s : ℤ, ((∑ m ∈ range k, mapCoeff (mulX (R := R) m) (mapCoeff (mapCoeff (b m)) C) :
      HahnSeries ℤ (HahnSeries ℤ M))).coeff s =
        ∑ m ∈ range k, mulX (R := R) m (mapCoeff (b m) (C.coeff s)) := fun s => by
    rw [HahnSeries.coeff_sum]
    rfl
  rw [← map_sum, ← sub_eq_zero, ← map_sub]
  refine hT _ (fun s hs => ?_) fun s hs l hl => ?_
  · rw [HahnSeries.coeff_sub, e, coeff_mapCoeff, hS s hs]
    simp
  · rw [HahnSeries.coeff_sub, e, coeff_mapCoeff, HahnSeries.coeff_sub, HahnSeries.coeff_sum, sub_eq_zero]
    rcases lt_or_ge s S with hs' | hs'
    · rw [hS s hs']
      simp
    have h1 : -K s ≤ T' := hT' _ (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hs', hs⟩))
    rw [coeff_seriesOp b (hK s) (k := k) (by omega)]
    exact Finset.sum_congr rfl fun m _ => by rw [coeff_mulX, coeff_mapCoeff]

section Apply

variable {R : Type*} [CommRing R] [Algebra ℚ R] {M N L : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [AddCommGroup L] [Module R L] (B : M →ₗ[R] N →ₗ[R] L) (a s₀ : R) (n : ℕ)

/-- The value of a symbol `∑ c_{i,s} xⁱ (a∂)^(n-s)` on a function `x^{s₀}Ψ`, for a bilinear map `B` between the
coefficients: `∑ⱼ B(c_{n-j}(x), (a∂)ʲ Ψ(x))`. The terms with a negative power of `∂` are left out. -/
def symbolValue (C : HahnSeries ℤ (HahnSeries ℤ M)) (Ψ : HahnSeries ℤ N) : HahnSeries ℤ L :=
  ∑ᶠ j : ℕ, laurentProduct B (C.coeff ((n : ℤ) - j)) (((a • derivX s₀ : Module.End R (HahnSeries ℤ N)) ^ j) Ψ)

omit [Algebra ℚ R] in
/-- The sum in `symbolValue` can be cut off. -/
theorem symbolValue_eq {C : HahnSeries ℤ (HahnSeries ℤ M)} {S : ℤ} (hS : ∀ s < S, C.coeff s = 0) {J : ℕ}
    (hJ : (n : ℤ) < S + J) (Ψ : HahnSeries ℤ N) : symbolValue B a s₀ n C Ψ =
      ∑ j ∈ range J, laurentProduct B (C.coeff ((n : ℤ) - j))
        (((a • derivX s₀ : Module.End R (HahnSeries ℤ N)) ^ j) Ψ) :=
  finsum_eq_sum_range J fun j hj => by rw [hS _ (by omega), map_zero, LinearMap.zero_apply]

omit [Algebra ℚ R] in
/-- A common cutoff. -/
theorem exists_cutoff (C : HahnSeries ℤ (HahnSeries ℤ M)) :
    ∃ (S : ℤ) (J : ℕ), (∀ s < S, C.coeff s = 0) ∧ (n : ℤ) < S + J := by
  obtain ⟨S, hS⟩ := exists_coeff_eq_zero C
  exact ⟨S, ((n : ℤ) - S + 1).toNat, hS, by omega⟩

/-- `symbolValue` as a bilinear map. -/
def symbolApply : HahnSeries ℤ (HahnSeries ℤ M) →ₗ[R] HahnSeries ℤ N →ₗ[R] HahnSeries ℤ L :=
  LinearMap.mk₂ R (symbolValue B a s₀ n)
    (fun C D Ψ => by
      obtain ⟨S, J, hS, hJ⟩ := exists_cutoff n C
      obtain ⟨S', J', hS', hJ'⟩ := exists_cutoff n D
      have h1 : (n : ℤ) < min S S' + (max J J' : ℕ) := by omega
      rw [symbolValue_eq B a s₀ n (S := min S S') (fun s hs => by
          rw [HahnSeries.coeff_add, hS s (by omega), hS' s (by omega), add_zero]) h1,
        symbolValue_eq B a s₀ n (S := min S S') (fun s hs => hS s (by omega)) h1,
        symbolValue_eq B a s₀ n (S := min S S') (fun s hs => hS' s (by omega)) h1, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [HahnSeries.coeff_add, map_add, LinearMap.add_apply])
    (fun c C Ψ => by
      obtain ⟨S, J, hS, hJ⟩ := exists_cutoff n C
      rw [symbolValue_eq B a s₀ n (S := S) (fun s hs => by rw [HahnSeries.coeff_smul, hS s hs, smul_zero]) hJ,
        symbolValue_eq B a s₀ n hS hJ, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [HahnSeries.coeff_smul, map_smul, LinearMap.smul_apply])
    (fun C Ψ Φ => by
      obtain ⟨S, J, hS, hJ⟩ := exists_cutoff n C
      rw [symbolValue_eq B a s₀ n hS hJ, symbolValue_eq B a s₀ n hS hJ, symbolValue_eq B a s₀ n hS hJ,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [map_add, map_add])
    (fun c C Ψ => by
      obtain ⟨S, J, hS, hJ⟩ := exists_cutoff n C
      rw [symbolValue_eq B a s₀ n hS hJ, symbolValue_eq B a s₀ n hS hJ, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul, map_smul])

omit [Algebra ℚ R] in
/-- The value of a symbol as a finite sum. -/
theorem symbolApply_eq {C : HahnSeries ℤ (HahnSeries ℤ M)} {S : ℤ} (hS : ∀ s < S, C.coeff s = 0) {J : ℕ}
    (hJ : (n : ℤ) < S + J) (Ψ : HahnSeries ℤ N) : symbolApply B a s₀ n C Ψ =
      ∑ j ∈ range J, laurentProduct B (C.coeff ((n : ℤ) - j))
        (((a • derivX s₀ : Module.End R (HahnSeries ℤ N)) ^ j) Ψ) :=
  symbolValue_eq B a s₀ n hS hJ Ψ

omit [Algebra ℚ R] in
/-- Powers of `x` from the left. -/
theorem symbolApply_mulX_left (m : ℤ) (C : HahnSeries ℤ (HahnSeries ℤ M)) (Ψ : HahnSeries ℤ N) :
    symbolApply B a s₀ n (mapCoeff (mulX (R := R) m) C) Ψ = mulX (R := R) m (symbolApply B a s₀ n C Ψ) := by
  obtain ⟨S, J, hS, hJ⟩ := exists_cutoff n C
  rw [symbolApply_eq B a s₀ n (S := S) (fun s hs => by rw [coeff_mapCoeff, hS s hs, map_zero]) hJ,
    symbolApply_eq B a s₀ n hS hJ, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [coeff_mapCoeff, laurentProduct_mulX_left]

variable {B} in
omit [Algebra ℚ R] in
/-- Linear maps on the coefficients of the value of a symbol. -/
theorem mapCoeff_symbolApply {M' N' L' : Type*} [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']
    [AddCommGroup L'] [Module R L'] {B' : M' →ₗ[R] N' →ₗ[R] L'} {f : M →ₗ[R] M'} {g : N →ₗ[R] N'} {h : L →ₗ[R] L'}
    (hB : ∀ x y, h (B x y) = B' (f x) (g y)) (C : HahnSeries ℤ (HahnSeries ℤ M)) (Ψ : HahnSeries ℤ N) :
    mapCoeff h (symbolApply B a s₀ n C Ψ) = symbolApply B' a s₀ n (mapCoeff (mapCoeff f) C) (mapCoeff g Ψ) := by
  obtain ⟨S, J, hS, hJ⟩ := exists_cutoff n C
  rw [symbolApply_eq B a s₀ n hS hJ,
    symbolApply_eq B' a s₀ n (S := S) (fun s hs => by rw [coeff_mapCoeff, hS s hs, map_zero]) hJ, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [mapCoeff_laurentProduct hB, coeff_mapCoeff, mapCoeff_pow_derivX]

variable {C : HahnSeries ℤ (HahnSeries ℤ M)} (hC : ∀ s : ℤ, (n : ℤ) < s → C.coeff s = 0) (Ψ : HahnSeries ℤ N)
include hC

omit [Algebra ℚ R] in
/-- The derivative from the left. -/
theorem symbolApply_deriv_left {a' : R} (ha : a' * a = 1) :
    symbolApply B a s₀ n
      ((mapCoeff (derivX (0 : R)) + a' • mulX (-1) : Module.End R (HahnSeries ℤ (HahnSeries ℤ M))) C) Ψ =
      derivX s₀ (symbolApply B a s₀ n C Ψ) := by
  obtain ⟨S, J, hS, hJ⟩ := exists_cutoff n C
  have e : ∀ s : ℤ,
      ((mapCoeff (derivX (0 : R)) + a' • mulX (-1) : Module.End R (HahnSeries ℤ (HahnSeries ℤ M))) C).coeff s =
      derivX (0 : R) (C.coeff s) + a' • C.coeff (s + 1) := fun s => by
    rw [LinearMap.add_apply, LinearMap.smul_apply, HahnSeries.coeff_add, HahnSeries.coeff_smul, coeff_mapCoeff,
      coeff_mulX, show s - -1 = s + 1 by ring]
  rw [symbolApply_eq B a s₀ n (S := S - 1) (fun s hs => by
      rw [e, hS s (by omega), hS (s + 1) (by omega), map_zero, smul_zero, add_zero]) (J := J + 1) (by push_cast; omega),
    symbolApply_eq B a s₀ n hS hJ, map_sum]
  simp only [e]
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply]
  rw [Finset.sum_add_distrib, Finset.sum_range_succ, Finset.sum_range_succ', hS _ (show (n : ℤ) - J < S by omega),
    hC _ (show (n : ℤ) < n - ((0 : ℕ) : ℤ) + 1 by simp)]
  simp only [map_zero, LinearMap.zero_apply, smul_zero, add_zero]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h2 := derivX_laurentProduct B (0 : R) s₀ (C.coeff ((n : ℤ) - j))
    (((a • derivX s₀ : Module.End R (HahnSeries ℤ N)) ^ j) Ψ)
  rw [zero_add] at h2
  rw [h2, show (n : ℤ) - ((j + 1 : ℕ) : ℤ) + 1 = n - j by push_cast; ring, pow_succ', mul_apply_eq_comp,
    LinearMap.smul_apply, map_smul, smul_smul, ha, one_smul]

omit [Algebra ℚ R] in
/-- The derivative from the right. -/
theorem symbolApply_deriv_right :
    symbolApply B a s₀ n (mulX (R := R) (-1) C) Ψ = a • symbolApply B a s₀ n C (derivX s₀ Ψ) := by
  obtain ⟨S, J, hS, hJ⟩ := exists_cutoff n C
  rw [symbolApply_eq B a s₀ n (S := S - 1) (fun s hs => by rw [coeff_mulX, hS _ (by omega)]) (J := J + 1)
      (by push_cast; omega), symbolApply_eq B a s₀ n hS hJ, Finset.sum_range_succ', coeff_mulX,
    hC _ (show (n : ℤ) < n - ((0 : ℕ) : ℤ) - -1 by simp), map_zero, LinearMap.zero_apply, add_zero, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_mulX, show (n : ℤ) - ((j + 1 : ℕ) : ℤ) - -1 = n - j by push_cast; ring, pow_succ, mul_apply_eq_comp,
    LinearMap.smul_apply, map_smul, map_smul]

omit hC in
/-- **Powers of `x` from the right** act on the function. -/
theorem symbolApply_mulX_right (m : ℤ) :
    symbolApply B a s₀ n (symbolHom a (n : R) (derivX 0) (mulX m) C) Ψ =
      symbolApply B a s₀ n C (mulX (R := R) m Ψ) := by
  obtain ⟨S, J, hS, hJ⟩ := exists_cutoff n C
  have hS' : ∀ s < S, (symbolHom a (n : R) (derivX 0) (mulX m) C).coeff s = 0 := fun s hs =>
    coeff_triangularOp_eq_zero _ hS hs
  rw [symbolApply_eq B a s₀ n hS' hJ, symbolApply_eq B a s₀ n hS hJ]
  -- both sides as sums over the number of derivatives and the index of the coefficient
  let F : ℕ → ℕ → HahnSeries ℤ L := fun j k => ((j + k).choose k * a ^ k * descPoch (m : R) k : R) •
    mulX (R := R) (m - k) (laurentProduct B (C.coeff ((n : ℤ) - (j + k : ℕ)))
      (((a • derivX s₀ : Module.End R (HahnSeries ℤ N)) ^ j) Ψ))
  have e1 : ∀ j ∈ range J, laurentProduct B ((symbolHom a (n : R) (derivX 0) (mulX m) C).coeff ((n : ℤ) - j))
      (((a • derivX s₀ : Module.End R (HahnSeries ℤ N)) ^ j) Ψ) = ∑ k ∈ range (J - j), F j k := fun j hj => by
    have hj' := Finset.mem_range.mp hj
    rw [symbolHom_apply, coeff_triangularOp _ hS (k := J - j) (by omega), map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [symbolCoeff, adIter_derivX_mulX, smul_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply,
      laurentProduct_mulX_left, show (n : ℤ) - j - k = n - (j + k : ℕ) by push_cast; ring,
      show (n : R) - (((n : ℤ) - j : ℤ) : R) + k = ((j + k : ℕ) : R) by push_cast; ring, genChoose_natCast]
    simp only [F]
    congr 1
    ring
  have e2 : ∀ i ∈ range J, laurentProduct B (C.coeff ((n : ℤ) - i))
      (((a • derivX s₀ : Module.End R (HahnSeries ℤ N)) ^ i) (mulX (R := R) m Ψ)) =
        ∑ j ∈ range (i + 1), F j (i - j) := fun i _ => by
    have h1 := LinearMap.congr_fun (pow_mul_eq_sum_adIter (a • derivX s₀ : Module.End R (HahnSeries ℤ N)) (mulX m) i) Ψ
    rw [mul_apply_eq_comp, LinearMap.sum_apply] at h1
    rw [h1, map_sum, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [show i + 1 - 1 - j = i - j by omega, adIter_smul_derivX_mulX, ← Nat.cast_smul_eq_nsmul R,
      LinearMap.smul_apply, mul_apply_eq_comp, LinearMap.smul_apply, map_smul, map_smul, laurentProduct_mulX_right,
      smul_smul, show i - (i - j) = j by omega]
    simp only [F]
    rw [show j + (i - j) = i by omega]
    congr 1
    ring
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2]
  exact (Finset.sum_range_diag_flip J F).symm

omit hC [Algebra ℚ R] in
/-- The powers of the derivative lower the index. -/
theorem coeff_pow_derivX_eq_zero {K : ℤ} (hK : ∀ i < K, Ψ.coeff i = 0) (j : ℕ) {i : ℤ} (hi : i < K - j) :
    (((a • derivX s₀ : Module.End R (HahnSeries ℤ N)) ^ j) Ψ).coeff i = 0 := by
  obtain ⟨r, hr⟩ := exists_coeff_pow_derivX R N a s₀ j i
  rw [hr, hK _ (by omega), smul_zero]

omit hC [Algebra ℚ R] in
/-- A coefficient of the value depends only on finitely many coefficients of the function. -/
theorem exists_symbolApply_eq_zero_right (C : HahnSeries ℤ (HahnSeries ℤ M)) (i : ℤ) :
    ∃ K : ℤ, ∀ Φ : HahnSeries ℤ N, (∀ l < K, Φ.coeff l = 0) → (symbolApply B a s₀ n C Φ).coeff i = 0 := by
  obtain ⟨S, J, hS, hJ⟩ := exists_cutoff n C
  have key : ∀ j ∈ range J, ∃ K : ℤ, ∀ Φ : HahnSeries ℤ N, (∀ l < K, Φ.coeff l = 0) → (laurentProduct B
      (C.coeff ((n : ℤ) - j)) (((a • derivX s₀ : Module.End R (HahnSeries ℤ N)) ^ j) Φ)).coeff i = 0 :=
    fun j _ => by
      obtain ⟨T, hT⟩ := exists_coeff_eq_zero (C.coeff ((n : ℤ) - j))
      refine ⟨i - T + j + 1, fun Φ hΦ => ?_⟩
      rw [coeff_laurentProduct B hT (fun l hl => coeff_pow_derivX_eq_zero a s₀ Φ hΦ j hl) (k := 0)
        (by push_cast; omega), Finset.sum_range_zero]
  choose! K hK using key
  obtain ⟨T, hT⟩ := ((range J).image K).exists_le
  refine ⟨T, fun Φ hΦ => ?_⟩
  rw [symbolApply_eq B a s₀ n hS hJ, HahnSeries.coeff_sum]
  exact Finset.sum_eq_zero fun j hj => hK j hj Φ fun l hl =>
    hΦ l (lt_of_lt_of_le hl (hT _ (Finset.mem_image_of_mem K hj)))

omit hC [Algebra ℚ R] in
/-- A coefficient of the value depends only on finitely many coefficients of each function in the symbol. -/
theorem exists_symbolApply_eq_zero_left (S i : ℤ) : ∃ K : ℤ, ∀ C : HahnSeries ℤ (HahnSeries ℤ M),
    (∀ s < S, C.coeff s = 0) → (∀ s ≤ (n : ℤ), ∀ l < K, (C.coeff s).coeff l = 0) →
      (symbolApply B a s₀ n C Ψ).coeff i = 0 := by
  obtain ⟨K, hK⟩ := exists_coeff_eq_zero Ψ
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, (n : ℤ) < S + J := ⟨((n : ℤ) - S + 1).toNat, by omega⟩
  refine ⟨i - K + J + 1, fun C hS hC => ?_⟩
  rw [symbolApply_eq B a s₀ n hS hJ, HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  rw [coeff_laurentProduct B (hC _ (by omega)) (fun l hl => coeff_pow_derivX_eq_zero a s₀ Ψ hK j hl) (k := 0)
    (by push_cast; omega), Finset.sum_range_zero]

omit hC [Algebra ℚ R] in
/-- A power series of operators on the coefficients of the function, as a sum over its terms. -/
theorem symbolApply_seriesOp_right (C : HahnSeries ℤ (HahnSeries ℤ M)) (b : ℕ → Module.End R N) (i : ℤ) :
    ∀ᶠ k : ℕ in Filter.atTop, (symbolApply B a s₀ n C (seriesOp b Ψ)).coeff i =
      ∑ m ∈ range k, (symbolApply B a s₀ n C (mulX (R := R) m (mapCoeff (b m) Ψ))).coeff i := by
  obtain ⟨T, hT⟩ := exists_symbolApply_eq_zero_right B a s₀ n C i
  obtain ⟨K, hK⟩ := exists_coeff_eq_zero Ψ
  filter_upwards [Filter.eventually_ge_atTop (T - K).toNat] with k hk
  rw [← HahnSeries.coeff_sum, ← map_sum, ← sub_eq_zero, ← HahnSeries.coeff_sub, ← map_sub]
  refine hT _ fun l hl => ?_
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum, coeff_seriesOp b hK (k := k) (by omega), sub_eq_zero]
  exact Finset.sum_congr rfl fun m _ => by rw [coeff_mulX, coeff_mapCoeff]

omit hC [Algebra ℚ R] in
/-- A power series of operators on the coefficients of the symbol, as a sum over its terms. -/
theorem symbolApply_seriesOp_left (C : HahnSeries ℤ (HahnSeries ℤ M)) (b : ℕ → Module.End R M) (i : ℤ) :
    ∀ᶠ k : ℕ in Filter.atTop, (symbolApply B a s₀ n (mapCoeff (seriesOp b) C) Ψ).coeff i =
      ∑ m ∈ range k, (symbolApply B a s₀ n (mapCoeff (mulX (R := R) m) (mapCoeff (mapCoeff (b m)) C)) Ψ).coeff i := by
  exact eventually_eq_sum_seriesOp (coeffHom R L i ∘ₗ (symbolApply B a s₀ n).flip Ψ) n
    (fun S => exists_symbolApply_eq_zero_left B a s₀ n Ψ S i) C b

end Apply

end W1Infinity.FormalCalculus
