module

public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The substitution `x ↦ x/(1 - ax)` in power series with noncommuting coefficients

Let `f(x) = ∑ₙ fₙ xⁿ` be a power series whose coefficients lie in an algebra `A` over a commutative ring `R`, and let
`a ∈ R`. This file defines

* `f'(x) = f(x/(1 - ax))` (`shiftSubst`), a ring homomorphism, and
* `δf = (f' - f)/a` (`shiftDeriv`), defined without division by `a`, so that it makes sense for all `a`. For `a = 0` it
  is `x²` times the derivative of `f`.

They satisfy the product rule `δ(fg) = δ(f)g' + fδ(g)` (`shiftDeriv_mul`), and `Q δ(L) Q' = -δ(Q)` for an inverse `Q` of
`L` (`shiftDeriv_inverse`). The maps `f ↦ f'` and `δ` are special cases of `twist s f = ∑ₙ fₙ sₙ(x)`, for a sequence of
series `sₙ = O(xⁿ)`.

In terms of `u = 1/x` the substitution is `u ↦ u - a`.

The file also contains the series `1 + c ∑ₙ pₙ xⁿ⁺¹` of a sequence `p` (`psiSeries`), and the series `∑ₛ fₛ(x) Aₛ` for
elements `Aₛ` of an algebra and series `fₛ(x) = O(xˢ)` (`fieldSeries`).
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.GeneratingFunctions

open Finset (range)
open PowerSeries (C X coeff)

/-! ### The geometric series -/

section Geometric

variable {R : Type*} [CommRing R]

/-- The geometric series `∑ cⁿ xⁿ`, the inverse of `1 - cx`. -/
def invOneSub (c : R) : PowerSeries R := PowerSeries.mk fun n => c ^ n

/-- `(1 - cx) ∑ₙ cⁿ xⁿ = 1`. -/
theorem one_sub_mul_invOneSub (c : R) : (1 - C c * X) * invOneSub c = 1 := by
  ext n
  rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul]
  cases n with
  | zero => simp [invOneSub]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, invOneSub, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_one,
      ite_eq_right (Nat.succ_ne_zero n), pow_succ', sub_self]

/-- The factor `1 - cx` may be cancelled. -/
theorem one_sub_mul_cancel {c : R} {f g : PowerSeries R} (h : (1 - C c * X) * f = (1 - C c * X) * g) : f = g := by
  have e := one_sub_mul_invOneSub c
  linear_combination (-f + g) * e + invOneSub c * h

end Geometric

/-! ### The generating function `ψ(u)` -/

/-- The function `ψ(u) = 1 + c ∑_n p_n u^{-n-1}` of a sequence `p`, as a power series in `y = u⁻¹`. -/
def psiSeries {R : Type*} [CommRing R] (c : R) (p : ℕ → R) : PowerSeries R := 1 + C c * (X * PowerSeries.mk p)

/-! ### Series `∑ₙ fₙ sₙ(x)` -/

section Twist

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- The series `∑ₙ fₙ sₙ(x)` for a sequence of series `sₙ(x)` with `sₙ = O(xⁿ)`. -/
def twist (A : Type*) [Ring A] [Algebra R A] (s : ℕ → PowerSeries R) : PowerSeries A →ₗ[R] PowerSeries A where
  toFun f := PowerSeries.mk fun k => ∑ n ∈ range (k + 1), coeff k (s n) • coeff n f
  map_add' f g := by ext k; simp [smul_add, Finset.sum_add_distrib]
  map_smul' c f := by ext k; simp [Finset.smul_sum, smul_comm c]

/-- The coefficients of a twisted series. -/
theorem coeff_twist (s : ℕ → PowerSeries R) (f : PowerSeries A) (k : ℕ) :
    coeff k (twist A s f) = ∑ n ∈ range (k + 1), coeff k (s n) • coeff n f := by
  simp [twist]

/-- `sₙ = O(xⁿ)`. -/
def OrderGe (s : ℕ → PowerSeries R) : Prop := ∀ n k, k < n → coeff k (s n) = 0

/-- The sum for a coefficient may be extended. -/
theorem coeff_twist_of_le {s : ℕ → PowerSeries R} (hs : OrderGe s) (f : PowerSeries A) {k N : ℕ} (h : k < N) :
    coeff k (twist A s f) = ∑ n ∈ range N, coeff k (s n) • coeff n f := by
  rw [coeff_twist]
  refine Finset.sum_subset (Finset.range_subset_range.mpr h) fun n _ hn => ?_
  rw [hs n k (by simpa using hn), zero_smul]

/-- The coefficients of a product of two twisted series. -/
theorem coeff_twist_mul_twist {s r : ℕ → PowerSeries R} (hs : OrderGe s) (hr : OrderGe r) (f g : PowerSeries A)
    (k : ℕ) : coeff k (twist A s f * twist A r g) =
      ∑ m ∈ range (k + 1), ∑ n ∈ range (k + 1), coeff k (s m * r n) • (coeff m f * coeff n g) := by
  simp only [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_smul]
  have e : ∀ p ∈ range (k + 1), coeff p (twist A s f) * coeff (k - p) (twist A r g) =
      ∑ m ∈ range (k + 1), ∑ n ∈ range (k + 1), (coeff p (s m) * coeff (k - p) (r n)) • (coeff m f * coeff n g) :=
    fun p hp => by
      rw [coeff_twist_of_le hs f (Finset.mem_range.mp hp), coeff_twist_of_le hr g (by omega : k - p < k + 1),
        Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => smul_mul_smul_comm _ _ _ _
  rw [Finset.sum_congr rfl e, Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ => Finset.sum_comm

/-- The coefficients of a twisted product. -/
theorem coeff_twist_mul {s : ℕ → PowerSeries R} (hs : OrderGe s) (f g : PowerSeries A) (k : ℕ) :
    coeff k (twist A s (f * g)) =
      ∑ m ∈ range (k + 1), ∑ n ∈ range (k + 1), coeff k (s (m + n)) • (coeff m f * coeff n g) := by
  have e : ∀ p ∈ range (k + 1), coeff k (s p) • coeff p (f * g) =
      ∑ m ∈ range (p + 1), coeff k (s (m + (p - m))) • (coeff m f * coeff (p - m) g) := fun p _ => by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]
  rw [coeff_twist, Finset.sum_congr rfl e,
    Finset.sum_range_diag_flip (k + 1) fun m n => coeff k (s (m + n)) • (coeff m f * coeff n g)]
  refine Finset.sum_congr rfl fun m _ => ?_
  refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun n _ hn => ?_
  rw [hs _ _ (by simp only [Finset.mem_range] at hn; omega), zero_smul]

/-- **The product rule.** -/
theorem twist_mul {s s₁ s₂ r₁ r₂ : ℕ → PowerSeries R} (hs : OrderGe s) (h₁ : OrderGe s₁) (h₂ : OrderGe s₂)
    (h₃ : OrderGe r₁) (h₄ : OrderGe r₂) (h : ∀ m n, s (m + n) = s₁ m * r₁ n + s₂ m * r₂ n) (f g : PowerSeries A) :
    twist A s (f * g) = twist A s₁ f * twist A r₁ g + twist A s₂ f * twist A r₂ g := by
  ext k
  rw [coeff_twist_mul hs, map_add, coeff_twist_mul_twist h₁ h₃, coeff_twist_mul_twist h₂ h₄, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [h, map_add, add_smul]

/-- The powers of `x`. -/
theorem orderGe_X_pow : OrderGe fun n => (X : PowerSeries R) ^ n := fun n k h => by
  rw [PowerSeries.coeff_X_pow, ite_eq_right (by omega)]

/-- The sequence `xⁿ` gives the identity. -/
theorem twist_X_pow (f : PowerSeries A) : twist A (fun n => (X : PowerSeries R) ^ n) f = f := by
  ext k
  rw [coeff_twist, Finset.sum_eq_single_of_mem k (Finset.self_mem_range_succ k) fun n _ hn => by
    rw [PowerSeries.coeff_X_pow, ite_eq_right (Ne.symm hn), zero_smul], PowerSeries.coeff_X_pow, ite_eq_left rfl,
    one_smul]

/-! ### The substitution `x ↦ x/(1 - ax)` and its difference quotient in `a` -/

variable (a : R)

/-- The series `x/(1 - ax)`. -/
def shiftVar : PowerSeries R := X * invOneSub a

/-- `x/(1 - ax) = x + a x · x/(1 - ax)`. -/
theorem shiftVar_eq : shiftVar a = X + C a * (X * shiftVar a) := by
  rw [shiftVar]
  linear_combination X * one_sub_mul_invOneSub a

/-- The series `((x/(1 - ax))ⁿ - xⁿ)/a`, defined without division. -/
def shiftDiff : ℕ → PowerSeries R
  | 0 => 0
  | n + 1 => X * shiftDiff n + shiftVar a ^ n * (X * shiftVar a)

/-- `a` times the quotient is the difference. -/
theorem C_mul_shiftDiff (n : ℕ) : C a * shiftDiff a n = shiftVar a ^ n - X ^ n := by
  induction n with
  | zero => simp [shiftDiff]
  | succ n ih =>
    rw [shiftDiff]
    linear_combination X * ih - shiftVar a ^ n * shiftVar_eq a

/-- The product rule for powers of `x`. -/
theorem shiftDiff_add (m n : ℕ) :
    shiftDiff a (m + n) = shiftDiff a m * shiftVar a ^ n + X ^ m * shiftDiff a n := by
  induction n with
  | zero => simp [shiftDiff]
  | succ n ih =>
    rw [← add_assoc, shiftDiff, ih, shiftDiff]
    linear_combination (-shiftDiff a m * shiftVar a ^ n) * shiftVar_eq a -
      (shiftVar a ^ n * X * shiftVar a) * C_mul_shiftDiff a m

/-- `(x/(1 - ax))ⁿ = O(xⁿ)`. -/
theorem orderGe_shiftVar_pow : OrderGe fun n => shiftVar a ^ n := fun n k h => by
  beta_reduce
  rw [shiftVar, mul_pow, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]

/-- The quotients are `O(xⁿ)`. -/
theorem orderGe_shiftDiff : OrderGe (shiftDiff a) := fun n => by
  induction n with
  | zero => exact fun k h => absurd h (Nat.not_lt_zero k)
  | succ n ih =>
    intro k h
    have e : shiftVar a ^ n * (X * shiftVar a) = X ^ (n + 1) * (invOneSub a ^ n * shiftVar a) := by
      rw [show shiftVar a ^ n = X ^ n * invOneSub a ^ n from mul_pow _ _ n]; ring
    rw [shiftDiff, map_add, e, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega), add_zero]
    cases k with
    | zero => exact PowerSeries.coeff_zero_X_mul _
    | succ k => rw [PowerSeries.coeff_succ_X_mul, ih k (by omega)]

variable (A) in
/-- `f(x) ↦ f(x/(1 - ax))`. -/
abbrev shiftSubst : PowerSeries A →ₗ[R] PowerSeries A := twist A fun n => shiftVar a ^ n

variable (A) in
/-- `f(x) ↦ (f(x/(1 - ax)) - f(x))/a`. -/
abbrev shiftDeriv : PowerSeries A →ₗ[R] PowerSeries A := twist A (shiftDiff a)

/-- The substitution is multiplicative. -/
theorem shiftSubst_mul (f g : PowerSeries A) : shiftSubst A a (f * g) = shiftSubst A a f * shiftSubst A a g := by
  have h := twist_mul (A := A) (orderGe_shiftVar_pow a) (orderGe_shiftVar_pow a) (s₂ := fun _ => 0) (r₂ := fun _ => 0)
    (fun _ _ _ => map_zero _) (orderGe_shiftVar_pow a) (fun _ _ _ => map_zero _)
    (fun m n => by rw [pow_add, mul_zero, add_zero]) f g
  have h0 : twist A (fun _ => (0 : PowerSeries R)) f = 0 := by ext k; simp [coeff_twist]
  rwa [h0, zero_mul, add_zero] at h

/-- **The product rule** `δ(fg) = δ(f)g' + fδ(g)`. -/
theorem shiftDeriv_mul (f g : PowerSeries A) :
    shiftDeriv A a (f * g) = shiftDeriv A a f * shiftSubst A a g + f * shiftDeriv A a g := by
  have h := twist_mul (A := A) (orderGe_shiftDiff a) (orderGe_shiftDiff a) orderGe_X_pow (orderGe_shiftVar_pow a)
    (orderGe_shiftDiff a) (shiftDiff_add a) f g
  rwa [twist_X_pow] at h

/-- The substitution fixes `1`. -/
@[simp] theorem shiftSubst_one : shiftSubst A a 1 = 1 := by
  ext k
  rw [coeff_twist, Finset.sum_range_succ', Finset.sum_eq_zero fun n _ => by
    rw [PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n), smul_zero], pow_zero, zero_add, PowerSeries.coeff_one,
    PowerSeries.coeff_one, ite_eq_left rfl]
  by_cases hk : k = 0 <;> simp [PowerSeries.coeff_one, hk]

/-- `δ1 = 0`. -/
@[simp] theorem shiftDeriv_one : shiftDeriv A a 1 = 0 := by
  ext k
  rw [coeff_twist, Finset.sum_range_succ', Finset.sum_eq_zero fun n _ => by
    rw [PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n), smul_zero], shiftDiff, map_zero, zero_smul, add_zero]
  rfl

/-- The substitution for the inverse of a series. -/
theorem shiftSubst_inverse {L Q : PowerSeries A} (h : Q * L = 1) : shiftSubst A a Q * shiftSubst A a L = 1 := by
  rw [← shiftSubst_mul, h, shiftSubst_one]

/-- The difference quotient for the inverse of a series. -/
theorem shiftDeriv_inverse {L Q : PowerSeries A} (h₁ : L * Q = 1) (h₂ : Q * L = 1) :
    Q * shiftDeriv A a L * shiftSubst A a Q = -shiftDeriv A a Q := by
  have e := shiftDeriv_mul a Q L
  rw [h₂, shiftDeriv_one] at e
  have e1 : Q * shiftDeriv A a L = -(shiftDeriv A a Q * shiftSubst A a L) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact e.symm
  rw [e1, neg_mul, mul_assoc, shiftSubst_inverse a h₁, mul_one]

/-- A twisted series commutes with an element that commutes with the series. -/
theorem commute_twist (s : ℕ → PowerSeries R) {t : A} {f : PowerSeries A} (h : Commute (C t) f) :
    Commute (C t) (twist A s f) := by
  refine PowerSeries.ext fun k => ?_
  have hn : ∀ n, t * coeff n f = coeff n f * t := fun n => by
    simpa only [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C] using congrArg (coeff n) h.eq
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C, coeff_twist, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun n _ => by rw [mul_smul_comm, smul_mul_assoc, hn]

end Twist

/-! ### The substitution for commuting coefficients -/

section Commutative

variable {R : Type*} [CommRing R] (a : R)

/-- `x' = x/(1 - ax)`. -/
theorem shiftSubst_X : shiftSubst R a X = shiftVar a := by
  ext k
  rw [coeff_twist]
  cases k with
  | zero => simp [shiftVar]
  | succ k =>
    rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (by omega)) fun n _ hn => by
      rw [PowerSeries.coeff_X, ite_eq_right hn, smul_zero], pow_one, PowerSeries.coeff_one_X, smul_eq_mul, mul_one]

/-- `δx = x · x/(1 - ax)`. -/
theorem shiftDeriv_X : shiftDeriv R a X = X * shiftVar a := by
  ext k
  rw [coeff_twist]
  cases k with
  | zero => simp
  | succ k =>
    rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (by omega)) fun n _ hn => by
      rw [PowerSeries.coeff_X, ite_eq_right hn, smul_zero], PowerSeries.coeff_one_X, smul_eq_mul, mul_one]
    simp [shiftDiff]

/-- `(1 - cx)' = 1 - cx'`, where `x' = x/(1 - ax)`. -/
theorem shiftSubst_one_sub (c : R) : shiftSubst R a (1 - C c * X) = 1 - C c * shiftVar a := by
  rw [← PowerSeries.smul_eq_C_mul, map_sub, map_smul, shiftSubst_one, shiftSubst_X, PowerSeries.smul_eq_C_mul]

/-- `δ(1 - cx) = -c x x'`, where `x' = x/(1 - ax)`. -/
theorem shiftDeriv_one_sub (c : R) : shiftDeriv R a (1 - C c * X) = -(C c * (X * shiftVar a)) := by
  rw [← PowerSeries.smul_eq_C_mul, map_sub, map_smul, shiftDeriv_one, shiftDeriv_X, PowerSeries.smul_eq_C_mul,
    zero_sub]

end Commutative

/-! ### Series `∑ₛ fₛ(x) Aₛ` for elements `Aₛ` of an algebra -/

section FieldSeries

variable {R B : Type*} [CommRing R] [Ring B] [Algebra R B]

/-- The series `∑ₛ fₛ(x) Aₛ` for elements `Aₛ` of an algebra and series `fₛ(x) = O(xˢ)`. -/
def fieldSeries (A : ℕ → B) (f : ℕ → PowerSeries R) : PowerSeries B :=
  PowerSeries.mk fun k => ∑ s ∈ range (k + 1), coeff k (f s) • A s

/-- The coefficients of the series. -/
theorem coeff_fieldSeries (A : ℕ → B) (f : ℕ → PowerSeries R) (k : ℕ) :
    coeff k (fieldSeries A f) = ∑ s ∈ range (k + 1), coeff k (f s) • A s := PowerSeries.coeff_mk _ _

/-- Differences. -/
theorem fieldSeries_sub (A : ℕ → B) (f g : ℕ → PowerSeries R) :
    fieldSeries A f - fieldSeries A g = fieldSeries A fun s => f s - g s := by
  ext k
  simp only [map_sub, coeff_fieldSeries, sub_smul, Finset.sum_sub_distrib]

/-- Multiplication by `cx` acts on the series `fₛ`. -/
theorem X_mul_fieldSeries (c : R) (A : ℕ → B) {f : ℕ → PowerSeries R} (hf : OrderGe f) :
    (c • X) * fieldSeries A f = fieldSeries A fun s => C c * X * f s := by
  ext k
  rw [smul_mul_assoc, PowerSeries.coeff_smul, coeff_fieldSeries]
  cases k with
  | zero => simp
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_fieldSeries, Finset.sum_range_succ _ (k + 1), mul_assoc,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, hf (k + 1) k (Nat.lt_succ_self k), mul_zero, zero_smul,
      add_zero, Finset.smul_sum]
    exact Finset.sum_congr rfl fun s _ => by
      rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, smul_smul]

/-- A change of the variable acts on the series `fₛ`. -/
theorem twist_fieldSeries (r : ℕ → PowerSeries R) (A : ℕ → B) {f : ℕ → PowerSeries R} (hf : OrderGe f) :
    twist B r (fieldSeries A f) = fieldSeries A fun s => twist R r (f s) := by
  ext k
  rw [coeff_twist, coeff_fieldSeries]
  have e : ∀ n ∈ range (k + 1), coeff k (r n) • coeff n (fieldSeries A f) =
      ∑ s ∈ range (k + 1), (coeff k (r n) * coeff n (f s)) • A s := fun n hn => by
    rw [coeff_fieldSeries, Finset.smul_sum]
    refine (Finset.sum_congr rfl fun s _ => smul_smul _ _ _).trans (Finset.sum_subset
      (Finset.range_subset_range.mpr (by have := Finset.mem_range.mp hn; omega)) fun s _ hs => ?_)
    rw [hf s n (by simpa using hs), mul_zero, zero_smul]
  rw [Finset.sum_congr rfl e, Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => by
    rw [← Finset.sum_smul, coeff_twist]; simp only [smul_eq_mul]

omit [Ring B] [Algebra R B] in
/-- A change of the variable preserves the order in `x`. -/
theorem orderGe_twist {f : ℕ → PowerSeries R} (hf : OrderGe f) (r : ℕ → PowerSeries R) :
    OrderGe fun s => twist R r (f s) := fun s k h => by
  beta_reduce
  rw [coeff_twist]
  exact Finset.sum_eq_zero fun n hn => by
    rw [hf s n (by have := Finset.mem_range.mp hn; omega), smul_zero]

end FieldSeries

end VertexAlgebraTools.GeneratingFunctions
