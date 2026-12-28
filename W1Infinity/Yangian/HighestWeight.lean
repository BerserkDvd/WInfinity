module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import W1Infinity.Yangian.GeneratorModes

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Highest weight vectors

Let `W s n = (u_{s+1})_n` be the modes of the generators, and let `t` be an operator with the commutators
`GeneratorModes`. A highest weight vector `v` with the weights `ω` satisfies `(u_{s+1})_n v = 0` for `n > 0` and
`(u_{s+1})₀ v = ω_s v` (`IsHighestWeight`). Suppose that `t v = τ v`. This file computes the generators `e_j`, `f_j`,
`ψ_n` of the affine Yangian of `gl₁` on `v` and on the vectors of level one, which are the elements of the span of the
`(u_{s+1})₋₁ v`. With `y = 1/u` put

    β_s(y) = y^s / ∏_{0 ≤ i < s} (1 + a i y),              β⁺_s(y) = y^s / ∏_{1 ≤ i ≤ s} (1 + a i y),
    W(y) = 1 + b ∑_{s ≥ 0} ω_s β_{s+1}(y),                 N(y) = ψy + ∑_{s ≥ 0} (s+1-λ) ω_s β_{s+2}(y)

(`weightDen a 0 s`, `weightDen a 1 s`, `weightSeries a b ω`, `psiNumerator a ψ lam ω`), where `λ = -bψ`. The main
theorems are

* `highest_eMode`: `W(y) ∑ⱼ y^{j+1} e_j v = ∑ₛ β_{s+1}(y) (u_{s+1})₋₁ v`;
* `highest_psiMode`: `ψ_n v = p_n v`, where `W(y) ∑ₙ p_n y^{n+1} = N(y)` (`psiWeight`, `weightSeries_mul_psiWeight`);
* `highest_fMode`: `W(y) ∑ⱼ y^{j+1} f_j x = -(1 + aλy) ∑ₛ β⁺_{s+1}(y) (u_{s+1})₁ x` for all `x` of level one, if the
  modes `(u_{s+1})_n` with `n ≥ 2` annihilate the vectors of level one.

The formulas for vectors are stated for the coefficients of `y^{n+1}`. There is no condition on the parameters. Recall
that `a = -ε₃`, `σ₃ = -ab` and `σ₃ψ = aλ`. In terms of `𝒲(u) = W(1/u)` the eigenvalues are given by
`1 + σ₃ ∑ₙ p_n u^{-n-1} = (u + σ₃ψ)/u · 𝒲(u - ε₃)/𝒲(u)` (`weightSeries_mul_one_sub_psiWeight`).

Consequences:

* The vectors `e_j v` and the vectors `(u_{s+1})₋₁ v` span the same space (`span_eMode_eq`).
* A vector of level one is annihilated by all `(u_{s+1})₁` if and only if it is annihilated by all `f_j`
  (`annihilated_iff`).

If `[e_i, f_j] = ψ_{i+j}`, as in the affine Yangian, then `f_i e_j v = -p_{i+j} v` (`fMode_eMode_highest`). So the
vectors of level one, modulo the ones annihilated by all `(u_{s+1})₁`, are described by the Hankel matrix `(p_{i+j})`.

The proof. On level one `(t - τ)(u_{s+1})₋₁ v = (u_{s+2})₋₁ v - a s (u_{s+1})₋₁ v - b ω_s J₋₁ v`
(`HighestWeight.lower_succ`). Since `(1 + a s y) β_{s+1} = y β_s`, both sides of the first formula satisfy the same
recursion in the power of `y`. The second formula follows from the first one and `ψ_n v = J₁ e_n v`. The third formula
is proved like the first one, from the commutator of `t` with `(u_{s+1})₁` (`HighestWeight.raise_succ`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian

open W1Infinity.VOA
open W1Infinity.Algebra hiding invFact
open Finset (range)
open PowerSeries (C X coeff)

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### The series -/

section Weights

variable {R : Type*} [CommRing R]

/-- The series `y^s / ∏ᵢ (1 + a i y)`, where the product is over `lo ≤ i < lo + s`. -/
def weightDen (a : R) (lo s : ℕ) : PowerSeries R := X ^ s * ∏ i ∈ range s, invOneSub (-(a * (lo + i : ℕ)))

/-- The series `W(y) = 1 + b ∑ₛ ω_s y^{s+1} / ∏_{0 ≤ i ≤ s} (1 + a i y)` of the weights `ω`. With `lo` in place of zero
the products are over `lo ≤ i ≤ lo + s`. -/
def weightSeries (a b : R) (ω : ℕ → R) (lo : ℕ := 0) : PowerSeries R := PowerSeries.mk fun k =>
  (if k = 0 then 1 else 0) + b * ∑ s ∈ Finset.range k, ω s * PowerSeries.coeff k (weightDen a lo (s + 1))

/-- The series `N(y) = ψy + ∑ₛ (s+1-λ) ω_s y^{s+2} / ∏_{0 ≤ i ≤ s+1} (1 + a i y)`. -/
def psiNumerator (a ψ lam : R) (ω : ℕ → R) : PowerSeries R := PowerSeries.mk fun k =>
  (if k = 1 then ψ else 0) +
    ∑ s ∈ Finset.range k, (((s : R) + 1) - lam) * ω s * PowerSeries.coeff k (weightDen a 0 (s + 2))

/-- The eigenvalue `p_n` of `ψ_n` on a highest weight vector with the weights `ω`: the coefficient of `y^{n+1}` in
`N(y)/W(y)`. -/
def psiWeight (a b ψ lam : R) (ω : ℕ → R) (n : ℕ) : R :=
  PowerSeries.coeff (n + 1) (psiNumerator a ψ lam ω * PowerSeries.invOfUnit (weightSeries a b ω) 1)

namespace HighestWeight

/-! #### Sequences of series with the recursion of the denominators -/

/-- A sequence of series with `(1 + d(s) y) θ_{s+1}(y) = y θ_s(y)`. -/
def Tower (d : ℕ → R) (θ : ℕ → PowerSeries R) : Prop := ∀ s, (1 + C (d s) * X) * θ (s + 1) = X * θ s

variable {d : ℕ → R} {θ : ℕ → PowerSeries R}

/-- The recursion is preserved by the multiplication with a fixed series. -/
theorem Tower.const_mul (h : Tower d θ) (g : PowerSeries R) : Tower d fun s => g * θ s := fun s => by
  linear_combination g * h s

/-- The recursion for the coefficients. -/
theorem Tower.coeff_succ (h : Tower d θ) (n s : ℕ) :
    coeff (n + 1) (θ (s + 1)) = coeff n (θ s) - d s * coeff n (θ (s + 1)) := by
  have e := congrArg (coeff (n + 1)) (h s)
  rw [add_mul, one_mul, mul_assoc, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_succ_X_mul] at e
  linear_combination e

/-- `θ_s(y) = O(y^s)`. -/
theorem Tower.coeff_of_lt (h : Tower d θ) : ∀ {n s : ℕ}, n < s → coeff n (θ s) = 0
  | 0, s + 1, _ => by
    have e := congrArg (coeff 0) (h s)
    rwa [add_mul, one_mul, mul_assoc, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul,
      PowerSeries.coeff_zero_X_mul, mul_zero, add_zero] at e
  | n + 1, s + 1, hn => by
    rw [h.coeff_succ, h.coeff_of_lt (by omega : n < s), h.coeff_of_lt (by omega : n < s + 1), mul_zero, sub_zero]

/-- The leading coefficients of all `θ_s(y)` are equal. -/
theorem Tower.coeff_self (h : Tower d θ) (s : ℕ) : coeff s (θ s) = coeff 0 (θ 0) := by
  induction s with
  | zero => rfl
  | succ s ih => rw [h.coeff_succ, h.coeff_of_lt (Nat.lt_succ_self s), mul_zero, sub_zero, ih]

/-- The recursion for the coefficients of `∑ₛ θ_{s+1}(y) Y_s`:
`∑ₛ θ_{s+1}(y) Y_s = y (θ₀(y) Y₀ + ∑ₛ θ_{s+1}(y) (Y_{s+1} - d(s) Y_s))`. -/
theorem Tower.sum_succ {M : Type*} [AddCommGroup M] [Module R M] (h : Tower d θ) (n : ℕ) (Y : ℕ → M) :
    ∑ s ∈ range (n + 2), coeff (n + 2) (θ (s + 1)) • Y s = coeff (n + 1) (θ 0) • Y 0 +
      ∑ s ∈ range (n + 1), coeff (n + 1) (θ (s + 1)) • (Y (s + 1) - d s • Y s) := by
  have e : ∀ s, coeff (n + 2) (θ (s + 1)) • Y s =
      coeff (n + 1) (θ s) • Y s - coeff (n + 1) (θ (s + 1)) • d s • Y s := fun s => by
    rw [h.coeff_succ]; module
  simp only [e, smul_sub, Finset.sum_sub_distrib]
  rw [Finset.sum_range_succ', Finset.sum_range_succ (fun s => coeff (n + 1) (θ (s + 1)) • d s • Y s),
    h.coeff_of_lt (Nat.lt_succ_self (n + 1)), zero_smul]
  abel

/-- A triangular system of linear equations with ones on the diagonal has only the zero solution. -/
theorem eq_zero_of_triangular {M : Type*} [AddCommGroup M] [Module R M] {c : ℕ → ℕ → R} (hc : ∀ n, c n n = 1)
    {z : ℕ → M} (h : ∀ n, ∑ j ∈ range (n + 1), c n j • z j = 0) (n : ℕ) : z n = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have e := h n
    rwa [Finset.sum_range_succ, Finset.sum_eq_zero fun j hj => by rw [ih j (Finset.mem_range.mp hj), smul_zero],
      zero_add, hc, one_smul] at e

end HighestWeight

open HighestWeight

/-! #### The series `β_s` and `β⁺_s` -/

variable (a : R)

/-- `(1 + a(lo+s)y) weightDen a lo (s+1) = y weightDen a lo s`. -/
theorem tower_weightDen (lo : ℕ) : Tower (fun s => a * (lo + s : ℕ)) (weightDen a lo) := fun s => by
  have e := one_sub_mul_invOneSub (-(a * ((lo + s : ℕ) : R)))
  rw [map_neg, neg_mul, sub_neg_eq_add] at e
  rw [weightDen, weightDen, Finset.prod_range_succ, pow_succ]
  linear_combination (X ^ s * X * ∏ i ∈ range s, invOneSub (-(a * ((lo + i : ℕ) : R)))) * e

/-- `β₀(y) = β⁺₀(y) = 1`. -/
theorem weightDen_zero (lo : ℕ) : weightDen a lo 0 = 1 := by
  rw [weightDen, pow_zero, Finset.range_zero, Finset.prod_empty, one_mul]

/-- `β_s(y) = O(y^s)`, and the same for `β⁺_s(y)`. -/
theorem coeff_weightDen_of_lt (lo : ℕ) {n s : ℕ} (h : n < s) : coeff n (weightDen a lo s) = 0 :=
  (tower_weightDen a lo).coeff_of_lt h

/-- The leading coefficients of `β_s(y)` and of `β⁺_s(y)` are one. -/
theorem coeff_weightDen_self (lo s : ℕ) : coeff s (weightDen a lo s) = 1 := by
  rw [(tower_weightDen a lo).coeff_self, weightDen_zero, PowerSeries.coeff_zero_one]

/-- `β_{s+1}(y) = y β⁺_s(y)`. -/
theorem weightDen_zero_succ (s : ℕ) : weightDen a 0 (s + 1) = X * weightDen a 1 s := by
  have e : invOneSub (-(a * ((0 + 0 : ℕ) : R))) = 1 := by
    simpa using one_sub_mul_invOneSub (-(a * ((0 + 0 : ℕ) : R)))
  rw [weightDen, weightDen, Finset.prod_range_succ', e, mul_one, pow_succ', mul_assoc]
  simp only [zero_add, add_comm 1]

/-- `(1 + a s y) β⁺_s(y) = β_s(y)`. -/
theorem one_add_mul_weightDen_one (s : ℕ) : (1 + C (a * s) * X) * weightDen a 1 s = weightDen a 0 s := by
  refine PowerSeries.X_mul_cancel ?_
  have e : (1 + C (a * ((0 + s : ℕ) : R)) * X) * weightDen a 0 (s + 1) = X * weightDen a 0 s := tower_weightDen a 0 s
  rw [zero_add, weightDen_zero_succ] at e
  linear_combination e

/-- `(1 + aλy) β⁺_s(y) = β_s(y) + a(λ-s) β_{s+1}(y)`. -/
theorem one_add_mul_weightDen (lam : R) (s : ℕ) :
    (1 + C (a * lam) * X) * weightDen a 1 s = weightDen a 0 s + C (a * (lam - s)) * weightDen a 0 (s + 1) := by
  rw [weightDen_zero_succ, ← one_add_mul_weightDen_one, mul_sub a, map_sub]
  ring

/-! #### The series `W` and `N` -/

namespace HighestWeight

variable (b lam : R) (ω : ℕ → R)

/-- The eigenvalues `w₀ = 1`, `w_{s+1} = b ω_s` of the zero modes of the Miura fields `t_s`. -/
def zeroWeight (b : R) (ω : ℕ → R) : ℕ → R
  | 0 => 1
  | s + 1 => b * ω s

/-- `W(y) = ∑ₛ w_s β_s(y)`, and `W⁺(y) = ∑ₛ w_s β⁺_s(y)` for `lo = 1`. -/
theorem coeff_weightSeries (n : ℕ) (lo : ℕ := 0) : coeff n (weightSeries a b ω lo) =
    ∑ s ∈ range (n + 1), zeroWeight b ω s * coeff n (weightDen a lo s) := by
  rw [weightSeries, PowerSeries.coeff_mk, Finset.sum_range_succ', weightDen_zero, PowerSeries.coeff_one, Finset.mul_sum,
    add_comm]
  simp only [zeroWeight, mul_assoc, one_mul]

/-- `W(y) - 1 = ∑ₛ w_{s+1} β_{s+1}(y)`. -/
theorem coeff_succ_weightSeries (n : ℕ) : coeff (n + 1) (weightSeries a b ω) =
    ∑ s ∈ range (n + 1), zeroWeight b ω (s + 1) * coeff (n + 1) (weightDen a 0 (s + 1)) := by
  rw [coeff_weightSeries, Finset.sum_range_succ', weightDen_zero, PowerSeries.coeff_one,
    ite_eq_right (Nat.succ_ne_zero n), mul_zero, add_zero]

/-- `W(0) = 1`. -/
theorem coeff_zero_weightSeries : coeff 0 (weightSeries a b ω) = 1 := by
  rw [coeff_weightSeries, Finset.sum_range_one, coeff_weightDen_self, zeroWeight, mul_one]

/-- The expansion `β_r(y) = (1 + aλy) ∑ₖ (-a)ᵏ [λ-r]ₖ β⁺_{r+k}(y)`. In a fixed degree `n` the sum is finite. -/
theorem coeff_weightDen_expansion (n : ℕ) : ∀ N r : ℕ, n < r + N → coeff n (weightDen a 0 r) =
    ∑ k ∈ range N, (-1) ^ k * a ^ k * descPoch (lam - r) k *
      coeff n ((1 + C (a * lam) * X) * weightDen a 1 (r + k)) := by
  intro N
  induction N with
  | zero => intro r h; rw [coeff_weightDen_of_lt a 0 (by omega), Finset.range_zero, Finset.sum_empty]
  | succ N ih =>
    intro r h
    have p : ∀ k, descPoch (lam - r) (k + 1) = (lam - r) * descPoch (lam - (r + 1 : ℕ)) k := fun k => by
      rw [descPoch_succ_left, sub_sub, ← Nat.cast_succ]
    rw [← sub_eq_of_eq_add (one_add_mul_weightDen a lam r), map_sub, PowerSeries.coeff_C_mul, ih (r + 1) (by omega),
      Finset.sum_range_succ', Finset.mul_sum, sub_eq_neg_add, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [p, show r + 1 + k = r + (k + 1) by omega]
      ring
    · rw [pow_zero, pow_zero, descPoch_zero, one_mul, one_mul, one_mul, add_zero]

/-- The coefficients `c_s = ∑ₖ (-a)ᵏ [λ-s+k]ₖ w_{s-k}` in the commutator of `t` with `(t_s)₁` (`raise_succ`). -/
def raiseWeight (a b lam : R) (ω : ℕ → R) (s : ℕ) : R :=
  ∑ k ∈ range (s + 1), (-1) ^ k * a ^ k * descPoch (lam - s + k) k * zeroWeight b ω (s - k)

/-- `W(y) = (1 + aλy) ∑ₛ c_s β⁺_s(y)`. -/
theorem coeff_weightSeries_eq_raise (n : ℕ) : coeff n (weightSeries a b ω) =
    ∑ s ∈ range (n + 1), coeff n ((1 + C (a * lam) * X) * weightDen a 1 s) * raiseWeight a b lam ω s := by
  let f : ℕ → ℕ → R := fun r k => coeff n ((1 + C (a * lam) * X) * weightDen a 1 (r + k)) *
    ((-1) ^ k * a ^ k * descPoch (lam - r) k * zeroWeight b ω r)
  have e : ∑ s ∈ range (n + 1), coeff n ((1 + C (a * lam) * X) * weightDen a 1 s) * raiseWeight a b lam ω s =
      ∑ s ∈ range (n + 1), ∑ k ∈ range (s + 1), f (s - k) k := by
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [raiseWeight, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk : k ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [f]
    rw [Nat.sub_add_cancel hk, Nat.cast_sub hk, sub_sub_eq_add_sub, add_sub_right_comm]
  rw [e, sum_triangle, coeff_weightSeries]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr := Finset.mem_range.mp hr
  rw [coeff_weightDen_expansion a lam n (n + 1 - r) r (by omega), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [f]
  ring

/-- `W(y) - 1 = aλy + (1 + aλy) ∑ₛ c_{s+1} β⁺_{s+1}(y)`. -/
theorem coeff_succ_weightSeries_eq_raise (n : ℕ) : coeff (n + 1) (weightSeries a b ω) =
    coeff (n + 1) ((1 + C (a * lam) * X) * weightDen a 1 0) + ∑ s ∈ range (n + 1),
      coeff (n + 1) ((1 + C (a * lam) * X) * weightDen a 1 (s + 1)) * raiseWeight a b lam ω (s + 1) := by
  rw [coeff_weightSeries_eq_raise a b lam, Finset.sum_range_succ', add_comm]
  simp [raiseWeight, zeroWeight]

end HighestWeight

/-- `N(0) = 0`. -/
theorem coeff_zero_psiNumerator (ψ lam : R) (ω : ℕ → R) : coeff 0 (psiNumerator a ψ lam ω) = 0 := by
  rw [psiNumerator, PowerSeries.coeff_mk, Finset.range_zero, Finset.sum_empty, add_zero, ite_eq_right zero_ne_one]

/-- The generating series of the eigenvalues: `W(y) ∑ₙ p_n y^{n+1} = N(y)`. -/
theorem weightSeries_mul_psiWeight (b ψ lam : R) (ω : ℕ → R) :
    weightSeries a b ω * (X * PowerSeries.mk (psiWeight a b ψ lam ω)) = psiNumerator a ψ lam ω := by
  have h1 : PowerSeries.constantCoeff (weightSeries a b ω) = ((1 : Rˣ) : R) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_zero_weightSeries, Units.val_one]
  have e : X * PowerSeries.mk (psiWeight a b ψ lam ω) =
      psiNumerator a ψ lam ω * PowerSeries.invOfUnit (weightSeries a b ω) 1 := by
    ext n
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_zero_psiNumerator, zero_mul]
    | succ n => rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, psiWeight]
  rw [e, mul_left_comm, PowerSeries.mul_invOfUnit _ _ h1, mul_one]

/-- The series `W⁺(y) = 1 + b ∑ₛ ω_s y^{s+1} / ∏_{1 ≤ i ≤ s+1} (1 + a i y)`. If `W(y) = 𝒲(1/y)`, then
`W⁺(y) = 𝒲(1/y + a)`. -/
abbrev weightSeriesShift (a b : R) (ω : ℕ → R) : PowerSeries R := weightSeries a b ω 1

/-- The eigenvalue of `1 - ab ∑ₙ ψ_n y^{n+1}` on a highest weight vector is `(1 + aλy) W⁺(y)/W(y)`. In terms of
`u = 1/y` and `𝒲(u) = W(1/u)` this is the formula `ψ(u) = (u + σ₃ψ)/u · 𝒲(u - ε₃)/𝒲(u)`. -/
theorem weightSeries_mul_one_sub_psiWeight {b ψ lam : R} (hlam : lam = -(b * ψ)) (ω : ℕ → R) :
    weightSeries a b ω * (1 - C (a * b) * (X * PowerSeries.mk (psiWeight a b ψ lam ω))) =
      (1 + C (a * lam) * X) * weightSeriesShift a b ω := by
  have hm : ∀ (f : PowerSeries R) (n : ℕ), coeff (n + 1) ((1 + C (a * lam) * X) * f) =
      coeff (n + 1) f + a * lam * coeff n f := fun f n => by
    rw [add_mul, one_mul, mul_assoc, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
  have hs (n : ℕ) := coeff_weightSeries a b ω n (lo := 1)
  rw [mul_sub, mul_one, mul_left_comm, weightSeries_mul_psiWeight]
  ext n
  cases n with
  | zero =>
    rw [map_sub, PowerSeries.coeff_C_mul, coeff_zero_weightSeries, coeff_zero_psiNumerator, mul_zero, sub_zero, add_mul,
      one_mul, mul_assoc, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul, mul_zero, add_zero, hs,
      Finset.sum_range_one, coeff_weightDen_self, zeroWeight, mul_one]
  | succ n =>
    have e₁ : coeff n (weightSeriesShift a b ω) =
        ∑ s ∈ range (n + 1 + 1), zeroWeight b ω s * coeff n (weightDen a 1 s) := by
      rw [hs, Finset.sum_range_succ _ (n + 1), coeff_weightDen_of_lt a 1 (Nat.lt_succ_self n), mul_zero, add_zero]
    have e₂ : ∑ s ∈ range (n + 1 + 1), zeroWeight b ω s * (a * (lam - s) * coeff (n + 1) (weightDen a 0 (s + 1))) =
        -(a * b * coeff (n + 1) (psiNumerator a ψ lam ω)) := by
      rw [psiNumerator, PowerSeries.coeff_mk, Finset.sum_range_succ', weightDen_zero_succ, weightDen_zero, mul_one,
        PowerSeries.coeff_X, mul_add, neg_add_rev, Finset.mul_sum, ← Finset.sum_neg_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun s _ => ?_
        rw [zeroWeight]
        push_cast
        ring
      · rw [zeroWeight, hlam]
        split_ifs
        · push_cast
          ring
        · ring
    have e₃ : ∀ s, zeroWeight b ω s * coeff (n + 1) (weightDen a 1 s) +
        a * lam * (zeroWeight b ω s * coeff n (weightDen a 1 s)) = zeroWeight b ω s * coeff (n + 1) (weightDen a 0 s) +
          zeroWeight b ω s * (a * (lam - s) * coeff (n + 1) (weightDen a 0 (s + 1))) := fun s => by
      have e := congrArg (coeff (n + 1)) (one_add_mul_weightDen a lam s)
      rw [hm, map_add, PowerSeries.coeff_C_mul] at e
      linear_combination zeroWeight b ω s * e
    rw [hm, hs, e₁, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun s _ => e₃ s,
      Finset.sum_add_distrib, e₂, ← coeff_weightSeries, ← sub_eq_add_neg, map_sub, PowerSeries.coeff_C_mul]

end Weights

/-! ### Highest weight vectors -/

/-- A vector `v` is a highest weight vector with the weights `ω` for the modes `W s n = (u_{s+1})_n` if
`(u_{s+1})_n v = 0` for `n > 0` and `(u_{s+1})₀ v = ω_s v`. -/
structure IsHighestWeight {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (W : ℕ → ℤ → Module.End R M)
    (ω : ℕ → R) (v : M) : Prop where
  raise : ∀ (s : ℕ) (n : ℤ), 0 < n → W s n v = 0
  weight : ∀ s, W s 0 v = ω s • v

/-- The multiples of a highest weight vector are highest weight vectors with the same weights. -/
theorem IsHighestWeight.of_mem {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {W : ℕ → ℤ → Module.End R M}
    {ω : ℕ → R} {v y : M} (h : IsHighestWeight W ω v) (hy : y ∈ Submodule.span R {v}) : IsHighestWeight W ω y := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
  exact ⟨fun s n hn => by rw [map_smul, h.raise s n hn, smul_zero], fun s => by rw [map_smul, h.weight, smul_comm]⟩

/-- The space of level one of a vector `v`: the span of the vectors `(u_{s+1})₋₁ v`. -/
def levelOne {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (W : ℕ → ℤ → Module.End R M) (v : M) :
    Submodule R M := Submodule.span R (Set.range fun s : ℕ => W s (-1) v)

/-- The weights of a highest weight vector `v ≠ 0` over a field are determined by `v`. -/
theorem IsHighestWeight.weights_unique {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    {W : ℕ → ℤ → Module.End K M} {ω ω' : ℕ → K} {v : M} (h : IsHighestWeight W ω v) (h' : IsHighestWeight W ω' v)
    (hv0 : v ≠ 0) : ω = ω' :=
  funext fun s => smul_left_injective K hv0 ((h.weight s).symm.trans (h'.weight s))

/-! ### The vectors `e_j v` and the eigenvalues of `ψ_n` -/

section Vectors

open HighestWeight

variable {R M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M]
  {a b ψ τ : R} {J : ℤ → Module.End R M} {t : Module.End R M} {W : ℕ → ℤ → Module.End R M} {ω : ℕ → R} {v : M}
  (h : GeneratorModes a b ψ J t W) (hv : IsHighestWeight W ω v) (ht : t v = τ • v)

namespace HighestWeight

omit [Algebra ℚ R] in
/-- `(t_s)_n v = 0` for `n > 0`. -/
theorem miuraOf_raise (hv : IsHighestWeight W ω v) (s : ℕ) {n : ℤ} (hn : 0 < n) : miuraOf b W s n v = 0 := by
  cases s with
  | zero => rw [miuraOf, ite_eq_right hn.ne', LinearMap.zero_apply]
  | succ s => rw [miuraOf, LinearMap.smul_apply, hv.raise s n hn, smul_zero]

omit [Algebra ℚ R] in
/-- `(t_s)₀ v = w_s v`. -/
theorem miuraOf_zero_apply (hv : IsHighestWeight W ω v) (s : ℕ) : miuraOf b W s 0 v = zeroWeight b ω s • v := by
  cases s with
  | zero => rw [miuraOf, ite_eq_left rfl, zeroWeight, one_smul, one_apply_eq_self]
  | succ s => rw [miuraOf, LinearMap.smul_apply, hv.weight, zeroWeight, smul_smul]

include h hv

/-- `J_n v = 0` for `n > 0`. -/
theorem J_raise {n : ℤ} (hn : 0 < n) : J n v = 0 := by rw [← h.zero, hv.raise 0 n hn]

/-- `J₁ J₋₁ v = ψ v`. -/
theorem J_one_lower_zero : J 1 (W 0 (-1) v) = ψ • v := by
  have e := LinearMap.congr_fun (h.lie_J_zero (-1)) v
  rwa [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, J_raise h hv one_pos, map_zero,
    sub_zero, ite_eq_left (neg_add_cancel _), LinearMap.smul_apply, one_apply_eq_self] at e

/-- `J₁(u_{s+2})₋₁ v = (s+1-λ) ω_s v`, where `λ = -bψ`. -/
theorem J_one_lower_succ (s : ℕ) : J 1 (W (s + 1) (-1) v) = ((b * ψ + (s + 1)) * ω s) • v := by
  have e := LinearMap.congr_fun (h.lie_J_succ s (-1)) v
  rwa [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, J_raise h hv one_pos, map_zero,
    sub_zero, LinearMap.smul_apply, neg_add_cancel, hv.weight, smul_smul] at e

include ht in
/-- The commutator of `t` with `(u_{s+1})₋₁` on the highest weight vector:
`(u_{s+2})₋₁ v = (t - τ)(u_{s+1})₋₁ v + a s (u_{s+1})₋₁ v + b ω_s J₋₁ v`. -/
theorem lower_succ (s : ℕ) : W (s + 1) (-1) v = t (W s (-1) v) - τ • W s (-1) v + (a * s) • W s (-1) v +
    (b * ω s) • J (-1) v := by
  have e := h.lie_t s (-1) v
  have h2 := two_mul_half (R := R)
  rw [finiteSum_eq_single 0 fun m hm => ?_] at e
  · rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, ht, map_smul] at e
    simp only [Nat.cast_zero, zero_add, neg_add_cancel, miuraOf_zero_apply hv, map_smul, J_raise h hv one_pos, map_zero,
      smul_zero, Finset.sum_const_zero, sub_zero, one_smul, Int.cast_neg, Int.cast_one, neg_neg, zeroWeight] at e
    linear_combination (norm := module) (-a * h2) • W s (-1) v - e
  · rw [J_raise h hv (by omega), miuraOf_raise hv _ (by omega), map_zero, zero_sub, Finset.sum_eq_zero, neg_zero,
      smul_zero]
    intro k _
    rw [map_zero, smul_zero]

omit h hv [Algebra ℚ R] in
include ht in
/-- `e_{j+1} v = (t - τ) e_j v`. -/
theorem eMode_succ_apply (e₀ : Module.End R M) (j : ℕ) :
    eMode t e₀ (j + 1) v = t (eMode t e₀ j v) - τ • eMode t e₀ j v := by
  rw [eMode, Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, ht, map_smul]

/-- `ψ_n v = J₁ e_n v`. -/
theorem psiMode_apply (n : ℕ) : psiMode t (J (-1)) (-J 1) n v = J 1 (eMode t (J (-1)) n v) := by
  rw [psiMode, Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.neg_apply,
    LinearMap.neg_apply, J_raise h hv one_pos, neg_zero, map_zero, zero_sub, neg_neg]

end HighestWeight

include h hv ht in
/-- **The vectors `e_j v`** of a highest weight vector `v` in terms of the modes of the generators:
`W(y) ∑ⱼ y^{j+1} e_j v = ∑ₛ β_{s+1}(y) (u_{s+1})₋₁ v`. -/
theorem highest_eMode (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), PowerSeries.coeff (n - j) (weightSeries a b ω) • eMode t (J (-1)) j v =
      ∑ s ∈ Finset.range (n + 1), PowerSeries.coeff (n + 1) (weightDen a 0 (s + 1)) • W s (-1) v := by
  induction n with
  | zero =>
    rw [Finset.sum_range_one, Finset.sum_range_one, coeff_zero_weightSeries, coeff_weightDen_self, eMode, h.zero]
  | succ n ih =>
    have e₁ : ∑ j ∈ range (n + 1), coeff (n + 1 - (j + 1)) (weightSeries a b ω) • eMode t (J (-1)) (j + 1) v =
        t (∑ j ∈ range (n + 1), coeff (n - j) (weightSeries a b ω) • eMode t (J (-1)) j v) -
          τ • ∑ j ∈ range (n + 1), coeff (n - j) (weightSeries a b ω) • eMode t (J (-1)) j v := by
      rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [eMode_succ_apply ht, Nat.add_sub_add_right, map_smul]
      module
    have e₂ : ∑ s ∈ range (n + 1), coeff (n + 1) (weightDen a 0 (s + 1)) •
          (W (s + 1) (-1) v - (a * (0 + s : ℕ)) • W s (-1) v) =
        t (∑ s ∈ range (n + 1), coeff (n + 1) (weightDen a 0 (s + 1)) • W s (-1) v) -
          τ • (∑ s ∈ range (n + 1), coeff (n + 1) (weightDen a 0 (s + 1)) • W s (-1) v) +
            coeff (n + 1) (weightSeries a b ω) • J (-1) v := by
      rw [coeff_succ_weightSeries, Finset.sum_smul, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [lower_succ h hv ht s, map_smul, zeroWeight, zero_add]
      module
    rw [Finset.sum_range_succ', e₁, ih, Nat.sub_zero, eMode, (tower_weightDen a 0).sum_succ n fun s => W s (-1) v, e₂,
      weightDen_zero, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n), zero_smul, zero_add]

include h hv ht in
/-- `W(y) ∑ₙ y^{n+1} ψ_n v = N(y) v`. -/
theorem HighestWeight.sum_psiMode (n : ℕ) :
    ∑ j ∈ range (n + 1), coeff (n - j) (weightSeries a b ω) • psiMode t (J (-1)) (-J 1) j v =
      coeff (n + 1) (psiNumerator a ψ (-(b * ψ)) ω) • v := by
  have e := congrArg (J 1) (highest_eMode h hv ht n)
  simp only [map_sum, map_smul, ← psiMode_apply h hv] at e
  rw [e, Finset.sum_range_succ', J_one_lower_zero h hv, weightDen_zero_succ, weightDen_zero, mul_one,
    PowerSeries.coeff_X, psiNumerator, PowerSeries.coeff_mk, Finset.sum_range_succ _ n,
    coeff_weightDen_of_lt a 0 (Nat.lt_succ_self (n + 1)), mul_zero, add_zero, add_smul, Finset.sum_smul, add_comm]
  congr 1
  · split_ifs
    · rw [one_smul]
    · rw [zero_smul, zero_smul]
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [J_one_lower_succ h hv, smul_smul]
    congr 1
    ring

include h hv ht in
/-- **The eigenvalues of `ψ_n`** on a highest weight vector: `ψ_n v = p_n v`, where `W(y) ∑ₙ p_n y^{n+1} = N(y)`. -/
theorem highest_psiMode (n : ℕ) : psiMode t (J (-1)) (-J 1) n v = psiWeight a b ψ (-(b * ψ)) ω n • v := by
  rw [← sub_eq_zero]
  refine eq_zero_of_triangular (c := fun n j => coeff (n - j) (weightSeries a b ω))
    (z := fun n => psiMode t (J (-1)) (-J 1) n v - psiWeight a b ψ (-(b * ψ)) ω n • v)
    (fun n => by rw [Nat.sub_self, coeff_zero_weightSeries]) (fun n => ?_) n
  have e := congrArg (coeff (n + 1)) (weightSeries_mul_psiWeight a b ψ (-(b * ψ)) ω)
  rw [mul_left_comm, PowerSeries.coeff_succ_X_mul, mul_comm, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
  simp only [smul_sub, Finset.sum_sub_distrib, smul_smul]
  rw [sum_psiMode h hv ht, ← Finset.sum_smul, ← e, sub_eq_zero]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [PowerSeries.coeff_mk, mul_comm]

/-! ### The vectors of level one

The span `levelOne W v` of the vectors `(u_{s+1})₋₁ v` is stable under `t`, and the modes `(u_{s+1})₁` map it to the
multiples of `v`. The modes `(u_{s+1})_n` with `n ≥ 2` are assumed to annihilate it. -/

namespace HighestWeight

variable {x : M}

include ht in
omit [Algebra ℚ R] in
/-- `t y = τ y` for the multiples `y` of `v`. -/
theorem t_of_mem {y : M} (hy : y ∈ Submodule.span R {v}) : t y = τ • y := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
  rw [map_smul, ht, smul_comm]

include h hv

/-- `J₁` maps level one to the multiples of `v`. -/
theorem J_one_mem (hx : x ∈ levelOne W v) : J 1 x ∈ Submodule.span R {v} := by
  refine (Submodule.map_span_le (J 1) _ _).mpr (Set.forall_mem_range.mpr fun s => ?_) (Submodule.mem_map_of_mem hx)
  cases s with
  | zero => rw [J_one_lower_zero h hv]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
  | succ s => rw [J_one_lower_succ h hv]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)

variable (h2 : ∀ (s : ℕ) (n : ℤ), 2 ≤ n → ∀ x ∈ levelOne W v, W s n x = 0)

include h2 in
/-- The commutator of `t` with `(u_{s+1})₁` on level one:
`(u_{s+2})₁ x = -[t, (u_{s+1})₁] x + a (s+1) (u_{s+1})₁ x + c_{s+1} J₁ x`. -/
theorem raise_succ (hx : x ∈ levelOne W v) (s : ℕ) : W (s + 1) 1 x =
    W s 1 (t x) - t (W s 1 x) + (a * (s + 1)) • W s 1 x + raiseWeight a b (-(b * ψ)) ω (s + 1) • J 1 x := by
  have e := h.lie_t s 1 x
  have h1 := hv.of_mem (J_one_mem h hv hx)
  have h3 : ∀ m : ℕ, miuraOf b W (s + 1) (1 + ((m : ℤ) + 1)) x = 0 := fun m => by
    rw [miuraOf, LinearMap.smul_apply, h2 s _ (by omega) x hx, smul_zero]
  rw [finiteSum_eq_single 0 fun m hm => ?_] at e
  · have e₁ : ∑ k ∈ range (s + 2), (genChoose (-(((0 : ℕ) : R) + 1)) k * a ^ k * descPoch (-(b * ψ) - (s + 1) + k) k) •
        miuraOf b W (s + 1 - k) (1 - (((0 : ℕ) : ℤ) + 1)) (J (((0 : ℕ) : ℤ) + 1) x) =
          raiseWeight a b (-(b * ψ)) ω (s + 1) • J 1 x := by
      rw [raiseWeight, Finset.sum_smul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.cast_zero, zero_add, genChoose_neg_one, show ((0 : ℕ) : ℤ) + 1 = 1 from rfl, sub_self,
        miuraOf_zero_apply h1, smul_smul, Nat.cast_succ]
    rw [e₁, h3 0, Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, map_zero, Int.cast_one,
      sub_self, mul_zero, add_zero, one_mul, Nat.cast_zero, zero_add] at e
    linear_combination (norm := module) e
  · have h4 : J ((m : ℤ) + 1) x = 0 := by rw [← h.zero, h2 0 _ (by omega) x hx]
    rw [h3, h4, map_zero, zero_sub, Finset.sum_eq_zero fun k _ => by rw [map_zero, smul_zero], neg_zero, smul_zero]

include ht

/-- Level one is stable under `t`. -/
theorem t_mem (hx : x ∈ levelOne W v) : t x ∈ levelOne W v := by
  refine (Submodule.map_span_le t _ _).mpr (Set.forall_mem_range.mpr fun s => ?_) (Submodule.mem_map_of_mem hx)
  have m : ∀ r, W r (-1) v ∈ levelOne W v := fun r => Submodule.subset_span ⟨r, rfl⟩
  have e : t (W s (-1) v) = W (s + 1) (-1) v + (τ - a * s) • W s (-1) v - (b * ω s) • W 0 (-1) v := by
    rw [lower_succ h hv ht s, h.zero]
    module
  rw [e]
  exact Submodule.sub_mem _ (Submodule.add_mem _ (m _) (Submodule.smul_mem _ _ (m _))) (Submodule.smul_mem _ _ (m 0))

/-- The operators `f_j` map level one to the multiples of `v`. -/
theorem fMode_mem (j : ℕ) : ∀ {x : M}, x ∈ levelOne W v → fMode t (-J 1) j x ∈ Submodule.span R {v} := by
  induction j with
  | zero => exact fun hx => Submodule.neg_mem _ (J_one_mem h hv hx)
  | succ j ih =>
    intro x hx
    rw [fMode, LinearMap.neg_apply, Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      t_of_mem ht (ih hx)]
    exact Submodule.neg_mem _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ (ih hx)) (ih (t_mem h hv ht hx)))

/-- `f_{j+1} x = f_j (t - τ) x` for `x` of level one. -/
theorem fMode_succ_apply (hx : x ∈ levelOne W v) (j : ℕ) :
    fMode t (-J 1) (j + 1) x = fMode t (-J 1) j (t x - τ • x) := by
  rw [fMode, LinearMap.neg_apply, Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    t_of_mem ht (fMode_mem h hv ht j hx), map_sub, map_smul, neg_sub]

include h2 in
/-- The modes `(u_{s+1})₁` map level one to the multiples of `v`. -/
theorem one_mem (s : ℕ) : ∀ {x : M}, x ∈ levelOne W v → W s 1 x ∈ Submodule.span R {v} := by
  induction s with
  | zero => exact fun hx => by rw [h.zero]; exact J_one_mem h hv hx
  | succ s ih =>
    intro x hx
    rw [raise_succ h hv h2 hx, t_of_mem ht (ih hx)]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.sub_mem _ (ih (t_mem h hv ht hx))
      (Submodule.smul_mem _ _ (ih hx))) (Submodule.smul_mem _ _ (ih hx)))
      (Submodule.smul_mem _ _ (J_one_mem h hv hx))

end HighestWeight

include h hv ht in
/-- **The operators `f_j` on the vectors of level one** in terms of the modes of the generators:
`W(y) ∑ⱼ y^{j+1} f_j x = -(1 + aλy) ∑ₛ β⁺_{s+1}(y) (u_{s+1})₁ x`. -/
theorem highest_fMode (h2 : ∀ (s : ℕ) (n : ℤ), 2 ≤ n → ∀ x ∈ levelOne W v, W s n x = 0) {x : M}
    (hx : x ∈ levelOne W v) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), PowerSeries.coeff (n - j) (weightSeries a b ω) • fMode t (-J 1) j x =
      -∑ s ∈ Finset.range (n + 1), PowerSeries.coeff (n + 1)
        ((1 + PowerSeries.C (a * -(b * ψ)) * PowerSeries.X) * weightDen a 1 (s + 1)) • W s 1 x := by
  have hT := (tower_weightDen a 1).const_mul (1 + C (a * -(b * ψ)) * X)
  have h0 : ∀ y, fMode t (-J 1) 0 y = -W 0 1 y := fun y => by rw [fMode, LinearMap.neg_apply, h.zero]
  induction n generalizing x with
  | zero =>
    rw [Finset.sum_range_one, Finset.sum_range_one, coeff_zero_weightSeries, hT.coeff_self, weightDen_zero, h0]
    simp
  | succ n ih =>
    have e₁ : ∀ s : ℕ, W (s + 1) 1 x - (a * (1 + s : ℕ)) • W s 1 x =
        W s 1 (t x - τ • x) + raiseWeight a b (-(b * ψ)) ω (s + 1) • W 0 1 x := fun s => by
      rw [raise_succ h hv h2 hx s, t_of_mem ht (one_mem h hv ht h2 s hx), map_sub, map_smul, h.zero]
      push_cast
      module
    have e₂ : coeff (n + 1) (weightSeries a b ω) • W 0 1 x =
        coeff (n + 1) ((1 + C (a * -(b * ψ)) * X) * weightDen a 1 0) • W 0 1 x + ∑ s ∈ range (n + 1),
          coeff (n + 1) ((1 + C (a * -(b * ψ)) * X) * weightDen a 1 (s + 1)) •
            raiseWeight a b (-(b * ψ)) ω (s + 1) • W 0 1 x := by
      rw [coeff_succ_weightSeries_eq_raise a b (-(b * ψ)), add_smul, Finset.sum_smul]
      simp only [mul_smul]
    rw [hT.sum_succ n fun s => W s 1 x, Finset.sum_range_succ', Nat.sub_zero, h0]
    simp only [Nat.add_sub_add_right, fMode_succ_apply h hv ht hx, e₁, smul_add, Finset.sum_add_distrib]
    rw [ih (Submodule.sub_mem _ (t_mem h hv ht hx) (Submodule.smul_mem _ _ hx)), smul_neg, e₂]
    abel

/-! ### Consequences -/

/-- The span of the vectors `e_j v`. -/
local notation "E₁" => Submodule.span R (Set.range fun j => eMode t (J (-1)) j v)

include h hv ht

/-- The vectors `e_j v` and the vectors `(u_{s+1})₋₁ v` span the same space. -/
theorem span_eMode_eq : Submodule.span R (Set.range fun j => eMode t (J (-1)) j v) = levelOne W v := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · refine Set.forall_mem_range.mpr fun j => ?_
    change eMode t (J (-1)) j v ∈ levelOne W v
    induction j with
    | zero => rw [eMode, ← h.zero]; exact Submodule.subset_span ⟨0, rfl⟩
    | succ j ih =>
      rw [eMode_succ_apply ht]
      exact Submodule.sub_mem _ (t_mem h hv ht ih) (Submodule.smul_mem _ _ ih)
  · have m : ∀ j, eMode t (J (-1)) j v ∈ E₁ := fun j => Submodule.subset_span ⟨j, rfl⟩
    have mt : ∀ x ∈ E₁, t x ∈ E₁ := fun x hx => by
      refine (Submodule.map_span_le t _ _).mpr (Set.forall_mem_range.mpr fun j => ?_) (Submodule.mem_map_of_mem hx)
      rw [← sub_add_cancel (t (eMode t (J (-1)) j v)) (τ • eMode t (J (-1)) j v), ← eMode_succ_apply ht]
      exact Submodule.add_mem _ (m _) (Submodule.smul_mem _ _ (m _))
    refine Set.forall_mem_range.mpr fun s => ?_
    change W s (-1) v ∈ E₁
    induction s with
    | zero => rw [h.zero]; exact m 0
    | succ s ih =>
      rw [lower_succ h hv ht s]
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.sub_mem _ (mt _ ih) (Submodule.smul_mem _ _ ih))
        (Submodule.smul_mem _ _ ih)) (Submodule.smul_mem _ _ (m 0))

/-- A vector of level one is annihilated by all modes `(u_{s+1})₁` if and only if it is annihilated by all `f_j`. -/
theorem annihilated_iff (h2 : ∀ (s : ℕ) (n : ℤ), 2 ≤ n → ∀ x ∈ levelOne W v, W s n x = 0) {x : M}
    (hx : x ∈ levelOne W v) : (∀ s, W s 1 x = 0) ↔ ∀ j, fMode t (-J 1) j x = 0 := by
  have e := highest_fMode h hv ht h2 hx
  have hT := (tower_weightDen a 1).const_mul (1 + C (a * -(b * ψ)) * X)
  refine ⟨fun hs j => ?_, fun hj s => ?_⟩
  · refine eq_zero_of_triangular (c := fun n j => coeff (n - j) (weightSeries a b ω))
      (z := fun j => fMode t (-J 1) j x) (fun n => by rw [Nat.sub_self, coeff_zero_weightSeries]) (fun n => ?_) j
    rw [e, Finset.sum_eq_zero fun s _ => by rw [hs, smul_zero], neg_zero]
  · refine eq_zero_of_triangular
      (c := fun n s => coeff (n + 1) ((1 + C (a * -(b * ψ)) * X) * weightDen a 1 (s + 1)))
      (z := fun s => W s 1 x) (fun n => ?_) (fun n => ?_) s
    · rw [hT.coeff_self, weightDen_zero]
      simp
    · rw [← neg_eq_zero, ← e, Finset.sum_eq_zero fun j _ => by rw [hj, smul_zero]]

/-- **The pairing on level one.** If `[e_i, f_j] = ψ_{i+j}`, then `f_i e_j v = -p_{i+j} v`. -/
theorem fMode_eMode_highest (i j : ℕ)
    (hef : ∀ i j, ⁅eMode t (J (-1)) i, fMode t (-J 1) j⁆ = psiMode t (J (-1)) (-J 1) (i + j)) :
    fMode t (-J 1) i (eMode t (J (-1)) j v) = -(psiWeight a b ψ (-(b * ψ)) ω (i + j) • v) := by
  have hf : fMode t (-J 1) i v = 0 := by
    induction i with
    | zero => rw [fMode, LinearMap.neg_apply, J_raise h hv one_pos, neg_zero]
    | succ i ih =>
      rw [fMode, LinearMap.neg_apply, Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, ht,
        map_smul, ih, smul_zero, map_zero, sub_zero, neg_zero]
  have e := LinearMap.congr_fun (hef j i) v
  rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, hf, map_zero, zero_sub,
    highest_psiMode h hv ht, add_comm j i] at e
  rw [← e, neg_neg]

end Vectors

end W1Infinity.Yangian
