module

public import W1Infinity.Yangian.Lax

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# From the Miura fields to the Lax equation

Let `a`, `b`, `λ` be scalars; in the application `a = -ε₃`, `b = ε₁ε₂`, `λ = -ε₁ε₂ψ`, and the `tₛ` are the Miura fields.
Let `[y]ₖ = y(y-1)⋯(y-k+1)`. For `λ` free bosons with the currents `jᵢ` the Miura operator
`∏ᵢ (a∂ + b jᵢ) = ∑ₛ tₛ (a∂)^{λ-s}` acts on the powers `z^{u/a-j}`. Its matrix element between
`z^{u/a-j}` and `z^{u/a-λ-i}` is `∑ₛ a^{λ-s} [u/a-j]_{λ-s} (tₛ)ᵢ₋ⱼ`. After division by `a^λ [u/a]_λ` the coefficients
are power series in `x = 1/u`, the weights `γₛ(j) = miuraWeight a λ s j`. They make sense for every `λ`:

* `γ₀(0) = 1` and `(1 - ajx) γ₀(j+1) = (1 - a(j+λ)x) γ₀(j)`;
* `(1 - a(j+λ-s)x) γₛ(j) = x γₛ₋₁(j)` for `s ≥ 1`.

Properties of the weights:

* `coeff_miuraWeight_of_lt`: `γₛ(j) = O(xˢ)`;
* `coeff_miuraWeight_add`: `γₛ(j+m) = ∑ₖ C(-m,k) aᵏ [λ-s]ₖ γₛ₊ₖ(j)`;
* `miuraWeight_succ_eq`: `γₛ(j+1) = (1 - aλx) γₛ(j)'`, where `f'(x) = f(x/(1 - ax))`;
* `shiftDeriv_miuraWeight`: `-(λ-s) γₛ₊₁(j+1) = (γₛ(j)' - γₛ(j))/a - λx γₛ(j)'`, an identity without a factor `a`.

The operators `laxRho a λ U k i j = ∑ₛ [xᵏ]γₛ(j) · (tₛ)ᵢ₋ⱼ` are the coefficients of the matrix elements with `i, j ≥ 0`.
Main theorem, `MiuraModes.laxData`: the commutators of `t` and `J₁` with the modes of the Miura fields (`MiuraModes`)
imply the properties `LaxData` of these matrix elements. Hence `b [t, ψ_n] = 0` (`MiuraModes.conserved`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian

open W1Infinity.VOA
open W1Infinity.Algebra hiding invFact
open Finset (range)
open PowerSeries (C X coeff)

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### The weights -/

section Weights

variable {R : Type*} [CommRing R]

/-- The weight `γ₀(j) = ∏_{i < j} (1 - a(i+λ)x)/(1 - aix)`. -/
def miuraWeightZero (a lam : R) : ℕ → PowerSeries R
  | 0 => 1
  | j + 1 => (1 - C (a * (j + lam)) * X) * invOneSub (a * j) * miuraWeightZero a lam j

/-- The weight `γₛ(j)` of the Miura field `tₛ` in the column `j` of the Miura operator: `γ₀(0) = 1`,
`(1 - ajx) γ₀(j+1) = (1 - a(j+λ)x) γ₀(j)`, and `(1 - a(j+λ-s)x) γₛ(j) = x γₛ₋₁(j)` for `s ≥ 1`. -/
def miuraWeight (a lam : R) : ℕ → ℕ → PowerSeries R
  | 0, j => miuraWeightZero a lam j
  | s + 1, j => X * invOneSub (a * (j + lam - (s + 1))) * miuraWeight a lam s j

variable (a lam : R)

/-- `γ₀(0) = 1`. -/
theorem miuraWeight_zero_zero : miuraWeight a lam 0 0 = 1 := rfl

/-- `(1 - ajx) γ₀(j+1) = (1 - a(j+λ)x) γ₀(j)`. -/
theorem one_sub_mul_miuraWeight_zero_succ (j : ℕ) :
    (1 - C (a * j) * X) * miuraWeight a lam 0 (j + 1) = (1 - C (a * (j + lam)) * X) * miuraWeight a lam 0 j := by
  have e := one_sub_mul_invOneSub (a * (j : R))
  rw [miuraWeight, miuraWeight, miuraWeightZero]
  linear_combination (1 - C (a * (j + lam)) * X) * miuraWeightZero a lam j * e

/-- `(1 - a(j+λ-s-1)x) γₛ₊₁(j) = x γₛ(j)`. -/
theorem one_sub_mul_miuraWeight_succ (s j : ℕ) :
    (1 - C (a * (j + lam - (s + 1))) * X) * miuraWeight a lam (s + 1) j = X * miuraWeight a lam s j := by
  have e := one_sub_mul_invOneSub (a * (j + lam - (s + 1)))
  rw [miuraWeight]
  linear_combination X * miuraWeight a lam s j * e

/-- `γ₀(j) = 1 + O(x)`. -/
theorem coeff_zero_miuraWeight_zero (j : ℕ) : coeff 0 (miuraWeight a lam 0 j) = 1 := by
  induction j with
  | zero => rw [miuraWeight_zero_zero, PowerSeries.coeff_zero_one]
  | succ j ih =>
    have e := congrArg (coeff 0) (one_sub_mul_miuraWeight_zero_succ a lam j)
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at ih ⊢
    simpa [ih] using e

/-- The coefficient of `xᵏ⁺¹` in `(1 - a(j+λ-s-1)x) γₛ₊₁(j) = x γₛ(j)`. -/
theorem coeff_succ_miuraWeight_succ (k s j : ℕ) :
    coeff (k + 1) (miuraWeight a lam (s + 1) j) =
      a * (j + lam - (s + 1)) * coeff k (miuraWeight a lam (s + 1) j) + coeff k (miuraWeight a lam s j) := by
  have e := congrArg (coeff (k + 1)) (one_sub_mul_miuraWeight_succ a lam s j)
  rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_succ_X_mul] at e
  linear_combination e

/-- `γₛ(j) = O(xˢ)`. -/
theorem coeff_miuraWeight_of_lt : ∀ {s n : ℕ} (j : ℕ), n < s → coeff n (miuraWeight a lam s j) = 0
  | s + 1, 0, j, _ => by rw [miuraWeight, mul_assoc, PowerSeries.coeff_zero_X_mul]
  | s + 1, n + 1, j, h => by
    rw [coeff_succ_miuraWeight_succ, coeff_miuraWeight_of_lt j (by omega : n < s + 1),
      coeff_miuraWeight_of_lt j (by omega : n < s), mul_zero, add_zero]

/-- `(1 - ajx) γₛ₊₁(j+1) = x γₛ(j)`. -/
theorem one_sub_mul_miuraWeight_succ_succ (s j : ℕ) :
    (1 - C (a * j) * X) * miuraWeight a lam (s + 1) (j + 1) = X * miuraWeight a lam s j := by
  induction s with
  | zero =>
    have e1 := one_sub_mul_miuraWeight_succ a lam 0 (j + 1)
    have e2 := one_sub_mul_miuraWeight_zero_succ a lam j
    rw [show a * (((j + 1 : ℕ) : R) + lam - (((0 : ℕ) : R) + 1)) = a * (j + lam) by push_cast; ring] at e1
    refine one_sub_mul_cancel (c := a * (j + lam)) ?_
    linear_combination (1 - C (a * (j : R)) * X) * e1 + X * e2
  | succ s ih =>
    have e1 := one_sub_mul_miuraWeight_succ a lam (s + 1) (j + 1)
    have e2 := one_sub_mul_miuraWeight_succ a lam s j
    rw [show a * (((j + 1 : ℕ) : R) + lam - (((s + 1 : ℕ) : R) + 1)) = a * (j + lam - (s + 1)) by
      push_cast; ring] at e1
    refine one_sub_mul_cancel (c := a * (j + lam - (s + 1))) ?_
    linear_combination (1 - C (a * (j : R)) * X) * e1 + X * ih - X * e2

/-- The difference equation `γₛ(j+1) - γₛ(j) = -a(λ-s) γₛ₊₁(j+1)`. -/
theorem miuraWeight_succ_sub (s j : ℕ) :
    miuraWeight a lam s (j + 1) - miuraWeight a lam s j = -(a * (lam - s)) • miuraWeight a lam (s + 1) (j + 1) := by
  have e1 := one_sub_mul_miuraWeight_succ a lam s (j + 1)
  have e2 := one_sub_mul_miuraWeight_succ_succ a lam s j
  have c : C (a * (((j + 1 : ℕ) : R) + lam - (s + 1))) = C (a * (j : R)) + C (a * (lam - s)) := by
    rw [← map_add]; congr 1; push_cast; ring
  rw [c] at e1
  refine PowerSeries.X_mul_cancel ?_
  rw [PowerSeries.smul_eq_C_mul, map_neg]
  linear_combination e2 - e1

/-- **The shift of the column index**: `γₛ(j+m) = ∑ₖ C(-m,k) aᵏ [λ-s]ₖ γₛ₊ₖ(j)`. In a fixed degree `n` of `x` the sum is
finite, because `γₛ₊ₖ = O(xˢ⁺ᵏ)`. -/
theorem coeff_miuraWeight_add [Algebra ℚ R] (n : ℕ) : ∀ (m N s j : ℕ), n < s + N →
    coeff n (miuraWeight a lam s (j + m)) = ∑ k ∈ range N,
      genChoose (-(m : R)) k * a ^ k * descPoch (lam - s) k * coeff n (miuraWeight a lam (s + k) j) := by
  intro m
  induction m with
  | zero =>
    intro N s j h
    cases N with
    | zero => rw [coeff_miuraWeight_of_lt a lam _ (by omega : n < s), Finset.range_zero, Finset.sum_empty]
    | succ N =>
      rw [Finset.sum_range_succ', Finset.sum_eq_zero, zero_add]
      · simp
      · intro k _
        rw [Nat.cast_zero, neg_zero, genChoose_zero_succ, zero_mul, zero_mul, zero_mul]
  | succ m ihm =>
    intro N
    induction N with
    | zero =>
      intro s j h
      rw [coeff_miuraWeight_of_lt a lam _ (by omega : n < s), Finset.range_zero, Finset.sum_empty]
    | succ N ihN =>
      intro s j h
      -- the difference equation, with the expansions of `γₛ(j+m)` and of `γₛ₊₁(j+m+1)`
      have e := congrArg (coeff n) (miuraWeight_succ_sub a lam s (j + m))
      rw [map_sub, PowerSeries.coeff_smul, smul_eq_mul, ihm (N + 1) s j h, add_assoc j m 1,
        ihN (s + 1) j (by omega), Finset.sum_range_succ', Finset.mul_sum] at e
      have key : ∀ k ∈ range N, genChoose (-((m + 1 : ℕ) : R)) (k + 1) * a ^ (k + 1) * descPoch (lam - s) (k + 1) *
          coeff n (miuraWeight a lam (s + (k + 1)) j) =
          genChoose (-(m : R)) (k + 1) * a ^ (k + 1) * descPoch (lam - s) (k + 1) *
            coeff n (miuraWeight a lam (s + (k + 1)) j) +
          -(a * (lam - s)) * (genChoose (-((m + 1 : ℕ) : R)) k * a ^ k * descPoch (lam - (s + 1 : ℕ)) k *
            coeff n (miuraWeight a lam (s + 1 + k) j)) := by
        intro k _
        have p := genChoose_succ_succ (-((m + 1 : ℕ) : R)) k
        rw [show -((m + 1 : ℕ) : R) + 1 = -(m : R) by push_cast; ring] at p
        rw [← p, descPoch_succ_left, show lam - ((s + 1 : ℕ) : R) = lam - s - 1 by push_cast; ring,
          show s + 1 + k = s + (k + 1) by omega]
        ring
      rw [Finset.sum_range_succ', Finset.sum_congr rfl key, Finset.sum_add_distrib, ← e]
      simp only [genChoose_zero_right]
      ring

/-- **The shift of the column index by one**: `γₛ(j+1) = (1 - aλx) γₛ(j)'`, where `f'(x) = f(x/(1-ax))`. -/
theorem miuraWeight_succ_eq (s j : ℕ) :
    miuraWeight a lam s (j + 1) = (1 - C (a * lam) * X) * shiftSubst R a (miuraWeight a lam s j) := by
  have hv := shiftVar_eq a
  induction s with
  | zero =>
    induction j with
    | zero =>
      have e := one_sub_mul_miuraWeight_zero_succ a lam 0
      rw [miuraWeight_zero_zero] at e ⊢
      rw [shiftSubst_one]
      simpa using e
    | succ j ih =>
      have e1 := one_sub_mul_miuraWeight_zero_succ a lam (j + 1)
      have e2 := congrArg (shiftSubst R a) (one_sub_mul_miuraWeight_zero_succ a lam j)
      rw [shiftSubst_mul, shiftSubst_mul, shiftSubst_one_sub, shiftSubst_one_sub] at e2
      refine one_sub_mul_cancel (c := a * ((j + 1 : ℕ) : R)) ?_
      rw [e1]
      simp only [Nat.cast_add, Nat.cast_one, map_mul, map_add, map_one, map_natCast] at e2 ih ⊢
      linear_combination (1 - C a * (j + 1 + C lam) * X) * ih -
        ((1 - C a * C lam * X) * (1 - C a * X)) * e2 - (1 - C a * C lam * X) *
          (C a * j * shiftSubst R a (miuraWeight a lam 0 (j + 1)) -
            C a * (j + C lam) * shiftSubst R a (miuraWeight a lam 0 j)) * hv
  | succ s ih =>
    have e1 := one_sub_mul_miuraWeight_succ a lam s (j + 1)
    have e2 := congrArg (shiftSubst R a) (one_sub_mul_miuraWeight_succ a lam s j)
    rw [shiftSubst_mul, shiftSubst_mul, shiftSubst_one_sub, shiftSubst_X] at e2
    refine one_sub_mul_cancel (c := a * (((j + 1 : ℕ) : R) + lam - (s + 1))) ?_
    rw [e1, ih]
    simp only [Nat.cast_add, Nat.cast_one, map_mul, map_add, map_sub, map_one, map_natCast] at e2 ⊢
    linear_combination (-(1 - C a * C lam * X) * (1 - C a * X)) * e2 - (1 - C a * C lam * X) *
      (shiftSubst R a (miuraWeight a lam s j) + C a * (j + C lam - (s + 1)) *
        shiftSubst R a (miuraWeight a lam (s + 1) j)) * hv

/-- **The weights and the commutator with the current**:
`-(λ-s) γₛ₊₁(j+1) = (γₛ(j)' - γₛ(j))/a - λx γₛ(j)'`, where `f'(x) = f(x/(1-ax))`. -/
theorem shiftDeriv_miuraWeight (s j : ℕ) :
    shiftDeriv R a (miuraWeight a lam s j) = C lam * X * shiftSubst R a (miuraWeight a lam s j) -
      C (lam - s) * miuraWeight a lam (s + 1) (j + 1) := by
  have hv := shiftVar_eq a
  induction s with
  | zero =>
    induction j with
    | zero =>
      have e := one_sub_mul_miuraWeight_succ_succ a lam 0 0
      rw [miuraWeight_zero_zero] at e ⊢
      rw [shiftSubst_one, shiftDeriv_one]
      simp only [Nat.cast_zero, mul_zero, map_zero, zero_mul, sub_zero, one_mul, mul_one] at e ⊢
      rw [e, sub_self]
    | succ j ih =>
      have w := miuraWeight_succ_eq a lam 0 j
      have e2 := congrArg (shiftSubst R a) (one_sub_mul_miuraWeight_zero_succ a lam j)
      have d := congrArg (shiftDeriv R a) (one_sub_mul_miuraWeight_zero_succ a lam j)
      rw [shiftSubst_mul, shiftSubst_mul, shiftSubst_one_sub, shiftSubst_one_sub] at e2
      rw [shiftDeriv_mul, shiftDeriv_mul, shiftDeriv_one_sub, shiftDeriv_one_sub] at d
      have h1 := one_sub_mul_miuraWeight_succ a lam 0 (j + 1)
      have h2 := one_sub_mul_miuraWeight_succ_succ a lam 0 (j + 1)
      refine one_sub_mul_cancel (c := a * j) (one_sub_mul_cancel (c := a * ((j + 1 : ℕ) : R)) ?_)
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add, map_mul, map_add, map_sub, map_one, map_natCast,
        sub_zero] at w e2 d h1 h2 ih ⊢
      -- the relation between the weights in the columns `j` and `j + 1` after the substitution
      have ε : (1 - C a * ((j : PowerSeries R) + 1) * X) * shiftSubst R a (miuraWeight a lam 0 (j + 1)) =
          (1 - C a * ((j : PowerSeries R) + 1 + C lam) * X) * shiftSubst R a (miuraWeight a lam 0 j) := by
        linear_combination (1 - C a * X) * e2 + (C a * j * shiftSubst R a (miuraWeight a lam 0 (j + 1)) -
          C a * (j + C lam) * shiftSubst R a (miuraWeight a lam 0 j)) * hv
      linear_combination (1 - C a * ((j : PowerSeries R) + 1) * X) * d +
        ((1 - C a * ((j : PowerSeries R) + 1) * X) * (1 - C a * (j + C lam) * X)) * ih +
        ((1 - C a * j * X) * C lam) * h2 - ((1 - C a * ((j : PowerSeries R) + 1) * X) * C lam) * h1 +
        (X * (C a * j * shiftVar a - (1 - C a * j * X) * C lam)) * ε + (C a * C lam * X ^ 2) * w -
        (C a * C lam * X * shiftSubst R a (miuraWeight a lam 0 j)) * hv
  | succ s ih =>
    have w := miuraWeight_succ_eq a lam (s + 1) j
    have e2 := congrArg (shiftSubst R a) (one_sub_mul_miuraWeight_succ a lam s j)
    have d := congrArg (shiftDeriv R a) (one_sub_mul_miuraWeight_succ a lam s j)
    rw [shiftSubst_mul, shiftSubst_mul, shiftSubst_one_sub, shiftSubst_X] at e2
    rw [shiftDeriv_mul, shiftDeriv_mul, shiftDeriv_one_sub, shiftDeriv_X] at d
    have h2 := one_sub_mul_miuraWeight_succ a lam (s + 1) (j + 1)
    refine one_sub_mul_cancel (c := a * (j + lam - (s + 1))) ?_
    simp only [Nat.cast_add, Nat.cast_one, map_mul, map_add, map_sub, map_one, map_natCast] at w e2 d h2 ih ⊢
    linear_combination d + X * ih + (C lam - s - 1) * h2 - X * w - (X + C lam * X * (1 - C a * X)) * e2 -
      C lam * X * (shiftSubst R a (miuraWeight a lam s j) +
        C a * (j + C lam - (s + 1)) * shiftSubst R a (miuraWeight a lam (s + 1) j)) * hv

end Weights

/-! ### Finite sums -/

section Sums

/-- Summation over a triangle, by diagonals and by rows. -/
theorem sum_triangle {B : Type*} [AddCommMonoid B] (n : ℕ) (f : ℕ → ℕ → B) :
    ∑ s ∈ range n, ∑ l ∈ range (s + 1), f (s - l) l = ∑ s ∈ range n, ∑ l ∈ range (n - s), f s l := by
  rw [← Finset.sum_range_diag_flip n f]
  refine Finset.sum_congr rfl fun s _ => ?_
  refine (Finset.sum_congr rfl fun l hl => ?_).trans (Finset.sum_flip fun k => f k (s - k))
  rw [Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))]

/-- A finite linear combination of locally finite sums. -/
theorem sum_smul_finiteSum {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (S : Finset ℕ) (c : ℕ → R)
    {g : ℕ → ℕ → M} (hg : ∀ s ∈ S, ∃ N, ∀ m, N ≤ m → g s m = 0) :
    ∑ s ∈ S, c s • finiteSum (g s) = finiteSum fun m => ∑ s ∈ S, c s • g s m := by
  rw [finiteSum_sum S fun s hs => ?_]
  · exact Finset.sum_congr rfl fun s hs => (finiteSum_smul _ (hg s hs)).symm
  · obtain ⟨N, hN⟩ := hg s hs
    exact ⟨N, fun m hm => by rw [hN m hm, smul_zero]⟩

end Sums

/-! ### The matrix elements of the Miura operator -/

section Rho

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The coefficient `ρ k i j = ∑ₛ [xᵏ]γₛ(j) · (tₛ)ᵢ₋ⱼ` of `xᵏ` in the matrix elements of the Miura operator. -/
def laxRho (a lam : R) (U : ℕ → ℤ → Module.End R M) (k i j : ℕ) : Module.End R M :=
  ∑ s ∈ Finset.range (k + 1), PowerSeries.coeff k (miuraWeight a lam s j) • U s ((i : ℤ) - j)

variable {a lam : R} {J : ℤ → Module.End R M} {U : ℕ → ℤ → Module.End R M}

/-- The matrix elements `ρ k i j` on a vector. -/
theorem laxRho_apply (k i j : ℕ) (v : M) : laxRho a lam U k i j v =
    ∑ s ∈ range (k + 1), coeff k (miuraWeight a lam s j) • U s ((i : ℤ) - j) v := by
  simp only [laxRho, LinearMap.sum_apply, LinearMap.smul_apply]

/-- The columns of the Miura operator are finite. -/
theorem laxRho_fin (h : ∀ s, Smooth (U s)) (k j : ℕ) (v : M) : ∃ N, ∀ i, N ≤ i → laxRho a lam U k i j v = 0 := by
  obtain ⟨N, hN⟩ := Smooth.exists_bound h (k + 1) v
  refine ⟨N + j, fun i hi => ?_⟩
  rw [laxRho_apply]
  exact Finset.sum_eq_zero fun s hs => by rw [hN s (Finset.mem_range.mp hs) _ (by omega), smul_zero]

/-- The constant term of the Miura operator is the identity. -/
theorem laxRho_zero (h0 : ∀ n : ℤ, U 0 n = if n = 0 then 1 else 0) (i j : ℕ) :
    laxRho a lam U 0 i j = if i = j then 1 else 0 := by
  rw [laxRho, Finset.sum_range_one, coeff_zero_miuraWeight_zero, one_smul, h0]
  by_cases h : i = j
  · rw [ite_eq_left h, ite_eq_left (by omega)]
  · rw [ite_eq_right h, ite_eq_right (by omega)]

/-- The matrix elements as power series. -/
theorem laxRho_series (i j : ℕ) : (PowerSeries.mk fun k => laxRho a lam U k i j) =
    fieldSeries (fun s => U s ((i : ℤ) - j)) fun s => miuraWeight a lam s j := rfl

/-- `γₛ(j) = O(xˢ)`. -/
theorem orderGe_miuraWeight (a lam : R) (j : ℕ) : OrderGe fun s => miuraWeight a lam s j :=
  fun _ _ h => coeff_miuraWeight_of_lt a lam j h

/-- **Neighbouring rows and columns**: `ρ_{i+1,j+1} = (1 - aλx) ρ_{ij}'`, where `f'(x) = f(x/(1 - ax))`. -/
theorem laxRho_shift (i j : ℕ) : (PowerSeries.mk fun k => laxRho a lam U k (i + 1) (j + 1)) =
    (1 - (a * lam) • X) * shiftSubst _ a (PowerSeries.mk fun k => laxRho a lam U k i j) := by
  have e : ((i + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ) = i - j := by push_cast; ring
  rw [laxRho_series, laxRho_series, twist_fieldSeries _ _ (orderGe_miuraWeight a lam j), sub_mul, one_mul,
    X_mul_fieldSeries _ _ (orderGe_twist (orderGe_miuraWeight a lam j) _), fieldSeries_sub, e]
  congr 1
  funext s
  rw [miuraWeight_succ_eq, sub_mul, one_mul]

/-- **The commutator with `J₁`**: `[J₁, ρ_{i,j+1}] = (ρ_{ij}' - ρ_{ij})/a - λx ρ_{ij}'`. -/
theorem laxRho_lie_J_one (h0 : ∀ n : ℤ, U 0 n = if n = 0 then 1 else 0)
    (h1 : ∀ (s : ℕ) (n : ℤ), ⁅J 1, U (s + 1) n⁆ = (-(lam - s)) • U s (n + 1)) (i j : ℕ) :
    (PowerSeries.mk fun k => ⁅J 1, laxRho a lam U k i (j + 1)⁆) =
      shiftDeriv _ a (PowerSeries.mk fun k => laxRho a lam U k i j) -
        (lam • X) * shiftSubst _ a (PowerSeries.mk fun k => laxRho a lam U k i j) := by
  have e : (i : ℤ) - ((j + 1 : ℕ) : ℤ) + 1 = i - j := by push_cast; ring
  have hz : ∀ n : ℤ, ⁅J 1, U 0 n⁆ = 0 := fun n => by
    rw [h0]
    split
    · rw [Ring.lie_def, mul_one, one_mul, sub_self]
    · rw [lie_zero]
  rw [laxRho_series, twist_fieldSeries _ _ (orderGe_miuraWeight a lam j),
    twist_fieldSeries _ _ (orderGe_miuraWeight a lam j),
    X_mul_fieldSeries _ _ (orderGe_twist (orderGe_miuraWeight a lam j) _),
    fieldSeries_sub]
  ext1 k
  rw [PowerSeries.coeff_mk, coeff_fieldSeries, laxRho, lie_sum, Finset.sum_range_succ', lie_smul, hz, smul_zero,
    add_zero, Finset.sum_range_succ]
  have hk : coeff k (miuraWeight a lam (k + 1) (j + 1)) = 0 := coeff_miuraWeight_of_lt a lam _ (Nat.lt_succ_self k)
  have e1 : ∀ s, shiftDeriv R a (miuraWeight a lam s j) - C lam * X * shiftSubst R a (miuraWeight a lam s j) =
      -(C (lam - s) * miuraWeight a lam (s + 1) (j + 1)) := fun s => by rw [shiftDeriv_miuraWeight]; ring
  rw [e1, map_neg, PowerSeries.coeff_C_mul, hk, mul_zero, neg_zero, zero_smul, add_zero]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [lie_smul, h1, e, e1, map_neg, PowerSeries.coeff_C_mul, smul_smul]
  congr 1; ring

end Rho

/-! ### The Lax equation -/

section Lax

variable {R M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M]
  {a b lam : R} {J : ℤ → Module.End R M} {t : Module.End R M} {U : ℕ → ℤ → Module.End R M}

/-- The terms of `[t, ρ k i j]` without the current. By the recursion
`[xᵏ⁺¹]γₛ₊₁(j) = a(j+λ-s-1)[xᵏ]γₛ₊₁(j) + [xᵏ]γₛ(j)` they are a combination of `ρ (k+1) i j` and `ρ k i j`. -/
theorem laxRho_linear (h0 : ∀ n : ℤ, U 0 n = if n = 0 then 1 else 0) (k i j : ℕ) (v : M) {n : ℤ}
    (hn : (i : ℤ) - j = n) :
    ∑ s ∈ range (k + 1), coeff k (miuraWeight a lam s j) •
      ((-(n : R)) • U (s + 1) n v + (a * (n * (s + half R * (n - 1)))) • U s n v) =
      ((j : R) - i) • laxRho a lam U (k + 1) i j v -
        (a * lam * (j - i) + half R * a * (j * (j - 1) - i * (i - 1))) • laxRho a lam U k i j v := by
  have h2 := two_mul_half (R := R)
  have hn' : (n : R) = (i : R) - j := by rw [← hn]; push_cast; rfl
  have z : (n : R) • U 0 n v = 0 := by
    rw [h0]
    split
    · rename_i h; rw [h, Int.cast_zero, zero_smul]
    · rw [LinearMap.zero_apply, smul_zero]
  -- the difference of the two sides is the telescoping sum of `G (s + 1) - G s`
  let G : ℕ → M := fun s => ((n : R) * (a * (j + lam - s)) * coeff k (miuraWeight a lam s j)) • U s n v
  have hG : ∑ s ∈ range (k + 1), (G (s + 1) - G s) = 0 := by
    have e : G (k + 1) - G 0 = -((a * (j + lam) * coeff k (miuraWeight a lam 0 j)) • ((n : R) • U 0 n v)) := by
      simp only [G]
      rw [coeff_miuraWeight_of_lt a lam j (Nat.lt_succ_self k), mul_zero, zero_smul, zero_sub, Nat.cast_zero, sub_zero]
      module
    rw [Finset.sum_range_sub, e, z, smul_zero, neg_zero]
  have hr : ((j : R) - i) • laxRho a lam U (k + 1) i j v = ∑ s ∈ range (k + 1),
      (-(n : R)) • coeff (k + 1) (miuraWeight a lam (s + 1) j) • U (s + 1) n v := by
    rw [show (j : R) - i = -(n : R) by rw [hn']; ring, laxRho_apply, Finset.sum_range_succ', hn, smul_add,
      smul_comm (-(n : R)) _ (U 0 n v), neg_smul (n : R) (U 0 n v), z, neg_zero, smul_zero, add_zero, Finset.smul_sum]
  rw [hr, laxRho_apply, hn, Finset.smul_sum, ← Finset.sum_sub_distrib, ← sub_eq_zero, ← Finset.sum_sub_distrib, ← hG]
  refine Finset.sum_congr rfl fun s _ => ?_
  have c1 := coeff_succ_miuraWeight_succ a lam k s j
  have c2 : a * ((n : R) * (s + half R * (n - 1))) =
      -(a * lam * (j - i) + half R * a * (j * (j - 1) - i * (i - 1))) - (n : R) * (a * (j + lam - s)) := by
    rw [hn']; linear_combination (-((i : R) - j) * a * j) * h2
  simp only [G]
  rw [c1, c2]
  push_cast
  module

/-- The terms of `[t, ρ k i j]` with the current, for one value `m + 1` of the mode number. The sum over `l` comes from
the poles of the operator product; it shifts the column index by `coeff_miuraWeight_add`. -/
theorem laxRho_quadratic (A : Module.End R M) (k i j m : ℕ) (v w : M) :
    ∑ s ∈ range (k + 1), coeff k (miuraWeight a lam s j) • (A (U s ((i : ℤ) - j + (m + 1)) v) -
      ∑ l ∈ range (s + 1), (genChoose (-((m : R) + 1)) l * a ^ l * descPoch (lam - s + l) l) •
        U (s - l) ((i : ℤ) - j - (m + 1)) w) =
      A (laxRho a lam U k (i + (m + 1)) j v) - laxRho a lam U k i (j + (m + 1)) w := by
  have h1 : A (laxRho a lam U k (i + (m + 1)) j v) = ∑ s ∈ range (k + 1),
      coeff k (miuraWeight a lam s j) • A (U s ((i : ℤ) - j + (m + 1)) v) := by
    rw [laxRho_apply, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul, show ((i + (m + 1) : ℕ) : ℤ) - j = (i : ℤ) - j + (m + 1) by push_cast; ring]
  let f : ℕ → ℕ → M := fun s l => (genChoose (-((m : R) + 1)) l * a ^ l * descPoch (lam - s) l *
    coeff k (miuraWeight a lam (s + l) j)) • U s ((i : ℤ) - j - (m + 1)) w
  have h2 : laxRho a lam U k i (j + (m + 1)) w = ∑ s ∈ range (k + 1), ∑ l ∈ range (s + 1), f (s - l) l := by
    rw [sum_triangle, laxRho_apply]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs := Finset.mem_range.mp hs
    rw [coeff_miuraWeight_add a lam k (m + 1) (k + 1 - s) s j (by omega), Finset.sum_smul, Nat.cast_add, Nat.cast_one,
      show (i : ℤ) - ((j + (m + 1) : ℕ) : ℤ) = (i : ℤ) - j - (m + 1) by push_cast; ring]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [smul_sub, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl : l ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  simp only [f]
  rw [Nat.sub_add_cancel hl, Nat.cast_sub hl, smul_smul, mul_comm (coeff k _),
    show lam - ((s : R) - l) = lam - s + l by ring]

/-- **The Lax equation** for the matrix elements of the Miura operator. -/
theorem MiuraModes.lax (h : MiuraModes a b lam J t U) (k i j : ℕ) (v : M) :
    ⁅t, laxRho a lam U k i j⁆ v = ((j : R) - i) • laxRho a lam U (k + 1) i j v -
      (a * lam * (j - i) + half R * a * (j * (j - 1) - i * (i - 1))) • laxRho a lam U k i j v -
        b • finiteSum fun m : ℕ => ((m : R) + 1) • (J (-((m : ℤ) + 1)) (laxRho a lam U k (i + (m + 1)) j v) -
          laxRho a lam U k i (j + (m + 1)) (J (m + 1) v)) := by
  obtain ⟨N₁, hN₁⟩ := Smooth.exists_bound h.smooth_U (k + 1) v
  obtain ⟨N₂, hN₂⟩ := h.smooth v
  -- the terms with the current in `[t, U s (i - j)]`, and their support
  let g : ℕ → ℕ → M := fun s m => ((m : R) + 1) • (J (-((m : ℤ) + 1)) (U s ((i : ℤ) - j + (m + 1)) v) -
    ∑ l ∈ range (s + 1), (genChoose (-((m : R) + 1)) l * a ^ l * descPoch (lam - s + l) l) •
      U (s - l) ((i : ℤ) - j - (m + 1)) (J (m + 1) v))
  have hg : ∀ s ∈ range (k + 1), ∃ N, ∀ m, N ≤ m → g s m = 0 := by
    refine fun s hs => ⟨N₁ + N₂ + j, fun m hm => ?_⟩
    simp only [g]
    rw [hN₁ s (Finset.mem_range.mp hs) _ (by omega), hN₂ _ (by omega), map_zero, zero_sub, Finset.sum_eq_zero, neg_zero,
      smul_zero]
    intro l _
    rw [map_zero, smul_zero]
  calc ⁅t, laxRho a lam U k i j⁆ v
      = ∑ s ∈ range (k + 1), coeff k (miuraWeight a lam s j) • ⁅t, U s ((i : ℤ) - j)⁆ v := by
        rw [laxRho, lie_sum, LinearMap.sum_apply]
        exact Finset.sum_congr rfl fun s _ => by rw [lie_smul, LinearMap.smul_apply]
    _ = ∑ s ∈ range (k + 1), coeff k (miuraWeight a lam s j) •
          ((-(((i : ℤ) - j : ℤ) : R)) • U (s + 1) ((i : ℤ) - j) v +
            (a * ((((i : ℤ) - j : ℤ) : R) * (s + half R * ((((i : ℤ) - j : ℤ) : R) - 1)))) • U s ((i : ℤ) - j) v) -
        b • ∑ s ∈ range (k + 1), coeff k (miuraWeight a lam s j) • finiteSum (g s) := by
        rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [h.lie_t, smul_sub, smul_comm b]
    _ = _ := by
        rw [laxRho_linear h.zero k i j v rfl, sum_smul_finiteSum _ _ hg]
        congr 2
        refine finiteSum_congr fun m => ?_
        rw [← laxRho_quadratic, Finset.smul_sum]
        exact Finset.sum_congr rfl fun s _ => smul_comm _ _ _

/-- **The matrix elements of the Miura operator satisfy the Lax equation**, and the relations with the shift of rows and
columns and with `J₁`. -/
theorem MiuraModes.laxData (h : MiuraModes a b lam J t U) : LaxData a b lam J t (laxRho a lam U) where
  smooth := h.smooth
  fin := laxRho_fin h.smooth_U
  one := laxRho_zero h.zero
  lax := h.lax
  shift := laxRho_shift
  lie_J_one := laxRho_lie_J_one h.zero h.lie_J_one

/-- **The conserved quantities**: `b ψ_n` commutes with `t` for all `n`. -/
theorem MiuraModes.conserved (h : MiuraModes a b lam J t U) (n : ℕ) :
    b • ⁅t, psiMode t (J (-1)) (-J 1) n⁆ = 0 := h.laxData.conserved n

end Lax

end W1Infinity.Yangian
