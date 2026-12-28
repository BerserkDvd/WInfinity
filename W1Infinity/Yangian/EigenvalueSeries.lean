module

public import W1Infinity.Yangian.Substitution
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Products and spectral shifts of formal generating functions

Write the eigenvalues as coefficients of `1 + σ ∑ₙ pₙ u^(-n-1)`. Multiplication of two such series gives the
sequence `mulSeq` by the Cauchy product (`series_mulSeq`). The shift `u ↦ u - c` gives the sequence `shiftSeq`.
Indeed, in the variable `y = 1/u`, the substitution is `y ↦ y/(1 - cy)` (`one_add_shift_series`).
For a quotient of products of linear factors, `one_add_shift_series_of_prod` translates the roots and poles.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open Finset (range)

namespace Yangian

section Sequences

variable {R X : Type*} [CommRing R] [AddCommGroup X] [Module R X]

/-- The sequence `∑ₖ C(n,k) c^{n-k} x_k`. If `f(u) = ∑ₙ x_n u^{-n-1}`, then this is the sequence of `f(u - c)`. -/
def shiftSeq (c : R) (x : ℕ → X) (n : ℕ) : X := ∑ k ∈ range (n + 1), ((n.choose k : R) * c ^ (n - k)) • x k

/-- The first term does not change. -/
@[simp] theorem shiftSeq_zero (c : R) (x : ℕ → X) : shiftSeq c x 0 = x 0 := by simp [shiftSeq]

/-- Pascal's rule: the shift by `c` satisfies the recursion `x ↦ x_{·+1} + c x`. -/
theorem shiftSeq_succ (c : R) (x : ℕ → X) (n : ℕ) :
    shiftSeq c x (n + 1) = shiftSeq c (fun k => x (k + 1)) n + c • shiftSeq c x n := by
  unfold shiftSeq
  rw [Finset.sum_range_succ' _ (n + 1), Finset.smul_sum,
    Finset.sum_range_succ' (fun k => c • ((n.choose k : R) * c ^ (n - k)) • x k) n]
  have e1 : ∑ k ∈ range (n + 1), (((n + 1).choose (k + 1) : R) * c ^ (n + 1 - (k + 1))) • x (k + 1) =
      ∑ k ∈ range (n + 1), ((n.choose k : R) * c ^ (n - k)) • x (k + 1) +
        ∑ k ∈ range (n + 1), ((n.choose (k + 1) : R) * c ^ (n - k)) • x (k + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.choose_succ_succ, Nat.add_sub_add_right]
    push_cast; module
  rw [e1, Finset.sum_range_succ (fun k => ((n.choose (k + 1) : R) * c ^ (n - k)) • x (k + 1)),
    Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), Nat.cast_zero, zero_mul, zero_smul, add_zero, add_assoc]
  congr 2
  · refine Finset.sum_congr rfl fun k hk => ?_
    have e : n - k = n - (k + 1) + 1 := by have := Finset.mem_range.mp hk; omega
    rw [e, smul_smul, pow_succ]; congr 1; ring
  · rw [smul_smul]; congr 1; simp [pow_succ, mul_comm]

/-- The sequence of the product of two generating functions: if `f(u) = 1 + σ ∑ₙ p_n u^{-n-1}` and
`g(u) = 1 + σ ∑ₙ r_n u^{-n-1}`, then `f(u)g(u) = 1 + σ ∑ₙ (mulSeq σ p r)_n u^{-n-1}`. -/
def mulSeq (σ : R) (p r : ℕ → R) (n : ℕ) : R := p n + r n + σ * ∑ i ∈ range n, p i * r (n - 1 - i)

/-- The generating function of `mulSeq` in the variable `y = 1/u`. -/
theorem series_mulSeq (σ : R) (p r : ℕ → R) :
    psiSeries σ (mulSeq σ p r) = psiSeries σ p * psiSeries σ r := by
  have e : PowerSeries.X * PowerSeries.mk (mulSeq σ p r) = PowerSeries.X * PowerSeries.mk p +
      PowerSeries.X * PowerSeries.mk r +
        PowerSeries.C σ * ((PowerSeries.X * PowerSeries.mk p) * (PowerSeries.X * PowerSeries.mk r)) := by
    have e1 : PowerSeries.mk (mulSeq σ p r) = PowerSeries.mk p + PowerSeries.mk r +
        PowerSeries.C σ * (PowerSeries.X * (PowerSeries.mk p * PowerSeries.mk r)) := by
      ext n
      rw [map_add, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul,
        mulSeq]
      congr 2
      cases n with
      | zero => simp
      | succ n =>
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        simp [PowerSeries.coeff_mk]
    rw [e1]; ring
  rw [psiSeries, psiSeries, psiSeries, e]; ring

/-- A sequence `E_{j+1} = (T - θ)E_j` with `E₀ = A₀ + G₀`, where `(T - θ)A_j = A_{j+1} + σp_j G₀` and
`(T - θ)G_j = G_{j+1}`. -/
theorem eq_of_recursion {T : Module.End R X} {θ σ : R} {A G E : ℕ → X} {p : ℕ → R}
    (hA : ∀ j, T (A j) = θ • A j + A (j + 1) + (σ * p j) • G 0) (hG : ∀ j, T (G j) = θ • G j + G (j + 1))
    (h0 : E 0 = A 0 + G 0) (hE : ∀ j, E (j + 1) = T (E j) - θ • E j) (j : ℕ) :
    E j = A j + G j + σ • ∑ i ∈ range j, p i • G (j - 1 - i) := by
  induction j with
  | zero => rw [h0, Finset.range_zero, Finset.sum_empty, smul_zero, add_zero]
  | succ j ih =>
    have e : ∑ i ∈ range (j + 1), p i • G (j + 1 - 1 - i) = ∑ i ∈ range j, p i • G (j - 1 - i + 1) + p j • G 0 := by
      rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have : j - i = j - 1 - i + 1 := by have := Finset.mem_range.mp hi; omega
      rw [this]
    have e' : T (∑ i ∈ range j, p i • G (j - 1 - i)) =
        θ • ∑ i ∈ range j, p i • G (j - 1 - i) + ∑ i ∈ range j, p i • G (j - 1 - i + 1) := by
      rw [map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hG, smul_add, smul_comm]
    rw [hE, ih, map_add, map_add, map_smul, hA, hG, e, e']
    module

end Sequences

end Yangian

end W1Infinity

namespace W1Infinity.W1Inf

open Finset (range)

namespace SpectralShift
end SpectralShift

open SpectralShift

/-! ### The generating function of the eigenvalues

The generating function of a sequence `P` is `ψ(u) = 1 + c ∑_n P_n u^{-n-1}`, where `c = σ₃` in the application. It is a
power series in `y = 1/u`, and the shift `u ↦ u - p` is the substitution `y ↦ y/(1 - py)`. -/

section Series

open PowerSeries (C X)

variable {R : Type*} [CommRing R] (p : R)

/-- The series `y/(1 - py)` has no constant term. -/
theorem SpectralShift.constantCoeff_series : PowerSeries.constantCoeff (X * Yangian.invOneSub p) = 0 := by
  rw [map_mul, PowerSeries.constantCoeff_X, zero_mul]

/-- `(y/(1 - py))^{k+1} = ∑_n C(n,k) p^{n-k} y^{n+1}`. -/
theorem SpectralShift.coeff_pow_succ (n k : ℕ) :
    PowerSeries.coeff (n + 1) ((X * Yangian.invOneSub p) ^ (k + 1)) = (n.choose k : R) * p ^ (n - k) := by
  have h : ∀ n k : ℕ, PowerSeries.coeff (n + 1) ((X * Yangian.invOneSub p) ^ (k + 1)) =
      PowerSeries.coeff n ((X * Yangian.invOneSub p) ^ k) +
        p * PowerSeries.coeff n ((X * Yangian.invOneSub p) ^ (k + 1)) := fun n k => by
    have e : (X * Yangian.invOneSub p) ^ (k + 1) =
        X * ((X * Yangian.invOneSub p) ^ k + C p * (X * Yangian.invOneSub p) ^ (k + 1)) := by
      linear_combination ((X * Yangian.invOneSub p) ^ k * X) * Yangian.one_sub_mul_invOneSub p
    have e' := congrArg (PowerSeries.coeff (n + 1)) e
    rwa [PowerSeries.coeff_succ_X_mul, map_add, PowerSeries.coeff_C_mul] at e'
  induction n generalizing k with
  | zero =>
    rw [h, PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow,
      map_pow, constantCoeff_series, zero_pow (Nat.succ_ne_zero k), mul_zero, add_zero]
    cases k <;> simp
  | succ n ih =>
    rw [h, ih]
    cases k with
    | zero => simp [PowerSeries.coeff_one, pow_succ']
    | succ k =>
      rw [ih, Nat.choose_succ_succ, Nat.cast_add, Nat.add_sub_add_right]
      rcases Nat.lt_or_ge k n with hk | hk
      · rw [show n - k = n - (k + 1) + 1 by omega, pow_succ]
        ring
      · rw [Nat.succ_eq_add_one, Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_le hk), Nat.cast_zero, zero_mul, mul_zero]
        ring

/-- **The generating function of the shifted eigenvalues** is `ψ(u - p)`: if `P'_n = ∑_k C(n,k) p^{n-k} P_k`, then
`1 + c ∑_n P'_n y^{n+1}` is obtained from `1 + c ∑_n P_n y^{n+1}` by the substitution `y ↦ y/(1 - py)`. -/
theorem one_add_shift_series (c : R) (P : ℕ → R) :
    Yangian.psiSeries c (fun n => ∑ k ∈ range (n + 1), (n.choose k : R) * p ^ (n - k) * P k) =
      (Yangian.psiSeries c P).subst (X * Yangian.invOneSub p) := by
  have hq : PowerSeries.HasSubst (X * Yangian.invOneSub p) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_series p)
  have h : X * PowerSeries.mk (fun n => ∑ k ∈ range (n + 1), (n.choose k : R) * p ^ (n - k) * P k) =
      (X * PowerSeries.mk P).subst (X * Yangian.invOneSub p) := by
    ext n
    rw [PowerSeries.coeff_subst' hq]
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_X_mul, finsum_eq_zero_of_forall_eq_zero]
      rintro (_ | k)
      · rw [PowerSeries.coeff_zero_X_mul, zero_smul]
      · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, constantCoeff_series, zero_pow (Nat.succ_ne_zero k),
          smul_zero]
    | succ n =>
      rw [finsum_eq_finsetSum_of_support_subset (s := range (n + 2)), Finset.sum_range_succ',
        PowerSeries.coeff_zero_X_mul, zero_smul, add_zero, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, coeff_pow_succ, smul_eq_mul, mul_comm]
      · refine Function.support_subset_iff'.mpr fun k hk => ?_
        have hk : n + 2 ≤ k := by simpa using hk
        obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        rw [coeff_pow_succ, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul, smul_zero]
  rw [Yangian.psiSeries, Yangian.psiSeries, h, ← PowerSeries.coe_substAlgHom hq, map_add, map_one,
    ← PowerSeries.smul_eq_C_mul, ← PowerSeries.smul_eq_C_mul, map_smul]

/-- **The shift moves the zeros and the poles of `ψ(u)` by `p`**: if `ψ(u) = ∏ᵢ (u - aᵢ)/(u - bᵢ)`, then
`ψ(u - p) = ∏ᵢ (u - aᵢ - p)/(u - bᵢ - p)`. In terms of `y = 1/u` the factors are `1 - aᵢy` and `1 - bᵢy`. -/
theorem one_add_shift_series_of_prod {ι : Type*} (s : Finset ι) (b a : ι → R) (c : R) (P : ℕ → R)
    (h : Yangian.psiSeries c P * ∏ i ∈ s, (1 - C (b i) * X) = ∏ i ∈ s, (1 - C (a i) * X)) :
    Yangian.psiSeries c (fun n => ∑ k ∈ range (n + 1), (n.choose k : R) * p ^ (n - k) * P k) *
      ∏ i ∈ s, (1 - C (b i + p) * X) = ∏ i ∈ s, (1 - C (a i + p) * X) := by
  have hq : PowerSeries.HasSubst (X * Yangian.invOneSub p) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_series p)
  have h1 : ∀ a : R, PowerSeries.substAlgHom hq (1 - C a * X) = (1 - C (a + p) * X) * Yangian.invOneSub p := fun a => by
    rw [map_sub, map_one, ← PowerSeries.smul_eq_C_mul, map_smul, PowerSeries.substAlgHom_X, PowerSeries.smul_eq_C_mul,
      map_add]
    linear_combination -Yangian.one_sub_mul_invOneSub p
  have h2 := congrArg (PowerSeries.substAlgHom hq) h
  simp only [map_mul, map_prod, h1, Finset.prod_mul_distrib, Finset.prod_const] at h2
  rw [PowerSeries.coe_substAlgHom hq, ← one_add_shift_series] at h2
  have hu : IsUnit (Yangian.invOneSub p) :=
    .of_mul_eq_one (1 - C p * X) (by rw [mul_comm, Yangian.one_sub_mul_invOneSub])
  rwa [← mul_assoc, (hu.pow s.card).mul_left_inj] at h2

end Series

end W1Infinity.W1Inf
