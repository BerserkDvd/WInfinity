module

public import W1Infinity.Foundation.Configuration
public import W1Infinity.Foundation.PolynomialExpansion

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Expansion of rational functions

`expand : ConfigRing n R → Ser R n` is the expansion of rational functions of `x₀, …, x_{n-1}` with poles on
the diagonals in the region `|x₀| < |x₁| < ⋯ < |x_{n-1}|`. It is a ring homomorphism that commutes with the
partial derivatives (`expand_pderiv`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.Configuration
open Ser

universe u v

variable {R : Type u} [CommRing R] {n : ℕ}

theorem isUnit_polyExpand_vandermonde : IsUnit (polyExpand R n (vandermonde n R)) := by
  have h : ∀ s : Finset (Fin n × Fin n), s ⊆ orderedPairs n →
      IsUnit (polyExpand R n (∏ p ∈ s, (MvPolynomial.X p.1 - MvPolynomial.X p.2))) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; rw [Finset.prod_empty, map_one]; exact isUnit_one
    | insert p s hp ih =>
      intro hs
      rw [Finset.prod_insert hp, map_mul, map_sub, polyExpand_X, polyExpand_X]
      exact (isUnit_x_sub_x (mem_orderedPairs.mp (hs (Finset.mem_insert_self p s)))).mul
        (ih fun q hq => hs (Finset.mem_insert_of_mem hq))
  exact h _ (Finset.Subset.refl _)

/-- **Expansion of rational functions** in the region `|x₀| < |x₁| < ⋯`. -/
def expand (R : Type u) [CommRing R] (n : ℕ) : ConfigRing n R →+* Ser R n :=
  IsLocalization.Away.lift (vandermonde n R) isUnit_polyExpand_vandermonde

theorem expand_toConfig (p : MvPolynomial (Fin n) R) :
    expand R n (ConfigRing.toConfig p) = polyExpand R n p :=
  IsLocalization.Away.lift_eq _ _ _

theorem expand_z (i : Fin n) : expand R n (ConfigRing.z i) = x i := by
  rw [ConfigRing.z, expand_toConfig, polyExpand_X]

theorem expand_algebraMap (r : R) : expand R n (algebraMap R (ConfigRing n R) r) = const R n r := by
  have h : algebraMap R (ConfigRing n R) r = ConfigRing.toConfig (MvPolynomial.C r) :=
    (AlgHom.commutes ConfigRing.toConfig r).symm
  rw [h, expand_toConfig, polyExpand_C]

theorem expand_smul (r : R) (f : ConfigRing n R) : expand R n (r • f) = const R n r * expand R n f := by
  rw [Algebra.smul_def, map_mul, expand_algebraMap]

/-- The expansion of `1/(xᵢ - xⱼ)²`. -/
theorem expand_invDiff_sq (i j : Fin n) : expand R n (ConfigRing.invDiff0 i j ^ 2) = invSq i j := by
  have key : ∀ {i j : Fin n}, i < j → expand R n (ConfigRing.invDiff0 i j ^ 2) = invSq i j := by
    intro i j hij
    have h1 := congrArg (expand R n) (ConfigRing.z_sub_z_mul_invDiff0 (𝕜 := R) i j)
    rw [ite_eq_right hij.ne, map_mul, map_sub, expand_z, expand_z, map_one] at h1
    have h2 := sq_mul_invSq (R := R) hij
    rw [map_pow]
    -- both sides are inverse to `(xᵢ - xⱼ)²`
    have h3 : (x i - x j) ^ 2 * expand R n (ConfigRing.invDiff0 i j) ^ 2 = 1 := by
      rw [← mul_pow, h1, one_pow]
    linear_combination (-(expand R n (ConfigRing.invDiff0 i j) ^ 2)) * h2 + invSq i j * h3
  rcases lt_trichotomy i j with h | h | h
  · exact key h
  · subst h
    rw [ConfigRing.invDiff0_self, zero_pow (by omega), map_zero]
    clear key
    induction n with
    | zero => exact i.elim0
    | succ n ih =>
      induction i using Fin.cases with
      | zero => rfl
      | succ i => rw [invSq_succ_succ, ← ih i, map_zero]
  · rw [ConfigRing.invDiff0_swap j i, neg_sq, key h, invSq_comm]

/-- The expansion commutes with the partial derivatives. -/
theorem expand_pderiv (i : Fin n) (f : ConfigRing n R) :
    expand R n (ConfigRing.pderiv i f) = D i (expand R n f) := by
  -- polynomials
  have hp : ∀ p : MvPolynomial (Fin n) R, expand R n (ConfigRing.pderiv i (ConfigRing.toConfig p)) =
      D i (expand R n (ConfigRing.toConfig p)) := by
    intro p
    rw [ConfigRing.pderiv_toConfig, expand_toConfig, expand_toConfig]
    induction p using MvPolynomial.induction_on with
    | C r => rw [MvPolynomial.pderiv_C, map_zero, polyExpand_C, D_const]
    | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
    | mul_X p j hp =>
      rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, map_mul, D_mul, hp, polyExpand_X, D_x]
      congr 2
      by_cases h : i = j
      · subst h; rw [MvPolynomial.pderiv_X_self, map_one, ite_eq_left rfl]
      · rw [MvPolynomial.pderiv_X_of_ne (Ne.symm h), map_zero, ite_eq_right h]
  obtain ⟨k, p, hk⟩ := IsLocalization.Away.surj (vandermonde n R) f
  have hv : algebraMap (MvPolynomial (Fin n) R) (ConfigRing n R) (vandermonde n R) ^ k =
    ConfigRing.toConfig (vandermonde n R ^ k) := by rw [← map_pow]; rfl
  have hk' : f * ConfigRing.toConfig (vandermonde n R ^ k) = ConfigRing.toConfig p := by
    rw [← hv]; exact hk
  have h1 := congrArg (fun g => expand R n (ConfigRing.pderiv i g)) hk'
  have h2 := congrArg (fun g => D i (expand R n g)) hk'
  rw [(ConfigRing.pderiv i).leibniz, map_add, map_mul, map_mul, hp, hp] at h1
  rw [map_mul, D_mul] at h2
  have hu : IsUnit (expand R n (ConfigRing.toConfig (vandermonde n R ^ k))) := by
    rw [expand_toConfig, map_pow]; exact isUnit_polyExpand_vandermonde.pow k
  refine hu.mul_right_cancel ?_
  linear_combination h1 - h2

end W1Infinity
