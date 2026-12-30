module

public import VertexAlgebraTools.Series.RationalFunctions
public import VertexAlgebraTools.Series.PolynomialExpansion

import Mathlib.Tactic.LinearCombination

/-!
# Expansion of rational functions

`expand : ConfigRing n R → Ser R n` is the expansion of rational functions of `x₀, …, x_{n-1}` with poles on
the diagonals in the region `|x₀| < |x₁| < ⋯ < |x_{n-1}|`. It is a ring homomorphism that commutes with the
partial derivatives (`expand_pderiv`). Here `ratDeriv i` is the partial derivative `∂ᵢ` as an additive map.

*Source.* For rational functions with complex coefficients and arbitrary denominators this map, and its compatibility
with the partial derivatives, are in H. Li, arXiv:math/0404110, Adv. Math. 202 (2006), 232–286, (2.3)–(2.5) and the text
after (2.7).
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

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
  by_cases h : i = j
  · rw [h, ConfigRing.invDiff0_self, zero_pow two_ne_zero, map_zero, invSq_self]
  · refine eq_invSq h ?_
    rw [← expand_z, ← expand_z, ← map_sub, ← map_pow, ← map_mul, ← mul_pow, ConfigRing.z_sub_z_mul_invDiff0,
      ite_eq_right h, one_pow, map_one]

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

/-- The partial derivatives of rational functions, as additive maps. -/
def ratDeriv (i : Fin n) : ConfigRing n R →+ ConfigRing n R := (ConfigRing.pderiv i).toLinearMap.toAddMonoidHom

/-- The expansion of rational functions commutes with the partial derivatives. -/
theorem expand_ratDeriv (i : Fin n) (f : ConfigRing n R) : expand R n (ratDeriv i f) = D i (expand R n f) :=
  expand_pderiv i f

end VertexAlgebraTools
