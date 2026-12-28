module

public import W1Infinity.Parameters
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.LinearCombination

/-!
# Splitting the parameter cubic over a commutative ring

Adjoin a root of `X³ + σ₂ X - σ₃`, then a root of the remaining monic quadratic.
Both steps embed a nonzero coefficient ring, also when the roots coincide or the ring has nilpotents.
-/

@[expose] public section

namespace W1Infinity

open Polynomial

universe u

variable {R : Type u} [CommRing R] [Nontrivial R]

private theorem adjoin_sparse_root (n : ℕ) (hn : 1 < n) (a b : R) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Nontrivial S) (g : R →+* S),
      Function.Injective g ∧ ∃ x : S, x ^ n + (g a * x + g b) = 0 := by
  let p := X ^ n + (C a * X + C b)
  have h : (C a * X + C b).degree < (n : WithBot ℕ) := by
    refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (degree_mul_le _ _) ?_
      rw [degree_X]
      exact lt_of_le_of_lt (add_le_add_left degree_C_le _)
        (by rw [zero_add]; exact_mod_cast hn)
    · exact lt_of_le_of_lt degree_C_le (by exact_mod_cast Nat.zero_lt_of_lt hn)
  have hm : p.Monic := monic_X_pow_add h
  have hd : 0 < p.degree := by
    unfold p
    rw [degree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]
    exact_mod_cast Nat.zero_lt_of_lt hn
  refine ⟨AdjoinRoot p, inferInstance, (AdjoinRoot.nontrivial_iff_of_monic hm).mpr hd, AdjoinRoot.of p,
    AdjoinRoot.of.injective_of_monic_of_degree_pos hm hd, AdjoinRoot.root p, ?_⟩
  simpa only [p, eval₂_add, eval₂_pow, eval₂_X, eval₂_mul, eval₂_C] using AdjoinRoot.eval₂_root p

/-- The parameters become elementary symmetric functions of three roots with sum zero after an
injective change of scalars. -/
theorem exists_parameter_roots (σ₂ σ₃ : R) :
    ∃ (S : Type u) (_ : CommRing S) (g : R →+* S), Function.Injective g ∧
      ∃ a b : S, g σ₂ = sigma₂ a b ∧ g σ₃ = sigma₃ a b := by
  obtain ⟨A, _, _, i, hi, x, hx⟩ := adjoin_sparse_root 3 (by decide) σ₂ (-σ₃)
  obtain ⟨B, _, _, j, hj, y, hy⟩ := adjoin_sparse_root 2 (by decide) x (i σ₂ + x ^ 2)
  have h := congrArg j hx
  simp only [map_add, map_mul, map_neg, map_pow, map_zero] at h hy
  refine ⟨B, inferInstance, j.comp i, hj.comp hi, j x, y, ?_, ?_⟩
  · unfold sigma₂ eps₃
    rw [RingHom.comp_apply]
    linear_combination hy
  · unfold sigma₃ eps₃
    rw [RingHom.comp_apply]
    linear_combination j x * hy - h

end W1Infinity
