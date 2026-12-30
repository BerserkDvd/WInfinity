module

public import VertexAlgebraTools.Algebra.Eigenvectors

import Mathlib.Algebra.Polynomial.RingDivision

/-!
# Polynomials of an operator

This file contains statements on operators on a vector space of any dimension: on vectors that are annihilated by a
nonzero polynomial of an operator, and on the joint eigenspaces of two operators. Statements on finite sums of
eigenvectors are in `VertexAlgebraTools.Algebra.Eigenvectors`.

* `aeval_intertwine`: if `E i = i J`, then `p(E) i = i p(J)` for every polynomial `p`.
* `locallyFinitePart E`: the subspace of the vectors `x` with `p(E)x = 0` for a polynomial `p ≠ 0`. An operator that
  raises the eigenvalues of `E` by a fixed number preserves this subspace (`locallyFinitePart_le_comap`).
* `exists_split`: if `p(E)x = 0` for a polynomial `p ≠ 0`, then `x = x₀ + E r(E)x` with a polynomial `r` and a vector
  `x₀` that is killed by a power of `E`.
* `jointEigen D C d c`: the joint eigenspace of two operators `D` and `C` for the eigenvalues `d` and `c`, which are
  integers.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open Polynomial

variable {𝕜 V W : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V] [AddCommGroup W] [Module 𝕜 W]

/-- If `E i = i J`, then `p(E) i = i p(J)` for every polynomial `p`. -/
theorem aeval_intertwine {E : Module.End 𝕜 W} {J : Module.End 𝕜 V} {i : V →ₗ[𝕜] W} (h : ∀ v, E (i v) = i (J v))
    (q : 𝕜[X]) (v : V) : aeval E q (i v) = i (aeval J q v) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial n a =>
    simp only [aeval_monomial, mul_apply_eq_comp, Module.algebraMap_end_apply, map_smul]
    congr 1
    induction n generalizing v with
    | zero => rfl
    | succ n ih => rw [pow_succ, mul_apply_eq_comp, h, ih, pow_succ, mul_apply_eq_comp]

/-- **The vectors that are killed by a nonzero polynomial in `E`.** They form a subspace. -/
def locallyFinitePart (E : Module.End 𝕜 W) : Submodule 𝕜 W where
  carrier := {x | ∃ p : 𝕜[X], p ≠ 0 ∧ aeval E p x = 0}
  zero_mem' := ⟨1, one_ne_zero, map_zero _⟩
  add_mem' := by
    rintro x y ⟨p, hp, hx⟩ ⟨q, hq, hy⟩
    refine ⟨p * q, mul_ne_zero hp hq, ?_⟩
    rw [map_add, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hy, map_zero, add_zero, ← mul_apply_eq_comp,
      ← map_mul, mul_comm, map_mul, mul_apply_eq_comp, hx, map_zero]
  smul_mem' := by
    rintro c x ⟨p, hp, hx⟩
    exact ⟨p, hp, by rw [map_smul, hx, smul_zero]⟩

/-- The elements of `locallyFinitePart E`. -/
theorem mem_locallyFinitePart {E : Module.End 𝕜 W} {x : W} : x ∈ locallyFinitePart E ↔ ∃ p :
    𝕜[X], p ≠ 0 ∧ aeval E p x = 0 := Iff.rfl

/-- If `E i = i (J + k)` with a number `k`, then `i` maps the vectors that are killed by a nonzero polynomial in `J` to
vectors that are killed by a nonzero polynomial in `E`. -/
theorem locallyFinitePart_le_comap {E : Module.End 𝕜 W} {J : Module.End 𝕜 V} {i : V →ₗ[𝕜] W} {k : 𝕜}
    (h : ∀ v, E (i v) = i (J v) + k • i v) : locallyFinitePart J ≤ (locallyFinitePart E).comap i := by
  rintro v ⟨p, hp, hv⟩
  -- `p(E - k) i = i p(J)`
  refine ⟨p.comp (X - C k), fun h0 => hp ?_, ?_⟩
  · have h1 : p = (p.comp (X - C k)).comp (X + C k) := by
      rw [comp_assoc, sub_comp, X_comp, C_comp, add_sub_cancel_right, comp_X]
    rw [h1, h0, zero_comp]
  · rw [aeval_intertwine (J := J + algebraMap 𝕜 _ k) (i := i) (fun v => by
      rw [h, LinearMap.add_apply, Module.algebraMap_end_apply, map_add, map_smul]), aeval_comp, map_sub, aeval_X,
      aeval_C, add_sub_cancel_right, hv, map_zero]

/-- If a nonzero polynomial in `E` kills `x`, then `x` is the sum of a vector that is killed by a power of `E` and of a
vector `E r(E)x`. -/
theorem exists_split (E : Module.End 𝕜 W) {x : W} {p : 𝕜[X]} (hp : p ≠ 0) (h : aeval E p x = 0) :
    ∃ (r : 𝕜[X]) (n : ℕ), (E ^ n) (x - E (aeval E r x)) = 0 := by
  -- `p = tⁿ q` with `q(0) ≠ 0`, and `r = -(q - q(0))/(t q(0))`
  obtain ⟨q, hq, hdvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0
  rw [map_zero, sub_zero] at hq hdvd
  have hc : q.coeff 0 ≠ 0 := fun h0 => hdvd (X_dvd_iff.mpr h0)
  refine ⟨C (-(q.coeff 0)⁻¹) * q.divX, p.rootMultiplicity 0, ?_⟩
  have hdiv : aeval E q x = E (aeval E q.divX x) + q.coeff 0 • x := by
    conv_lhs => rw [← X_mul_divX_add q]
    rw [map_add, map_mul, aeval_C, aeval_X, LinearMap.add_apply, mul_apply_eq_comp, Module.algebraMap_end_apply]
  have hx : x - E (aeval E (C (-(q.coeff 0)⁻¹) * q.divX) x) = (q.coeff 0)⁻¹ • aeval E q x := by
    rw [hdiv, smul_add, smul_smul, inv_mul_cancel₀ hc, one_smul, map_mul, aeval_C, mul_apply_eq_comp,
      Module.algebraMap_end_apply, map_smul, neg_smul, sub_neg_eq_add, add_comm]
  have h2 : (E ^ p.rootMultiplicity 0) (aeval E q x) = aeval E p x := by
    conv_rhs => rw [hq]
    rw [map_mul, map_pow, aeval_X, mul_apply_eq_comp]
  rw [hx, map_smul, h2, h, smul_zero]

/-- The vectors on which two operators have the eigenvalues `d` and `c`, for integers `d` and `c`. -/
abbrev jointEigen (D C : Module.End 𝕜 V) (d c : ℤ) : Submodule 𝕜 V :=
  Module.End.eigenspace D (d : 𝕜) ⊓ Module.End.eigenspace C (c : 𝕜)

end VertexAlgebraTools
