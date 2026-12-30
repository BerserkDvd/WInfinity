module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Ring

/-!
# A nonzero determinant for linear forms without a common zero

Linear forms on `A^J` over a domain `A`, where `J` is finite: if only the vector zero is annihilated by all of them,
then some of them, one for every element of `J`, have a nonzero determinant (`exists_det_ne_zero`).

For a vertex algebra over a polynomial ring the linear forms are the functionals `x ↦ χ(b₍ₙ₎x)` on the vectors of a
given weight. The determinant is then a polynomial in the parameters, and where it does not vanish there are no null
vectors of this weight.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open scoped Matrix

/-- Let `F w` be linear forms on `A^J` over a domain `A`, where `J` is finite. If only the vector zero is annihilated by
all of them, then some of them, one for every element of `J`, have a nonzero determinant. -/
theorem exists_det_ne_zero {A J W : Type*} [CommRing A] [IsDomain A] [Fintype J] [DecidableEq J] (F : W → J → A)
    (h : ∀ x : J → A, (∀ w, F w ⬝ᵥ x = 0) → x = 0) : ∃ r : J → W, (Matrix.of fun i j => F (r i) j).det ≠ 0 := by
  let K := FractionRing A
  let F' : W → J → K := fun w j => algebraMap A K (F w j)
  -- over the field of fractions the linear forms span the dual space
  have h1 : Submodule.span K (Set.range fun w => dotProductEquiv K J (F' w)) = ⊤ := by
    refine Submodule.span_eq_top_of_ne_zero fun z hz => ?_
    by_contra! h2
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors A) z
    choose x hx using hb
    have h3 : x = 0 := h x fun w => IsFractionRing.injective A K (by
      have h4 := congrArg (algebraMap A K b * ·) (h2 _ ⟨w, rfl⟩)
      simp only [dotProductEquiv_apply_apply, dotProduct, Finset.mul_sum, mul_zero] at h4
      rw [dotProduct, map_sum, map_zero, ← h4]
      exact Finset.sum_congr rfl fun j _ => by rw [map_mul, hx, Algebra.smul_def]; ring)
    refine hz (funext fun j => ?_)
    have h4 := hx j
    rw [h3, Pi.zero_apply, map_zero, Algebra.smul_def] at h4
    exact (mul_eq_zero.mp h4.symm).resolve_left (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2)
  -- so some of them are a basis
  let b := (Module.Basis.ofSpan h1.ge).map (dotProductEquiv K J).symm
  let e := (Pi.basisFun K J).indexEquiv b
  have h2 : ∀ j, ∃ w, F' w = b (e j) := fun j => by
    obtain ⟨w, hw⟩ := Module.Basis.ofSpan_subset h1.ge ⟨e j, rfl⟩
    exact ⟨w, (dotProductEquiv K J).eq_symm_apply.mpr hw⟩
  choose r hr using h2
  refine ⟨r, fun h0 => ((Pi.basisFun K J).isUnit_det (b.reindex e.symm)).ne_zero ?_⟩
  rw [Pi.basisFun_det_apply, ← map_zero (algebraMap A K), ← h0, RingHom.map_det]
  exact congrArg Matrix.det (Matrix.ext fun i j =>
    (congrFun (b.reindex_apply e.symm i) j).trans (congrFun (hr i) j).symm)

end VertexAlgebraTools
