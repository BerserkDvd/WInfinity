module

public import Mathlib.LinearAlgebra.Basis.Basic
import VertexAlgebraTools.Algebra.Eigenvectors

/-!
# Triangular changes of an infinite basis

Give each basis vector a natural number. Adding any combination of vectors
of strictly smaller degree to each vector gives another basis. A degree
may have infinitely many indices.
-/

@[expose] public section

namespace VertexAlgebraTools

variable {R M I : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Let every `v i - w i` be a combination of the `w j` of smaller degree. Then the `v i` of degree smaller than `n`
span the same submodule as the `w i` of degree smaller than `n`. The families need not be bases. -/
theorem triangular_span (d : I → ℕ) (v w : I → M)
    (h : ∀ i, v i - w i ∈ Submodule.span R (w '' {j | d j < d i})) (n : ℕ) :
    Submodule.span R (v '' {i | d i < n}) = Submodule.span R (w '' {i | d i < n}) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    apply le_antisymm <;> apply Submodule.span_le.mpr <;> rintro _ ⟨i, hi, rfl⟩
    · rw [← sub_add_cancel (v i) (w i)]
      exact add_mem (Submodule.span_mono (Set.image_mono (fun j hj =>
        lt_trans (show d j < d i from hj) (show d i < n from hi))) (h i))
        (Submodule.subset_span ⟨i, hi, rfl⟩)
    · have hh := h i
      rw [← ih (d i) hi] at hh
      rw [← sub_sub_cancel (v i) (w i)]
      exact sub_mem (Submodule.subset_span ⟨i, hi, rfl⟩)
        (Submodule.span_mono (Set.image_mono (fun j hj => lt_trans (show d j < d i from hj) (show d i < n from hi))) hh)

/-- A unitriangular family with respect to a basis is again a basis. -/
theorem triangular_basis (d : I → ℕ) (v : I → M) (w : Module.Basis I R M)
    (h : ∀ i, v i - w i ∈ Submodule.span R (w '' {j | d j < d i})) :
    ∃ u : Module.Basis I R M, ∀ i, u i = v i := by
  have hs : ⊤ ≤ Submodule.span R (Set.range v) := by
    rw [← w.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply Submodule.span_mono (Set.image_subset_range v {j | d j < d i + 1})
    rw [triangular_span d v w h]
    exact Submodule.subset_span ⟨i, Nat.lt_succ_self _, rfl⟩
  exact ⟨Module.Basis.mk (linearIndependent_of_sub_mem d w.linearIndependent h) hs,
    fun i => Module.Basis.mk_apply _ _ i⟩

end VertexAlgebraTools
