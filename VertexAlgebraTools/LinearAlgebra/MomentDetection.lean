module

public import VertexAlgebraTools.LinearAlgebra.MomentMinor
public import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Torsion.Free

/-!
# Detecting a moment minor on a sequence of vectors

Suppose only the diagonal index lowers a sequence of vectors,
with nonzero coefficients. In the determinant expansion only
the identity permutation survives on the appropriate vector.
-/

@[expose] public section

namespace VertexAlgebraTools

open Equiv

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ}
    {J : ℕ → Module.End K V} {x : ℕ → V} {c : ℕ → K}
    (hc : ∀ d, c d ≠ 0)
    (h : ∀ m : ℕ, 0 < m → ∀ d : ℕ, J m (x (d+1)) = if m = n+1 then c d • x d else 0)

include hc h

private theorem moment_product (l : List (Fin (n+1))) :
    ∃ a : K, a ≠ 0 ∧ ∀ σ : Perm (Fin (n+1)),
      ((l.map fun j => J (n+1+(σ j).val-j.val)).prod) (x l.length) =
        if ∀ j ∈ l, σ j = j then a • x 0 else 0 := by
  classical
  induction l using List.reverseRecOn with
  | nil => exact ⟨1, one_ne_zero, fun σ => by simp⟩
  | append_singleton l i ih =>
    obtain ⟨a, ha, e⟩ := ih
    refine ⟨c l.length * a, mul_ne_zero (hc _) ha, fun σ => ?_⟩
    simp only [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
      List.length_append, List.length_singleton, mul_apply_eq_comp]
    rw [h _ (by omega)]
    simp only [show n+1+(σ i).val-i.val = n+1 ↔ σ i = i by omega, List.forall_mem_append]
    by_cases he : σ i = i
    · simp [he, e σ, mul_smul, smul_ite]
    · simp [he]

/-- Under these hypotheses, and if `x 0 ≠ 0`, the minor is not zero. -/
theorem momentMinor_ne_zero (hx : x 0 ≠ 0) : momentMinor J n ≠ 0 := by
  classical
  obtain ⟨a, ha, e⟩ := moment_product hc h (List.finRange (n+1))
  intro he
  have hz := LinearMap.congr_fun he (x (List.finRange (n+1)).length)
  simp only [momentMinor, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply, e] at hz
  rw [Finset.sum_eq_single (1 : Perm (Fin (n+1)))] at hz
  · simp [ha, hx] at hz
  · intro σ _ hs
    have hd : ¬∀ j ∈ List.finRange (n+1), σ j = j := fun hj =>
      hs (Equiv.ext fun j => hj j (List.mem_finRange _))
    rw [ite_eq_right hd, smul_zero]
  · simp

end VertexAlgebraTools
