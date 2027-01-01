module

public import Mathlib.Algebra.Algebra.Subalgebra.MulOpposite
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-!
# Free right modules from a product basis

If the vectors of a basis of an algebra are the products of a fixed family
on the left and a basis of a subalgebra on the right, the first family is a
basis over the opposite subalgebra. The coefficient map is the same map on
both sides after expressing each coefficient in the second basis.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

variable {R Y I J : Type*} [CommRing R] [Ring Y] [Algebra R Y] (A : Subalgebra R Y)

/-- Restrict a linearly independent family to the subalgebra that it spans. -/
theorem subalgebra_basis (v : J → Y) (hl : LinearIndependent R v)
    (hs : Submodule.span R (Set.range v) = A.toSubmodule) :
    ∃ b : Module.Basis J R A, ∀ j, (b j : Y) = v j := by
  let w : J → A := fun j =>
    ⟨v j, show v j ∈ A.toSubmodule by rw [← hs]; exact Submodule.subset_span ⟨j, rfl⟩⟩
  have hw : LinearIndependent R w := LinearIndependent.of_comp A.val.toLinearMap hl
  have ht : Submodule.span R (Set.range w) = ⊤ := by
    apply Submodule.map_injective_of_injective (f := A.val.toLinearMap) (fun _ _ => Subtype.ext)
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top]
    change Submodule.span R (Set.range v) = A.val.range.toSubmodule
    rw [hs, Subalgebra.range_val]
  exact ⟨Module.Basis.mk hw ht.ge, fun j => by rw [Module.Basis.mk_apply]⟩

/-- Grouping the coefficients of a product basis gives a basis over the opposite subalgebra. -/
theorem right_basis_of_products (u : I → Y) (v : Module.Basis J R A)
    (b : Module.Basis (I × J) R Y) (h : ∀ i j, b (i, j) = u i * v j) :
    ∃ w : Module.Basis I A.op Y, ∀ i, w i = u i := by
  let c := v.map A.linearEquivOp
  let d := Finsupp.basis (fun _ : I => c)
  let e := d.equiv b (Equiv.sigmaEquivProd I J)
  let f := Finsupp.linearCombination A.op u
  have he : f.restrictScalars R = e.toLinearMap := by
    apply d.ext
    rintro ⟨i, j⟩
    change f (d _) = d.equiv b _ (d _)
    rw [Module.Basis.equiv_apply]
    change Finsupp.linearCombination A.op u (Finsupp.basis (fun _ : I => c) ⟨i, j⟩) = b (i, j)
    rw [Finsupp.coe_basis, Finsupp.linearCombination_single, h]
    rfl
  have hf : Function.Bijective f := by
    change Function.Bijective (f.restrictScalars R)
    rw [he]
    exact e.bijective
  refine ⟨Module.Basis.ofRepr (LinearEquiv.ofBijective f hf).symm, fun i => ?_⟩
  change Finsupp.linearCombination A.op u (Finsupp.single i 1) = u i
  rw [Finsupp.linearCombination_single, one_smul]

/-- Adjoining a central letter to a subalgebra adds just its powers to a spanning family. -/
theorem span_central_powers (v : J → Y) (hs : Submodule.span R (Set.range v) = A.toSubmodule)
    (z : Y) (hz : ∀ y, Commute y z) :
    Submodule.span R (Set.range (fun i : ℕ × J => z ^ i.1 * v i.2)) =
      (A ⊔ Algebra.adjoin R {z}).toSubmodule := by
  let N := Submodule.span R (Set.range (fun i : ℕ × J => z ^ i.1 * v i.2))
  have hv (j : J) : v j ∈ A := by
    change _ ∈ A.toSubmodule
    rw [← hs]
    exact Submodule.subset_span ⟨j, rfl⟩
  have hm (n : ℕ) {x : Y} (hx : x ∈ A) : z ^ n * x ∈ N := by
    change x ∈ A.toSubmodule at hx
    rw [← hs] at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact Submodule.subset_span ⟨(n, j), rfl⟩
    | zero => rw [mul_zero]; exact zero_mem _
    | add _ _ _ _ h k => rw [mul_add]; exact add_mem h k
    | smul r _ _ h => rw [mul_smul_comm]; exact N.smul_mem r h
  have ha : A.toSubmodule ≤ N := fun x hx => by simpa using hm 0 hx
  have mul (x y : Y) (hx : x ∈ N) (hy : y ∈ N) : x*y ∈ N := by
    induction hx, hy using Submodule.span_induction₂ with
    | mem_mem _ _ hx hy =>
      obtain ⟨⟨n, i⟩, rfl⟩ := hx
      obtain ⟨⟨m, j⟩, rfl⟩ := hy
      change z^n * v i * (z^m * v j) ∈ N
      rw [← mul_assoc, mul_assoc (z^n), ((hz _).pow_right _).eq, ← mul_assoc, ← pow_add, mul_assoc]
      exact hm _ (mul_mem (hv i) (hv j))
    | zero_left => rw [zero_mul]; exact zero_mem _
    | zero_right => rw [mul_zero]; exact zero_mem _
    | add_left _ _ _ _ _ _ h k => rw [add_mul]; exact add_mem h k
    | add_right _ _ _ _ _ _ h k => rw [mul_add]; exact add_mem h k
    | smul_left r _ _ _ _ h => rw [smul_mul_assoc]; exact N.smul_mem r h
    | smul_right r _ _ _ _ h => rw [mul_smul_comm]; exact N.smul_mem r h
  let B := N.toSubalgebra (ha A.one_mem) mul
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨n, i⟩, rfl⟩
    have h₁ : A ≤ A ⊔ Algebra.adjoin R {z} := le_sup_left
    have h₂ : Algebra.adjoin R {z} ≤ A ⊔ Algebra.adjoin R {z} := le_sup_right
    change z ^ n * v i ∈ A ⊔ Algebra.adjoin R {z}
    exact mul_mem (pow_mem (h₂ (Algebra.self_mem_adjoin_singleton R z)) n) (h₁ (hv i))
  · suffices A ⊔ Algebra.adjoin R {z} ≤ B from this
    refine sup_le ha (Algebra.adjoin_le ?_)
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    change z ∈ N
    simpa using hm 1 A.one_mem

end VertexAlgebraTools
