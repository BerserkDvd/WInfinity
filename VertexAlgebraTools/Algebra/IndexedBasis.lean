module

public import VertexAlgebraTools.Algebra.DirectFamilies
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# A basis for all partial sums

Concatenate the bases of the summands. The dimension count is
needed only for the full family. Every subfamily then has the
specified span in the ambient vector space.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open Module Submodule

variable {K V J : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The vectors of a basis of a subspace span this subspace. -/
theorem span_basis_val {S : Submodule K V} (B : Basis J K S) :
    span K (Set.range fun j => (B j).val) = S := by
  have h := congrArg (Submodule.map S.subtype) B.span_eq
  rw [Submodule.map_span, ← Set.range_comp, Submodule.map_subtype_top] at h
  exact h

variable [FiniteDimensional K V] {ι : Type} {F : ι → Submodule K V} {s : Finset ι}

/-- A basis adapted to every subsum, with its original index attached. -/
theorem DirectOn.basis (h : DirectOn F s) {P : Submodule K V} (hp : s.sup F = P) :
    ∃ (A : Type) (_ : Fintype A) (d : A → ι) (B : Basis A K P),
      (∀ j, d j ∈ s) ∧ ∀ t ⊆ s, span K {v : V | ∃ j, d j ∈ t ∧ (B j).val = v} = t.sup F := by
  classical
  let A := (i : ↥s) × Fin (finrank K (F i.val))
  let d (j : A) := j.1.val
  let v (j : A) : P := ⟨(finBasis K (F (d j)) j.2).val, by
    apply (show F (d j) ≤ P by rw [← hp]; exact Finset.le_sup j.1.property)
    exact (finBasis K (F (d j)) j.2).property⟩
  have he (t : Finset ι) (ht : t ⊆ s) :
      span K {x : V | ∃ j, d j ∈ t ∧ (v j).val = x} = t.sup F := by
    apply le_antisymm
    · apply span_le.mpr
      rintro _ ⟨j, hj, rfl⟩
      exact (Finset.le_sup (f := F) hj) (finBasis K (F (d j)) j.2).property
    · apply Finset.sup_le
      intro i hi
      have hx := span_basis_val (finBasis K (F i))
      refine hx.symm.le.trans (span_mono ?_)
      rintro _ ⟨k, rfl⟩
      exact ⟨⟨⟨i, ht hi⟩, k⟩, hi, rfl⟩
  have htop : span K (Set.range v) = ⊤ := by
    refine (Submodule.span_range_subtype_eq_top_iff _ fun j => (v j).property).mpr ?_
    have hm : {x : V | ∃ j, d j ∈ s ∧ (v j).val = x} = Set.range fun j => (v j).val := by
      ext x
      exact ⟨fun ⟨j, _, e⟩ => ⟨j, e⟩, fun ⟨j, e⟩ => ⟨j, j.1.property, e⟩⟩
    rw [← hm, he s (Finset.Subset.refl s), hp]
  have hc : Fintype.card A = finrank K P := by
    rw [← hp, show finrank K ↥(s.sup F) = _ from h]
    simp only [A, Fintype.card_sigma, Fintype.card_fin, Finset.univ_eq_attach]
    exact Finset.sum_attach s fun i => finrank K (F i)
  refine ⟨A, inferInstance, d, basisOfTopLeSpanOfCardEqFinrank v htop.ge hc, fun j => j.1.property, ?_⟩
  rw [coe_basisOfTopLeSpanOfCardEqFinrank]
  exact he

end VertexAlgebraTools
