module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
import VertexAlgebraTools.Algebra.Eigenvectors
import Mathlib.LinearAlgebra.DirectSum.Basis
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Homogeneous bases of invariant subspaces

A stable subspace of a sum of finite-dimensional eigenspaces inherits
a homogeneous basis with finite multiplicities.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

variable {K M : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  (D : Module.End K M) (S : Submodule K M)

/-- The eigenspaces on an invariant subspace still span it. -/
theorem stable_eigenspaces (ht : ⨆ j : ℕ, D.eigenspace (j : K) = ⊤) (hs : ∀ z ∈ S, D z ∈ S) :
    ⨆ j : ℕ, Module.End.eigenspace (D.restrict hs) (j : K) = ⊤ := by
  have h := VertexAlgebraTools.le_iSup_inf_eigenspace ht hs
  apply top_unique
  intro x _
  have hx : x.val ∈ (⨆ j : ℕ, Module.End.eigenspace (D.restrict hs) (j : K)).map S.subtype := by
    rw [Submodule.map_iSup]
    refine (h.trans (iSup_mono fun j y hy => ?_)) x.property
    exact ⟨⟨y, hy.1⟩, Module.End.mem_eigenspace_iff.mpr
      (Subtype.ext (Module.End.mem_eigenspace_iff.mp hy.2)), rfl⟩
  obtain ⟨y, hy, he⟩ := hx
  exact (show y = x from Subtype.ext he) ▸ hy

/-- A stable subspace has a basis of eigenvectors of `D`, finitely many for every eigenvalue `j = 0, 1, 2, …`; they are
indexed by pairs `(j, k)`. -/
theorem stable_basis (ht : ⨆ j : ℕ, D.eigenspace (j : K) = ⊤) (hs : ∀ z ∈ S, D z ∈ S)
    (hf : ∀ j : ℕ, FiniteDimensional K (D.eigenspace (j : K))) :
    ∃ (d : ℕ → ℕ) (b : Module.Basis (Σ j, Fin (d j)) K S),
      ∀ i, D (b i) = (i.1 : K) • (b i).val := by
  have h1 := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    ((Module.End.eigenspaces_iSupIndep (D.restrict hs)).comp (Nat.cast_injective (R := K)))
    (stable_eigenspaces D S ht hs)
  have h2 (j : ℕ) : FiniteDimensional K (Module.End.eigenspace (D.restrict hs) (j : K)) := by
    let f := S.subtype.domRestrict (Module.End.eigenspace (D.restrict hs) (j : K))
    have hmem : ∀ x, f x ∈ D.eigenspace (j : K) := fun x =>
      Module.End.mem_eigenspace_iff.mpr (congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp x.property))
    have := hf j
    exact FiniteDimensional.of_injective (f.codRestrict _ hmem)
      (fun x y he => by
        have he₁ := congrArg Subtype.val he
        exact Subtype.ext (Subtype.ext he₁))
  let u (j : ℕ) := letI := h2 j; Module.finBasis K (Module.End.eigenspace (D.restrict hs) (j : K))
  refine ⟨_, h1.collectedBasis u, fun i => ?_⟩
  have he := Module.End.mem_eigenspace_iff.mp (h1.collectedBasis_mem u i)
  exact congrArg Subtype.val he

/-- There are finitely many labels of each degree. -/
theorem finite_degree_labels (d : ℕ → ℕ) (n : ℕ) : Finite {i : Σ j, Fin (d j) // i.1 = n} := by
  let f := fun i : Fin (d n) => (⟨⟨n, i⟩, rfl⟩ : {i : Σ j, Fin (d j) // i.1 = n})
  apply Finite.of_surjective f
  rintro ⟨⟨j, i⟩, h⟩
  change j = n at h
  subst j
  exact ⟨i, rfl⟩

end VertexAlgebraTools
