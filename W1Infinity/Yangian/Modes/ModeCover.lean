module

public import W1Infinity.Yangian.Modes.FullyFaithful
public import W1Infinity.Yangian.Modes.LowerBound
import VertexAlgebraTools.LinearAlgebra.CyclicImage
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Covering a Yangian representation by vertex modules

For each vector it suffices to find a vector in a vertex module
whose Yangian annihilator is contained in the given annihilator.
The Yangian orbit in that module is a vertex submodule.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Inf

open VertexAlgebraTools VertexModule Yangian.AffineYangian

variable {R M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M]
  {a b z : R}

local notation "W" => W1Inf R a b z
local notation "Y" => Yangian.AffineYangian (sigma₂ a b) (sigma₃ a b)

variable {ρ : Yangian.AffineYangian (sigma₂ a b) (sigma₃ a b) →ₐ[R] Module.End R M}
  {U T : Type} [AddCommGroup U] [Module R U] [VertexModule R (W1Inf R a b z) U]
  [AddCommGroup T] [Module R T] [VertexModule R (W1Inf R a b z) T]

local notation "π" => yangianAction a b z U
local notation "τ" => yangianAction a b z T
local notation "A" => VertexModule.act (R := R) (V := W)

variable (z ρ) in
/-- A linear map to the representation which intertwines every Yangian operator. -/
def Intertwines (f : U →ₗ[R] M) : Prop :=
  ∀ (y : Y) (u : U), f (π y u) = ρ y (f u)

variable (a b z ρ) in
/-- Every vector is in the image of a map from a vertex module. -/
def Covered : Prop :=
  ∀ x : M, ∃ (S : Type) (_ : AddCommGroup S) (_ : Module R S) (_ : VertexModule R (W) S)
    (f : S →ₗ[R] M), Intertwines z ρ f ∧ ∃ u, f u = x

/-- The kernel of an intertwiner is a vertex submodule. -/
theorem Intertwines.ker {f : U →ₗ[R] M} (h : Intertwines z ρ f) :
    IsSubmodule R (W) (LinearMap.ker f) := by
  apply isSubmodule_iff_yangian.mpr
  intro y u hu
  rw [LinearMap.mem_ker, h, LinearMap.mem_ker.mp hu, map_zero]

/-- The sum map on a product intertwines the two actions. -/
theorem Intertwines.coprod {f : U →ₗ[R] M} {g : T →ₗ[R] M}
    (h : Intertwines z ρ f) (k : Intertwines z ρ g) :
    letI := VertexModule.product R (W) U T
    Intertwines z ρ (f.coprod g) := by
  let := VertexModule.product R (W) U T
  intro y u
  have h₁ := FullyFaithful.map_yangianAction (isHom_fst R (W) U T) y u
  have h₂ := FullyFaithful.map_yangianAction (isHom_snd R (W) U T) y u
  simp only [LinearMap.fst_apply, LinearMap.snd_apply] at h₁ h₂
  simp only [LinearMap.coprod_apply, h₁, h₂, h y, k y, map_add]

/-- A single smaller annihilator supplies a cyclic covering module. -/
theorem covered_of_vectorIdeal
    (h : ∀ x : M, ∃ u : U, vectorIdeal (π) u ≤ vectorIdeal ρ x) : Covered a b z ρ := by
  intro x
  obtain ⟨u, hu⟩ := h x
  let F := LinearMap.applyₗ u ∘ₗ (π).toLinearMap
  let G := LinearMap.applyₗ x ∘ₗ ρ.toLinearMap
  have hF : IsSubmodule R (W) (LinearMap.range F) := by
    apply isSubmodule_iff_yangian.mpr
    rintro y _ ⟨w, rfl⟩
    exact ⟨y*w, show π (y*w) u = π y (π w u) by rw [map_mul, mul_apply_eq_comp]⟩
  let := ofSubmodule hF
  have hk : LinearMap.ker F.rangeRestrict ≤ LinearMap.ker G := by
    intro y hy
    apply hu
    exact congrArg Subtype.val (LinearMap.mem_ker.mp hy)
  let f := F.rangeRestrict.liftOfSurjective F.surjective_rangeRestrict ⟨G, hk⟩
  have he (y : Y) : f (F.rangeRestrict y) = ρ y x :=
    LinearMap.equivOfSurjective_apply F.surjective_rangeRestrict hk
  refine ⟨LinearMap.range F, inferInstance, inferInstance, inferInstance, f, ?_, F.rangeRestrict 1, ?_⟩
  · intro y v
    obtain ⟨w, rfl⟩ := F.surjective_rangeRestrict v
    have hv : yangianAction a b z _ y (F.rangeRestrict w) = F.rangeRestrict (y*w) := by
      apply (LinearMap.range F).subtype_injective
      rw [FullyFaithful.map_yangianAction (isHom_subtype hF)]
      change π y (π w u) = π (y*w) u
      rw [map_mul, mul_apply_eq_comp]
    rw [hv, he, he, map_mul, mul_apply_eq_comp]
  · rw [he, map_one, one_apply_eq_self]

end W1Infinity.W1Inf
