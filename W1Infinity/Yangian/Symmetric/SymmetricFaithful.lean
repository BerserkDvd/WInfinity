module

public import W1Infinity.Yangian.Symmetric.SymmetricMaps
public import VertexAlgebraTools.Modules.Embedding
public import VertexAlgebraTools.Algebra.StableRange

/-!
# Full faithfulness and restriction of the comparison

The graph of a map is stable under the vertex modes exactly when
it is stable under the Yangian. An invariant embedded subspace can
receive either action from the other.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Sym

open VertexAlgebraTools VertexModule Yangian.AffineYangian

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M]
  {s p z : R} [VertexModule R (W1Sym R s p z) M]

local notation "W" => W1Sym R s p z
local notation "Y" => Yangian.AffineYangian s p
local notation "J" => current s p z M
local notation "L" => stressMode s p z M
local notation "V" => thirdMode s p z M
local notation "H" => energy s p z M

variable {N : Type*} [AddCommGroup N] [Module R N]
  {ρ : Yangian.AffineYangian s p →ₐ[R] Module.End R M}
  {τ : Yangian.AffineYangian s p →ₐ[R] Module.End R N}

section Both

variable [VertexModule R (W1Sym R s p z) N]

/-- Compatibility on the product of two representations. -/
theorem Corresponds.product (h : Corresponds s p z ρ) (k : Corresponds s p z τ) :
    letI := VertexModule.product R (W) M N
    Corresponds s p z (productAction ρ τ) := by
  let := VertexModule.product R (W) M N
  exact h.detect k (isHom_fst R (W) M N) (isHom_snd R (W) M N)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun a b => Prod.ext a b)

/-- Full faithfulness without a choice of roots. -/
theorem Corresponds.isHom_iff (h : Corresponds s p z ρ) (k : Corresponds s p z τ)
    (F : M →ₗ[R] N) : IsHom R (W) F ↔ ∀ y v, F (ρ y v) = τ y (F v) := by
  let := VertexModule.product R (W) M N
  have d := h.product k
  constructor
  · intro hf y v
    have hg : IsSubmodule R (W) (LinearMap.graph F) := by
      intro n a t ht
      rw [LinearMap.mem_graph_iff] at ht ⊢
      change act (R := R) n a t.2 = F (act (R := R) n a t.1)
      rw [ht, hf n a t.1]
    exact ((LinearMap.mem_graph_iff F _).mp (d.preserves hg y (v, F v)
      ((LinearMap.mem_graph_iff F _).mpr rfl))).symm
  · intro hf
    have hg : IsSubmodule R (W) (LinearMap.graph F) := by
      apply d.stable
      intro y t ht
      rw [LinearMap.mem_graph_iff] at ht ⊢
      change τ y t.2 = F (ρ y t.1)
      rw [ht, hf]
    exact fun n a v => ((LinearMap.mem_graph_iff F _).mp (hg n a (v, F v)
      ((LinearMap.mem_graph_iff F _).mpr rfl))).symm

/-- Restriction to an embedded vertex submodule gives a Yangian representation. -/
theorem Corresponds.restrict_yangian (h : Corresponds s p z ρ)
    {F : N →ₗ[R] M} (hi : Function.Injective F) (hf : IsHom R (W) F) :
    ∃ π : (Y) →ₐ[R] Module.End R N, Corresponds s p z π := by
  obtain ⟨π, hπ⟩ := action_of_range ρ hi (fun y => h.preserves hf.range y)
  exact ⟨π, h.of_injective hf hπ hi⟩

end Both

/-- Restriction to an embedded Yangian submodule gives a vertex representation. -/
theorem Corresponds.restrict_vertex (h : Corresponds s p z ρ)
    {F : N →ₗ[R] M} (hi : Function.Injective F) (hf : ∀ y v, F (τ y v) = ρ y (F v)) :
    ∃ _ : VertexModule R (W) N, Corresponds s p z τ := by
  have hg : IsSubmodule R (W) (LinearMap.range F) := by
    apply h.stable
    rintro y _ ⟨v, rfl⟩
    exact ⟨_, hf y v⟩
  obtain ⟨D, hD⟩ := exists_of_range hi hg
  exact ⟨D, h.of_injective hD hf hi⟩

end W1Infinity.W1Sym
