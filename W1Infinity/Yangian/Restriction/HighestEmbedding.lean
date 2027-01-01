module

public import W1Infinity.Yangian.Restriction.HighestGraph
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Embedding a simple module by its highest vector

The graph comparison lets the orbit map of the second vector factor through
the first module. The resulting homomorphism is nonzero, hence injective.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Inf

open VertexAlgebraTools GeneratingFunctions VertexModule

variable {K M N : Type*} [Field K] [Algebra ℚ K] {a b z : K}
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  [VertexModule K (W1Inf K a b z) M] [VertexModule K (W1Inf K a b z) N]
  {ω : ℕ → K} {v : M} {u : N} {h : K}

local notation "W" => W1Inf K a b z
local notation "Y" => Yangian.AffineYangian (sigma₂ a b) (sigma₃ a b)
local notation "ρ" => yangianAction a b z M
local notation "τ" => yangianAction a b z N

/-- An embedding into a module with no submodule above the highest line. -/
theorem IsHighestWeight.embedding_of_noHigher (hv : IsHighestWeight a b z M ω v) (hv0 : v ≠ 0)
    (hM : IsIrreducible K (W) M) (hu : IsHighestWeight a b z N ω u)
    (hh : modeL a b z N 0 u = h • u) (hu0 : u ≠ 0) (hN : NoHigherSubmodule a b z N h) :
    ∃ F : M →ₗ[K] N, Function.Injective F ∧ F v = u ∧ ∀ y x, F (ρ y x) = τ y (F x) := by
  let f : (Y) →ₗ[K] M := LinearMap.applyₗ v ∘ₗ (ρ).toLinearMap
  let g : (Y) →ₗ[K] N := LinearMap.applyₗ u ∘ₗ (τ).toLinearMap
  have hi := (isIrreducible_iff_yangian.mp hM).2
  have hf : Function.Surjective f := by
    rw [← LinearMap.range_eq_top]
    apply (hi _ _).resolve_left
    · intro he
      have hx : v ∈ LinearMap.range f := ⟨1, by simp [f]⟩
      exact hv0 (Submodule.mem_bot K |>.mp (he ▸ hx))
    · rintro y _ ⟨x, rfl⟩
      refine ⟨y*x, ?_⟩
      change ρ (y*x) v = ρ y (ρ x v)
      rw [map_mul, mul_apply_eq_comp]
  have hk : LinearMap.ker f ≤ LinearMap.ker g := fun y hy =>
    hv.relations_of_noHigher hv0 hu hh hu0 hN y hy
  let F : M →ₗ[K] N := f.liftOfSurjective hf ⟨g, hk⟩
  have he (y : Y) : F (ρ y v) = τ y u := LinearMap.equivOfSurjective_apply hf hk
  have hF (y : Y) (x : M) : F (ρ y x) = τ y (F x) := by
    obtain ⟨t, ht⟩ := hf x
    change ρ t v = x at ht
    rw [← ht, he, ← mul_apply_eq_comp, ← map_mul, he, map_mul, mul_apply_eq_comp]
  have hFu : F v = u := by simpa using he 1
  refine ⟨F, LinearMap.ker_eq_bot.mp ?_, hFu, hF⟩
  apply (hi _ _).resolve_right
  · intro htop
    exact hu0 (hFu.symm.trans (LinearMap.mem_ker.mp (htop.symm ▸ Submodule.mem_top)))
  · intro y x hx
    exact LinearMap.mem_ker.mpr (by rw [hF, LinearMap.mem_ker.mp hx, map_zero])

end W1Infinity.W1Inf
