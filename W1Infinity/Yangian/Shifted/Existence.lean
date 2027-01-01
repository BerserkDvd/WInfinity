module

public import W1Infinity.Yangian.Restriction.HighestWeights
public import W1Infinity.Yangian.Shifted.Image
import W1Infinity.Yangian.Restriction.HighestLine
import W1Infinity.Yangian.HighestWeight.Existence
import W1Infinity.Yangian.Level.Levels

/-!
# Existence of simple highest weight modules of the shifted algebra

For any sequence of weights over a field of characteristic zero with specified
roots, the simple highest weight Yangian module supplies a cyclic representation
of the shifted algebra. Even the smaller algebra of M2 branes can return any
nonzero vector of the ambient module to the highest vector.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.Shifted

open VertexAlgebraTools GeneratingFunctions AffineYangian

universe u

variable {K : Type u} [Field K] [Algebra ℚ K] {s p : K}
  {M : Type*} [AddCommGroup M] [Module K M]

/-- Every nonzero vector can be taken to the highest vector by a single element of the M2 algebra. -/
theorem m2_returns (ρ : AffineYangian s p →ₐ[K] Module.End K M) {z : K}
    (hz : ρ (psi s p 0) = algebraMap K (Module.End K M) z)
    (simple : ∀ S : Submodule K M, S ≠ ⊥ → (∀ y, ∀ x ∈ S, ρ y x ∈ S) → S = ⊤)
    {v : M} {w : ℕ → K} (hv : v ≠ 0) (hf : ∀ j, ρ (f s p j) v = 0)
    (hp : ∀ j, ρ (psi s p j) v = w j • v) (x : M) (hx : x ≠ 0) :
    ∃ a, ρ (m2ToYangian s p a) x = v := by
  let F : M2 s p →ₗ[K] M := {
    toFun := fun a => ρ (m2ToYangian s p a) x
    map_add' := fun a b => by rw [map_add, map_add, LinearMap.add_apply]
    map_smul' := fun c a => by rw [map_smul, map_smul, LinearMap.smul_apply, RingHom.id_apply] }
  have hne : LinearMap.range F ≠ ⊥ := by
    have h : x ∈ LinearMap.range F := ⟨1, by simp [F]⟩
    exact fun he => hx (by simpa only [he, Submodule.mem_bot] using h)
  apply m2_highest_mem ρ hz simple hv hf hp hne
  rintro a _ ⟨b, rfl⟩
  refine ⟨a * b, ?_⟩
  change ρ (m2ToYangian s p (a * b)) x = _
  rw [map_mul, map_mul, mul_apply_eq_comp]
  rfl

/-- Every Cartan sequence occurs on a simple cyclic span. The ambient Yangian
representation has scalar level and all nonzero vectors return to the highest line. -/
theorem exists_simpleHighest (a b : K) (w : ℕ → K) :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module K V)
      (ρ : AffineYangian (sigma₂ a b) (sigma₃ a b) →ₐ[K] Module.End K V) (v : V),
      ρ (psi (sigma₂ a b) (sigma₃ a b) 0) = algebraMap K (Module.End K V) (w 0) ∧
      SimpleHighest (ρ.comp (shifted (sigma₂ a b) (sigma₃ a b)).val) w v ∧
      ∀ x : V, x ≠ 0 → ∃ u, ρ (m2ToYangian (sigma₂ a b) (sigma₃ a b) u) x = v := by
  obtain ⟨V, _, _, _, ω, v, hV, hv, hω, hw⟩ :=
    W1Inf.exists_irreducible_of_psi (ε₁ := a) (ε₂ := b) (ψ := w 0) (p := w) rfl
  let ρ := W1Inf.yangianAction a b (w 0) V
  have hz : ρ (psi (sigma₂ a b) (sigma₃ a b) 0) = algebraMap K (Module.End K V) (w 0) := by
    simp only [ρ, W1Inf.yangianAction_psi, W1Inf.yangianPsi_zero, Algebra.algebraMap_eq_smul_one]
  have hf (j : ℕ) : ρ (f (sigma₂ a b) (sigma₃ a b) j) v = 0 := by
    simp only [ρ, W1Inf.yangianAction_f, hω.yangianF_apply]
  have hp (j : ℕ) : ρ (psi (sigma₂ a b) (sigma₃ a b) j) v = w j • v := by
    simp only [ρ, W1Inf.yangianAction_psi, hω.yangianPsi_apply, hw]
  have ret := m2_returns ρ hz
    (fun N hn stable => ((W1Inf.isIrreducible_iff_yangian.mp hV).2 N stable).resolve_left hn) hv hf hp
  refine ⟨V, _, _, ρ, v, hz, ⟨hv, hf, hp, ?_⟩, ret⟩
  intro x hx
  obtain ⟨u, hu⟩ := ret _ hx
  have hm : ρ (m2ToYangian (sigma₂ a b) (sigma₃ a b) u) ∈ (shifted (sigma₂ a b) (sigma₃ a b)).map ρ := by
    rw [map_shifted_of_level ρ hz]
    exact ⟨u, rfl⟩
  obtain ⟨y, hy, he⟩ := hm
  exact ⟨⟨y, hy⟩, by rw [← he] at hu; exact hu⟩

end W1Infinity.Yangian.Shifted
