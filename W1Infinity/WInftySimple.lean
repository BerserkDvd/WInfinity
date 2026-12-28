module

public import W1Infinity.Generic
public import W1Infinity.OneBoson
public import W1Infinity.WInfty

import W1Infinity.Correlators.AddBoson

/-!
# `W_∞` is simple at generic parameters

Let the base ring be a field and `ψ ≠ 0`, so that `W_{1+∞} = H(ψ) ⊗ W_∞`. A null vector of `W_∞` is a null vector of
`W_{1+∞}` (`coe_mem_rad`). Hence `W_∞` has no null vectors if `W_{1+∞}` has none, and then it is simple
(`wInfty_simple`). This holds in particular if `ε₁/ε₃` and `λ = -ε₁ε₂ψ` are algebraically independent over `ℚ`
(`wInfty_simple_of_algebraicIndependent`). For the universal algebra see Linshaw, arXiv:1710.02275, Corollary 5.2.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.VOA W1Infinity.Fock VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact
open scoped TensorProduct

namespace W1Inf

variable {K : Type*} [Field K] [Algebra ℚ K] (ε₁ ε₂ : K) (ψ : Kˣ)

/-- The vacuum functional of `W_∞`. -/
def vacCoeffW : (wInfty ε₁ ε₂ ψ).carrier →ₗ[K] K :=
  (vacCoeff K ε₁ ε₂ (ψ : K)).comp (wInfty ε₁ ε₂ ψ).carrier.subtype

variable {ε₁ ε₂ ψ}

/-- **Null vectors of `W_∞` are null vectors of `W_{1+∞}`.** -/
theorem coe_mem_rad {x : (wInfty ε₁ ε₂ ψ).carrier} (hx : x ∈ rad (vacCoeffW ε₁ ε₂ ψ)) :
    x.1 ∈ rad (vacCoeff K ε₁ ε₂ (ψ : K)) := fun b n => by
  have hJ := isCurrent_J ε₁ ε₂ (ψ : K)
  obtain ⟨t, rfl⟩ : ∃ t, decouplingHom (κ := ψ) hJ t = b :=
    ⟨(decoupleU1 ε₁ ε₂ ψ).symm b, (decoupleU1 ε₁ ε₂ ψ).apply_symm_apply b⟩
  have hx1 : x.1 = decouplingHom (κ := ψ) hJ (vac (𝕜 := K) ⊗ₜ x) := (decouplingHom_vac_tmul hJ x).symm
  rw [hx1, ← VertexAlgHom.map_prod]
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => rw [map_add, LinearMap.add_apply, map_add, map_add, hs, ht, add_zero]
  | tmul h c =>
    obtain ⟨A, B, hA, hB⟩ := exists_bounds (R := K) n h (vac (𝕜 := K)) c x
    rw [prod_tmul n h (vac (𝕜 := K)) c x hA hB, map_sum, map_sum]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [functional_decouplingHom hJ (fun r v => vacCoeff_create r v)]
    exact mul_eq_zero_of_right _ (hx c (n - 1 - r))

/-- **`W_∞` is simple if `W_{1+∞}` has no null vectors.** -/
theorem wInfty_simple (h0 : ∀ x ∈ rad (vacCoeff K ε₁ ε₂ (ψ : K)), x = 0)
    (I : Submodule K (wInfty ε₁ ε₂ ψ).carrier)
    (hI : ∀ (a : (wInfty ε₁ ε₂ ψ).carrier) (n : ℤ) (x : (wInfty ε₁ ε₂ ψ).carrier), x ∈ I →
      prod (𝕜 := K) n a x ∈ I) : I = ⊥ ∨ I = ⊤ := by
  by_cases hvac : vac (𝕜 := K) ∈ I
  · refine Or.inr (eq_top_iff.mpr fun x _ => ?_)
    have h := hI x (-1) _ hvac
    rwa [prod_vac_neg_one] at h
  · refine Or.inl (eq_bot_iff.mpr fun x hx => (Submodule.mem_bot K).mpr (Subtype.ext ?_))
    refine h0 _ (coe_mem_rad fun b n => ?_)
    refine vacCoeff_eq_zero_of_mem (I := I.map (wInfty ε₁ ε₂ ψ).carrier.subtype) ?_ ?_
      ⟨_, hI b n x hx, rfl⟩
    · rintro _ ⟨y, hy, rfl⟩
      have h := stressW_prod ε₁ ε₂ ψ 1 y.2
      rw [Nat.cast_one] at h
      change prod (𝕜 := K) 1 (stress ε₁ ε₂ (ψ : K)) y.1 ∈ _
      rw [← h]
      exact ⟨_, hI ⟨stressW ε₁ ε₂ ψ, stressW_mem ε₁ ε₂ ψ⟩ 1 y hy, rfl⟩
    · rintro ⟨y, hy, hy'⟩
      refine hvac ?_
      have e : y = vac (𝕜 := K) := Subtype.ext hy'
      rwa [← e]

/-- **`W_∞` is simple at generic parameters.** -/
theorem wInfty_simple_of_algebraicIndependent (h₃ : eps₃ ε₁ ε₂ ≠ 0)
    (h : AlgebraicIndependent ℚ ![ε₁ / eps₃ ε₁ ε₂, -(ε₁ * ε₂ * (ψ : K))])
    (I : Submodule K (wInfty ε₁ ε₂ ψ).carrier)
    (hI : ∀ (a : (wInfty ε₁ ε₂ ψ).carrier) (n : ℤ) (x : (wInfty ε₁ ε₂ ψ).carrier), x ∈ I →
      prod (𝕜 := K) n a x ∈ I) : I = ⊥ ∨ I = ⊤ :=
  wInfty_simple (fun _ hx => eq_zero_of_mem_rad_of_algebraicIndependent h₃ h hx) I hI

end W1Inf

end W1Infinity
