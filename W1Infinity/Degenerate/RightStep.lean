module

public import W1Infinity.Degenerate.CrossEnergy
public import W1Infinity.Degenerate.FockCrossing
public import W1Infinity.Degenerate.ParticleQuotient
public import W1Infinity.Degenerate.TwoBosons

/-!
# Transporting one endpoint on ground vectors

Allow a nonzero scalar leading coefficient. This covers both the normalized
fusion through a different boson and the first order Miura operator.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Degenerate

open VertexAlgebraTools FormalCalculus GeneratingFunctions W1Infinity.W1Inf
open scoped TensorProduct

universe u

variable {K : Type u} [Field K] [Algebra ℚ K] {a b z c ε t u : K}
  {M N S T : Type u} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  [AddCommGroup S] [Module K S] [AddCommGroup T] [Module K T]

/-- A bounded right field carrying v to a nonzero multiple of w in degree zero. -/
def RightStep (a b z ε t : K) [VertexModule K (W1Inf K a b z) M] [VertexModule K (W1Inf K a b z) N]
    (v : M) (w : N) : Prop :=
  ∃ φ : ℤ → M →ₗ[K] N, IsBoundedField φ ∧ IsInsertion a b z (rightEnd ε ε⁻¹ t) (fieldOp φ) ∧
    (∀ i < 0, φ i v = 0) ∧ ∃ r : K, r ≠ 0 ∧ φ 0 v = r • w

namespace RightStep

variable [VertexModule K (W1Inf K a b z) M] [VertexModule K (W1Inf K a b z) N]
  [VertexModule K (W1Inf K a b c) S] [VertexModule K (W1Inf K a b c) T]
  {v : M} {w : N} {x : S} {y : T}

/-- Attach a new outer field and extract its degree zero coefficient. -/
theorem prepend (h : RightStep a b z ε t v w) (hε : ε ≠ 0) (hr : ε^3 + sigma₂ a b * ε = sigma₃ a b)
    {L : List (LineKind (sigma₂ a b) (sigma₃ a b) × K)} (hv : EndpointProduct a b z v L) :
    EndpointProduct a b z w ((⟨ε, ε⁻¹, inv_mul_cancel₀ hε, hr⟩, t) :: L) := by
  obtain ⟨φ, hφ, hO, _, r, hr', he⟩ := h
  have e := hv.cons ⟨ε, ε⁻¹, inv_mul_cancel₀ hε, hr⟩ t hφ hO 0
  rw [he] at e
  intro X Ω hΩ P V _ _ B d hd
  have e' := e X Ω hΩ P V B d hd
  rw [map_smul, map_smul] at e'
  exact (smul_eq_zero.mp e').resolve_left hr'

/-- The initial endpoint on its receiving boson. -/
theorem fock (hz : z ≠ 0) (hc : centralCharge a b z = 1) (p : K)
    (hε : ε ≠ 0) (hk : z * ε * (ε - sigma₃ a b * z) = 1) :
    RightStep a b z ε (ε⁻¹ * z⁻¹ * p) (fockVac hz hc p) (fockVac hz hc (p + ε⁻¹)) :=
  ⟨_, isBoundedField_fockField hz hc p ε⁻¹, isInsertion_fieldRight hz hc p hε hk,
    fun _ hi => fockField_vac_neg hz hc p _ hi, 1, one_ne_zero, by rw [fockField_vac, one_smul]⟩

attribute [local instance] tensorModule

/-- A factor on the left is unchanged. -/
theorem spectator (h : RightStep a b z ε t v w) (x : S) :
    RightStep a b (c+z) ε t (x ⊗ₜ[K] v) (x ⊗ₜ[K] w) := by
  obtain ⟨φ, hφ, hO, hl, r, hr, he⟩ := h
  refine ⟨fun i => (φ i).lTensor S, isBoundedField_of_tmul fun s v => (hφ v).imp fun _ hK i hi => by
    rw [LinearMap.lTensor_tmul, hK i hi, TensorProduct.tmul_zero], ?_, ?_, r, hr, ?_⟩
  · have e : fieldOp (fun i => (φ i).lTensor S) = lTensorOp (fieldOp φ) S :=
      Finsupp.lhom_ext' fun i => LinearMap.ext_ring (by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.lsingle_apply, fieldOp_single, one_smul, lTensorOp,
          LinearMap.comp_apply, fieldOp_single, one_smul]
        rfl)
    rw [e]
    exact hO.lTensor rfl
  · intro i hi
    rw [LinearMap.lTensor_tmul, hl i hi, TensorProduct.tmul_zero]
  · rw [LinearMap.lTensor_tmul, he, TensorProduct.tmul_smul]

/-- Transport through a normalized crossing on the right. -/
theorem transport (h : RightStep a b z ε t v w) {D : ℤ → ℤ → S →ₗ[K] T}
    (hD : IsCrossing a b c ε ε⁻¹ t u D)
    (hx : ∀ j < 0, ∀ d, D j d x = 0) (hy : D 0 0 x = y) :
    RightStep a b (z+c) ε u (v ⊗ₜ[K] x) (w ⊗ₜ[K] y) := by
  obtain ⟨φ, hφ, hO, hl, r, hr, he⟩ := h
  obtain ⟨h₁, h₂⟩ := crossed_ground hφ hD hl hx
  exact ⟨_, crossed_bounded hφ hD, isInsertion_crossed hφ hO hD, h₁, r, hr, by
    rw [h₂, he, hy, TensorProduct.smul_tmul']⟩

/-- A spectator of either of the other two kinds. -/
theorem through_other (h : RightStep a b z ε t v w) (hz : c ≠ 0) (hc : centralCharge a b c = 1) (p : K)
    (hε : ε ≠ 0) (hk : c * ε * (ε - sigma₃ a b * c) = 1)
    (h₁ : ∀ n : ℤ, t - ε⁻¹ * c⁻¹ * p ≠ n)
    (h₂ : ∀ n : ℤ, t - ε⁻¹ * c⁻¹ * p + 1 - (ε⁻¹ * c⁻¹)^2 * c ≠ n) :
    RightStep a b (z+c) ε (t+1-(ε⁻¹*c⁻¹)^2*c) (v ⊗ₜ[K] fockVac hz hc p) (w ⊗ₜ[K] fockVac hz hc p) := by
  obtain ⟨D, hD, hx, hy⟩ := exists_fock_crossing hz hc p hε hk h₁ h₂
  exact h.transport hD hx hy

end RightStep

end W1Infinity.Degenerate
