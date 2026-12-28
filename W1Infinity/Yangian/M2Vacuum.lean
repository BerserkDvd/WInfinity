module

public import W1Infinity.Yangian.M2Action
public import W1Infinity.Yangian.Shifted.Specialization
public import Mathlib.Algebra.Polynomial.AlgebraMap

import W1Infinity.ParameterRoots
import Mathlib.RingTheory.Adjoin.Polynomial.Basic

/-!
# Polynomials in the central mode and the M2 image

For parameters given by three roots with sum zero, the vacuum carries the same character of the M2
algebra at every level (`m2Action_vac`). Its generators on the vertical axis and its energy kill the vacuum.
Since `ψ₀` acts by the level, a polynomial in it belonging to the M2 image takes the same value at
all levels. To show the polynomial itself is constant, use levels zero and `X` over an extension of
`R[X]` splitting the parameter cubic. This works for arbitrary parameters over any commutative
rational algebra (`aeval_psi_mem_range_iff`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Inf

open W1Infinity.VOA VertexSuperAlgebra
open Yangian.Shifted

attribute [local instance] VertexModule.adjoint

variable {R : Type*} [CommRing R] [Algebra ℚ R] (ε₁ ε₂ : R)

/-- The energy kills the vacuum because every term contains a nonnegative vertex mode on the right. -/
theorem energyOp_vac (ψ : R) : energyOp ε₁ ε₂ ψ (W1Inf R ε₁ ε₂ ψ) (vac (𝕜 := R)) = 0 := by
  have hV : modeV ε₁ ε₂ ψ (W1Inf R ε₁ ε₂ ψ) (-2) (vac (𝕜 := R)) = 0 := prod_vac_nonneg _ _ (by decide)
  have hJ (m : ℕ) : modeJ ε₁ ε₂ ψ (W1Inf R ε₁ ε₂ ψ) m (vac (𝕜 := R)) = 0 :=
    prod_vac_nonneg _ _ (by omega)
  simp only [energyOp, LinearMap.add_apply, hV, zero_add, LinearMap.smul_apply, Yangian.quadSum,
    Yangian.locSum_apply, mul_apply_eq_comp, hJ, map_zero, smul_zero, finiteSum_zero]

/-- Every M2 element acts on the vacuum by a scalar independent of the level. -/
theorem m2Action_vac (a : M2 (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂)) :
    ∃ r : R, ∀ ψ : R, m2Action ε₁ ε₂ ψ (W1Inf R ε₁ ε₂ ψ) a (vac (𝕜 := R)) = r • vac (𝕜 := R) := by
  have ha : a ∈ (⊤ : Subalgebra R (M2 (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂))) := Algebra.mem_top
  rw [← M2.adjoin_eq_top] at ha
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    refine ⟨0, fun ψ => ?_⟩
    rcases hx with rfl | ⟨d, rfl⟩
    · rw [m2Action_energy, energyOp_vac, zero_smul]
    · rw [m2Action_vertical, zero_smul]
      exact prod_vac_nonneg _ _ (by omega)
  | algebraMap r =>
    exact ⟨r, fun ψ => by rw [AlgHom.commutes]; rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨r, hr⟩ := hx
    obtain ⟨s, hs⟩ := hy
    exact ⟨r + s, fun ψ => by rw [map_add, LinearMap.add_apply, hr, hs, add_smul]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨r, hr⟩ := hx
    obtain ⟨s, hs⟩ := hy
    exact ⟨s * r, fun ψ => by rw [map_mul, mul_apply_eq_comp, hs, map_smul, hr, mul_smul]⟩

open Polynomial

/-- For split parameters the vacuum at any two levels gives the same value on a polynomial
in the central mode belonging to the M2 image. -/
theorem eval_eq_of_aeval_psi_mem (p : R[X])
    (h : aeval (Yangian.AffineYangian.psi (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) 0) p ∈ (m2ToYangian _ _).range)
    (x y : R) : p.eval x = p.eval y := by
  rw [AlgHom.mem_range] at h
  obtain ⟨a, ha⟩ := h
  obtain ⟨r, hr⟩ := m2Action_vac ε₁ ε₂ a
  have level (ψ : R) : p.eval ψ = r := by
    have hv := hr ψ
    have hz : yangianAction ε₁ ε₂ ψ (W1Inf R ε₁ ε₂ ψ) (Yangian.AffineYangian.psi _ _ 0) =
        algebraMap R _ ψ := by
      rw [yangianAction_psi, yangianPsi_zero, Algebra.algebraMap_eq_smul_one]
    rw [m2Action, AlgHom.comp_apply, ha, ← aeval_algHom_apply, hz,
      aeval_algebraMap_apply_eq_algebraMap_eval, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
      one_apply_eq_self] at hv
    have hc := congrArg (vacCoeff R ε₁ ε₂ ψ) hv
    simpa only [map_smul, vacCoeff_vac, smul_eq_mul, mul_one] using hc
  exact (level x).trans (level y).symm

end W1Infinity.W1Inf

namespace W1Infinity.Yangian.Shifted

open AffineYangian Polynomial

variable {R : Type*} [CommRing R] [Algebra ℚ R] (σ₂ σ₃ : R)

/-- Exactly the constant polynomials in `ψ₀` lie in the M2 image, for arbitrary parameters. -/
theorem aeval_psi_mem_range_iff (p : R[X]) :
    aeval (psi σ₂ σ₃ 0) p ∈ (m2ToYangian σ₂ σ₃).range ↔ p = C (p.coeff 0) := by
  constructor
  · intro h
    nontriviality R
    obtain ⟨S, _, g, hg, a, b, h₂, h₃⟩ := exists_parameter_roots (C σ₂) (C σ₃)
    let i := g.comp (C : R →+* R[X])
    let : Algebra ℚ S := (i.comp (algebraMap ℚ R)).toAlgebra
    have hs := specialize_mem_range i h₂ h₃ h
    have hc : (algebraMap S _).comp i = (specialize i h₂ h₃).comp (algebraMap R _) :=
      RingHom.ext fun r => (specialize_scalar i h₂ h₃ r).symm
    rw [map_aeval_eq_aeval_map hc, specialize_psi] at hs
    have he := W1Inf.eval_eq_of_aeval_psi_mem a b _ hs (g X) 0
    rw [eval_map, eval_map, eval₂_at_zero] at he
    unfold i at he
    rw [← hom_eval₂, eval₂_C_X] at he
    exact hg he
  · intro h
    rw [h, aeval_C]
    exact Subalgebra.algebraMap_mem _ _

/-- Evaluation at the central mode embeds the polynomial ring into the affine Yangian.
If a polynomial vanishes there, multiplying it by the indeterminate gives a constant with zero
constant term. -/
theorem aeval_psi_injective : Function.Injective (aeval (psi σ₂ σ₃ 0) : R[X] →ₐ[R] _) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  have h := (aeval_psi_mem_range_iff σ₂ σ₃ (p * X)).mp (by rw [map_mul, hp, zero_mul]; exact zero_mem _)
  rw [coeff_mul_X_zero, map_zero] at h
  ext n
  simpa using congrArg (fun q : R[X] => q.coeff (n + 1)) h

/-- The M2 image meets the polynomial subalgebra generated by the central mode in the scalars. -/
theorem range_inf_adjoin_psi :
    (m2ToYangian σ₂ σ₃).range ⊓ Algebra.adjoin R {psi σ₂ σ₃ 0} = ⊥ := by
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  apply bot_unique
  intro x hx
  obtain ⟨h, hp⟩ := hx
  rw [SetLike.mem_coe, AlgHom.mem_range] at hp
  obtain ⟨p, rfl⟩ := hp
  rw [(aeval_psi_mem_range_iff σ₂ σ₃ p).mp h, aeval_C]
  exact Subalgebra.algebraMap_mem _ _

/-- The central mode is missing from the M2 image over every nonzero rational algebra. -/
theorem psi_zero_notMem_range [Nontrivial R] :
    psi σ₂ σ₃ 0 ∉ (m2ToYangian σ₂ σ₃).range := by
  simpa using mt (aeval_psi_mem_range_iff σ₂ σ₃ X).mp (by simp)

/-- Before fixing the level the M2 image is a proper subalgebra of the shifted subalgebra, for a nonzero base ring. -/
theorem m2_range_lt_shifted [Nontrivial R] :
    (m2ToYangian σ₂ σ₃).range < shifted σ₂ σ₃ := by
  refine lt_of_le_not_ge (range_le_shifted _ _) ?_
  intro h
  exact psi_zero_notMem_range σ₂ σ₃ ((shifted_le_iff.mp h).2.2 0)

end W1Infinity.Yangian.Shifted
