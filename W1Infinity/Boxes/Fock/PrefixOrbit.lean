module

public import W1Infinity.Boxes.Fock.LiftTensor
public import W1Infinity.Boxes.Induction.OrbitBasis
import W1Infinity.Yangian.InducedModules.VacuumPrefix
import W1Infinity.Boxes.Legs.LegTypeMissing
import Mathlib.Tactic.Module

/-!
# Transporting a homogeneous orbit to the second tensor factor

An embedding taking the generator to a vacuum tensor identifies its shifted
orbit with vectors having the vacuum in the first factor. On that subspace
the relative energy is exactly the relative energy of the second factor.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Inf

open VertexAlgebraTools W1Infinity.Fock VertexSuperAlgebra GeneratingFunctions W1Infinity.Yangian Yangian.Shifted
  Yangian.AffineYangian
open VertexAlgebraTools.Induction TensorProduct

attribute [local instance] tensorModule VertexModule.adjoint

variable {K P M J : Type*} [Field K] [Algebra ℚ K] [AddCommGroup P] [Module K P]
  [AddCommGroup M] [Module K M] {a b z c : K} [VertexModule K (W1Inf K a b c) P]
  [VertexModule K (W1Inf K a b (z+c)) M] {v : M} {w : P} {r t h : K}

local notation "W" => W1Inf K a b z
local notation "U" => (W) ⊗[K] P
local notation "Ω" => (vac (𝕜 := K) : W)
local notation "B" => shifted (sigma₂ a b) (sigma₃ a b)
local notation "π" => yangianAction a b (z+c) M
local notation "ρ" => yangianAction a b (z+c) (U)
local notation "H" => (h - ratHalf K * sigma₃ a b * z * t + ratHalf K * sigma₃ a b * c * r)

/-- On a vacuum tensor, all correction terms in the energy are scalars. -/
theorem prefix_energy (hJ : modeJ a b z (W) 0 = r • 1) (hJ' : modeJ a b c P 0 = t • 1)
    (h : K) (x : P) :
    (modeL a b (z+c) (U) 0 - (h - ratHalf K * sigma₃ a b * z * t + ratHalf K * sigma₃ a b * c * r) • 1)
      ((Ω) ⊗ₜ[K] x) = (Ω) ⊗ₜ[K] ((modeL a b c P 0 - h • 1) x) := by
  have hv : modeL a b z (W) 0 (Ω) = 0 := prod_vac_nonneg _ _ (by omega)
  rw [LinearMap.sub_apply, modeL_tmul, hv, hJ, hJ']
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, zero_tmul,
    tmul_sub, tmul_smul, ← smul_tmul', Int.cast_zero, zero_add, mul_one, smul_smul]
  module

/-- Shifted translates stay in the copy of the second module. -/
theorem prefix_orbit {F : M →ₗ[K] (U)} (hf : F v = (Ω) ⊗ₜ[K] w)
    (hF : ∀ y x, F (π y x) = ρ y (F x)) (x : Induction.orbit (B) (π) v) :
    ∃ q : P, F x = (Ω) ⊗ₜ[K] q := by
  have hz : π (psi _ _ 0) = algebraMap K (Module.End K M) (z+c) := by
    simp only [yangianAction_psi, yangianPsi_zero, Algebra.algebraMap_eq_smul_one]
  obtain ⟨y, hy⟩ := (mem_orbit _ _ _).mp x.property
  have hm : π y ∈ (B).map (π) := ⟨_, y.property, rfl⟩
  rw [map_shifted_of_level (π) hz] at hm
  obtain ⟨u, hu⟩ := hm
  refine ⟨m2Action a b c P u w, ?_⟩
  change π (m2ToYangian _ _ u) = π y at hu
  rw [← hy, ← hu, hF, hf, ← m2Action_vac_tmul a b z c]
  rfl

/-- Translates by homogeneous raising lifts are independent on the shifted orbit. -/
theorem independent_prefix_orbit (hJ : modeJ a b z (W) 0 = r • 1) (hJ' : modeJ a b c P 0 = t • 1)
    (hL : ⨆ j : ℕ, (modeL a b c P 0 - h • 1).eigenspace (j : K) = ⊤)
    {F : M →ₗ[K] (U)} (hi : Function.Injective F) (hf : F v = (Ω) ⊗ₜ[K] w)
    (hF : ∀ y x, F (π y x) = ρ y (F x))
    (u : Module.Basis J K (Induction.orbit (B) (π) v)) (d : J → ℕ)
    (hd : ∀ i, (modeL a b (z+c) M 0 - (H) • 1) (u i) = (d i : K) • (u i).val) :
    LinearIndependent K fun i : WMonomial × J => π (raisingLift a b z i.1) (u i.2) := by
  choose q hq using fun i => prefix_orbit hf hF (u i)
  let S := Induction.orbit (B) (π) v
  have hqi : LinearIndependent K q := by
    apply LinearIndependent.of_comp (TensorProduct.mk K (W) P (Ω))
    have he : (TensorProduct.mk K (W) P (Ω)) ∘ q = (F ∘ₗ S.subtype) ∘ u := funext fun i => (hq i).symm
    rw [he]
    exact u.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr (hi.comp S.subtype_injective))
  have hm : VertexModule.IsHom K (W1Inf K a b (z+c)) F := isHom_iff_yangian.mpr hF
  have he (j : J) : (modeL a b c P 0 - h • 1) (q j) = (d j : K) • q j := by
    have hj := congrArg F (hd j)
    rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, map_sub, map_smul, map_smul,
      hm.map_modeL_zero, hq] at hj
    by_contra hn
    apply RationalModules.tmul_ne_zero (K := K) (show (Ω) ≠ 0 from vac_ne_zero) (sub_ne_zero.mpr hn)
    rw [tmul_sub, ← prefix_energy hJ hJ', tmul_smul, LinearMap.sub_apply,
      LinearMap.smul_apply, one_apply_eq_self, hj, sub_self]
  apply LinearIndependent.of_comp F
  simp only [Function.comp_def, hF, hq]
  exact independent_raisingLift hJ hJ' hL hqi d he

end W1Infinity.W1Inf
