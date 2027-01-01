module

public import W1Infinity.Boxes.Fock.RaisingLifts
public import W1Infinity.Boxes.Fock.TensorLeading
import W1Infinity.Boxes.Legs.LegTypeMissing
import Mathlib.Algebra.CharP.Algebra

/-!
# Action of the raising lifts on the vacuum tensor product

Each raising letter acts on the first factor modulo terms which strictly
increase the second degree. The same holds for all raising polynomials,
so the vacuum lifts applied to independent homogeneous vectors of the
second factor give an independent family.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools VertexSuperAlgebra W1Infinity.Fock GeneratingFunctions W1Infinity.W1Inf Yangian Yangian.Shifted
open TensorProduct TensorSpectrum

attribute [local instance] tensorModule VertexModule.adjoint

variable {K N J : Type*} [Field K] [Algebra ℚ K] [AddCommGroup N] [Module K N]
  {a b z c : K} [VertexModule K (W1Inf K a b c) N] {r t h : K}

local notation "W" => W1Inf K a b z
local notation "U" => (W) ⊗[K] N
local notation "Ω" => (vac (𝕜 := K) : W)
local notation "Y" => AffineYangian (sigma₂ a b) (sigma₃ a b)
local notation "ρ" => yangianAction a b (z+c) (U)
local notation "L" => modeL a b c N 0 - h • 1

variable (hJ : modeJ a b z (W1Inf K a b z) 0 = r • 1) (hJ' : modeJ a b c N 0 = t • 1)
  (hL : ⨆ j : ℕ, (modeL a b c N 0 - h • 1 : Module.End K N).eigenspace (j : K) = ⊤)

include hJ hJ' hL

/-- Every raising polynomial has the indicated leading term on the second filtration. -/
theorem raisingPart_tensor {q : N} {d : ℕ} (hq : (L) q = (d : K) • q) {n : ℕ} {x : Y}
    (hx : x ∈ raisingPart (sigma₂ a b) (sigma₃ a b) n) :
    ρ x ((Ω) ⊗ₜ[K] q) - vacuumEvaluation a b z x ⊗ₜ[K] q ∈ tensorGE (W) (L) (d+1) := by
  let F : (Y) →ₗ[K] (U) := (LinearMap.applyₗ ((Ω) ⊗ₜ[K] q) ∘ₗ (ρ).toLinearMap) -
    ((TensorProduct.mk K (W) N).flip q ∘ₗ vacuumEvaluation a b z)
  have hF (x : Y) : F x = ρ x ((Ω) ⊗ₜ[K] q) - vacuumEvaluation a b z x ⊗ₜ[K] q := rfl
  have hp (n : ℕ) : raisingPart (sigma₂ a b) (sigma₃ a b) n ≤ (tensorGE (W) (L) (d+1)).comap F := by
    induction n with
    | zero =>
      refine Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
      have he : vacuumEvaluation a b z 1 = Ω := by
        change yangianAction a b z (W) 1 (Ω) = _
        rw [map_one, one_apply_eq_self]
      change F 1 ∈ tensorGE (W) (L) (d+1)
      rw [hF, he, map_one, one_apply_eq_self, sub_self]
      exact zero_mem _
    | succ n ih =>
      apply raised_succ_le
      intro j y hy
      obtain ⟨h₁, h₀⟩ := TensorSpectrum.yangianE_mem_raising hJ hJ' hL j
      have H₁ := mem_raising.mp h₁ (d : ℤ) _ (tmul_mem_tensorGE (vacuumEvaluation a b z y)
        (mem_energyGE le_rfl hq))
      have H₀ := mem_raising.mp h₀ ((d : ℤ)+1) (F y) (ih hy)
      rw [add_zero] at H₀
      rw [LinearMap.sub_apply, TensorProduct.map_tmul, one_apply_eq_self] at H₁
      rw [hF, map_sub] at H₀
      have he : vacuumEvaluation a b z (AffineYangian.e _ _ j * y) =
          yangianE a b z (W) j (vacuumEvaluation a b z y) := by
        change yangianAction a b z (W) (AffineYangian.e _ _ j * y) (Ω) = _
        rw [map_mul, mul_apply_eq_comp, yangianAction_e]
        rfl
      rw [Submodule.mem_comap, LinearMap.mulLeft_apply, hF, he, map_mul, mul_apply_eq_comp, yangianAction_e]
      simpa only [sub_add_sub_cancel] using add_mem H₀ H₁
  exact hp n hx

/-- The lifted vacuum basis times independent homogeneous vectors is independent. -/
theorem independent_raisingLift {q : J → N} (hq : LinearIndependent K q) (d : J → ℕ)
    (hd : ∀ j, (L) (q j) = (d j : K) • q j) :
    LinearIndependent K fun i : WMonomial × J => ρ (raisingLift a b z i.1) ((Ω) ⊗ₜ[K] q i.2) := by
  have _ : CharZero K := algebraRat.charZero K
  refine independent_of_tensorGE (W1Inf.basis (R := K) (ε₁ := a) (ε₂ := b) (ψ := z)).linearIndependent hq d hd ?_
  intro m j
  rw [← raisingLift_apply]
  exact raisingPart_tensor hJ hJ' hL (hd j) (raisingLift_mem a b z m)

end W1Infinity
