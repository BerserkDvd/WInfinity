module

public import W1Infinity.Yangian.Modes.ModeTransfer
public import W1Infinity.Yangian.Modes.BoundedProduct
public import W1Infinity.Yangian.VertexModules.ModuleBaseChange
public import W1Infinity.Yangian.Modes.LevelOperator
import W1Infinity.Yangian.Restriction.HighestProjection

/-!
# From a separating test to the vertex action

A test over an extension sees the original two-parameter algebra.
Restrict a bounded product of this test to the polynomial ring in
the level, where every operator still has a representative over
the two-parameter algebra.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Inf

open VertexAlgebraTools VertexModule Yangian.AffineYangian Polynomial

variable {P K M : Type*} [CommRing P] [Algebra ℚ P] [CommRing K] [Algebra ℚ K]
  (a b : P) (g : Polynomial P →+* K)
  [AddCommGroup M] [Module (Polynomial P) M]

local notation "R" => Polynomial P
local notation "α" => C a
local notation "β" => C b
local notation "Z" => (-X : Polynomial P)
local notation "j" => RingHom.comp g (C : P →+* Polynomial P)
local notation "Y" => Yangian.AffineYangian (sigma₂ a b) (sigma₃ a b)
local notation "F" => specialize (j) (map_sigma₂ (j) a b) (map_sigma₃ (j) a b)
local notation "G" => specialize C (map_sigma₂ C a b) (map_sigma₃ C a b)

variable (H : Type) [AddCommGroup H] [Module K H]
  [VertexModule K (W1Inf K (g (C a)) (g (C b)) (g (-X))) H]

local notation "π" => yangianAction (g (α)) (g (β)) (g (Z)) H

/-- A single vertex module detects the finite quotients over P. -/
def Detects : Prop :=
  ∀ (d : ℕ) (x : Y), (∀ v : H,
    lowerIdeal (sigma₂ (g (α)) (g (β))) (sigma₃ (g (α)) (g (β))) d ≤ vectorIdeal (π) v →
      π ((F) x) v = 0) → x ∈ lowerIdeal (sigma₂ a b) (sigma₃ a b) d

/-- Each bounded representation at the universal level is covered by vertex modules. -/
theorem Detects.cover (h : Detects a b g H)
    (ρ : Yangian.AffineYangian (sigma₂ (α) (β)) (sigma₃ (α) (β)) →ₐ[R] Module.End (R) M)
    (hz : ρ (psi _ _ 0) = algebraMap (R) _ (Z)) (hb : LowerBounded ρ) : Covered (α) (β) (Z) ρ := by
  obtain ⟨U, _, _, _, hU⟩ := stage_product (a := g (α)) (b := g (β)) (z := g (Z)) H
  let := Module.compHom U g
  let := pullback U (map_isVertexHom (ε₁ := α) (ε₂ := β) (ψ := Z) g rfl rfl rfl)
  let τ := yangianAction (α) (β) (Z) U
  have ht : τ (psi _ _ 0) = algebraMap (R) _ (Z) := by
    unfold τ
    rw [yangianAction_psi, yangianPsi_zero]
    exact (Algebra.algebraMap_eq_smul_one _).symm
  apply covered_of_vectorIdeal (U := U)
  intro x
  obtain ⟨d, hd⟩ := (lowerBounded_iff_ideal ρ).mp hb x
  obtain ⟨u, hu⟩ := hU d
  refine ⟨u, ?_⟩
  intro y hy
  obtain ⟨w, hw, kw⟩ := level_representative (map_sigma₂ C a b) (map_sigma₃ C a b) ρ τ hz ht y
  change ρ y x = 0
  rw [← hw]
  apply hd
  apply specialize_lowerIdeal C (map_sigma₂ C a b) (map_sigma₃ C a b) d
  apply h d w
  apply hu
  change τ y u = 0 at hy
  rw [← kw] at hy
  unfold τ at hy
  rw [pullback_yangianAction, specialize_comp] at hy
  exact hy

end W1Infinity.W1Inf
