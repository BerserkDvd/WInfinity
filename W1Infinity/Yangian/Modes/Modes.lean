module

public import W1Infinity.Yangian.Basis.Detector
public import W1Infinity.Yangian.Modes.ModeCriterion

/-!
# Bounded Yangian modules come from vertex modules

Existence holds over every commutative `ℚ`-algebra, with no
genericity condition on the roots or the level. Only the construction
of a test over the universal ring needs a field.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.YangianCharts

open VertexAlgebraTools W1Infinity.DoubleCurrent W1Infinity.DoubleCurrent.Parameters
open GeneratingFunctions W1Infinity.Yangian W1Infinity.Yangian.AffineYangian

local notation "P" => Poly ℚ
local notation "a" => (MvPolynomial.X 0 : P)
local notation "b" => (MvPolynomial.X 1 : P)
local notation "R" => Polynomial (P)

universe u v

/-- Existence before specialization. The negative of the level is a polynomial variable. -/
theorem universal_modes : W1Inf.AllBounded.{0, v} (Polynomial.C a) (Polynomial.C b) (-Polynomial.X) := by
  obtain ⟨K, _, _, _, _, z, hz⟩ := FiniteTest.detecting_field
  have h := FiniteTest.exists_detector K hz
  rw [← map_neg] at h
  obtain ⟨M, _, _, _, hm⟩ := h
  have e : W1Inf.Detects a b (algebraMap (R) K) M := hm
  exact e.allBounded

/-- Existence for arbitrary parameters and level, including zero divisors. -/
theorem all_modes {S : Type u} [CommRing S] [Algebra ℚ S] (x y c : S) :
    W1Inf.AllBounded.{u, v} x y c := by
  let g : P →+* S := (MvPolynomial.aeval («R» := ℚ) (values x y)).toRingHom
  let h := Polynomial.eval₂RingHom g (-c)
  have e : h (Polynomial.C a) = x := by simp [h, g, values]
  have f : h (Polynomial.C b) = y := by simp [h, g, values]
  have d : h (-Polynomial.X) = c := by simp [h]
  have ht := W1Inf.AllBounded.map (universal_modes.{v}) h
  rwa [e, f, d] at ht

/-- Precisely the bounded representations at level c come from vertex modules
with an exhaustive nonnegative filtration respected by homogeneous modes. -/
theorem mode_criterion {S : Type u} [CommRing S] [Algebra ℚ S] (x y c : S)
    {M : Type v} [AddCommGroup M] [Module S M]
    (ρ : AffineYangian (sigma₂ x y) (sigma₃ x y) →ₐ[S] Module.End S M) :
    (∃! D : VertexModule S (W1Inf S x y c) M, W1Inf.onModule D = ρ ∧
      letI := D
      ∃ F : ℤ → Submodule S M, VertexAlgebraTools.EnergyFiltration F ∧ W1Inf.ModeSteps x y c F) ↔
      ρ (psi _ _ 0) = algebraMap S _ c ∧ LowerBounded ρ :=
  (all_modes x y c).criterion ρ

end W1Infinity.YangianCharts
