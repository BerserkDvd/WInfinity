module

public import W1Infinity.Yangian.Basis.M2Basis
import W1Infinity.Yangian.ScalarExtension.Descent

/-!
# Injectivity of the M2 homomorphism for arbitrary parameters

The ordered words in the first chart form a subset of a basis. Projection gives a
linear retraction over the polynomial ring in the two roots. Base change and
descent along a free splitting ring prove injectivity also for nonsplit parameters.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.YangianCharts

open VertexAlgebraTools W1Infinity.DoubleCurrent W1Infinity.DoubleCurrent.Parameters
open W1Infinity.DoubleCurrent.LoopShift W1Infinity.DoubleCurrent.LoopShift.Central
open GeneratingFunctions W1Infinity.Yangian W1Infinity.Yangian.Shifted

local notation "P" => Poly ℚ
local notation "a" => (MvPolynomial.X 0 : P)
local notation "b" => (MvPolynomial.X 1 : P)

variable {S : Type*} [CommRing S] [Algebra ℚ S]

/-- Injectivity after specifying the two roots in the base ring. -/
theorem m2_injective_of_roots (x y : S) :
    Function.Injective (m2ToYangian (sigma₂ x y) (sigma₃ x y)) := by
  obtain ⟨p, hp⟩ := m2_retraction
  let g : P →+* S := (MvPolynomial.aeval (R := ℚ) (values x y)).toRingHom
  have h₀ : g a = x := by simp [g, values]
  have h₁ : g b = y := by simp [g, values]
  apply injective_of_retraction p hp g
  · simp [sigma₂, eps₃, h₀, h₁]
  · simp [sigma₃, eps₃, h₀, h₁]

/-- The M2 algebra embeds in the affine Yangian over any commutative `ℚ`-algebra. -/
theorem m2ToYangian_injective (s t : S) : Function.Injective (m2ToYangian s t) :=
  injective_of_all_roots (fun _ _ _ => m2_injective_of_roots) s t

end W1Infinity.YangianCharts
