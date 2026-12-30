module

public import Mathlib.Algebra.Ring.Hom.Defs

/-!
# The three parameters with sum zero and their elementary symmetric functions

These polynomials specialize the independent Yangian parameters to a pair of roots.
They also determine the weights of boxes and the coefficients of the vertex algebra.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

variable {R : Type*} [CommRing R]

/-- `ε₃ = -ε₁ - ε₂`. -/
def eps₃ (ε₁ ε₂ : R) : R := -ε₁ - ε₂

/-- `σ₂ = ε₁ε₂ + ε₂ε₃ + ε₃ε₁`. -/
def sigma₂ (ε₁ ε₂ : R) : R := ε₁ * ε₂ + ε₂ * eps₃ ε₁ ε₂ + eps₃ ε₁ ε₂ * ε₁

/-- `σ₃ = ε₁ε₂ε₃`. -/
def sigma₃ (ε₁ ε₂ : R) : R := ε₁ * ε₂ * eps₃ ε₁ ε₂

/-- `λ = -ε₁ε₂ψ`, the number of free bosons of the third kind. -/
def lamOf (ε₁ ε₂ ψ : R) : R := -(ε₁ * ε₂ * ψ)

variable {S : Type*} [CommRing S] (f : R →+* S)

/-- The third root commutes with change of scalars. -/
theorem map_eps₃ (ε₁ ε₂ : R) : f (eps₃ ε₁ ε₂) = eps₃ (f ε₁) (f ε₂) := by simp [eps₃]

/-- The second elementary symmetric function commutes with change of scalars. -/
theorem map_sigma₂ (ε₁ ε₂ : R) : f (sigma₂ ε₁ ε₂) = sigma₂ (f ε₁) (f ε₂) := by
  simp [sigma₂, map_eps₃]

/-- The third elementary symmetric function commutes with change of scalars. -/
theorem map_sigma₃ (ε₁ ε₂ : R) : f (sigma₃ ε₁ ε₂) = sigma₃ (f ε₁) (f ε₂) := by
  simp [sigma₃, map_eps₃]

end W1Infinity
