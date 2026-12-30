module

public import VertexAlgebraTools.Series.Expansion
public import W1Infinity.Correlators.Family
public import W1Infinity.Parameters

/-!
# The rational functions of the sphere correlators
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Inf

open VertexAlgebraTools

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- **The sphere correlators as rational functions**: the coefficients of `∏ᵢ (-ε₃∂ᵢ)^{λ-sᵢ}` in the `λ`-th
power, `λ = -ε₁ε₂ψ`, of the operator `∑ ∏ (-ε₁ε₂)/(xᵢ-xⱼ)² ∏ (-ε₃∂ₖ)`, summed over the sets of disjoint pairs of
points. -/
def sphereCor (ε₁ ε₂ ψ : R) {n : ℕ} (s : Fin n → ℕ) : ConfigRing n R :=
  wickPow (algebraMap R (ConfigRing n R)) ratDeriv (fun i j => ConfigRing.invDiff0 i j ^ 2)
    (algebraMap R _ (ε₁ * ε₂)) (algebraMap R _ (eps₃ ε₁ ε₂)) (lamOf ε₁ ε₂ ψ) s

end W1Infinity.W1Inf
