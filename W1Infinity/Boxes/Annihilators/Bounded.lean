module

public import W1Infinity.Boxes.Modules.BoxExtension
public import W1Infinity.Boxes.Legs.LegWeights

/-!
# Modules that are bounded by the plane partitions with given legs

Let `Λ` be a triple of Young diagrams and let `N` be a box. On a highest weight vector with the function of the legs `Λ`
the operator `L₀` has the eigenvalue `h_Λ = legsWeight ε₁ ε₂ ψ Λ`. A module `U` of level `ψ` over `W_{1+∞}` is called
bounded by `(Λ, N)` (`IsBounded`) if it is the sum of the eigenspaces of `L₀` for `h_Λ, h_Λ + 1, h_Λ + 2, …`, and if the
dimension of the eigenspace for `h_Λ + d` is at most the number of the plane partitions with the legs `Λ` that do not
contain `N` and have `d` boxes outside of the legs. This number is finite (`AvoidStates.finite_size`).

The definition is meant for the level that belongs to the box `N`, `σ₃ψ + h_N = 0`, and for a box `N` outside of the
legs. These two conditions are not part of the definition. If `N` belongs to the legs, then the number in the definition
is the number of all plane partitions with the legs `Λ` and `d` more boxes.
-/

@[expose] public section

namespace W1Infinity

open VertexAlgebraTools GeneratingFunctions W1Infinity.W1Inf BoxSet

/-- **Bounded modules**: `U` is the sum of the eigenspaces of `L₀` for `h_Λ + d`, `d = 0, 1, 2, …`. These eigenspaces
are finite dimensional, and their dimensions are at most the numbers of the plane partitions with the legs `Λ` that do
not contain the box `N` and have `d` boxes outside of the legs. Here `h_Λ` is the eigenvalue of `L₀` on a highest weight
vector with the function of the legs. -/
def IsBounded {K : Type*} [Field K] [Algebra ℚ K] (ε₁ ε₂ ψ : K) (Λ : Fin 3 → YoungDiagram) (N : Box) (U : Type*)
    [AddCommGroup U] [Module K U] [VertexModule K (W1Inf K ε₁ ε₂ ψ) U] : Prop :=
  (⨆ d : ℕ, (modeL ε₁ ε₂ ψ U 0).eigenspace (legsWeight ε₁ ε₂ ψ Λ + d) = ⊤) ∧
    ∀ d : ℕ, FiniteDimensional K ((modeL ε₁ ε₂ ψ U 0).eigenspace (legsWeight ε₁ ε₂ ψ Λ + d)) ∧
      Module.finrank K ((modeL ε₁ ε₂ ψ U 0).eigenspace (legsWeight ε₁ ε₂ ψ Λ + d)) ≤
        Nat.card {T : AvoidStates (legs Λ) N // T.1.size = d}

end W1Infinity
