module

public import W1Infinity.Degenerate.RightStep
import W1Infinity.Yangian.Coproduct.ModeTensor

/-!
# Ground vectors in an ordered tensor product

Keep the level in the type of a module with a chosen vector. A product
of ground vectors satisfying the vacuum equations again satisfies them.
An endpoint step can be extended by any factor on the left.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Degenerate

open VertexAlgebraTools GeneratingFunctions W1Infinity.W1Inf
open scoped TensorProduct

universe u

variable {K : Type u} [Field K] [Algebra ℚ K]

/-- A module with a specified vector, without a simplicity assumption. -/
structure GroundTensor (a b z : K) where
  carrier : Type u
  [group : AddCommGroup carrier]
  [module : Module K carrier]
  [vertex : VertexModule K (W1Inf K a b z) carrier]
  vector : carrier

attribute [instance] GroundTensor.group GroundTensor.module GroundTensor.vertex

namespace GroundTensor

variable {a b z c : K}

attribute [local instance] tensorModule

/-- A single boson at its momentum ground state. -/
def boson (hz : z ≠ 0) (hc : centralCharge a b z = 1) (p : K) : GroundTensor a b z where
  carrier := FockSpace hz hc p
  vector := fockVac hz hc p

/-- Ordered tensor product of two pointed spaces. -/
def tensor (X : GroundTensor a b z) (Y : GroundTensor a b c) : GroundTensor a b (z+c) where
  carrier := X.carrier ⊗[K] Y.carrier
  vector := X.vector ⊗ₜ Y.vector

/-- The two vacuum equations needed for the junction identity. -/
def Initial (X : GroundTensor a b z) : Prop :=
  energyOp a b z X.carrier X.vector = 0 ∧ ∀ n : ℕ, modeJ a b z X.carrier n X.vector = 0

/-- The zero momentum boson satisfies the initial conditions. -/
theorem initial_boson (hz : z ≠ 0) (hc : centralCharge a b z = 1) : (boson hz hc 0).Initial :=
  ⟨energyOp_fockVac hz hc, modeJ_fockVac hz hc⟩

/-- The initial conditions are preserved by tensor products. -/
theorem Initial.tensor {X : GroundTensor a b z} {Y : GroundTensor a b c}
    (hx : X.Initial) (hy : Y.Initial) : (X.tensor Y).Initial := by
  constructor
  · change energyOp a b (z+c) (X.carrier ⊗[K] Y.carrier) (X.vector ⊗ₜ Y.vector) = 0
    rw [energyOp_tmul a b z c (K := 0) (fun m _ => hx.2 m) (fun m _ => hy.2 m), hx.1, hy.1,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, Finset.range_zero, Finset.sum_empty,
      smul_zero, zero_add, zero_add]
  · intro n
    change modeJ a b (z+c) (X.carrier ⊗[K] Y.carrier) n (X.vector ⊗ₜ Y.vector) = 0
    rw [modeJ_tmul, hx.2, hy.2, TensorProduct.zero_tmul, TensorProduct.tmul_zero, zero_add]

/-- One right endpoint changing the chosen vector. -/
abbrev Step (ε t : K) (X Y : GroundTensor a b z) : Prop := RightStep a b z ε t X.vector Y.vector

/-- The kernel condition for a list of exterior fields. -/
abbrev Product (X : GroundTensor a b z) (L : List (LineKind (sigma₂ a b) (sigma₃ a b) × K)) : Prop :=
  EndpointProduct a b z X.vector L

/-- Adjoining a spectator on the left preserves a step. -/
theorem Step.left {X Y : GroundTensor a b z} {ε t : K} (h : Step ε t X Y)
    (P : GroundTensor a b c) : Step ε t (P.tensor X) (P.tensor Y) :=
  RightStep.spectator h P.vector

end GroundTensor

end W1Infinity.Degenerate
