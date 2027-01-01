module

public import W1Infinity.Yangian.Signed.ModeAction

/-!
# Bounds for the bracket with a signed scalar mode

This file is a step in the proof of the basis theorem (`W1Infinity.Yangian.Basis.Descent`). It follows section 7 of D.
Gaiotto, M. Rapčák and Y. Zhou, arXiv:2309.16929. There the algebra `Y` is glued from two copies of the algebra `A`.
The statements with the assumption `Fact (K = 1)` are proved only for matrices of size `K = 1`. The assumption
`Fact all` says that all labels are allowed.
-/

@[expose] public section
noncomputable section
namespace W1Infinity.DoubleCurrent.LoopShift.Central
open Parameters
attribute [local instance 100] LieRing.ofAssociativeRing
variable (k : Type*) [Field k] [Algebra ℚ k] (K : ℕ)
local notation "P" => Poly k

local notation "Y" => Presented k K

open Weights
local notation "R" => Polynomial (P)

local notation "W" => mode k K

local notation "V" => fil k K

open Ordered PBW

variable [NeZero K]

/-- The bracket with a scalar mode has the predicted upper bound. -/
theorem scalar_commutator [Fact (K = 1)] (all : Prop) [Fact all] (s : Slot P K) (hs : allowed all s)
    (n : ℕ) (m : ℤ) (j : ℕ) (q : ℤ) :
    ⁅W none n m, W s j q⁆ ∈ V all ((n:ℤ)+j) :=
  widen k K (by omega) (scalar_acts k K all n m (mode_mem k K all s hs j q))

/-- The bound of `scalar_commutator` also holds after the leading term is subtracted, because this term has the same
cost. The better bound is `scalar_lead`. -/
theorem scalar_remainder [Fact (K = 1)] (all : Prop) [Fact all] (s : Slot P K) (hs : allowed all s)
    (n : ℕ) (m : ℤ) (j : ℕ) (q : ℤ) :
    ⁅W none n m, W s j q⁆ - ((n:P)*q-(m:P)*j) • W s (n+j-1) (m+q-1) ∈
      V all ((n:ℤ)+j) := by
  refine sub_core (A := R) (B := Y) (scalar_commutator k K all s hs n m j q) ?_
  by_cases h : n+j=0
  · rw [show (n:P)*q-(m:P)*j = 0 by rw [show n=0 by omega, show j=0 by omega]; simp,
      zero_smul (P) (W s (n+j-1) (m+q-1))]
    exact zero_mem _
  exact p_smul k K (widen k K (by omega)
    (mode_mem k K all s hs (n+j-1) (m+q-1))) _

end W1Infinity.DoubleCurrent.LoopShift.Central
