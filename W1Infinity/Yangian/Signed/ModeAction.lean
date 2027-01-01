module

public import W1Infinity.Yangian.Signed.ActionPiece

/-!
# Adjoint bounds for every signed mode in Y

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
local notation "a" => (MvPolynomial.X 0 : P)
local notation "b" => (MvPolynomial.X 1 : P)
local notation "g" => A.gen K a b

local notation "Y" => Presented k K

local notation "U" => copy k K false
local notation "D" => copy k K true
local notation "E" => U (g (none, 0, 1))

open Weights
local notation "R" => Polynomial (P)
local notation "M" => modified (g)
local notation "A₁" => A.satisfies K a b
local notation "W" => mode k K

local notation "V" => fil k K
local notation "G" => letters k K
open Ordered PBW

local notation "𝔄" all:max => VertexAlgebraTools.Weighted.Acts (G all) (R)
variable [NeZero K]
local notation "𝒜" => action k K

/-- Bound the adjoint action of a mode on the coordinate axis. -/
theorem axis_acts [Fact (K = 1)] (all : Prop) [Fact all] (s : Slot P K) (n : ℕ) :
    g (s, n, 0) ∈ 𝒜 all ((n:ℤ)-(if s.isSome then (0:ℤ) else 1)) := by
  cases n with
  | zero => exact diagonal_acts k K all s 0 (by decide)
  | succ n =>
    induction n with
    | zero =>
      have u : g (none, 1, 0) ∈ 𝒜 all 0 := momentum_acts k K all
      have v : g (s, 1, 1) ∈ 𝒜 all ((↑(1:ℕ):ℤ)-(if s.isSome then (0:ℤ) else 1)) := diagonal_acts k K all s 1 (by decide)
      have e : ⁅g (none, 1, 0), g (s, 1, 1)⁆ = g (s, 1, 0) := by
        rw [(A₁).low 1 0 (by decide)]; simp
      rw [← e, ← zero_add ((↑(1:ℕ):ℤ)-(if s.isSome then (0:ℤ) else 1))]
      intro d y hy
      exact action_lie k K u v hy
    | succ n ih =>
      apply unscale _ (n := n+1) (by omega)
      rw [← (A₁).tower, show ((n+1+1:ℕ):ℤ)-(if s.isSome then (0:ℤ) else 1) =
        ((n+1:ℕ):ℤ)-(if s.isSome then (0:ℤ) else 1) + 1 by omega]
      exact action_lie k K ih (tower_acts k K all)

/-- Bound the action of an inner mode. -/
theorem inner_acts [Fact (K = 1)] (all : Prop) [Fact all] (s : Slot P K) (n m : ℕ) :
    inner (g) s n m ∈ 𝒜 all ((n:ℤ)-(if s.isSome then (0:ℤ) else 1)) := by
  induction m with
  | zero => exact axis_acts k K all s n
  | succ m ih =>
    rw [inner]
    apply Submodule.smul_mem
    rw [← zero_add ((n:ℤ)-(if s.isSome then (0:ℤ) else 1))]
    exact action_lie k K (raise_acts k K all) ih

/-- The modified mode acts by the prescribed change in cost. -/
theorem modified_action [Fact (K = 1)] (all : Prop) [Fact all] (s : Slot P K) (n m : ℕ) :
    ∀ d y, y ∈ V all d →
      ⁅U (M s n m), y⁆ ∈ V all (((n:ℤ)-(if s.isSome then (0:ℤ) else 1))+d) := by
  intro d y hy
  by_cases hm : m ≤ 2*n
  · rw [modified_inner _ _ hm]
    exact inner_acts k K all s n m hy
  rw [modified_outer _ _ (lt_of_not_ge hm), map_smul (U),
    smul_lie _ (U ⁅M s (n+1) m, g (none, 0, 1)⁆) y, ← Gluing.copy_lie k K (B := Y)]
  rw [show (n:ℤ)-(if s.isSome then (0:ℤ) else 1) =
    ((n+1:ℕ):ℤ)-(if s.isSome then (0:ℤ) else 1) + (-1) by omega]
  exact p_smul k K ((G all).acts_lie (R)
    (x := U (M s (n+1) m)) (y := E) (k := ((n+1:ℕ):ℤ)-(if s.isSome then (0:ℤ) else 1))
    (l := -1) (fun {e z} hz => modified_action all s (n+1) m e z hz)
      (positive_pole_acts k K all) hy) _
termination_by m-2*n
decreasing_by omega

/-- Adjoint bound for a modified generator. -/
theorem modified_acts [Fact (K = 1)] (all : Prop) [Fact all] (s : Slot P K) (n m : ℕ) :
    M s n m ∈ 𝒜 all ((n:ℤ)-(if s.isSome then (0:ℤ) else 1)) := by
  intro d y hy
  exact modified_action k K all s n m d y hy

/-- Adjoint bound for every signed mode. -/
theorem signed_acts [Fact (K = 1)] (all : Prop) [Fact all] (s : Slot P K) (n : ℕ) (m : ℤ) :
    (𝔄 all) (W s n m) ((n:ℤ)-(if s.isSome then (0:ℤ) else 1)) := by
  cases m with
  | ofNat m => exact modified_acts k K all s n m
  | negSucc m =>
    intro e x hx
    have h := exchange_acts k K (all := all) (x := U (M s n (2*n+(m+1))))
      (d := (n:ℤ)-(if s.isSome then (0:ℤ) else 1)) (modified_acts k K all s n (2*n+(m+1))) hx
    rw [exchange_copy] at h
    change ⁅(-1:P)^n • D (M s n (2*n+(m+1))), x⁆ ∈ _
    rw [smul_lie ((-1:P)^n) (D (M s n (2*n+(m+1)))) x]
    exact p_smul k K h _

/-- The bound specialized to scalar modes. -/
theorem scalar_acts [Fact (K = 1)] (all : Prop) [Fact all] (n : ℕ) (m : ℤ) :
    (𝔄 all) (W none n m) ((n:ℤ)-1) := signed_acts k K all none n m

end W1Infinity.DoubleCurrent.LoopShift.Central
