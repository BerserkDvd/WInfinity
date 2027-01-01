module

public import W1Infinity.Yangian.Signed.Filtration
public import W1Infinity.Yangian.Chart.Order

/-!
# The shifted vertical degree of the modified modes

This file is a step in the proof of the basis theorem (`W1Infinity.Yangian.Basis.Descent`). It follows section 7 of D.
Gaiotto, M. Rapčák and Y. Zhou, arXiv:2309.16929. There the algebra `Y` is glued from two copies of the algebra `A`.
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

open Weights

local notation "M" => modified (g)
local notation "A₁" => A.satisfies K a b

open Ordered PBW

local notation "L₁" all:max => vertPlus.fil (1:P) (g) all

/-- Degree of the original generator in the chart filtration. -/
theorem raw_degree (all : Prop) (s : Slot P K) (hs : allowed all s) (n m : ℕ) :
    g (s, n, m) ∈ (L₁ all) ((n:ℤ)+1) := by
  simpa only [one_smul, vertPlus, wt, one_mul, zero_mul, add_zero] using
    vertPlus.basic 1 (g) all hs n m

/-- An inner mode with first index `n` has shifted vertical degree at most `n + 1`. -/
theorem inner_degree (all : Prop) (s : Slot P K) (hs : allowed all s) (n m : ℕ) :
    inner (g) s n m ∈ (L₁ all) ((n:ℤ)+1) := by
  induction m with
  | zero => exact raw_degree k K all s hs n 0
  | succ m ih =>
    rw [inner]
    refine Submodule.smul_mem _ _ ?_
    refine vertPlus.widen _ _ _ ?_ (vertPlus.scalar_acts all (A₁) (one_mul a).symm 1 2 ih)
    simp [vertPlus]

/-- Degree bound for the modified generator. -/
theorem modified_degree (all : Prop) (s : Slot P K) (hs : allowed all s) (n m : ℕ) :
    M s n m ∈ (L₁ all) ((n:ℤ)+1) := by
  by_cases hm : m ≤ 2*n
  · rw [modified_inner _ _ hm]
    exact inner_degree k K all s hs n m
  rw [modified_outer _ _ (lt_of_not_ge hm), ← lie_skew]
  refine Submodule.smul_mem _ _ (Submodule.neg_mem _ ?_)
  refine vertPlus.widen _ _ _ ?_
    (vertPlus.low_acts all (A₁) 1 0 1 (by decide) (modified_degree all s hs (n+1) m))
  simp only [vertPlus]
  omega
termination_by m-2*n
decreasing_by omega

end W1Infinity.DoubleCurrent.LoopShift.Central
