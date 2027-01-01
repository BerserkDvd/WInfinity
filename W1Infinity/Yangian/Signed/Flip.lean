module

public import W1Infinity.Yangian.Signed.PoleAction

/-!
# Exchange acts on the shifted filtration and interchanges the poles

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

open Weights
local notation "R" => Polynomial (P)
local notation "M" => modified (g)

local notation "W" => mode k K

local notation "V" => fil k K
local notation "G" => letters k K
open Ordered PBW

local notation "I" => exchange k K
variable [NeZero K]

omit [NeZero K] in
/-- The exchange takes a signed mode into the piece of the same cost. -/
theorem exchange_mode [Fact (K = 1)] (all : Prop) [Fact all] (s : Slot P K) (hs : allowed all s)
    (n : ℕ) (m : ℤ) : I (W s n m) ∈ V all ((n:ℤ)+1) := by
  cases m with
  | ofNat m =>
    change I (U (M s n m)) ∈ _
    rw [exchange_copy]
    exact negative_filtered k K (modified_degree k K all s hs n m)
  | negSucc m =>
    change I ((-1:P)^n • D (M s n (2*n+(m+1)))) ∈ _
    rw [map_smul (I), exchange_copy]
    exact p_smul k K (positive_filtered k K (modified_degree k K all s hs n _)) _

omit [NeZero K] in
/-- The chart involution respects the signed filtration. -/
theorem exchange_filtered [Fact (K = 1)] {all : Prop} [Fact all] {d : ℤ} {x : Y} (hx : x ∈ V all d) :
    I x ∈ V all d := by
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
  | smul _ _ _ h => rw [exchange_smul]; exact Submodule.smul_mem _ _ h
  | mem _ h =>
    obtain ⟨l, hl, rfl⟩ := h
    apply widen k K hl
    clear hl
    induction l with
    | nil =>
      rw [VertexAlgebraTools.Weighted.word, List.map_nil, List.prod_nil, map_one]
      exact (G all).word_mem (R) []
    | cons j l ih =>
      obtain ⟨⟨s, n, m⟩, hs, _⟩ := j
      rw [VertexAlgebraTools.Weighted.word_cons, VertexAlgebraTools.Weighted.cost_cons, map_mul (I)]
      exact (G all).mul (R) (exchange_mode k K all s hs n m) ih

omit [NeZero K] in
/-- Exchange transports adjoint bounds. -/
theorem exchange_acts [Fact (K = 1)] {all : Prop} [Fact all] {d : ℤ} {x : Y} (h : (G all).Acts (R) x d) :
    (G all).Acts (R) (I x) d := by
  intro e y hy
  have t := exchange_filtered k K (h (exchange_filtered k K hy))
  rw [Ring.lie_def, map_sub (I), map_mul (I), map_mul (I), exchange_involutive k K] at t
  exact t

end W1Infinity.DoubleCurrent.LoopShift.Central
