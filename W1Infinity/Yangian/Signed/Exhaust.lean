module

public import W1Infinity.Yangian.Signed.Reflect

/-!
# Generation and exhaustion for the shifted filtration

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
local notation "A₀" => Universal k K
local notation "base" => RingHom.mapMatrix (algebraMap k (P))

local notation "Y" => Presented k K

open Weights
local notation "R" => Polynomial (P)

local notation "V" => fil k K
local notation "G" => letters k K
open Ordered PBW

local notation "L₁" all:max => vertPlus.fil (1:P) (g) all

local notation "B" all:max => Algebra.adjoin (R) (Set.range (VertexAlgebraTools.Weighted.val (G all)))
variable [NeZero K]

omit [NeZero K] in
/-- The image in `Y` of every filtered piece of a copy lies in the algebra that the signed modes generate. -/
theorem shifted_copy [Fact (K = 1)] (i : Bool) {all : Prop} [Fact all] {d : ℤ} {x : A₀}
    (h : x ∈ (L₁ all) d) : copy k K i x ∈ B all := by
  apply (G all).piece_le (R) d
  cases i with
  | false => exact positive_filtered k K h
  | true => exact negative_filtered k K h

omit [NeZero K] in
/-- The generated algebra contains the full image of a chart. -/
theorem image_mem [Fact (K = 1)] (i : Bool) (x : A₀) : copy k K i x ∈ B True := by
  induction x using A.induction with
  | mode j =>
    obtain ⟨s, n, m⟩ := j
    exact shifted_copy k K i (raw_degree k K True s (Or.inr trivial) n m)
  | «base» r =>
    rw [AlgHom.commutes, ← central_C]
    exact (B True).algebraMap_mem _
  | add _ _ h₁ h₂ => rw [map_add]; exact (B True).add_mem h₁ h₂
  | mul _ _ h₁ h₂ => rw [map_mul]; exact (B True).mul_mem h₁ h₂

omit [NeZero K] in
/-- For `K = 1` the signed modes and the central element generate the glued algebra. -/
theorem modes_generate [Fact (K = 1)] : (B True) = ⊤ := by
  apply top_unique
  intro x _
  exact generate k K ((B True).restrictScalars (P))
    (by rw [← central_X]; exact (B True).algebraMap_mem _) (image_mem k K) x

omit [NeZero K] in
/-- For `K = 1` every element belongs to a finite stage of the signed filtration. -/
theorem exhaustive [Fact (K = 1)] (x : Y) : ∃ d, x ∈ V True d := by
  apply exhaust_words (G True)
  rw [modes_generate]
  exact Algebra.mem_top

end W1Infinity.DoubleCurrent.LoopShift.Central
