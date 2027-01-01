module

public import W1Infinity.Yangian.Signed.Modes

/-!
# Shifted vertical degree on signed Y modes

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

local notation "Y" => Presented k K
local notation "C" => central k K

open Weights
local notation "R" => Polynomial (P)

local notation "W" => mode k K

/-- Signed letter family with the cost assigned to each label. -/
def letters (all : Prop) : VertexAlgebraTools.Weighted (ModeIndex (P) K all True) (Y) :=
  ⟨fun i => W i.val.1 i.val.2.1 i.val.2.2, fun i => (i.val.2.1:ℤ)+1⟩

/-- Span of signed words of bounded cost over the central polynomial ring. -/
abbrev fil (all : Prop) := (letters k K all).piece (R)
local notation "G" => letters k K
local notation "V" => fil k K

/-- A signed mode lies in the piece of its assigned cost. -/
theorem mode_mem (all : Prop) (s : Slot P K) (hs : allowed all s) (n : ℕ) (m : ℤ) :
    W s n m ∈ V all ((n:ℤ)+1) :=
  (G all).mem (R) ⟨(s, n, m), hs, Or.inr trivial⟩

/-- Enlarging the bound preserves membership. -/
theorem widen {all : Prop} {d e : ℤ} (h : d ≤ e) : V all d ≤ V all e :=
  (G all).mono (R) h

/-- The negative part of the signed filtration vanishes. -/
theorem negative {all : Prop} {d : ℤ} (hd : d < 0) {x : Y} (hx : x ∈ V all d) : x = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl, _⟩ := hx
    have h : 0 ≤ (G all).cost l :=
      nonneg_cost (G all) (fun _ => add_nonneg (Nat.cast_nonneg _) zero_le_one) l
    omega
  | zero => rfl
  | add _ _ _ _ hx hy => rw [hx, hy, add_zero]
  | smul _ _ _ hx => rw [hx, smul_zero]

/-- The filtration contains the scalar coefficients in degree zero. -/
theorem scalar_fil (all : Prop) (r : R) : algebraMap (R) (Y) r ∈ V all 0 := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ _ ((G all).word_mem (R) [])

/-- The central charge has filtration degree zero. -/
theorem central_fil (all : Prop) : C ∈ V all 0 := by
  rw [← central_X]
  exact scalar_fil k K all _

/-- Scalar multiplication preserves the signed piece. -/
theorem p_smul {all : Prop} {d : ℤ} {x : Y} (h : x ∈ V all d) (t : P) : t • x ∈ V all d :=
  ((V all d).restrictScalars (P)).smul_mem t h

/-- Multiplication by the central generator preserves the signed piece. -/
theorem c_mul {all : Prop} {d : ℤ} {x : Y} (h : x ∈ V all d) : x * C ∈ V all d := by
  have e := (V all d).smul_mem Polynomial.X h
  rw [Algebra.smul_def, central_X, (central_commute k K x).eq] at e
  exact e

/-- Membership in a piece of negative degree is equivalent to vanishing. -/
theorem negative_iff {all : Prop} {d : ℤ} (hd : d < 0) (x : Y) :
    x ∈ V all d ↔ x = 0 :=
  ⟨negative k K hd, by rintro rfl; exact zero_mem _⟩

end W1Infinity.DoubleCurrent.LoopShift.Central
