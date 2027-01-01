module

public import W1Infinity.Yangian.Signed.ModeAction

/-!
# Shifted words on a spanning set of labels in Y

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

local notation "Y" => Presented k K

open Weights
local notation "R" => Polynomial (P)
local notation "M" => modified (g)
local notation "A₁" => A.satisfies K a b
local notation "W" => mode k K

local notation "V" => fil k K

open Ordered PBW

/-- Signed modes respect the linearity relations of labels. -/
theorem labels_mode (n : ℕ) (m : ℤ) : labels (b) (fun s => W s n m) := by
  have h (j : Bool) (i : ℕ) : labels (b) (fun s => copy k K j (M s n i)) :=
    labels_apply (labels_modified (A₁) n i) _ (map_add (copy k K j)) (map_smul (copy k K j))
  cases m with
  | ofNat i => exact h false i
  | negSucc i =>
    exact labels_apply (h true (2*n+(i+1))) (fun z => (-1:P)^n • z)
      (fun x y => smul_add _ x y) (fun d x => smul_comm _ d x)

/-- The matrix label acts linearly at fixed signed indices. -/
def modeLinear (n : ℕ) (m : ℤ) : Mat P K →ₗ[P] Y where
  toFun X := W (some X) n m
  map_add' := (labels_mode k K n m).2.1
  map_smul' := (labels_mode k K n m).2.2

/-- The mode of the identity matrix in scalar coordinates. -/
theorem mode_identity (n : ℕ) (m : ℤ) : W (some 1) n m = b • W none n m :=
  (labels_mode k K n m).1

variable (S : Set (Mat (Poly k) K)) (all : Prop)
local notation "J" => ChosenMode k K S all

/-- The family of signed letters with selected matrix labels. -/
def chosenLetters : VertexAlgebraTools.Weighted (J) (Y) :=
  ⟨fun i => W i.val.1 i.val.2.1 i.val.2.2, fun i => (i.val.2.1:ℤ)+1⟩

local notation "B" => chosenLetters k K S all

/-- The words in the chosen letters lie in the filtration by all letters. -/
theorem chosen_allowed (d : ℤ) : (B).piece (R) d ≤ V all d := by
  apply VertexAlgebraTools.Weighted.le_of_mem
  rintro ⟨⟨s, n, m⟩, hs⟩
  exact mode_mem k K all s (permitted S all hs) n m

variable (hS : Submodule.span (Poly k) (insert (1 : Mat (Poly k) K) S) = ⊤)
include hS

/-- Every allowed signed mode is a combination of words in the chosen letters of at most its cost. -/
theorem chosen_mode (s : Slot P K) (hs : allowed all s) (n : ℕ) (m : ℤ) :
    W s n m ∈ (B).piece (R) ((n:ℤ)+1) := by
  let Z := ((B).piece (R) ((n:ℤ)+1)).restrictScalars (P)
  have h (t : Slot P K) (ht : Ordered.chosen S all t) : W t n m ∈ Z :=
    (B).mem (R) ⟨(t, n, m), ht⟩
  cases s with
  | none => exact h none (hs.resolve_left (by simp))
  | some X =>
    have hx : X ∈ Submodule.span (P) (insert 1 S) := by rw [hS]; exact Submodule.mem_top
    clear hs
    change modeLinear k K n m X ∈ Z
    induction hx using Submodule.span_induction with
    | mem X hx =>
      rcases hx with rfl|hx
      · by_cases ha : all
        · change W (some 1) n m ∈ _
          rw [mode_identity]
          exact Z.smul_mem _ (h none ha)
        exact h (some 1) (Or.inr ⟨rfl, ha⟩)
      exact h (some X) (Or.inl hx)
    | zero => rw [map_zero]; exact zero_mem _
    | add _ _ _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
    | smul _ _ _ h₁ => rw [map_smul]; exact Z.smul_mem _ h₁

/-- The chosen family gives the same filtration as all labels. -/
theorem chosen_eq (d : ℤ) : (B).piece (R) d = V all d := by
  apply le_antisymm (chosen_allowed k K S all d)
  apply VertexAlgebraTools.Weighted.le_of_mem
  rintro ⟨⟨s, n, m⟩, hs, _⟩
  exact chosen_mode k K S all hS s hs n m

end W1Infinity.DoubleCurrent.LoopShift.Central
