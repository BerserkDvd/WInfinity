module

public import W1Infinity.Yangian.Signed.Bounds

/-!
# Error spaces for scalar leading brackets, retaining degree-zero central terms

This file is a step in the proof of the basis theorem (`W1Infinity.Yangian.Basis.Descent`). It follows section 7 of D.
Gaiotto, M. Rapčák and Y. Zhou, arXiv:2309.16929. There the algebra `Y` is glued from two copies of the algebra `A`.
The statements with the assumption `Fact (K = 1)` are proved only for matrices of size `K = 1`.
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

open Weights
local notation "M" => modified (g)

local notation "V" => fil k K
local notation "G" => letters k K
open Ordered PBW

local notation "T" => mode k K none

/-- Submodule of allowable errors in the principal symbol calculation. -/
def errorPiece (d : ℤ) : Submodule (P) (Y) := (V True (max d 0)).restrictScalars (P)

/-- The bracket agrees with the determinant expression up to the allowed error. -/
def Poisson (n : ℕ) (m : ℤ) (j : ℕ) (q : ℤ) : Prop :=
  ⁅T n m, T j q⁆ - ((n:P)*q-(m:P)*j) • T (n+j-1) (m+q-1) ∈
    errorPiece k K ((n:ℤ)+j-1)

local notation "Z" => errorPiece k K

/-- Increase the bound on a symbol error. -/
theorem error_widen {d e : ℤ} (h : d ≤ e) : Z d ≤ Z e :=
  fun _ hx => widen k K (max_le_max_right 0 h) hx

/-- A lower filtered piece is contained in the error space. -/
theorem error_of_fil {d e : ℤ} (h : d ≤ max e 0) {x : Y} (hx : x ∈ V True d) :
    x ∈ Z e := widen k K h hx

/-- Linear combinations of central elements are central. -/
theorem central_span {A B : Type*} [CommRing A] [Ring B] [Algebra A B]
    {S : Set B} (h : ∀ x ∈ S, ∀ y : B, ⁅y, x⁆ = 0)
    {x : B} (hx : x ∈ Submodule.span A S) (y : B) : ⁅y, x⁆ = 0 := by
  induction hx using Submodule.span_induction with
  | zero => rw [lie_zero]
  | add _ _ _ _ h₁ h₂ => rw [lie_add, h₁, h₂, add_zero]
  | smul _ _ _ u => rw [lie_smul, u, smul_zero]
  | mem x h' => exact h x h' y

/-- Central terms contribute zero to the adjoint action. -/
theorem zero_central {x : Y} (h : x ∈ V True 0) (y : Y) : ⁅y, x⁆ = 0 := by
  refine central_span (A := Polynomial (P)) (B := Y) ?_ h y
  rintro _ ⟨l, hl, rfl⟩ z
  cases l with
  | nil => exact sub_eq_zero.mpr ((mul_one z).trans (one_mul z).symm)
  | cons j l =>
    rw [VertexAlgebraTools.Weighted.cost_cons] at hl
    have nn := nonneg_cost (G True) (fun _ => add_nonneg (Nat.cast_nonneg _) zero_le_one) l
    change (j.val.2.1:ℤ)+1+_ ≤ _ at hl
    omega

/-- Control the adjoint action of an error term. -/
theorem error_acts {x : Y} {e d : ℤ} (h : (G True).Acts (Polynomial (P)) x e)
    {y : Y} (hy : y ∈ Z d) : ⁅x, y⁆ ∈ Z (e+d) := by
  by_cases hd : d ≤ 0
  · unfold errorPiece at hy
    rw [max_eq_right hd] at hy
    rw [zero_central k K hy]
    exact zero_mem _
  unfold errorPiece at hy
  rw [max_eq_left (le_of_not_ge hd)] at hy
  exact error_of_fil k K (le_max_left _ _) (h hy)

variable [NeZero K]

/-- The adjoint bound for a scalar error. -/
theorem scalar_error_acts [Fact (K = 1)] (n : ℕ) (m : ℤ) {d : ℤ} {y : Y} (hy : y ∈ Z d) :
    ⁅T n m, y⁆ ∈ Z ((n:ℤ)-1+d) :=
  error_acts k K (scalar_acts k K True n m) hy

/-- The action bound after applying a chart inclusion. -/
theorem copied_action [Fact (K = 1)] (i : Bool) (n m : ℕ) :
    (G True).Acts (Polynomial (P)) (copy k K i (M none n m)) ((n:ℤ)-1) := by
  intro d y hy
  cases i with
  | false => exact modified_action k K True none n m d y hy
  | true =>
    have h := exchange_acts k K (all := True) (x := U (M none n m))
      (d := (n:ℤ)-1) (modified_acts k K True none n m) hy
    rw [exchange_copy] at h
    exact h

end W1Infinity.DoubleCurrent.LoopShift.Central
