module

public import W1Infinity.Yangian.Signed.Degree

/-!
# Central scalar extension of each shifted piece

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
local notation "A₀" => Universal k K

local notation "Y" => Presented k K
local notation "C" => central k K

open Weights
local notation "R" => Polynomial (P)

local notation "A₁" => A.satisfies K a b

open Ordered PBW

local notation "L₁" all:max => vertPlus.fil (1:P) (g) all

/-- Image of a filtered chart piece after allowing polynomial central coefficients. -/
def chunk (i : Bool) (all : Prop) (d : ℤ) : Submodule (R) (Y) :=
  Submodule.span (R) (copy k K i '' ((L₁ all) d : Set (A₀)))
local notation "J" => chunk k K

/-- An element of a chart piece belongs to its extended image. -/
theorem chunk_mem (i : Bool) {all : Prop} {d : ℤ} {x : A₀} (hx : x ∈ (L₁ all) d) :
    copy k K i x ∈ J i all d :=
  Submodule.subset_span ⟨x, hx, rfl⟩

/-- The extended piece is closed under scalar multiplication. -/
theorem central_smul {S : Submodule (R) (Y)} {x : Y} (r : P) (h : x ∈ S) :
    r • x ∈ S := (S.restrictScalars (P)).smul_mem r h

/-- Multiplication by the central generator preserves each piece. -/
theorem central_mul {S : Submodule (R) (Y)} {x : Y} (h : x ∈ S) : x*C ∈ S := by
  have e := S.smul_mem Polynomial.X h
  rw [Algebra.smul_def, central_X, (central_commute k K x).eq] at e
  exact e

/-- Cancel an invertible scalar in a piece membership test. -/
theorem central_unscale {S : Submodule (R) (Y)} {x : Y} {n : ℕ} (hn : 0 < n)
    (h : (n:P) • x ∈ S) : x ∈ S :=
  unscale (B := Y) («R» := P) (S.restrictScalars (P)) hn h

omit [Algebra ℚ k] in
/-- Extend an adjoint bound from a spanning set. -/
theorem ad_span {B : Type*} [Ring B] [Algebra (Polynomial (Poly k)) B]
    (x : B) {S : Set B} {T : Submodule (R) B}
    (h : ∀ y ∈ S, ⁅x, y⁆ ∈ T) {y : B} (hy : y ∈ Submodule.span (R) S) :
    ⁅x, y⁆ ∈ T := by
  induction hy using Submodule.span_induction with
  | zero => rw [lie_zero]; exact zero_mem _
  | add _ _ _ _ h₁ h₂ => rw [lie_add]; exact add_mem h₁ h₂
  | smul _ _ _ h₁ => rw [lie_smul]; exact Submodule.smul_mem _ _ h₁
  | mem y hy => exact h y hy

/-- The action on an extended chart piece follows from a bound on its generators. -/
theorem chunk_acts (i : Bool) {all : Prop} {x : A₀} {d e : ℤ}
    (h : ∀ y ∈ (L₁ all) d, ⁅x, y⁆ ∈ (L₁ all) e)
    {y : Y} (hy : y ∈ J i all d) : ⁅copy k K i x, y⁆ ∈ J i all e := by
  refine ad_span k (B := Y) _ ?_ hy
  rintro _ ⟨z, hz, rfl⟩
  rw [Gluing.copy_lie k K (B := Y)]
  exact chunk_mem k K i (h z hz)

/-- Commuting past a central factor in a product. -/
theorem charge_bracket {B : Type*} [Ring B] (x y c : B) (h : c*y = y*c) :
    ⁅x*c, y⁆ = ⁅x, y⁆*c := by
  rw [Ring.lie_def, Ring.lie_def, mul_assoc, h, sub_mul, mul_assoc, mul_assoc]

/-- The central coefficient may be taken outside the bracket. -/
theorem charge_lie (x y : Y) : ⁅x*C, y⁆ = ⁅x, y⁆*C :=
  charge_bracket (B := Y) x y (C) (central_commute k K y).eq

/-- Enlarge the degree bound of an extended chart piece. -/
theorem relax {i : Bool} {all : Prop} {d e : ℤ} (h : d ≤ e) :
    J i all d ≤ J i all e := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x, hx, rfl⟩
  exact chunk_mem k K i (vertPlus.widen _ _ _ h hx)

/-- An adjoint action respects the shift on the extended generators. -/
theorem shifted_ad {all : Prop} (n m : ℕ) {d : ℤ} {y : A₀}
    (h : y ∈ (L₁ all) d) :
    ⁅g (none, n, m), y⁆ ∈ (L₁ all) (d+n-1) := by
  refine vertPlus.widen _ _ _ ?_ (vertPlus.scalar_acts all (A₁) (one_mul a).symm n m h)
  simp only [vertPlus, one_mul, zero_mul, add_zero]
  omega

/-- The adjoint bound on the entire extended chart piece. -/
theorem chunk_ad (i : Bool) {all : Prop} (n m : ℕ) {d : ℤ} {y : Y}
    (h : y ∈ J i all d) :
    ⁅copy k K i (g (none, n, m)), y⁆ ∈ J i all (d+n-1) :=
  chunk_acts k K i (fun _ hy => shifted_ad k K n m hy) h

end W1Infinity.DoubleCurrent.LoopShift.Central
