module

public import W1Infinity.Yangian.Signed.Reflect

/-!
# Exchange of the two central shifted pieces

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

local notation "V" => fil k K

open Ordered PBW

local notation "J" => chunk k K

local notation "I" => exchange k K

/-- Exchange acts on a central polynomial by negating its variable. -/
theorem exchange_scalar (r : R) : I (algebraMap (R) (Y) r) =
    algebraMap (R) (Y) (r.comp (-Polynomial.X)) := by
  induction r using Polynomial.induction_on' with
  | add q u hq hu =>
    rw [map_add, map_add (I), hq, hu, Polynomial.add_comp, map_add]
  | monomial n z =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, central_X, central_C,
      map_mul (I), map_pow, exchange_central, AlgHom.commutes, Polynomial.mul_comp,
      Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, map_mul, map_pow, map_neg, central_X, central_C]

/-- Exchange is semilinear for the change of central parameter. -/
theorem exchange_smul (r : R) (x : Y) : I (r • x) = r.comp (-Polynomial.X) • I x := by
  rw [Algebra.smul_def, map_mul (I), exchange_scalar, Algebra.smul_def]

/-- Exchange carries a chart piece to the opposite piece. -/
theorem exchange_piece {i : Bool} {all : Prop} {d : ℤ} {x : Y} (h : x ∈ J i all d) :
    I x ∈ J (!i) all d := by
  induction h using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
  | smul _ _ _ h => rw [exchange_smul]; exact Submodule.smul_mem _ _ h
  | mem _ h =>
    obtain ⟨y, hy, rfl⟩ := h
    rw [exchange_copy]
    exact chunk_mem k K _ hy

/-- The endpoint estimate after exchanging the charts. -/
theorem reverse_endpoint [Fact (K = 1)] (all : Prop) [Fact all] (s : Slot P K) (hs : allowed all s) (n : ℕ) :
    U (g (s, n, 0)) - (-1:P)^n • D (M s n (2*n)) ∈ J true all n := by
  have e := exchange_piece k K (endpoint k K all s hs n)
  rw [map_sub (I), map_smul (I), exchange_copy, exchange_copy, modified_axis] at e
  exact e

/-- Bound the opposite chart along the coordinate axis. -/
theorem opposite_axis [Fact (K = 1)] (all : Prop) [Fact all] (s : Slot P K) (hs : allowed all s) (n : ℕ) :
    U (g (s, n, 0)) ∈ J true all ((n:ℤ)+1) := by
  have h := relax k K (show (n:ℤ) ≤ n+1 by omega) (reverse_endpoint k K all s hs n)
  have u := central_smul k K ((-1:P)^n) (chunk_mem k K true (modified_degree k K all s hs n (2*n)))
  have e := add_mem h u
  rw [sub_add_cancel (U (g (s, n, 0))) ((-1:P)^n • D (M s n (2*n)))] at e
  exact e

/-- Each extended chart piece is contained in the signed filtration. -/
theorem chunk_filtered [Fact (K = 1)] (i : Bool) (all : Prop) [Fact all] (d : ℤ) : J i all d ≤ V all d := by
  apply chunk_le
  cases i with
  | false => exact positive_bounded k K all d
  | true => exact negative_bounded k K all d

end W1Infinity.DoubleCurrent.LoopShift.Central
