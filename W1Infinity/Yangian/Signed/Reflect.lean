module

public import W1Infinity.Yangian.Signed.Transfer
public import W1Infinity.Yangian.Signed.Strip

/-!
# Gluing the shifted vertical filtrations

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

local notation "D" => copy k K true

open Weights

local notation "M" => modified (g)

local notation "W" => mode k K

local notation "V" => fil k K

open Ordered PBW

local notation "L₁" all:max => vertPlus.fil (1:P) (g) all

/-- Reflection up to a lower filtered term assuming the preceding bounds. -/
theorem reflect_low [Fact (K = 1)] {all : Prop} [Fact all] (s : Slot P K) (hs : allowed all s)
    (n m : ℕ) (h : Bounded k K true all n) :
    D (M s n m) - (-1:P)^n • W s n (2*n-m) ∈ V all n := by
  by_cases hm : m ≤ 2*n
  · rw [show 2*(n:ℤ)-(m:ℤ) = ((2*n-m:ℕ):ℤ) by omega, mode_nat]
    exact sup_le (chunk_le k K (positive_bounded k K all n)) (chunk_le k K h)
      (sum_strip k K all s hs n m hm)
  rw [mode_outside k K s n m (lt_of_not_ge hm), sub_self ((-1:P)^n • W s n (2*n-m))]
  exact zero_mem _

/-- The opposite chart is bounded in every degree. -/
theorem negative_bounded [Fact (K = 1)] (all : Prop) [Fact all] (d : ℤ) : Bounded k K true all d := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hnd s hs m
    have h : Bounded k K true all n := fun j hj => ih j (by omega) (by omega)
    apply transfer_generator k K h s hs m
    have u := widen k K (show (n:ℤ) ≤ (n:ℤ)+1 by omega) (reflect_low k K s hs n m h)
    have t := add_mem u (p_smul k K (mode_mem k K all s hs n (2*n-m)) ((-1:P)^n))
    rw [sub_add_cancel (D (M s n m)) ((-1:P)^n • W s n (2*n-m))] at t
    exact t

/-- Inclusion of the opposite chart preserves the filtered pieces. -/
theorem negative_filtered [Fact (K = 1)] {all : Prop} [Fact all] {d : ℤ} {x : A₀} (h : x ∈ (L₁ all) d) :
    D x ∈ V all d := transfer_low k K (negative_bounded k K all d) h

/-- The reflected generator agrees with the signed mode up to lower cost. -/
theorem reflected [Fact (K = 1)] (all : Prop) [Fact all] (s : Slot P K) (hs : allowed all s) (n m : ℕ) :
    D (M s n m) - (-1:P)^n • W s n (2*n-m) ∈ V all n :=
  reflect_low k K s hs n m (negative_bounded k K all n)

/-- Reflection of a scalar generator up to lower cost. -/
theorem reflected_scalar [Fact (K = 1)] (n m : ℕ) :
    D (M none n m) - (-1:P)^n • W none n (2*n-m) ∈ V True n :=
  reflected k K True _ (Or.inr trivial) n m

end W1Infinity.DoubleCurrent.LoopShift.Central
