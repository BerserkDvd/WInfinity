module

public import W1Infinity.Yangian.Signed.ScalarError

/-!
# Central correction at the reflected endpoint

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

local notation "p" => (a*b*eps3 K a b)
local notation "Y" => Presented k K
local notation "C" => central k K
local notation "U" => copy k K false
local notation "D" => copy k K true

open Weights

local notation "M" => modified (g)
local notation "A₁" => A.satisfies K a b

local notation "H" => relations k K

open Ordered PBW

local notation "J" => chunk k K
omit [Algebra ℚ k] in
/-- Rewrite the difference at the raising endpoint. -/
theorem up_difference {B : Type*} [Ring B] [Algebra (Poly k) B]
    {x y z c u v : B} (e : x = -y + p • (z*c)) (h : c*u = u*c) :
    ⁅x, u⁆ - ⁅-y, v⁆ = -⁅y, u-v⁆ + p • (⁅z, u⁆*c) := by
  rw [e, add_lie, smul_lie, charge_bracket _ _ _ h, lie_sub, neg_lie, neg_lie]
  abel

/-- Closure under adding a negated element. -/
theorem neg_add_core {B : Type*} [Ring B] {A : Type*} [CommRing A] [Algebra A B]
    {S : Submodule A B} {x y : B} (h : x ∈ S) (t : y ∈ S) : -x+y ∈ S :=
  S.add_mem (S.neg_mem h) t

/-- Closure under subtraction from a negated element. -/
theorem neg_sub_core {B : Type*} [Ring B] {A : Type*} [CommRing A] [Algebra A B]
    {S : Submodule A B} {x y : B} (h : x ∈ S) (t : y ∈ S) : -x-y ∈ S :=
  S.sub_mem (S.neg_mem h) t

section

variable {X : Type*} [Ring X] [Algebra (Poly k) X]
  (left right : Universal k K →ₐ[Poly k] X)
  (piece : ℤ → Submodule (Poly k) X)
  (inside : ∀ {x : Universal k K} {d : ℤ}, x ∈ (Weights.vertPlus.fil (1:Poly k) (A.gen K (MvPolynomial.X 0)
      (MvPolynomial.X 1)) True) d → left x ∈ piece d)
  (grow : ∀ {d e : ℤ}, d ≤ e → piece d ≤ piece e)
  (act : ∀ i j : ℕ, ∀ {d : ℤ} {x : X}, x ∈ piece d →
    ⁅left (A.gen K (MvPolynomial.X 0 : Poly k) (MvPolynomial.X 1) (none, i, j)), x⁆ ∈ piece (d+i-1))
  (c₀ : X) (level : ∀ {d : ℤ} {x : X}, x ∈ piece d → x*c₀ ∈ piece d)
  (center : ∀ x, c₀*x = x*c₀)
  (up : right (A.gen K (MvPolynomial.X 0 : Poly k) (MvPolynomial.X 1) (none, 1, 0)) = -left (A.gen K
      (MvPolynomial.X 0 : Poly k) (MvPolynomial.X 1) (none, 1, 2)) + ((MvPolynomial.X 0 : Poly k)*MvPolynomial.X
      1*eps3 K (MvPolynomial.X 0) (MvPolynomial.X 1)) • (left (A.gen K (MvPolynomial.X 0 : Poly k) (MvPolynomial.X
      1) (none, 0, 1))*c₀))
  (fixed : right (A.gen K (MvPolynomial.X 0 : Poly k) (MvPolynomial.X 1) (none, 2, 2)) = left (A.gen K
      (MvPolynomial.X 0 : Poly k) (MvPolynomial.X 1) (none, 2, 2)))
  (origin : right (A.gen K (MvPolynomial.X 0 : Poly k) (MvPolynomial.X 1) (none, 0, 0)) = left (A.gen K
      (MvPolynomial.X 0 : Poly k) (MvPolynomial.X 1) (none, 0, 0)))
local notation "T" => fun (n m : ℕ) => g (none, n, m)

include inside grow act level center up in
private theorem at_up {x : A₀} {n m : ℕ} {c : P}
    (h : right x - c • left ((T) n m) ∈ piece n) :
    right ⁅(T) 1 0, x⁆ - (c * (2*n - (m:P))) • left ((T) n (m+1)) ∈ piece n := by
  have e := add_mem (grow (show (n:ℤ) ≤ (n:ℤ)+1 by omega) h)
    (Submodule.smul_mem _ c (inside (raw_degree k K True none (Or.inr trivial) n m)))
  rw [sub_add_cancel] at e
  have t := neg_add_core
    (grow (show (n:ℤ)+(1:ℕ)-1 ≤ n by omega) (act 1 2 h))
    (Submodule.smul_mem _ (p) (level (grow (show (n:ℤ)+1+(0:ℕ)-1 ≤ n by omega) (act 0 1 e))))
  rw [← up_difference k K up (center (right x)),
    Gluing.copy_lie k K, neg_lie, lie_smul, Gluing.copy_lie k K] at t
  have q := (scalar_bounds (A₁) 1 2 n m).2.1
  rw [show 1+n-1=n by omega, show 2+m-1=m+1 by omega] at q
  simp only [Nat.cast_one, Nat.cast_ofNat, one_mul] at q
  have z := Submodule.smul_mem _ c (grow (show ((1:ℕ):ℤ)+n-1 ≤ n by omega) (inside q))
  rw [map_sub, map_smul, smul_sub] at z
  have v := (piece n).sub_mem t z
  rw [sub_neg_eq_add, add_comm (right _), add_sub_sub_cancel, ← mul_smul,
    show c * ((m:P)-2*n) = -(c * (2*n-m)) by ring, neg_smul, ← sub_eq_add_neg] at v
  exact v

include inside grow act fixed in
private theorem at_fixed {x : A₀} {n m : ℕ} {c : P}
    (h : right x - c • left ((T) n m) ∈ piece n) :
    right ⁅(T) 2 2, x⁆ - (c * (2*m - 2*(n:P))) • left ((T) (n+1) (m+1)) ∈ piece (n+1:ℕ) := by
  have t := grow (show (n:ℤ)+(2:ℕ)-1 ≤ ((n+1:ℕ):ℤ) by omega) (act 2 2 h)
  rw [lie_sub, lie_smul, Gluing.copy_lie k K, ← fixed, Gluing.copy_lie k K] at t
  have q := (scalar_bounds (A₁) 2 2 n m).2.1
  rw [show 2+n-1=n+1 by omega, show 2+m-1=m+1 by omega, Nat.cast_ofNat] at q
  have z := Submodule.smul_mem _ c
    (grow (show ((2:ℕ):ℤ)+n-1 ≤ ((n+1:ℕ):ℤ) by omega) (inside q))
  rw [map_sub, map_smul, smul_sub] at z
  rw [mul_smul]
  have e := add_mem t z
  rw [sub_add_sub_cancel] at e
  exact e

include inside grow act level center up fixed
private theorem axis_next (n : ℕ) (hn : 0 < n)
    (h : right ((T) n 0) - (-1:P)^n • left ((T) n (2*n)) ∈ piece n) :
    right ((T) (n+1) 0) - (-1:P)^(n+1) • left ((T) (n+1) (2*(n+1))) ∈ piece (n+1:ℕ) := by
  have t := at_up k K left right piece inside grow act c₀ level center up
    (at_fixed k K left right piece inside grow act fixed h)
  have u := at_fixed k K left right piece inside grow act fixed
    (at_up k K left right piece inside grow act c₀ level center up h)
  have e := (piece (n+1:ℕ)).sub_mem t u
  rw [show (-1:P)^n * (2*n - ((2*n:ℕ):P)) = 0 by push_cast; ring,
    zero_mul, zero_smul, sub_zero, sub_right_comm, ← map_sub, ← lie_lie,
    (A₁).transfer none 2 1, Nat.cast_one, one_add_one_eq_two, smul_lie (2:P) (g (none, 2, 1)) ((T) n 0), ← lie_skew,
    (A₁).tower, map_smul, map_neg, map_smul, smul_neg, ← mul_smul,
    show (-1:P)^n * (2*((2*n:ℕ):P) - 2*n) * (2*((n+1:ℕ):P) - ((2*n+1:ℕ):P)) =
      -(2*n)*(-1)^(n+1) by push_cast; ring, show 2*n+1+1=2*(n+1) by omega,
    mul_smul (-(2*(n:P))) ((-1:P)^(n+1)), neg_smul, neg_sub_neg, ← neg_sub, ← smul_sub] at e
  apply unscale _ (n := 2*n) (by omega)
  rw [Nat.cast_mul, Nat.cast_ofNat]
  exact (piece _).neg_mem_iff.mp e

include origin in
private theorem axis (s : Slot P K) [Fact (K = 1)] (n : ℕ) :
    right (M s n 0) - (-1:P)^n • left (M s n (2*n)) ∈ piece n := by
  obtain ⟨r, hr⟩ := scalar_label k K s
  rw [(hr n 0).1, (hr n (2*n)).1, map_smul, map_smul, smul_comm ((-1:P)^n) r,
    ← smul_sub, modified_axis]
  apply Submodule.smul_mem
  have t := Submodule.smul_mem _ ((-1:P)^n) (inside (scalar_error k K n (2*n)))
  rw [map_sub, smul_sub] at t
  rw [← Submodule.add_mem_iff_left _ t, sub_add_sub_cancel]
  clear t
  cases n with
  | zero =>
    rw [origin, pow_zero, one_smul, sub_self]
    exact zero_mem _
  | succ n =>
    induction n with
    | zero =>
      rw [up, pow_one, neg_one_smul, add_sub_cancel_left]
      exact Submodule.smul_mem _ _ (level (inside (raw_degree k K True none (Or.inr trivial) 0 1)))
    | succ n ih =>
      exact axis_next k K left right piece inside grow act c₀ level center up fixed _
        (Nat.succ_pos n) ih
end

/-- Reflection exchanges the two endpoints modulo one lower degree. -/
theorem endpoint [Fact (K = 1)] (all : Prop) [Fact all] (s : Slot P K) (_ : allowed all s) (n : ℕ) :
    D (M s n 0) - (-1:P)^n • U (M s n (2*n)) ∈ J false all n := by
  rw [show all = True from eq_true Fact.out]
  exact axis k K (X := Y) (U) (D) (fun d => (J false True d).restrictScalars (P))
    (fun h => chunk_mem k K false h) (fun e _ h => relax k K e h)
    (fun i j {_ _} h => chunk_ad k K false i j h) (C) (fun h => central_mul k K h)
    (fun x => (central_commute k K x).eq) (H).up (H).fixed (H).origin s n

end W1Infinity.DoubleCurrent.LoopShift.Central
