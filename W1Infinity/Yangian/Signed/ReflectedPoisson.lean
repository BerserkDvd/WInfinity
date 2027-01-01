module

public import W1Infinity.Yangian.Signed.PositivePoisson

/-!
# Scalar leading brackets on the reflected chart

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

local notation "D" => copy k K true

open Weights
local notation "M" => modified (g)

open Ordered PBW

local notation "T" => mode k K none

section
variable {A B : Type*} [CommRing A] [Ring B] [Algebra A B]
  {S : Submodule A B} {x y z x' y' z' : B}

/-- Transform the commutator by reflection. -/
theorem transform_bracket (r s d e : A)
    (h : ⁅x', y'⁆ - e • z' ∈ S) (u : ⁅y, x-r • x'⁆ ∈ S)
    (v : ⁅x', y-s • y'⁆ ∈ S) (w : d • z - ((r*s)*e) • z' ∈ S) :
    ⁅x, y⁆ - d • z ∈ S := by
  have l := S.sub_mem (S.sub_mem (S.add_mem (S.smul_mem r (S.smul_mem s h))
      (S.smul_mem r v)) u) w
  rw [lie_sub, lie_sub, lie_smul, lie_smul, ← lie_skew y x, ← lie_skew y x'] at l
  convert l using 1
  module

/-- Transform the leading term by reflection. -/
theorem transform_target (r d : A) (h : z-r • z' ∈ S) :
    d • z - (r*d) • z' ∈ S := by
  rw [mul_comm, mul_smul, ← smul_sub]
  exact S.smul_mem d h

/-- The transformation at index zero. -/
theorem transform_zero : (0:A) • z - (0:A) • z' ∈ S := by
  rw [zero_smul, zero_smul, sub_self]
  exact zero_mem _
end

local notation "Z" => errorPiece k K
local notation "Q" => Poisson k K
variable [NeZero K]

omit [NeZero K] in
/-- The scalar error term after reflection. -/
theorem reflected_scalar_error [Fact (K = 1)] (n m : ℕ) :
    T n (2*n-m) - (-1:P)^n • D (M none n m) ∈ Z n := by
  have h := reflected_scalar k K n m
  have u := p_smul k K h ((-1:P)^n)
  rw [smul_sub ((-1:P)^n) (D (M none n m)) ((-1:P)^n • T n (2*n-m)),
    signed_twice (P) (T n (2*n-m)) n] at u
  have v := neg_core (A := Polynomial (P)) (B := Y) u
  rw [neg_sub ((-1:P)^n • D (M none n m)) (T n (2*n-m))] at v
  exact error_of_fil k K (le_max_left _ _) v

/-- The principal symbol formula transported to the other chart. -/
theorem poisson_reflected [Fact (K = 1)] (n m j q : ℕ) : Q n (2*n-m) j (2*j-q) := by
  unfold Poisson
  refine transform_bracket (A := P) (B := Y) ((-1:P)^n) ((-1:P)^j) _ _
    (copied_poisson k K true n m j q) ?_ ?_ ?_
  · exact error_widen k K (by omega)
      (scalar_error_acts k K j (2*j-q) (reflected_scalar_error k K n m))
  · exact error_widen k K (by omega) (error_acts k K (copied_action k K true n m)
      (reflected_scalar_error k K j q))
  rw [show (n:P)*((2*(j:ℤ)-(q:ℤ):ℤ):P)-((2*(n:ℤ)-(m:ℤ):ℤ):P)*j =
      -((n:P)*q-(m:P)*j) by push_cast; ring]
  by_cases h : n+j=0 ∨ m+q=0
  · have hz : (n:P)*q-(m:P)*j = 0 := by
      rcases h with h|h
      · rw [show n=0 by omega, show j=0 by omega]; simp
      rw [show m=0 by omega, show q=0 by omega]; simp
    rw [hz, neg_zero, mul_zero]
    exact transform_zero (A := P) (B := Y)
  have e : ((-1:P)^n*(-1:P)^j) * ((n:P)*q-(m:P)*j) =
      (-1:P)^(n+j-1) * (-((n:P)*q-(m:P)*j)) := by
    conv_lhs => rw [← pow_add, show n+j = (n+j-1)+1 by omega, pow_succ]
    ring
  rw [e, show 2*(n:ℤ)-m+(2*(j:ℤ)-q)-1 = 2*((n+j-1:ℕ):ℤ)-((m+q-1:ℕ):ℤ) by omega]
  exact transform_target (A := P) (B := Y) _ _ (error_widen k K (by omega)
    (reflected_scalar_error k K (n+j-1) (m+q-1)))

/-- The formula on the positive side. -/
theorem poisson_positive [Fact (K = 1)] (n : ℕ) (m : ℤ) (j : ℕ) (q : ℤ)
    (hm : 0 ≤ m) (hq : 0 ≤ q) : Q n m j q := by
  obtain ⟨l, rfl⟩ : ∃ l : ℕ, m=(l:ℤ) := ⟨m.toNat, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, q=(r:ℤ) := ⟨q.toNat, by omega⟩
  exact poisson_nat k K n l j r

/-- The formula on the negative side. -/
theorem poisson_negative [Fact (K = 1)] (n : ℕ) (m : ℤ) (j : ℕ) (q : ℤ)
    (hm : m ≤ 2*n) (hq : q ≤ 2*j) : Q n m j q := by
  obtain ⟨l, rfl⟩ : ∃ l : ℕ, m=2*(n:ℤ)-l := ⟨(2*n-m).toNat, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, q=2*(j:ℤ)-r := ⟨(2*j-q).toNat, by omega⟩
  exact poisson_reflected k K n l j r

/-- The principal symbol formula in the strip where both chart descriptions apply. -/
theorem poisson_strip [Fact (K = 1)] (n : ℕ) (m : ℤ) (j : ℕ) (q : ℤ)
    (h : 0 ≤ m ∧ m ≤ 2*n) : Q n m j q := by
  by_cases e : 0 ≤ q
  · exact poisson_positive k K n m j q h.1 e
  exact poisson_negative k K n m j q h.2 (by omega)

end W1Infinity.DoubleCurrent.LoopShift.Central
