module

public import W1Infinity.Yangian.Signed.PoissonPiece

/-!
# Positive scalar brackets modulo one lower shifted degree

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
local notation "A₀" => Universal k K

local notation "Y" => Presented k K

open Weights
local notation "M" => modified (g)
local notation "A₁" => A.satisfies K a b

local notation "V" => fil k K

open Ordered PBW

local notation "L" => vertPlus.fil (1:P) (g) True
local notation "Z" => errorPiece k K
local notation "Q" => Poisson k K

/-- Replace both bracket entries by representatives of the same principal symbols. -/
theorem replace_bracket {A B : Type*} [CommRing A] [Ring B] [Algebra A B]
    {S : Submodule A B} {x y z x' y' z' : B} (r : A)
    (h : ⁅x', y'⁆ - r • z' ∈ S) (u : ⁅y, x-x'⁆ ∈ S) (v : ⁅x', y-y'⁆ ∈ S)
    (t : r • (z-z') ∈ S) : ⁅x, y⁆ - r • z ∈ S := by
  have l := S.sub_mem (S.sub_mem (S.add_mem h v) u) t
  rw [lie_sub, lie_sub, smul_sub, ← lie_skew y x, ← lie_skew y x'] at l
  convert l using 1
  abel

variable [NeZero K]

/-- The leading bracket can be computed after mapping into either chart. -/
theorem copied_poisson [Fact (K = 1)] (i : Bool) (n m j q : ℕ) :
    ⁅copy k K i (M none n m), copy k K i (M none j q)⁆ -
      ((n:P)*q-(m:P)*j) • copy k K i (M none (n+j-1) (m+q-1)) ∈ Z ((n:ℤ)+j-1) := by
  let f := copy k K i
  have push {d : ℤ} {x : A₀} (h : x ∈ L d) : f x ∈ V True d :=
    chunk_filtered k K i True d (chunk_mem k K i h)
  have h := push (scalar_bounds (A₁) n m j q).2.1
  rw [map_sub f, ← Gluing.copy_lie k K (B := Y), map_smul f] at h
  apply error_of_fil k K (le_max_left _ _)
  refine replace_bracket (A := P) (B := Y)
    (S := (V True ((n:ℤ)+j-1)).restrictScalars (P)) _ h ?_ ?_ ?_
  · have t := push (scalar_error k K n m)
    rw [map_sub f] at t
    exact widen k K (by omega) (copied_action k K i j q t)
  · have t := push (shifted_ad k K n m (scalar_error k K j q))
    rw [← Gluing.copy_lie k K (B := Y), map_sub f] at t
    exact widen k K (by omega) t
  by_cases h₀ : n+j=0
  · rw [show (n:P)*q-(m:P)*j=0 by rw [show n=0 by omega, show j=0 by omega]; simp,
      zero_smul (P) (_:Y)]
    exact zero_mem _
  have t := push (scalar_error k K (n+j-1) (m+q-1))
  rw [map_sub f] at t
  exact p_smul k K (widen k K (by omega) t) _

/-- The scalar principal bracket in the nonnegative chart. -/
theorem poisson_nat [Fact (K = 1)] (n m j q : ℕ) : Q n m j q := by
  unfold Poisson
  rw [mode_nat, mode_nat, Int.cast_natCast, Int.cast_natCast]
  by_cases h : m+q=0
  · have e : (n:P)*q-(m:P)*j = 0 := by rw [show m=0 by omega, show q=0 by omega]; simp
    have u := copied_poisson k K false n m j q
    rw [e, zero_smul] at u ⊢
    exact u
  rw [show (m:ℤ)+q-1=((m+q-1:ℕ):ℤ) by omega, mode_nat]
  exact copied_poisson k K false n m j q

end W1Infinity.DoubleCurrent.LoopShift.Central
