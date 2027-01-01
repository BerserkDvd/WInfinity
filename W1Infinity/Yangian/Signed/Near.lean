module

public import W1Infinity.Yangian.Signed.Horizontal

/-!
# The bracket with `t_{0,1}` of the first copy, by descent in the first index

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
local notation "C" => central k K
local notation "U" => copy k K false
local notation "D" => copy k K true
local notation "E" => U (g (none, 0, 1))
local notation "F" => D (g (none, 0, 1))
open Weights
local notation "R" => Polynomial (P)
local notation "M" => modified (g)
local notation "A₁" => A.satisfies K a b

local notation "H" => relations k K

open Ordered PBW

local notation "J" => chunk k K

section
variable {A B : Type*} [CommRing A] [Ring B] [Algebra A B]
  {S T : Submodule A B} {x y e f : B}

/-- The element `x` is congruent modulo `S` to an element whose bracket with `e` lies in `S`. -/
def NearAction (e : B) (S : Submodule A B) (x : B) : Prop :=
  ∃ y, x-y ∈ S ∧ ⁅e, y⁆ ∈ S

/-- Scale the adjoint estimate. -/
theorem near_scale (r : A) (h : NearAction e S x) : NearAction e S (r • x) := by
  obtain ⟨y, hy, h'⟩ := h
  refine ⟨r • y, ?_, ?_⟩
  · rw [← smul_sub]; exact S.smul_mem _ hy
  rw [lie_smul]; exact S.smul_mem _ h'

/-- Interchange the two entries of the estimate. -/
theorem near_swap (r : A) (hr : r • r • x = x) (h : y-r • x ∈ S)
    (hy : ⁅e, y⁆ ∈ S) : NearAction e S x := by
  refine ⟨r • y, ?_, ?_⟩
  · have u := S.neg_mem (S.smul_mem r h)
    rwa [smul_sub, hr, neg_sub] at u
  rw [lie_smul]
  exact S.smul_mem _ hy

/-- Shift a bracket estimate by a controlled error. -/
theorem near_shift (hf : ∀ z ∈ S, ⁅f, z⁆ ∈ T)
    (hc : ∀ z : B, ⁅⁅f, e⁆, z⁆ = 0) (h : NearAction e S x) : NearAction e T ⁅x, f⁆ := by
  obtain ⟨y, hy, h'⟩ := h
  refine ⟨⁅y, f⁆, ?_, ?_⟩
  · rw [← sub_lie, ← lie_skew]
    exact T.neg_mem (hf _ hy)
  have u := hc y
  rw [lie_lie, sub_eq_zero] at u
  rw [← lie_skew y f, lie_neg, ← u]
  exact T.neg_mem (hf _ h')

/-- Turn the congruence into a bound. -/
theorem near_bound {V' : Submodule A B} (h : NearAction e S x)
    (hst : S ≤ V') (ht : ∀ z ∈ S, ⁅e, z⁆ ∈ V') :
    ⁅e, x⁆ ∈ V' := by
  obtain ⟨y, hy, h'⟩ := h
  have u := V'.add_mem (ht _ hy) (hst h')
  rwa [lie_sub, sub_add_cancel] at u

end

/-- This condition for `e = t_{0,1}` of the first copy and the piece of degree `d` of the second copy. -/
def near (all : Prop) (d : ℤ) := NearAction (E) ((J true all d).restrictScalars (P))
local notation "N" => near k K

variable [NeZero K]

omit [NeZero K] in
/-- The adjoint action at the first index. -/
theorem first_ad [Fact (K = 1)] (all : Prop) [Fact all] (s : Slot P K) (hs : allowed all s)
    (n : ℕ) (hn : 1 < n) :
    ⁅E, U (M s n 1)⁆ ∈ J true all n := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  rw [← lie_skew (E) (U (M s (n+1) 1)), Gluing.copy_lie k K (B := Y), first_descent (A₁),
    map_add (U), map_smul (U), Nat.cast_succ]
  exact neg_core (B := Y) (A := R) (add_mem
    (central_smul k K (n:P) (opposite_first k K all s hs n (by omega)))
    (opposite_raw_first k K all s hs n (by omega)))

omit [NeZero K] in
/-- The approximation on the coordinate axis. -/
theorem near_axis [Fact (K = 1)] (all : Prop) [Fact all] (s : Slot P K) (hs : allowed all s)
    (n : ℕ) (hn : 0 < n) :
    N all n (D (M s n (2*n))) :=
  near_swap (B := Y) (A := P) ((-1:P)^n) (signed_twice (P) (D (M s n (2*n))) n)
    (reverse_endpoint k K all s hs n) (axis_ad k K all s hs n hn)

omit [NeZero K] in
/-- The estimate at the first row. -/
theorem near_first [Fact (K = 1)] (all : Prop) [Fact all] (s : Slot P K) (hs : allowed all s)
    (n : ℕ) (hn : 1 < n) :
    N all n (D (M s n (2*n-1))) :=
  near_swap (B := Y) (A := P) ((-1:P)^n) (signed_twice (P) (D (M s n (2*n-1))) n)
    (reverse_first k K all s hs n (by omega)) (first_ad k K all s hs n hn)

omit [NeZero K] in
/-- The pole commutator is a central term. -/
theorem poles_central (z : Y) : ⁅⁅F, E⁆, z⁆ = 0 := by
  rw [(H).scalarPole, smul_lie (K:P) (C) z, Ring.lie_def, (central_commute k K z).eq, sub_self, smul_zero]

omit [NeZero K] in
/-- Carry the estimate down one step in the recursion. -/
theorem near_descend {all : Prop} {d : ℤ} {x : Y} (h : N all (d+1) x) :
    N all d ⁅x, F⁆ := by
  refine near_shift (B := Y) (A := P) ?_ (poles_central k K) h
  intro z hz
  exact relax k K (show d+1+(0:ℕ)-1 ≤ d by omega) (chunk_ad k K true 0 1 hz)

omit [NeZero K] in
/-- The estimate for the outer contribution. -/
theorem near_outer [Fact (K = 1)] (all : Prop) [Fact all] (s : Slot P K) (hs : allowed all s)
    (n m : ℕ) (hn : 0 < n) (hm : 2*n < m) :
    N all n (D (M s n m)) := by
  have h : N all ((n:ℤ)+1) (D (M s (n+1) m)) := by
    rw [← Nat.cast_succ]
    rcases lt_trichotomy m (2*(n+1)) with h|h|h
    · rw [show m = 2*(n+1)-1 by omega]
      exact near_first k K all s hs (n+1) (by omega)
    · rw [h]
      exact near_axis k K all s hs (n+1) (by omega)
    exact near_outer all s hs (n+1) m (by omega) h
  rw [modified_outer _ _ hm, map_smul (D), ← Gluing.copy_lie k K (B := Y)]
  exact near_scale (A := P) (B := Y) _ (near_descend k K h)
termination_by m-2*n
decreasing_by omega

end W1Infinity.DoubleCurrent.LoopShift.Central
