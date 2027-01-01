module

public import W1Infinity.Yangian.Signed.FirstOverlap

/-!
# The first unmodified column also lies in the opposite shifted piece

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

local notation "Y" => Presented k K

local notation "U" => copy k K false
local notation "D" => copy k K true

open Weights
local notation "R" => Polynomial (P)
local notation "M" => modified (g)
local notation "A₁" => A.satisfies K a b

open Ordered PBW

local notation "G₁" all:max => vertPlus.family (1:P) (g) all

local notation "J" => chunk k K

/-- Products respect bounds on spanning sets. -/
theorem product_span {A B : Type*} [CommRing A] [Ring B] [Algebra A B]
    {S T : Set B} {V' : Submodule A B} (h : ∀ x ∈ S, ∀ y ∈ T, x*y ∈ V')
    {x y : B} (hx : x ∈ Submodule.span A S) (hy : y ∈ Submodule.span A T) : x*y ∈ V' := by
  induction hx using Submodule.span_induction with
  | zero => rw [zero_mul]; exact zero_mem _
  | add _ _ _ _ u v => rw [add_mul]; exact add_mem u v
  | smul _ _ _ u => rw [smul_mul_assoc]; exact V'.smul_mem _ u
  | mem x hx =>
    induction hy using Submodule.span_induction with
    | zero => rw [mul_zero]; exact zero_mem _
    | add _ _ _ _ u v => rw [mul_add]; exact add_mem u v
    | smul _ _ _ u => rw [mul_smul_comm]; exact V'.smul_mem _ u
    | mem y hy => exact h x hx y hy

/-- Multiply two extended pieces from the same chart. -/
theorem chunk_mul {i : Bool} {all : Prop} {d e : ℤ} {x y : Y}
    (hx : x ∈ J i all d) (hy : y ∈ J i all e) : x*y ∈ J i all (d+e) := by
  refine product_span (A := R) (B := Y) ?_ hx hy
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
  rw [← map_mul]
  exact chunk_mem k K i (vertPlus.mul _ _ _ hu hv)

/-- The horizontal cost assigned to a chart generator. -/
def horizontalWeight (n : ℕ) : Weights :=
  ⟨1, n+1, 1, by decide, by omega, by decide, by omega⟩
local notation "T" => horizontalWeight

/-- Bound the correction at the first shift. -/
theorem first_shift_error (all : Prop) (s : Slot P K) (hs : allowed all s)
    (n : ℕ) (hn : 0 < n) :
    M s n 1 - g (s, n, 1) ∈ (T n).fil (1:P) (g) all ((n:ℤ)+1) := by
  have h := (T n).scalar_lead all (A₁) (one_mul a).symm 1 2 s hs n 0
  have u := h.to_fil (show (T n).u * ((1:ℤ)+n-2) + (T n).v * ((2:ℤ)+0-2) +
      2*(T n).w - (T n).gain s ≤ (n:ℤ)+1 by
    have v := (T n).gain_nonneg s
    simp only [horizontalWeight, one_mul, add_zero, sub_self, mul_zero] at v ⊢
    omega)
  rw [first_raise (A₁), Nat.cast_zero, mul_zero, zero_sub, Nat.cast_ofNat,
    show 1+n-1=n by omega, show 2+0-1=1 by rfl, ← smul_sub (-(2*(n:P))) (M s n 1) (g (s, n, 1)),
    neg_smul (2*(n:P)) (M s n 1 - g (s, n, 1))] at u
  apply unscale _ (n := 2*n) (by omega)
  rw [Nat.cast_mul, Nat.cast_ofNat]
  exact ((T n).fil (1:P) (g) all ((n:ℤ)+1)).neg_mem_iff.mp u

/-- Transport the horizontal bound across the overlap. -/
theorem opposite_horizontal [Fact (K = 1)] {all : Prop} [Fact all] {n : ℕ} {x : A₀}
    (hx : x ∈ (T n).fil (1:P) (g) all ((n:ℤ)+1)) :
    U x ∈ J true all ((n:ℤ)+1) := by
  let B := (T n).family (1:P) (g) all
  have nn (i : Weights.Index (P) K all) : 0 ≤ B.deg i :=
    add_nonneg (add_nonneg (mul_nonneg (T n).hu (Nat.cast_nonneg _))
      (mul_nonneg (T n).hv (Nat.cast_nonneg _))) (T n).hw
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r _ _ hx => rw [map_smul]; exact central_smul k K r hx
  | mem _ hx =>
    obtain ⟨l, hl, rfl⟩ := hx
    change B.cost l ≤ _ at hl
    apply relax k K hl
    induction l with
    | nil =>
      change U 1 ∈ J true all 0
      rw [map_one, ← map_one (D)]
      exact chunk_mem k K true ((G₁ all).word_mem (P) [])
    | cons i l ih =>
      rw [VertexAlgebraTools.Weighted.cost_cons] at hl ⊢
      rw [VertexAlgebraTools.Weighted.word_cons, map_mul]
      have m := nn i
      have t := nonneg_cost B nn l
      refine chunk_mul k K ?_ (ih (by omega))
      obtain ⟨⟨s, j, q⟩, hs⟩ := i
      have eq : q = 0 := by
        change (T n).wt j q + _ ≤ _ at hl
        simp only [horizontalWeight, wt, one_mul] at hl
        by_contra hq
        have : 1 ≤ (q:ℤ) := by omega
        nlinarith
      subst q
      change U ((1:P) • g (s, j, 0)) ∈ J true all ((T n).wt j 0)
      rw [one_smul, show (T n).wt j 0 = (j:ℤ)+1 by simp [horizontalWeight, wt]]
      exact opposite_axis k K all s hs j

/-- Submodules are closed under subtraction. -/
theorem sub_core {A B : Type*} [CommRing A] [Ring B] [Algebra A B]
    {S : Submodule A B} {x y : B} (h : x ∈ S) (e : y ∈ S) : x-y ∈ S := S.sub_mem h e

/-- The original mode of the first copy with second index one lies in the piece of the second copy with the same cost.
-/
theorem opposite_raw_first [Fact (K = 1)] (all : Prop) [Fact all] (s : Slot P K) (hs : allowed all s)
    (n : ℕ) (hn : 0 < n) : U (g (s, n, 1)) ∈ J true all ((n:ℤ)+1) := by
  have e := opposite_horizontal k K (first_shift_error k K all s hs n hn)
  rw [map_sub] at e
  have u := sub_core (A := R) (B := Y) (opposite_first k K all s hs n hn) e
  rw [sub_sub_cancel (U (M s n 1)) (U (g (s, n, 1)))] at u
  exact u

end W1Infinity.DoubleCurrent.LoopShift.Central
