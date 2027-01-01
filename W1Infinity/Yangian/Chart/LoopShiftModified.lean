module

public import W1Infinity.Yangian.Chart.LoopShiftString
public import W1Infinity.Yangian.Chart.Axes

/-!
# Extension beyond the strip and triangularity

The second recurrence in the paper is a single descending recurrence
for each fixed m. The two unshifted filtrations suffice. In the scalar
case we retain the extra unit of improvement from the cubic estimate.

This file is a step in the proof of the basis theorem (`W1Infinity.Yangian.Basis.Descent`). It follows sections 2 and
6 of D. Gaiotto, M. Rapčák and Y. Zhou, arXiv:2309.16929, where the relations (A0)–(A5) and the algebras `A`, `B`, `D`
for matrices of size `K` are defined.
-/

@[expose] public section
noncomputable section
namespace W1Infinity.DoubleCurrent.LoopShift
open Weights
attribute [local instance 100] LieRing.ofAssociativeRing

variable {R B : Type*} [CommRing R] [Algebra ℚ R] [Ring B] [Algebra R B]
  {K : ℕ} {a b : R} (f : Modes R K B)

/-- Chart generators with the correction for a change of coordinate. -/
def modified (s : Slot R K) (n m : ℕ) : B :=
  if m ≤ 2*n then inner f s n m else
    rat R (((n+1:ℕ):ℚ)⁻¹) • ⁅modified s (n+1) m, f (none, 0, 1)⁆
termination_by m-2*n
decreasing_by omega

/-- The inner part of a modified mode. -/
theorem modified_inner (s : Slot R K) {n m : ℕ} (hm : m ≤ 2*n) :
    modified f s n m = inner f s n m := by
  rw [modified, ite_eq_left hm]

/-- The outer part of a modified mode. -/
theorem modified_outer (s : Slot R K) {n m : ℕ} (hm : 2*n < m) :
    modified f s n m = rat R (((n+1:ℕ):ℚ)⁻¹) • ⁅modified f s (n+1) m, f (none, 0, 1)⁆ := by
  rw [modified, ite_eq_right (not_le.mpr hm)]

/-- The modified family agrees with its axis values. -/
theorem modified_axis (s : Slot R K) (n : ℕ) :
    modified f s n 0 = f (s, n, 0) := by
  rw [modified_inner _ _ (Nat.zero_le _), inner_zero]

/-- Raising identity for modified modes. -/
theorem modified_raise (s : Slot R K) (n m : ℕ) (hm : m < 2*n) :
    ⁅f (none, 1, 2), modified f s n m⁆ = ((m:R)-2*n) • modified f s n (m+1) := by
  rw [modified_inner _ _ hm.le, modified_inner _ _ hm, inner_raise _ _ _ _ hm]

/-- Descent identity for modified modes. -/
theorem modified_descend (s : Slot R K) {n m : ℕ} (hm : 2*n < m) :
    ⁅modified f s (n+1) m, f (none, 0, 1)⁆ = ((n+1:ℕ):R) • modified f s n m := by
  rw [modified_outer _ _ hm, ← mul_smul, mul_comm, inv_nat R (Nat.succ_pos n), one_smul]

variable {f} (H : Satisfies a b f)
include H

/-- Lowering identity for modified modes. -/
theorem modified_lower (s : Slot R K) (n m : ℕ) (hm : m < 2*n) :
    ⁅f (none, 1, 0), modified f s n (m+1)⁆ = ((m:R)+1) • modified f s n m := by
  rw [modified_inner _ _ hm, modified_inner _ _ hm.le, inner_lower H _ _ _ hm]

/-- Descent identity for the original modes. -/
theorem mode_descend (s : Slot R K) (n m : ℕ) :
    ⁅f (s, n+1, m), f (none, 0, 1)⁆ = ((n+1:ℕ):R) • f (s, n, m) := by
  rw [← lie_skew, H.low 0 1 (by decide)]
  simp
  module

variable (W : Weights) (hw : W.w = 0) (all : Prop) (s : Slot R K) (hs : allowed all s)
local notation "V" => W.fil (1:R) f all

omit H in
/-- Degree allowed for the error in the change of generators. -/
def gapDegree (W : Weights) (s : Slot R K) (n m : ℕ) : ℤ :=
  W.u*((n:ℤ)-1) + W.v*((m:ℤ)-1) - W.gain s

include hw hs

/-- Raising controls the change of variables up to lower order terms. -/
theorem raising_error (n m : ℕ) :
    ⁅f (none, 1, 2), f (s, n, m)⁆ - ((m:R)-2*n) • f (s, n, m+1) ∈ V (gapDegree W s n (m+1)) := by
  have e := W.scalar_lead all H (one_mul a).symm 1 2 s hs n m
  simp only [Near, one_smul, Nat.cast_one, Nat.cast_ofNat, one_mul,
    show 1+n-1 = n by omega, show 2+m-1 = m+1 by omega] at e
  refine W.widen _ _ _ ?_ e
  rw [gapDegree, hw]
  push_cast
  exact le_of_eq (by ring)

/-- Bound the inner correction in the chart filtration. -/
theorem inner_error (n m : ℕ) (hm : m ≤ 2*n) :
    inner f s n m - f (s, n, m) ∈ V (gapDegree W s n m) := by
  induction m with
  | zero => rw [inner_zero, sub_self]; exact zero_mem _
  | succ m ih =>
    have h := W.scalar_acts all H (one_mul a).symm 1 2 (ih (by omega))
    have e := (V (gapDegree W s n (m+1))).add_mem (W.widen _ _ _ (by
      unfold gapDegree
      push_cast
      exact le_of_eq (by ring)) h) (raising_error H W hw all s hs n m)
    rw [lie_sub, sub_add_sub_cancel, inner_raise _ _ _ _ hm, ← smul_sub,
      show (m:R)-2*n = -((2*n-m : ℕ):R) by
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, neg_sub], neg_smul] at e
    exact unscale _ (n := 2*n-m) (by omega) ((V _).neg_mem_iff.mp e)

/-- The modified and original generators agree to leading order. -/
theorem modified_error (n m : ℕ) :
    modified f s n m - f (s, n, m) ∈ V (gapDegree W s n m) := by
  by_cases hm : m ≤ 2*n
  · rw [modified_inner _ _ hm]
    exact inner_error H W hw all s hs n m hm
  have h := W.low_acts all H 1 0 1 (by decide) (modified_error (n+1) m)
  rw [← lie_skew, sub_lie, modified_descend _ _ (lt_of_not_ge hm), mode_descend H,
    ← smul_sub] at h
  apply unscale _ (n := n+1) (Nat.succ_pos _)
  apply (V _).neg_mem_iff.mp
  refine W.widen _ _ _ ?_ h
  unfold gapDegree
  push_cast
  exact le_of_eq (by ring)
termination_by m-2*n
decreasing_by omega

end W1Infinity.DoubleCurrent.LoopShift
