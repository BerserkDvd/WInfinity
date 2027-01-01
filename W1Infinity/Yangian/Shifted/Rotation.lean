module

public import W1Infinity.Yangian.Automorphisms.InnerFlow
public import W1Infinity.Yangian.Shifted.Presentation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-!
# The quarter turn of the two M2 coordinates

On the labels of the generators the two quadratic commutators
act by x∂y and −y∂x. Three successive shears give (−y,x).
We compute the turn on the four modes needed to change the cut.

The shears belong to the action of `SL₂` in D. Gaiotto, M. Rapčák and Y. Zhou,
arXiv:2309.16929, (2.4). The turn is the inverse of their `τ`, (2.5).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.Shifted.M2

open VertexAlgebraTools

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type*} [CommRing R] [Algebra ℚ R] (s p : R)

local notation "A" => M2 s p
local notation "T" => t s p
local notation "D" => ratHalf R • T 2 0
local notation "H" => ratHalf R • T 0 2

private theorem dx (n m : ℕ) : ⁅D, T n m⁆ = (m : R) • T (n + 1) (m - 1) := by
  rw [smul_lie, (relations s p).low 2 0 (by decide), smul_smul, Nat.cast_zero, mul_zero, sub_zero,
    Nat.cast_ofNat, mul_comm (m : R), ← mul_assoc, ratHalf_mul_two, one_mul, Nat.zero_add,
    show 2 + n - 1 = n + 1 by omega]

private theorem dy (n m : ℕ) : ⁅H, T n m⁆ = (-(n : R)) • T (n - 1) (m + 1) := by
  rw [smul_lie, (relations s p).low 0 2 (by decide), smul_smul, Nat.cast_zero, mul_zero, zero_sub,
    Nat.cast_ofNat, mul_neg, mul_comm (n : R), ← mul_assoc, ratHalf_mul_two, one_mul, Nat.zero_add,
    show 2 + m - 1 = m + 1 by omega]

private theorem diesD (n m : ℕ) : adIter (D) (m + 1) (T n m) = 0 := by
  induction m generalizing n with
  | zero => rw [adIter, adIter, dx, Nat.cast_zero, zero_smul]
  | succ m ih => rw [adIter_succ', dx, adIter_smul, Nat.add_sub_cancel, ih, smul_zero]

private theorem diesH (n m : ℕ) : adIter (H) (n + 1) (T n m) = 0 := by
  induction n generalizing m with
  | zero => rw [adIter, adIter, dy, Nat.cast_zero, neg_zero, zero_smul]
  | succ n ih => rw [adIter_succ', dy, adIter_smul, Nat.add_sub_cancel, ih, smul_zero]

/-- Shear the vertical axis by the horizontal axis. -/
def horizontalShear : (A) →ₐ[R] (A) :=
  InnerFlow.hom R (D) (locallyNilpotent_of_generators (adjoin_eq_top s p) (by
    rintro x (rfl | ⟨m, rfl⟩)
    · exact ⟨_, diesD s p 2 0⟩
    · exact ⟨_, diesD s p 0 m⟩))

/-- Shear the horizontal axis by minus the vertical axis. -/
def verticalShear : (A) →ₐ[R] (A) :=
  InnerFlow.hom R (H) (locallyNilpotent_of_generators (adjoin_eq_top s p) (by
    rintro x (rfl | ⟨m, rfl⟩)
    · exact ⟨_, diesH s p 2 0⟩
    · exact ⟨_, diesH s p 0 m⟩))

private theorem xsum (n m : ℕ) :
    horizontalShear s p (T n m) = ∑ i ∈ Finset.range (m + 1), invFact R i • adIter (D) i (T n m) :=
  InnerFlow.apply R _ _ _ (diesD s p n m)

private theorem ysum (n m : ℕ) :
    verticalShear s p (T n m) = ∑ i ∈ Finset.range (n + 1), invFact R i • adIter (H) i (T n m) :=
  InnerFlow.apply R _ _ _ (diesH s p n m)

private theorem x0 (n : ℕ) : horizontalShear s p (T n 0) = T n 0 := by
  simp [xsum, adIter]

private theorem y0 (m : ℕ) : verticalShear s p (T 0 m) = T 0 m := by
  simp [ysum, adIter]

private theorem x1 (n : ℕ) : horizontalShear s p (T n 1) = T n 1 + T (n+1) 0 := by
  simp [xsum, Finset.sum_range_succ, -smul_lie, adIter, dx]

private theorem y1 (m : ℕ) : verticalShear s p (T 1 m) = T 1 m - T 0 (m+1) := by
  simp [ysum, Finset.sum_range_succ, -smul_lie, adIter, dy, sub_eq_add_neg]

private theorem x2 (n : ℕ) : horizontalShear s p (T n 2) = T n 2 + (2 : R) • T (n+1) 1 + T (n+2) 0 := by
  have h : invFact R 2 * 2 = 1 := by simpa [Nat.factorial] using invFact_mul_fact (𝕜 := R) 2
  norm_num [xsum, Finset.sum_range_succ, -smul_lie, adIter, dx, lie_smul, smul_smul, h]

private theorem y2 (m : ℕ) : verticalShear s p (T 2 m) = T 2 m - (2 : R) • T 1 (m+1) + T 0 (m+2) := by
  have h : invFact R 2 * 2 = 1 := by simpa [Nat.factorial] using invFact_mul_fact (𝕜 := R) 2
  norm_num [ysum, Finset.sum_range_succ, -smul_lie, adIter, dy, lie_smul, smul_smul, h, sub_eq_add_neg]

private theorem x3 :
    horizontalShear s p (T 0 3) = T 0 3 + (3 : R) • T 1 2 + (3 : R) • T 2 1 + T 3 0 := by
  have h : invFact R 2 * 6 = 3 := by
    have e : invFact R 2 * 2 = 1 := by simpa [Nat.factorial] using invFact_mul_fact (𝕜 := R) 2
    linear_combination 3 * e
  have k : invFact R 3 * 6 = 1 := by convert invFact_mul_fact (𝕜 := R) 3 using 2; norm_num [Nat.factorial]
  norm_num [xsum, Finset.sum_range_succ, -smul_lie, adIter, dx, lie_smul, smul_smul, h, k]

private theorem y3 :
    verticalShear s p (T 3 0) = T 3 0 - (3 : R) • T 2 1 + (3 : R) • T 1 2 - T 0 3 := by
  have h : invFact R 2 * 6 = 3 := by
    have e : invFact R 2 * 2 = 1 := by simpa [Nat.factorial] using invFact_mul_fact (𝕜 := R) 2
    linear_combination 3 * e
  have k : invFact R 3 * 6 = 1 := by convert invFact_mul_fact (𝕜 := R) 3 using 2; norm_num [Nat.factorial]
  norm_num [ysum, Finset.sum_range_succ, -smul_lie, adIter, dy, lie_smul, smul_smul, h, k, sub_eq_add_neg]

/-- The Weyl element, acting on the two axes by a quarter turn. -/
def turn : (A) →ₐ[R] (A) :=
  (horizontalShear s p).comp ((verticalShear s p).comp (horizontalShear s p))

/-- The first horizontal mode goes to minus the first vertical mode. -/
theorem turn_horizontal : turn s p (T 1 0) = -T 0 1 := by
  simp only [turn, Nat.reduceAdd, AlgHom.comp_apply, x0, y1, map_sub, x1]
  abel

/-- The first vertical mode goes to the first horizontal mode. -/
theorem turn_vertical : turn s p (T 0 1) = T 1 0 := by
  simp only [turn, Nat.reduceAdd, AlgHom.comp_apply, x1, map_add, y0, y1, map_sub, x0]
  abel

/-- The mode giving the next raising operator. -/
theorem turn_two_one : turn s p (T 2 1) = T 1 2 := by
  simp only [turn, Nat.reduceAdd, AlgHom.comp_apply, x1, map_add, y2, y3, map_sub, map_smul, x0, x2, x3]
  module

/-- The mode giving the next lowering operator. -/
theorem turn_one_two : turn s p (T 1 2) = -T 2 1 := by
  simp only [turn, Nat.reduceAdd, AlgHom.comp_apply, x2, map_add, map_smul, y1, y2, y3, map_sub, x0, x1, x3]
  module

end W1Infinity.Yangian.Shifted.M2
