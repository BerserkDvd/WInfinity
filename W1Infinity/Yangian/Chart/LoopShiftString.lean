module

public import W1Infinity.Yangian.Chart.Raising

/-!
# The inner range of the modified modes

Use the raising recurrence as a construction from the lower endpoint.
The lowering equation follows just from the low commutators. These
identities hold before passage to the loop algebra.

This file is a step in the proof of the basis theorem (`W1Infinity.Yangian.Basis.Descent`). It follows sections 2 and
6 of D. Gaiotto, M. Rapčák and Y. Zhou, arXiv:2309.16929, where the relations (A0)–(A5) and the algebras `A`, `B`, `D`
for matrices of size `K` are defined.
-/

@[expose] public section
noncomputable section
namespace W1Infinity.DoubleCurrent.LoopShift
attribute [local instance 100] LieRing.ofAssociativeRing

variable {R B : Type*} [CommRing R] [Algebra ℚ R] [Ring B] [Algebra R B]
  {K : ℕ} {a b : R} (f : Modes R K B)

/-- Raising construction in the strip 0 ≤ m ≤ 2n. -/
def inner (s : Slot R K) (n : ℕ) : ℕ → B
  | 0 => f (s, n, 0)
  | m+1 => -(rat R (((2*n-m : ℕ) : ℚ)⁻¹)) • ⁅f (none, 1, 2), inner s n m⁆

/-- The zero-index relation for the inner modes. -/
theorem inner_zero (s : Slot R K) (n : ℕ) : inner f s n 0 = f (s, n, 0) := rfl

/-- Raising along the inner string. -/
theorem inner_raise (s : Slot R K) (n m : ℕ) (hm : m < 2*n) :
    ⁅f (none, 1, 2), inner f s n m⁆ = ((m:R)-2*n) • inner f s n (m+1) := by
  have e : (m:R)-2*n = -((2*n-m : ℕ):R) := by
    rw [Nat.cast_sub hm.le, Nat.cast_mul, Nat.cast_ofNat, neg_sub]
  rw [inner, e, ← mul_smul, neg_mul_neg, mul_comm, inv_nat R (by omega), one_smul]

variable {f}
/-- Cancel the numerical factor in the inner recursion. -/
theorem cancel_inner {n m : ℕ} (hm : m < 2*n) {x y : B}
    (e : ((m:R)-2*n) • x = ((m:R)-2*n) • y) : x = y := by
  apply cancel_nat (R := R) (n := 2*n-m) (by omega)
  rw [Nat.cast_sub hm.le, Nat.cast_mul, Nat.cast_ofNat, ← neg_sub, neg_smul, neg_smul, e]

variable (H : Satisfies a b f)
include H

/-- Weight of the inner mode under the diagonal action. -/
theorem inner_weight (s : Slot R K) (n m : ℕ) :
    ⁅f (none, 1, 1), inner f s n m⁆ = ((m:R)-n) • inner f s n m := by
  induction m with
  | zero => exact H.weight s n 0
  | succ m ih =>
    rw [inner, lie_smul, leibniz_lie, H.weight, ih, smul_lie, lie_smul]
    push_cast
    module

/-- Lowering along the inner string. -/
theorem inner_lower (s : Slot R K) (n m : ℕ) (hm : m < 2*n) :
    ⁅f (none, 1, 0), inner f s n (m+1)⁆ = ((m:R)+1) • inner f s n m := by
  induction m with
  | zero =>
    apply cancel_inner (R := R) hm
    rw [← lie_smul, ← inner_raise f s n 0 hm, leibniz_lie, H.transfer none 1 1, smul_lie,
      inner_weight H, inner_zero,
      show ⁅f (none, 1, 0), f (s, n, 0)⁆ = 0 by simpa using H.low 1 0 (by decide) s n 0, lie_zero]
    push_cast
    module
  | succ m ih =>
    apply cancel_inner (R := R) hm
    rw [← lie_smul, ← inner_raise f s n (m+1) hm, leibniz_lie, H.transfer none 1 1, smul_lie,
      inner_weight H, ih (by omega), lie_smul, inner_raise f s n m (by omega)]
    push_cast
    module

end W1Infinity.DoubleCurrent.LoopShift
