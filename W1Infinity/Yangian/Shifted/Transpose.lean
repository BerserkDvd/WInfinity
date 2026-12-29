module

public import W1Infinity.Yangian.Shifted.TopRelations
public import Mathlib.Algebra.Algebra.Opposite

import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The transpose on the algebra of M2 branes

The algebra of M2 branes has an anti-automorphism that fixes the generators `t₀,ₙ` and `t₂,₀`. Its value on `t_{n,m}` is
`(-1)ⁿ t_{n,m}`. We write it as a homomorphism `M2.transpose` to the opposite algebra. It changes a right action into a
left action.

`IsM2Action.op`: if the algebra acts by `E` and `v_n`, then it also acts by the same elements of the opposite algebra.

Gaiotto and Rapčák, arXiv:2012.04118, §2.7, use this map to exchange lines on the two sides of a surface.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.Shifted

open Finset (range)
open MulOpposite (op unop)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type*} [CommRing R] [Algebra ℚ R] {B : Type*} [Ring B] [Algebra R B] {E : B} {v : ℕ → B}

/-- Commutators in the opposite algebra. -/
theorem lie_op (a b : B) : ⁅op a, op b⁆ = -op ⁅a, b⁆ := by
  rw [Ring.lie_def, Ring.lie_def, ← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_sub,
    ← MulOpposite.op_neg, neg_sub]

/-- The family of the opposite elements is `(-1)ⁿ u_{n,m}`. -/
theorem raise_op (E : B) (v : ℕ → B) (n m : ℕ) :
    raise R (op E) (fun k => op (v k)) n m = ((-1 : R) ^ n) • op (raise R E v n m) := by
  induction n generalizing m with
  | zero => rw [pow_zero, one_smul]; rfl
  | succ n ih =>
    rw [raise, raise, ih, lie_smul, lie_op, MulOpposite.op_smul, pow_succ]
    module

namespace IsM2Action

variable {σ₂ σ₃ : R} (h : IsM2Action σ₂ σ₃ E v)

include h in
/-- The opposite elements also satisfy the relations. -/
theorem op : IsM2Action σ₂ σ₃ (op E) fun n => op (v n) := by
  have hs := h.seed
  refine ⟨⟨fun q hq n => ?_, fun d => ?_, ?_, fun d => ?_, fun d => ?_⟩, fun d => ?_⟩
  · rw [lie_op, hs.comm q hq, MulOpposite.op_zero, neg_zero]
  · rw [raise_op, lie_smul, lie_op, hs.top, MulOpposite.op_zero, neg_zero, smul_zero]
  · rw [lie_op, neg_lie, lie_op, hs.weight_E, MulOpposite.op_neg, MulOpposite.op_smul, neg_neg]
  · rw [lie_op, neg_lie, lie_op, hs.shift, MulOpposite.op_smul, neg_neg]
  · rw [lie_op, neg_lie, lie_op, hs.weight, MulOpposite.op_smul, neg_neg]
  · rw [raise_op, raise_op, smul_lie, lie_op, h.cubic d]
    have e : ∑ m ∈ range (d + 1), (((m : R) + 1) * ((d : R) + 1 - m)) • (MulOpposite.op (v m) *
        MulOpposite.op (v (d - m))) = MulOpposite.op (∑ m ∈ range (d + 1),
          (((m : R) + 1) * ((d : R) + 1 - m)) • (v m * v (d - m))) := by
      rw [← Finset.sum_range_reflect, Finset.op_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm' : m ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [show d + 1 - 1 - m = d - m by omega, show d - (d - m) = m by omega, MulOpposite.op_smul,
        ← MulOpposite.op_mul]
      push_cast [hm']
      congr 1
      ring
    rw [e]
    simp only [MulOpposite.op_add, MulOpposite.op_smul]
    module

end IsM2Action

namespace M2

variable (σ₂ σ₃ : R)

/-- **The transpose**, as a homomorphism to the opposite algebra. -/
def transpose : M2 σ₂ σ₃ →ₐ[R] (M2 σ₂ σ₃)ᵐᵒᵖ := (IsM2Action.of_hom (AlgHom.id R (M2 σ₂ σ₃))).op.hom

/-- The transpose fixes `t₀,ₙ`. -/
theorem transpose_vertical (n : ℕ) : transpose σ₂ σ₃ (t σ₂ σ₃ 0 n) = op (t σ₂ σ₃ 0 n) :=
  IsM2Action.hom_vertical _ n

/-- The transpose fixes `t₂,₀`. -/
theorem transpose_energy : transpose σ₂ σ₃ (t σ₂ σ₃ 2 0) = op (t σ₂ σ₃ 2 0) := IsM2Action.hom_energy _

/-- **The values of the transpose**: `t_{n,m} ↦ (-1)ⁿ t_{n,m}`. -/
theorem transpose_t (n m : ℕ) : transpose σ₂ σ₃ (t σ₂ σ₃ n m) = ((-1 : R) ^ n) • op (t σ₂ σ₃ n m) := by
  rw [transpose, IsM2Action.hom_t, raise_op, IsM2Action.raise_hom]
  rfl

end M2

end W1Infinity.Yangian.Shifted
