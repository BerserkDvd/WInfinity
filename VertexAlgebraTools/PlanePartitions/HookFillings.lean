module

public import VertexAlgebraTools.PlanePartitions.HookIntervals
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Nat

/-!
# Arbitrary fillings and their sums on hooks

Record how many times a hook is used. The corresponding trace
at a content is the sum of entries whose hooks contain that
content. Removing a corner has an explicit effect on these sums.
-/

@[expose] public section

namespace VertexAlgebraTools.ReversePlane

/-- An ordinary nonnegative filling, supported on the diagram. -/
abbrev Filling (D : YoungDiagram) := {f : ℕ × ℕ → ℕ // ∀ p, p ∉ D → f p = 0}

variable {D B : YoungDiagram} {i j : ℕ}

/-- The sum of entries on hooks containing d. -/
def hookTrace (w : Filling D) (d : ℤ) := ∑ p ∈ D.cells, w.val p * hit D p d

namespace Corner

/-- Separate one coordinate from a filling. -/
def separate (c : Corner D B i j) : Filling D ≃ Filling B × ℕ where
  toFun w :=
    (⟨fun p => if p ∈ B then w.val p else 0, fun p hp => ite_eq_right hp⟩, w.val (i, j))
  invFun w := ⟨fun p => if p = (i, j) then w.2 else w.1.val p, by
    rintro ⟨x, y⟩ hp
    rw [c.mem] at hp
    dsimp only
    rw [ite_eq_right (mt Prod.mk.inj (not_or.mp hp).1), w.1.property _ (not_or.mp hp).2]⟩
  left_inv w := by
    dsimp only
    apply Subtype.ext
    funext p
    by_cases he : p = (i, j)
    · subst p
      simp
    simp only [ite_eq_right he]
    split
    · rfl
    next h =>
      exact (w.property _ (fun hp => (Finset.mem_insert.mp
        (show p ∈ insert (i, j) B.cells by rw [← c.cells]; exact hp)).elim he h)).symm
  right_inv w := by
    refine Prod.ext (Subtype.ext ?_) (by simp)
    dsimp only
    funext p
    by_cases h : p ∈ B
    · have hn : p ≠ (i, j) := fun e => c.absent (e ▸ h)
      simp [h, hn]
    simp [h, w.1.property p h]

variable (c : Corner D B i j) (w : Filling D)

/-- Separate the corner term from the hook trace. -/
theorem trace_split (k : ℤ) : hookTrace w k = w.val (i, j) * hit D (i, j) k +
    ∑ p ∈ B.cells, (c.separate w).1.val p * hit D p k := by
  rw [hookTrace, c.cells, Finset.sum_insert c.absent]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun p hp => ?_)
  simp [separate, show p ∈ B from hp]

/-- Deleting the corner preserves all traces of other contents. -/
theorem trace_other {k : ℤ} (hk : k ≠ (j : ℤ)-i) :
    hookTrace w k = hookTrace (c.separate w).1 k := by
  rw [c.trace_split, c.hit_corner, ite_eq_right hk, mul_zero, zero_add, hookTrace]
  exact Finset.sum_congr rfl fun p _ => congrArg (_ * ·) (c.hit_other p hk)

/-- The trace at the deleted corner is determined by the neighboring traces and the removed value. -/
theorem trace_step :
    let d := (j : ℤ)-i
    hookTrace w d + hookTrace (c.separate w).1 d =
      hookTrace w (d+1) + hookTrace w (d-1) + (c.separate w).2 := by
  intro d
  rw [c.trace_split w d, c.trace_split w (d+1), c.trace_split w (d-1)]
  simp only [c.hit_corner, show d = (j : ℤ)-i from rfl, ite_true,
    ite_eq_right (show (j : ℤ)-i+1 ≠ j-i by omega), ite_eq_right (show (j : ℤ)-i-1 ≠ j-i by omega), mul_one,
    mul_zero, zero_add, hookTrace, add_assoc (w.val (i, j)), ← Finset.sum_add_distrib]
  rw [add_comm (w.val (i, j))]
  refine congrArg (· + w.val (i, j)) (Finset.sum_congr rfl fun p hp => ?_)
  rw [← mul_add, ← mul_add, c.hit_step p hp]

end Corner

end VertexAlgebraTools.ReversePlane
