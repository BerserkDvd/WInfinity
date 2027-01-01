module

public import W1Infinity.Boxes.Octants.OctantLines
public import Mathlib.Data.Finset.NatAntidiagonal

/-!
# Separating two tags

Restricting a family to a tag preserves invariance. Conversely
two families supported at distinct tags combine independently.
Their dimensions add, giving a convolution of the counts.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.Octant

open Triples
open scoped Classical

variable {K G : Type*} [Field K] {H : Type*} [Fintype G] {D : Triples.System K G H}
  (w : D.Grading (Option (Fin 3))) {n m : ℕ}
open Module

variable {S : Submodule K (D.arrays m)} {F : Degree → Submodule K (G → K)}

variable {w} {a b : ℤ}

/-- Keep a single tag in an indexed family. -/
def part (a : ℤ) (F : Degree → Submodule K (G → K)) (d : Degree) : Submodule K (G → K) :=
  if d none = a then F d else ⊥

/-- An invariant family remains invariant after restriction to a tag. -/
theorem Invariant.part (h : Invariant w F) (a : ℤ) : Invariant w (part a F) := by
  constructor
  · intro d x hx
    apply h.valid
    unfold Octant.part at hx
    split at hx
    · exact hx
    · rw [show x = 0 from hx]; exact zero_mem _
  · intro d e he x hx
    unfold Octant.part at hx ⊢
    rw [(reaches_iff.mp he).1]
    split at hx
    · rename_i ha; rw [ite_eq_left ha]; exact h.lower he _ hx
    · rw [show x = 0 from hx, map_zero]; exact zero_mem _

/-- Restricting to a tag gives a slice of finite total size. -/
theorem part_slice (F : Families w n) (a : ℤ) :
    ∃ m, ∃ S : Slice w a m, S.val = part a F.val := by
  have hl (d : Degree) : finrank K (part a F.val d) ≤ finrank K (F.val d) := by
    apply Submodule.finrank_mono
    unfold part
    split
    · exact le_rfl
    · exact bot_le
  obtain ⟨m, hm⟩ := F.property.2.restrict Function.injective_id hl
  refine ⟨m, ⟨_, F.property.1.part a, hm, ?_⟩, rfl⟩
  intro d hd
  by_contra he
  exact hd (ite_eq_right he)

/-- Use the first family at its tag and the second family everywhere else. -/
def combine (S : Slice w a m) (T : Slice w b n) (d : Degree) : Submodule K (G → K) :=
  if d none = a then S.val d else T.val d

/-- Combining by tag preserves invariance because restriction keeps the tag. -/
theorem invariant_combine (S : Slice w a m) (T : Slice w b n) : Invariant w (combine S T) := by
  constructor
  · intro d x hx
    unfold combine at hx
    split at hx
    · exact S.property.1.valid d x hx
    · exact T.property.1.valid d x hx
  · intro d e he x hx
    unfold combine at hx ⊢
    rw [(reaches_iff.mp he).1]
    split at hx
    · rename_i h; rw [ite_eq_left h]; exact S.property.1.lower he x hx
    · rename_i h; rw [ite_eq_right h]; exact T.property.1.lower he x hx

/-- Separate tags give a sum of dimensions. -/
theorem total_combine (hab : a ≠ b) (S : Slice w a m) (T : Slice w b n) :
    FiniteTotal (fun d => finrank K (combine S T d)) (m+n) := by
  have he : (fun d => finrank K (combine S T d)) =
      fun d => finrank K (S.val d) + finrank K (T.val d) := by
    funext d
    unfold combine
    by_cases h : d none = a
    · rw [ite_eq_left h]
      have ht : T.val d = ⊥ := Classical.byContradiction fun hn => hab (h.symm.trans (T.property.2.2 d hn))
      rw [ht]; simp
    · rw [ite_eq_right h]
      have hs : S.val d = ⊥ := Classical.byContradiction fun hn => h (S.property.2.2 d hn)
      rw [hs]; simp
  rw [he]
  exact S.property.2.1.add T.property.2.1

/-- Recover the first slice. -/
theorem part_left (S : Slice w a m) (T : Slice w b n) : part a (combine S T) = S.val := by
  funext d
  unfold part combine
  by_cases h : d none = a
  · simp [h]
  · have hs : S.val d = ⊥ := Classical.byContradiction fun hn => h (S.property.2.2 d hn)
    simp [h, hs]

/-- Recover the second slice. -/
theorem part_right (hab : a ≠ b) (S : Slice w a m) (T : Slice w b n) : part b (combine S T) = T.val := by
  funext d
  unfold part combine
  by_cases h : d none = b
  · simp [h, Ne.symm hab]
  · have ht : T.val d = ⊥ := Classical.byContradiction fun hn => h (T.property.2.2 d hn)
    simp [h, ht]

end VertexAlgebraTools.Octant
