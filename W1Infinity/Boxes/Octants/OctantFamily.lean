module

public import VertexAlgebraTools.Algebra.FiniteTotal
public import W1Infinity.Boxes.Octants.OctantTuple

/-!
# Invariant families of tuples

One nonzero entry gives nonzero tuples at all intermediate
degrees from its column degree up to the given degree.
This bounds each exponent by the total dimension.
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

/-- Valid tuple subspaces closed under restriction along every interval. -/
structure Invariant (F : Degree → Submodule K (G → K)) : Prop where
  valid : ∀ d, ∀ x ∈ F d, Valid w d x
  lower : ∀ {d e}, Reaches d e → ∀ x ∈ F e, mask w.col d x ∈ F d

/-- Families of a given total dimension. -/
abbrev Families (n : ℕ) :=
  {F : Degree → Submodule K (G → K) // Invariant w F ∧ FiniteTotal (fun d => finrank K (F d)) n}

variable {w}

/-- Nonzero entries force every intermediate dimension to be positive. -/
theorem Invariant.pos (h : Invariant w F) {d e : Degree} (hd : Reaches d e)
    {x : G → K} (hx : x ∈ F e) {j : G} (hj : x j ≠ 0) (hr : Reaches (w.col j) d) :
    1 ≤ finrank K (F d) := by
  apply Nat.pos_of_ne_zero
  intro hz
  have hm := h.lower hd x hx
  rw [Submodule.finrank_eq_zero.mp hz, Submodule.mem_bot] at hm
  exact hj ((ite_eq_left hr).symm.trans (congrFun hm j))

/-- The exponent of each nonzero entry is strictly below the total in every direction. -/
theorem Invariant.bound (h : Invariant w F) (ht : FiniteTotal (fun d => finrank K (F d)) n)
    {j : G} {u : Exponent} {x : G → K} (hx : x ∈ F (w.col j + inc u)) (hj : x j ≠ 0)
    (i : Fin 3) : u i < n := by
  let f (k : ℕ) := w.col j + inc (Pi.single i k)
  have hf : Function.Injective f := by
    intro a b he
    have hh := inc_injective (add_left_cancel he : inc (Pi.single i a) = inc (Pi.single i b))
    simpa using congrFun hh i
  let s := (Finset.range (u i+1)).image f
  have hs (d) (hd : d ∈ s) : 1 ≤ finrank K (F d) := by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hd
    have hle : (Pi.single i k : Exponent) ≤ u := by
      intro r
      by_cases hr : r = i
      · subst r; simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      · simp [Pi.single_eq_of_ne hr]
    obtain ⟨v, hv⟩ := reaches_inc.mpr hle
    exact h.pos ⟨v, by simp only [f, add_assoc, hv]⟩ hx hj ⟨Pi.single i k, rfl⟩
  calc
    u i + 1 = ∑ _ ∈ s, 1 := by simp [s, Finset.card_image_of_injective _ hf]
    _ ≤ ∑ d ∈ s, finrank K (F d) := Finset.sum_le_sum hs
    _ ≤ n := ht.sum_le s

/-- A tuple in an invariant family therefore packs into the finite cube. -/
theorem Invariant.packed (h : Invariant w F) (hw : w.inc = inc)
    (ht : FiniteTotal (fun d => finrank K (F d)) n) {d : Degree} {x : G → K} (hx : x ∈ F d) :
    pack w.col d x ∈ D.arrays n := by
  refine ⟨?_, valid_pack w hw (h.valid d x hx)⟩
  intro j u i hi
  by_cases he : w.col j + inc u = d
  · subst d
    exact (ite_eq_left rfl).trans (by
      by_contra hj
      exact (h.bound ht hx hj i).not_ge hi)
  · exact ite_eq_right he

end VertexAlgebraTools.Octant
