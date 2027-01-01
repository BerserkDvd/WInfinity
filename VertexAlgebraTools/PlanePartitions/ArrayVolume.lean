module

public import VertexAlgebraTools.PlanePartitions.HookCorrespondence

/-!
# Entrywise description of volume and monotonicity

The trace of a diagonal is the sum over cells of that content. Adding
these sums counts each cell once. Neighbour inequalities imply the
inequality between any two comparable cells.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.ReversePlane

open Finset

variable {D : YoungDiagram} {t : Grid} {p q : ℕ × ℕ}

/-- Entry at natural coordinates. -/
def entry (t : Grid) (p : ℕ × ℕ) := t p.1 p.2

/-- The diagonal index of a cell. -/
def content (p : ℕ × ℕ) : ℤ := (p.2 : ℤ)-p.1

/-- A diagonal trace is the sum over cells of the specified content. -/
theorem Valid.trace (h : Valid D t) (d : ℤ) :
    traceSum t d = ∑ p ∈ D.cells, if content p = d then entry t p else 0 := by
  let F := D.cells.filter fun p => content p = d
  let f := fun p : ℕ × ℕ => (p.1 : ℤ)
  rw [← sum_filter, traceSum, finsum_eq_sum_of_support_subset (s := F.image f)]
  · rw [sum_image]
    · apply sum_congr rfl
      intro p hp
      have e := (mem_filter.mp hp).2
      unfold content at e
      rw [show f p + d = p.2 by unfold f; omega]
      rfl
    · intro p hp q hq e
      have a := (mem_filter.mp hp).2
      have b := (mem_filter.mp hq).2
      unfold content at a b
      unfold f at e
      exact Prod.ext (by omega) (by omega)
  · intro x hx
    have e : Inside D x (x+d) := by_contra fun he => hx (h.outside _ _ he)
    obtain ⟨ha, hb, hc⟩ := e
    refine mem_image.mpr ⟨(x.toNat, (x+d).toNat), mem_filter.mpr ⟨hc, ?_⟩, Int.toNat_of_nonneg ha⟩
    simp [content, Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb]

/-- The volume is the sum of all entries in the diagram. -/
theorem volume_cells (v : RPP D) : volume v = ∑ p ∈ D.cells, entry v.val p := by
  rw [volume, finsum_congr v.property.trace, finsum_sum_comm]
  · refine sum_congr rfl fun p _ => ?_
    rw [finsum_eq_single _ (content p) (fun x hx => ite_eq_right (Ne.symm hx)), ite_eq_left rfl]
  · intro p _
    refine (Set.finite_singleton (content p)).subset fun x hx => ?_
    exact by_contra fun h => hx (ite_eq_right (Ne.symm h))

/-- The adjacent inequalities imply monotonicity for every pair of comparable cells. -/
theorem Valid.monotone (h : Valid D t) (hq : q ∈ D) (hp : p ≤ q) : entry t p ≤ entry t q := by
  obtain ⟨a, b⟩ := p
  obtain ⟨i, j⟩ := q
  have hi : a ≤ i := hp.1
  have hj : b ≤ j := hp.2
  change t a b ≤ t i j
  have e : t a b ≤ t i b := by
    have f := D.up_left_mem (le_refl i) hj hq
    clear hq hp
    induction i, hi using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      have u := h.bound _ _ ((inside_nat _ _ _).mpr f)
      simp only [lower, Nat.cast_succ, add_sub_cancel_right, max_le_iff] at u
      exact (ih (D.up_left_mem (Nat.le_succ n) le_rfl f)).trans u.1
  clear hp
  induction j, hj using Nat.le_induction with
  | base => exact e
  | succ n hn ih =>
    have u := h.bound _ _ ((inside_nat _ _ _).mpr hq)
    simp only [lower, Nat.cast_succ, add_sub_cancel_right, max_le_iff] at u
    exact (ih (D.up_left_mem le_rfl (Nat.le_succ n) hq)).trans u.2

end VertexAlgebraTools.ReversePlane
