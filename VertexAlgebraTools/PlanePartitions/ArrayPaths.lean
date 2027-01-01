module

public import VertexAlgebraTools.PlanePartitions.ArraySites
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The multiset of diagonal steps

Let the cell `(i, j)` with the entry `t` move in `t` steps along its diagonal to `(i + t, j + t)` (`site` in
`VertexAlgebraTools.PlanePartitions.ArraySites`). `departures u` is the multiset of the positions from which all these
steps start. The final positions together with the starts of the steps are the cells of the diagram together with the
ends of the steps (`conservation`). So the starts determine the final positions, and with them the entries
(`departures_injective`). If a cell can make the next step from a position, the last step did not start there
(`Step.no_return`).
-/

@[expose] public section

namespace VertexAlgebraTools.ReversePlane

open Finset

variable {D : YoungDiagram} {u v : RPP D} {p : ℕ × ℕ}

/-- Starting positions of the successive steps of a single cell. -/
def path (p : ℕ × ℕ) : ℕ → Multiset (ℕ × ℕ)
  | 0 => 0
  | k+1 => (p.1+k, p.2+k) ::ₘ path p k

/-- The multiset of the positions from which the diagonal steps of all cells start. -/
def departures (u : RPP D) := ∑ p ∈ D.cells, path p (entry u.val p)

/-- An empty array has no steps. -/
theorem departures_zero (h : volume u = 0) : departures u = 0 := by
  rw [volume_cells, sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)] at h
  exact sum_eq_zero fun p hp => by rw [h _ hp, path]

/-- A step adds the old position to the list of departures. -/
theorem Step.departures_eq (h : Step u v p) : departures v = site u p ::ₘ departures u := by
  rw [departures, departures, ← add_sum_erase _ _ (show p ∈ D.cells from h.cell),
    ← add_sum_erase D.cells (fun x => path x (entry u.val x)) h.cell, h.up, path, Multiset.cons_add]
  have e : ∑ q ∈ D.cells.erase p, path q (entry v.val q) =
      ∑ q ∈ D.cells.erase p, path q (entry u.val q) := by
    refine sum_congr rfl fun q hq => ?_
    rw [h.same _ (mem_erase.mp hq).2 (mem_erase.mp hq).1]
  rw [e]
  rfl

/-- In the list of final sites only the cell that moves is replaced. -/
theorem Step.sites_eq (h : Step u v p) : site u p ::ₘ sites v = nextSite (site u p) ::ₘ sites u := by
  have he : Multiset.map (site v) (D.cells.erase p).val = Multiset.map (site u) (D.cells.erase p).val := by
    refine Multiset.map_congr rfl fun q hq => ?_
    have e := mem_erase.mp (show q ∈ D.cells.erase p from hq)
    rw [site, site, h.same q e.2 e.1]
  have hd : D.cells.val = p ::ₘ (D.cells.erase p).val :=
    (Multiset.cons_erase (show p ∈ D.cells.val from h.cell)).symm
  rw [sites, sites, hd, Multiset.map_cons, Multiset.map_cons, h.site_eq, he, Multiset.cons_swap]

/-- Each step removes one site and inserts the following one. -/
theorem conservation (u : RPP D) :
    sites u + departures u = D.cells.val + (departures u).map nextSite := by
  induction u using WellFounded.induction (measure volume).wf with
  | h u ih =>
    by_cases hz : volume u = 0
    · rw [departures_zero hz, add_zero, Multiset.map_zero, add_zero, sites]
      rw [volume_cells, sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)] at hz
      conv => rhs; rw [← Multiset.map_id' D.cells.val]
      exact Multiset.map_congr rfl fun p hp => by simp [site, hz p hp]
    obtain ⟨t, p, h⟩ := predecessor u hz
    have hi := ih t (show volume t < volume u by rw [h.volume_eq]; omega)
    rw [h.departures_eq, Multiset.add_cons, Multiset.map_cons, Multiset.add_cons,
      ← Multiset.cons_add, h.sites_eq, Multiset.cons_add, hi]

/-- Departure multiplicities distinguish the arrays. -/
theorem departures_injective (D : YoungDiagram) : Function.Injective (departures (D := D)) := by
  intro u v h
  apply sites_injective D
  apply add_right_cancel (b := departures v)
  rw [conservation v, ← h, conservation u]

/-- A possible next step cannot also have been the last step into this array. -/
theorem Step.no_return (h : Step u v p) (t : RPP D) :
    departures u ≠ site u p ::ₘ departures t := by
  intro e
  have he := conservation u
  rw [e, Multiset.add_cons, Multiset.map_cons, Multiset.add_cons, ← conservation t,
    ← Multiset.cons_add, ← Multiset.cons_add, add_left_inj] at he
  have hm : nextSite (site u p) ∈ site u p ::ₘ sites u := he.symm ▸ Multiset.mem_cons_self _ _
  exact (Multiset.mem_cons.mp hm).elim (fun h => Nat.succ_ne_self _ (congrArg Prod.fst h)) h.next_absent

end VertexAlgebraTools.ReversePlane
