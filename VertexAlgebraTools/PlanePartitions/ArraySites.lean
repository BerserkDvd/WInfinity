module

public import VertexAlgebraTools.PlanePartitions.ArrayStep
import Mathlib.Data.Finset.Max

/-!
# Diagonal positions of the entries

Place each cell as many diagonal steps from its initial position as
the value of its entry. The positions determine all values. A legal
step leaves the two intermediate positions and the destination vacant
in the original array.
-/

@[expose] public section

namespace VertexAlgebraTools.ReversePlane

open Finset

variable {D : YoungDiagram} {u v : RPP D} {p : ℕ × ℕ}

/-- Position after moving along the diagonal. -/
def site (u : RPP D) (p : ℕ × ℕ) :=
  (p.1 + entry u.val p, p.2 + entry u.val p)

/-- The multiset of occupied positions. -/
def sites (u : RPP D) := D.cells.val.map (site u)

/-- One diagonal step. -/
def nextSite (p : ℕ × ℕ) := (p.1+1, p.2+1)

/-- A single increment advances the position by one step. -/
theorem Step.site_eq (h : Step u v p) : site v p = nextSite (site u p) := by
  simp [site, nextSite, h.up, add_assoc]

/-- If `u` and `v` have the same multiset of sites, no entry of `u` is larger than the entry of `v` in the same cell. -/
theorem entry_le_of_sites (e : sites u = sites v) (p : ℕ × ℕ) (hp : p ∈ D) :
    entry u.val p ≤ entry v.val p := by
  by_contra! he
  let s := D.cells.filter fun q => entry v.val q < entry u.val q
  obtain ⟨q, hq, hm⟩ := exists_max_image s (fun q => q.1 + q.2) ⟨p, mem_filter.mpr ⟨hp, he⟩⟩
  obtain ⟨hd, hlt⟩ := mem_filter.mp hq
  have hs : site u q ∈ sites v := e ▸ Multiset.mem_map.mpr ⟨q, hd, rfl⟩
  obtain ⟨r, hr, hrq⟩ := Multiset.mem_map.mp hs
  simp only [site, Prod.mk.injEq] at hrq
  by_cases ht : entry u.val q ≤ entry v.val r
  · have hr' : r ≤ q := ⟨by omega, by omega⟩
    have := v.property.monotone hd hr'
    omega
  · have hqr : q ≤ r := ⟨by omega, by omega⟩
    have h := hm r (mem_filter.mpr ⟨hr, (lt_of_not_ge ht).trans_le (u.property.monotone hr hqr)⟩)
    omega

/-- The site multiset determines all entries. -/
theorem sites_injective (D : YoungDiagram) : Function.Injective (sites (D := D)) :=
  fun _ _ e => ext_cells fun p hp => le_antisymm (entry_le_of_sites e p hp) (entry_le_of_sites e.symm p hp)

/-- Of the four positions on the unit square of a step only its start is occupied. -/
theorem Step.vacant (h : Step u v p) {w : ℕ × ℕ} (lo : site u p ≤ w) (hi : w ≤ nextSite (site u p))
    (ne : w ≠ site u p) : w ∉ sites u := by
  intro hw
  obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hw
  have e : q ≠ p := fun he => ne (congrArg _ he)
  obtain ⟨l, r⟩ := lo
  obtain ⟨i, j⟩ := hi
  simp only [nextSite, site] at l r i j
  rcases le_or_gt (entry u.val q) (entry u.val p) with he | he
  · have h1 := v.property.monotone (p := p) hq (show p ≤ q from ⟨by omega, by omega⟩)
    rw [h.same q hq e, h.up] at h1
    omega
  · have h2 := u.property.monotone h.cell (show q ≤ p from ⟨by omega, by omega⟩)
    omega

/-- A legal move has an unoccupied destination. -/
theorem Step.next_absent (h : Step u v p) : nextSite (site u p) ∉ sites u :=
  h.vacant ⟨Nat.le_succ _, Nat.le_succ _⟩ le_rfl (fun e => Nat.succ_ne_self _ (congrArg Prod.fst e))

end VertexAlgebraTools.ReversePlane
