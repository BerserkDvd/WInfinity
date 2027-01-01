module

public import VertexAlgebraTools.PlanePartitions.DiagonalToggle

/-!
# Removing one corner from a reverse plane partition

An array on the larger shape determines the excess at its corner.
Changing the diagonal with this excess gives an array on the smaller
shape. Changing it again with the same integer restores the input.
-/

@[expose] public section

namespace VertexAlgebraTools.ReversePlane.Corner

variable {D B : YoungDiagram} {i j r : ℕ} {x y : ℤ} {t : Grid} (c : Corner D B i j)
include c

/-- An interior entry is reflected between its two bounds. -/
theorem inner_toggle (h : Partial D B t) (hd : y-x = (j : ℤ)-i) (hb : Inside B x y) (r : ℕ) :
    lower t x y ≤ toggle i j r t x y ∧ toggle i j r t x y ≤ upper t x y := by
  obtain ⟨hl, hu⟩ := c.window h hd hb
  have e := ((c.earlier_iff hd).mp hb).2.2
  rw [toggle, ite_eq_left hd, bonus, ite_eq_right (by omega)]
  omega

/-- A diagonal position outside the diagram stays zero. -/
theorem zero_toggle (h : Partial D B t) (ho : ¬ Inside D x y) (r : ℕ) : toggle i j r t x y = 0 := by
  have he := h.outside _ _ ho
  by_cases hd : y-x = (j : ℤ)-i
  · obtain ⟨hl, hu⟩ := c.boundary h hd ho
    have hn : ¬(x = i ∧ y = j) := fun e => ho (c.inside.mpr (.inl e))
    simp [toggle, hd, he, hl, hu, bonus, hn]
  rw [toggle_off hd, he]

private theorem bounded (h : Partial D B t) (hd : y-x = (j : ℤ)-i) (he : ¬(x = i ∧ y = j)) (r : ℕ) :
    toggle i j r t x y ≤ upper t x y := by
  by_cases hx : Inside D x y
  · exact (c.inner_toggle h hd ((c.inside.mp hx).resolve_left he) r).2
  rw [c.zero_toggle h hx]
  exact Nat.zero_le _

/-- Toggling the diagonal preserves the inequalities away from the corner. -/
theorem partial_toggle (h : Partial D B t) (r : ℕ) : Partial D B (toggle i j r t) := by
  refine ⟨fun _ _ he => c.zero_toggle h he r, fun x y hb => ?_⟩
  have hn : ¬(i ≤ x ∧ j ≤ y) := fun e => c.absent (B.up_left_mem (by omega) (by omega) hb.2.2)
  by_cases hd : y-x = (j : ℤ)-i
  · rw [lower_toggle hd]
    exact (c.inner_toggle h hd hb r).1
  rw [toggle_off hd, lower, max_le_iff]
  have hl := h.bound _ _ hb
  rw [lower, max_le_iff] at hl
  constructor
  · by_cases e : y-(x-1) = (j : ℤ)-i
    · have he := (c.bounded h e (by omega) r).trans (min_le_left _ _)
      simpa using he
    rw [toggle_off e]
    exact hl.1
  · by_cases e : y-1-x = (j : ℤ)-i
    · have he := (c.bounded h e (by omega) r).trans (min_le_right _ _)
      simpa using he
    rw [toggle_off e]
    exact hl.2

/-- The upper neighbor term vanishes at the corner. -/
theorem at_corner (h : Partial D B t) (r : ℕ) :
    toggle i j r t i j = lower t i j + r - t i j := by
  simp [toggle, bonus, c.edge h]

/-- The two versions of each entry sum to the bounds and the corner correction. -/
theorem sum_toggle (h : Partial D B t) (e : t i j ≤ lower t i j + r)
    (hd : y-x = (j : ℤ)-i) :
    t x y + toggle i j r t x y = lower t x y + upper t x y + bonus i j r x y := by
  rw [toggle, ite_eq_left hd, Nat.add_sub_of_le]
  by_cases hx : Inside D x y
  · rcases c.inside.mp hx with ⟨rfl, rfl⟩ | hb
    · simpa [bonus, c.edge h] using e
    · exact (c.window h hd hb).2.trans (by omega)
  rw [h.outside _ _ hx]
  exact Nat.zero_le _

/-- Applying the same toggle twice restores the array. -/
theorem twice (h : Partial D B t) (e : t i j ≤ lower t i j + r) :
    toggle i j r (toggle i j r t) = t := by
  funext x y
  by_cases hd : y-x = (j : ℤ)-i
  · rw [toggle, ite_eq_left hd, lower_toggle hd, upper_toggle hd, ← c.sum_toggle h e hd, Nat.add_sub_cancel]
  rw [toggle_off hd, toggle_off hd]

/-- Exchange the corner for one arbitrary nonnegative integer. -/
def switch (c : Corner D B i j) : RPP D ≃ RPP B × ℕ where
  toFun t :=
    let r := t.val i j - lower t.val i j
    have h := c.partial_big t.property
    have e := t.property.bound _ _ ((inside_nat _ _ _).mpr c.has)
    (⟨toggle i j r t.val, c.small (c.partial_toggle h r) (by rw [c.at_corner h]; unfold r; omega)⟩, r)
  invFun w :=
    have h := c.partial_small w.1.property
    have e : w.1.val i j = 0 := w.1.property.outside _ _ (mt (inside_nat _ _ _).mp c.absent)
    ⟨toggle i j w.2 w.1.val, c.big (c.partial_toggle h w.2) (by
      rw [lower_toggle rfl, c.at_corner h, e, Nat.sub_zero]
      omega)⟩
  left_inv t := by
    have e := t.property.bound _ _ ((inside_nat _ _ _).mpr c.has)
    exact Subtype.ext (c.twice (c.partial_big t.property) (by omega))
  right_inv w := by
    have h := c.partial_small w.1.property
    have e : w.1.val i j = 0 := w.1.property.outside _ _ (mt (inside_nat _ _ _).mp c.absent)
    have hr : toggle i j w.2 w.1.val i j - lower (toggle i j w.2 w.1.val) i j = w.2 := by
      rw [lower_toggle rfl, c.at_corner h, e]
      omega
    refine Prod.ext (Subtype.ext ?_) hr
    change toggle i j _ (toggle i j w.2 w.1.val) = w.1.val
    rw [hr]
    exact c.twice h (by omega)

end VertexAlgebraTools.ReversePlane.Corner
