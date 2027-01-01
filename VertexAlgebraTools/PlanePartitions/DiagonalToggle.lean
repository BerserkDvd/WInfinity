module

public import VertexAlgebraTools.PlanePartitions.ReversePlane

/-!
# Diagonal reflection of an array at a corner

The corner itself is free. At every earlier cell on its diagonal
both successors exist. Reflect the entry between the maximum of
its predecessors and the minimum of its successors. The two bounds
are unchanged since their entries are on adjacent diagonals.
-/

@[expose] public section

namespace VertexAlgebraTools.ReversePlane

variable {D B : YoungDiagram} {i j : ℕ} {x y : ℤ} {t : Grid}

/-- The array is increasing away from the corner and is supported in the larger shape. -/
structure Partial (D B : YoungDiagram) (t : Grid) : Prop where
  outside : ∀ x y, ¬Inside D x y → t x y = 0
  bound : ∀ x y, Inside B x y → lower t x y ≤ t x y

/-- The corner has a separate contribution r. -/
def bonus (i j r : ℕ) (x y : ℤ) := if x = i ∧ y = j then r else 0

/-- The toggle of the diagonal through the cell `(i, j)`. An entry `t` on this diagonal becomes `lower + upper - t`, its
mirror image between its two bounds, and `r` is added in the cell `(i, j)`. The other entries do not change. -/
def toggle (i j r : ℕ) (t : Grid) : Grid := fun x y =>
  if y-x = (j : ℤ)-i then lower t x y + upper t x y + bonus i j r x y - t x y else t x y

/-- Entries off the chosen diagonal are unchanged. -/
theorem toggle_off (h : y-x ≠ (j : ℤ)-i) (r : ℕ) : toggle i j r t x y = t x y :=
  ite_eq_right h

/-- Toggling leaves the lower bound on the chosen diagonal unchanged. -/
theorem lower_toggle (h : y-x = (j : ℤ)-i) (r : ℕ) :
    lower (toggle i j r t) x y = lower t x y := by
  unfold lower
  rw [toggle_off (by omega), toggle_off (by omega)]

/-- Toggling leaves the upper bound on the chosen diagonal unchanged. -/
theorem upper_toggle (h : y-x = (j : ℤ)-i) (r : ℕ) :
    upper (toggle i j r t) x y = upper t x y := by
  unfold upper
  rw [toggle_off (by omega), toggle_off (by omega)]

namespace Corner

variable (c : Corner D B i j)
include c

/-- A filling of the large diagram satisfies the partial inequalities. -/
theorem partial_big (h : Valid D t) : Partial D B t :=
  ⟨h.outside, fun x y he => h.bound x y (c.inside.mpr (.inr he))⟩

/-- A filling of the small diagram satisfies the partial inequalities. -/
theorem partial_small (h : Valid B t) : Partial D B t :=
  ⟨fun x y he => h.outside x y (fun hb => he (c.inside.mpr (.inr hb))), h.bound⟩

/-- Vanishing at the corner gives a filling of the small diagram. -/
theorem small (h : Partial D B t) (e : t i j = 0) : Valid B t := by
  refine ⟨fun x y he => ?_, h.bound⟩
  by_cases hd : Inside D x y
  · obtain ⟨rfl, rfl⟩ := (c.inside.mp hd).resolve_right he
    exact e
  exact h.outside _ _ hd

/-- The missing lower inequality gives a filling of the large diagram. -/
theorem big (h : Partial D B t) (e : lower t i j ≤ t i j) : Valid D t := by
  refine ⟨h.outside, fun x y he => ?_⟩
  rcases c.inside.mp he with ⟨rfl, rfl⟩ | hb
  · exact e
  exact h.bound x y hb

/-- The upper bound at the outer corner is zero. -/
theorem edge (h : Partial D B t) : upper t i j = 0 := by
  have he : ¬ Inside D (i+1) j := fun hx => by
    have := c.maximal hx (by omega) le_rfl
    omega
  simp [upper, h.outside _ _ he]

/-- The small diagram contains just the earlier nonnegative positions of the diagonal. -/
theorem earlier_iff (hd : y-x = (j : ℤ)-i) : Inside B x y ↔ 0 ≤ x ∧ 0 ≤ y ∧ x < i := by
  constructor
  · intro h
    refine ⟨h.1, h.2.1, lt_of_not_ge fun hx => ?_⟩
    obtain ⟨rfl, rfl⟩ := c.maximal (c.inside.mpr (.inr h)) hx (by omega)
    exact c.absent ((inside_nat _ _ _).mp h)
  · rintro ⟨hx, hy, hi⟩
    exact (c.inside.mp (c.earlier hx hy hi.le (by omega))).resolve_left (by omega)

/-- Each earlier entry lies between its two bounds. -/
theorem window (h : Partial D B t) (hd : y-x = (j : ℤ)-i) (hb : Inside B x y) :
    lower t x y ≤ t x y ∧ t x y ≤ upper t x y := by
  obtain ⟨hx, hy, hi⟩ := (c.earlier_iff hd).mp hb
  have hx' := h.bound (x+1) y ((c.inside.mp
    (c.earlier (by omega) hy (by omega) (by omega))).resolve_left (by omega))
  have hy' := h.bound x (y+1) ((c.inside.mp
    (c.earlier hx (by omega) (by omega) (by omega))).resolve_left (by omega))
  simp only [lower, add_sub_cancel_right, max_le_iff] at hx' hy'
  exact ⟨h.bound x y hb, le_min hx'.1 hy'.2⟩

/-- Both bounds vanish past the ends of the diagonal. -/
theorem boundary (h : Partial D B t) (hd : y-x = (j : ℤ)-i) (ho : ¬ Inside D x y) :
    lower t x y = 0 ∧ upper t x y = 0 := by
  have out : x < 0 ∨ y < 0 ∨ i < x := by
    by_contra he
    exact ho (c.earlier (by omega) (by omega) (by omega) (by omega))
  have a : ¬ Inside D (x-1) y := fun hx => by
    have hx0 := hx.1
    have hy0 := hx.2.1
    have := c.maximal hx (by omega) (by omega)
    omega
  have b : ¬ Inside D x (y-1) := fun hy => by
    have hx0 := hy.1
    have hy0 := hy.2.1
    have := c.maximal hy (by omega) (by omega)
    omega
  refine ⟨by simp [lower, h.outside _ _ a, h.outside _ _ b], ?_⟩
  by_cases hx : x < 0
  · simp [upper, h.outside x (y+1) (fun e => (not_le.mpr hx) e.1)]
  · have e : ¬ Inside D (x+1) y := fun h' => by
      have hy0 := h'.2.1
      have := c.maximal h' (by omega) (by omega)
      omega
    simp [upper, h.outside _ _ e]

end Corner

end VertexAlgebraTools.ReversePlane
