module

public import W1Infinity.Boxes.Counting.PTSeries
public import W1Infinity.Boxes.Faces.PlaneOccupancy

/-!
# The regions of the boxes

The names of the three regions are those of D. Gaiotto and M. Rapčák, arXiv:2012.04118, §4.5. A point is red if it
lies in all three cylinders, blue if it lies in exactly two of them, and uncolored if it lies in the negative half of
one cylinder. In R. Pandharipande and R. P. Thomas, arXiv:0709.3823, §2.5, these are the weights of the types III, II
and I⁻. Two boxes fit at a red point (`capacity_two`), one box fits at a blue or an uncolored one (`capacity_one`). If
the label of a component is not determined, then all its points are red and have one box (`free_red`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.PT

open VertexAlgebraTools PowerSeries Octant Plane

variable (Λ : Fin 3 → YoungDiagram)

/-- Membership in the cylinder along axis i, including its negative half. -/
def Cylinder (p : Point) (i : Fin 3) : Prop :=
  0 ≤ p (i+1) ∧ 0 ≤ p (i+2) ∧ ((p (i+1)).toNat, (p (i+2)).toNat) ∈ Λ i

/-- The red region at the intersection of all three cylinders. -/
def Red (p : Point) : Prop := ∀ i, Cylinder Λ p i

/-- A blue site lies in exactly two cylinders in the positive octant. -/
def Blue (p : Point) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∃ i, ¬Cylinder Λ p i ∧ ∀ j, j ≠ i → Cylinder Λ p j

/-- The uncolored region consists of the three negative half-cylinders. -/
def Uncolored (p : Point) : Prop := ∃ i, Negative p i ∧ Cylinder Λ p i

/-- The local capacity left by the upper and lower bounds. -/
def capacity (p : Point) : ℕ := 2 - (base (Negative p) + base (Missing Λ p))

/-- Local multiplicities and binary colors using only positive face steps. -/
abbrev Boxes (n : ℕ) := Occupancy Negative (Missing Λ) Bool n

/-- Adding the base gives the configuration in absolute dimensions. -/
def boxesEquiv (n : ℕ) : Boxes Λ n ≃ Config Λ n :=
  occupancyEquiv Negative (Missing Λ) Bool n

instance finite_boxes (n : ℕ) : Finite (Boxes Λ n) := Finite.of_equiv _ (boxesEquiv Λ n).symm

/-- The coefficient counts local configurations of total multiplicity n. -/
theorem coeff_boxes (n : ℕ) : coeff n (series Λ) = (Nat.card (Boxes Λ n) : ℤ) := by
  rw [coeff_series, Nat.card_congr (boxesEquiv Λ n)]

variable {Λ} {p : Point}

private theorem base_zero {S : Fin 3 → Prop} : base S = 0 ↔ ∀ i, ¬S i := by
  constructor
  · intro he i hi
    have := base_pos hi
    omega
  · intro h
    simp [base, h]

private theorem base_one {S : Fin 3 → Prop} : base S = 1 ↔ ∃ i, S i ∧ ∀ j, j ≠ i → ¬S j := by
  unfold base
  constructor
  · split
    · simp
    · rename_i hd
      split
      · rename_i h
        obtain ⟨i, hi⟩ := h
        exact fun _ => ⟨i, hi, fun j hn hj => hd ⟨j, i, hj, hi, hn⟩⟩
      · simp
  · rintro ⟨i, hi, hu⟩
    split
    · rename_i h
      obtain ⟨j, k, hj, hk, hne⟩ := h
      have hj' : j = i := Classical.byContradiction fun he => hu _ he hj
      exact (hu k (hj' ▸ Ne.symm hne) hk).elim
    · exact ite_eq_left ⟨i, hi⟩

private theorem nonnegative : base (Negative p) = 0 ↔ ∀ i, 0 ≤ p i := by
  simp only [base_zero, Negative, not_lt]

private theorem inside (h : ∀ i, 0 ≤ p i) (i : Fin 3) :
    Cylinder Λ p i ↔ ¬Missing Λ p i := by
  simp [Cylinder, Missing, h]

/-- Two boxes fit exactly in the red region. -/
theorem capacity_two : capacity Λ p = 2 ↔ Red Λ p := by
  unfold capacity
  rw [show 2 - (base (Negative p) + base (Missing Λ p)) = 2 ↔
    base (Negative p) = 0 ∧ base (Missing Λ p) = 0 by omega, nonnegative, base_zero]
  constructor
  · exact fun ⟨h, k⟩ i => (inside h i).mpr (k i)
  · intro h
    have hn (i : Fin 3) : 0 ≤ p i := by
      simpa only [(BoxSet.fin_three_add i).2.1] using (h (i+1)).2.1
    exact ⟨hn, fun i => (inside hn i).mp (h i)⟩

private theorem blue_iff : Blue Λ p ↔ base (Negative p) = 0 ∧ base (Missing Λ p) = 1 := by
  rw [nonnegative, base_one]
  unfold Blue
  apply and_congr_right
  intro h
  simp only [inside h, not_not]

private theorem uncolored_iff : Uncolored Λ p ↔ base (Negative p) = 1 ∧ base (Missing Λ p) = 0 := by
  rw [base_one, base_zero]
  constructor
  · rintro ⟨i, hi, ha, hb, hc⟩
    obtain ⟨_, h₁, h₂, -⟩ := BoxSet.fin_three_add i
    have hc' := (show ∀ i j : Fin 3, j = i ∨ j = i+1 ∨ j = i+2 by decide) i
    constructor
    · refine ⟨i, hi, fun j hn => ?_⟩
      rcases hc' j with rfl|rfl|rfl
      · exact (hn rfl).elim
      · exact not_lt.mpr ha
      · exact not_lt.mpr hb
    · intro j hj
      rcases hc' j with rfl|rfl|rfl
      · exact hj.2.2 hc
      · exact (not_lt.mpr (show 0 ≤ p i by simpa only [h₁] using hj.2.1)) hi
      · exact (not_lt.mpr (show 0 ≤ p i by simpa only [h₂] using hj.1)) hi
  · rintro ⟨⟨i, hi, hu⟩, hm⟩
    obtain ⟨_, _, _, _, ha, hb, -⟩ := BoxSet.fin_three_add i
    have h₁ : 0 ≤ p (i+1) := not_lt.mp (hu _ ha)
    have h₂ : 0 ≤ p (i+2) := not_lt.mp (hu _ hb)
    exact ⟨i, hi, h₁, h₂, Classical.byContradiction fun hn => hm i ⟨h₁, h₂, hn⟩⟩

/-- Single capacity occurs exactly at a blue site or a negative half-cylinder. -/
theorem capacity_one : capacity Λ p = 1 ↔ Blue Λ p ∨ Uncolored Λ p := by
  rw [blue_iff, uncolored_iff]
  unfold capacity
  omega

/-- The number of boxes never exceeds the capacity. -/
theorem multiplicity_le {n : ℕ} (B : Boxes Λ n) (p : Point) : B.1.val p ≤ capacity Λ p := by
  have := B.1.property.capacity p
  unfold capacity
  omega

/-- Every member of a freely colored face component is a single red box. -/
theorem free_red {n : ℕ} (B : Boxes Λ n) (x : Site (height (Missing Λ) B.1.val))
    (h : ¬∃ i, FaceForces Negative (Missing Λ) _ (faceClass x) i) :
    Red Λ x.val ∧ B.1.val x.val = 1 := by
  have hn : base (Negative x.val) = 0 := base_zero.mpr fun i hi => h ⟨i, x, rfl, .inl hi⟩
  have hm : base (Missing Λ x.val) = 0 := base_zero.mpr fun i hi => h ⟨i, x, rfl, .inr hi⟩
  refine ⟨capacity_two.mp (by simp [capacity, hn, hm]), ?_⟩
  simpa only [height, hm, zero_add] using x.property

end W1Infinity.PT
