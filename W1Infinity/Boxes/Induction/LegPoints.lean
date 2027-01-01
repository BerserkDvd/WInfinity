module

public import W1Infinity.Boxes.Legs.Asymptotics
public import W1Infinity.Boxes.Octants.OctantBasis

/-!
# A finite presentation from the complement of the legs

Clip the octant at any common bound on the three diagrams.
The outside points still generate the complement. Three strict
coordinate inequalities are simultaneously feasible whenever
every pair is, since a cylinder only sees two coordinates.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.LegPoints

open VertexAlgebraTools.Octant

variable (Λ : Fin 3 → YoungDiagram) (m : ℕ)

/-- A common bound on all coordinates in the three diagrams. -/
def Encloses : Prop := ∀ i a b, (a, b) ∈ Λ i → a < m ∧ b < m

/-- A sufficiently large cube exists for every triple. -/
theorem exists_bound : ∃ r, Encloses Λ r := by
  let r (i) := (Λ i).colLen 0 + (Λ i).rowLen 0
  refine ⟨∑ i, r i, fun i a b h => ?_⟩
  have h₁ := YoungDiagram.mem_iff_lt_colLen.mp ((Λ i).up_left_mem le_rfl (Nat.zero_le _) h)
  have h₂ := YoungDiagram.mem_iff_lt_rowLen.mp ((Λ i).up_left_mem (Nat.zero_le _) le_rfl h)
  have hi : r i ≤ ∑ j, r j := Finset.single_le_sum (f := r) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  exact ⟨h₁.trans_le ((Nat.le_add_right _ _).trans hi), h₂.trans_le ((Nat.le_add_left _ _).trans hi)⟩

/-- The finite set of generator points. -/
def points : Finset Box := by
  classical
  exact (Finset.Iic fun _ => m).filter fun x => x ∉ (legs Λ).boxes

/-- Membership uses precisely the bound and the three diagram exclusions. -/
theorem mem_points (x : Box) : x ∈ points Λ m ↔ x ≤ (fun _ => m) ∧ x ∉ (legs Λ).boxes := by
  classical
  simp [points]

variable {Λ m}

/-- The multidegree of a generator. -/
def pos (x : points Λ m) : Box := x.val

/-- The coordinates are bounded by the side of the cube. -/
theorem bounded (x : points Λ m) : pos x ≤ (fun _ => m) := ((mem_points Λ m _).mp x.property).1

/-- All generator points are outside the legs. -/
theorem outside (x : points Λ m) : pos x ∉ (legs Λ).boxes := ((mem_points Λ m _).mp x.property).2

/-- A point has an outside generator below it exactly when it is outside the legs. -/
theorem generated (h : Encloses Λ m) (b : Box) :
    (∃ x : points Λ m, pos x ≤ b) ↔ b ∉ (legs Λ).boxes := by
  constructor
  · rintro ⟨x, hx⟩ hb
    exact outside x ((legs Λ).isLowerSet hx hb)
  intro hb
  let d : Box := fun i => min (b i) m
  have hd : d ∉ (legs Λ).boxes := by
    rintro ⟨i, hi⟩
    obtain ⟨ha, hc⟩ := h i _ _ hi
    have he (j) (hj : d j < m) : d j = b j := by unfold d at *; omega
    rw [he _ ha, he _ hc] at hi
    exact hb ⟨i, hi⟩
  exact ⟨⟨d, (mem_points Λ m d).mpr ⟨fun _ => min_le_right _ _, hd⟩⟩, fun _ => min_le_left _ _⟩

/-- There is at least one generator, even when the diagrams are empty. -/
theorem nonempty (h : Encloses Λ m) : Nonempty ↥(points Λ m) := by
  refine ⟨⟨fun _ => m, (mem_points _ _ _).mpr ⟨le_rfl, ?_⟩⟩⟩
  rintro ⟨i, hi⟩
  exact (lt_irrefl m) (h i _ _ hi).1

private theorem misses {b : Box} {x : points Λ m} (i : Fin 3)
    (hx : pos x ∈ face b (i+1)) (hy : pos x ∈ face b (i+2)) :
    (b (i+1)-1, b (i+2)-1) ∉ Λ i := by
  have ha := (Finset.mem_filter.mp hx).2
  have hc := (Finset.mem_filter.mp hy).2
  exact fun h => outside x ⟨i, (Λ i).up_left_mem (by omega) (by omega) h⟩

/-- The three predecessor regions satisfy the simultaneous intersection property. -/
theorem compatible (h : Encloses Λ m) : Compatible (pos (Λ := Λ) (m := m)) := by
  intro b x y z hx kx hy ky hz kz
  let d : Box := fun i => b i - 1
  have hd : d ∉ (legs Λ).boxes := by
    rw [mem_legs_iff]
    rintro (h₀|h₁|h₂)
    · exact misses 0 hz kz h₀
    · exact misses 1 ky hy h₁
    · exact misses 2 hx kx h₂
  obtain ⟨v, hv⟩ := (generated h d).mpr hd
  have hf (i : Fin 3) (w : points Λ m) (hw : pos w ∈ face b i) : pos v ∈ face b i := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (hv.trans fun _ => Nat.sub_le _ _), ?_⟩
    have ha := (Finset.mem_filter.mp hw).2
    have he : pos v i ≤ b i - 1 := hv i
    omega
  exact ⟨v, hf 0 x hx, hf 1 x kx, hf 2 y ky⟩

/-- The basis for the presentation exists over every field. -/
theorem basis (K : Type*) [Field K] (h : Encloses Λ m) :
    Nonempty (Adapted (pos (Λ := Λ) (m := m)) (fun _ => m) K) :=
  adapted_exists K (compatible h) bounded

end W1Infinity.LegPoints
