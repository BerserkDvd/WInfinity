module

public import W1Infinity.Degenerate.PlanePartitions.LegCounts
import Mathlib.Algebra.Order.Sub.Prod
import Mathlib.Tactic.Abel

/-!
# Lists of assignments for three legs

Read the path in reverse. The most recent step becomes the leftmost
boson. The boson counts give the final point of the path and the
particle counts give the areas removed from the three diagrams.
-/

@[expose] public section

namespace W1Infinity.Degenerate

open VertexAlgebraTools BoxSet

/-- A sequence of slices, with its destination and the associated ordered list of bosons. -/
inductive LegRoute (Λ : Fin 3 → YoungDiagram) : Box → List Assignment → Prop where
  | nil : LegRoute Λ 0 []
  | step {m c : Box} {i : Fin 3} {L : List Assignment} (prev : LegRoute Λ m L)
      (slice : LegSlice Λ m i c) : LegRoute Λ (m + Pi.single i 1) (LegSlice.batch m i c :: L)

namespace LegRoute

variable {Λ : Fin 3 → YoungDiagram} {m N : Box} {L : List Assignment}

/-- Every point outside the legs is reached by such a path. -/
theorem exists_of_outside (hN : N ∉ (legs Λ).boxes) : ∃ L, LegRoute Λ N L := by
  suffices ∀ d m : Box, m+d = N → ∀ L, LegRoute Λ m L → ∃ l, LegRoute Λ N l from
    this N 0 (zero_add _) [] .nil
  intro d m h
  induction hn : ∑ i, d i generalizing m d with
  | zero =>
    have hd : d = 0 := funext fun i => Finset.sum_eq_zero_iff.mp hn i (Finset.mem_univ i)
    rw [hd, add_zero] at h
    subst m
    exact fun L hl => ⟨L, hl⟩
  | succ n ih =>
    intro L hl
    obtain ⟨i, c, hi, hc, hci, hq⟩ := exists_direction (m := m) (h ▸ le_add_of_nonneg_right zero_le) hN (by
      intro he
      rw [he, add_eq_left] at h
      simp [h] at hn)
    obtain ⟨d, rfl⟩ : ∃ d', d = d' + Pi.single i 1 := by
      refine ⟨d - Pi.single i 1, (tsub_add_cancel_of_le (update_le_iff.mpr ⟨?_, fun _ _ => zero_le⟩)).symm⟩
      have : m i + d i = N i := congrFun h i
      omega
    exact ih d (m + Pi.single i 1) (by rw [← h]; abel) (by simpa [Finset.sum_add_distrib] using hn)
      _ (.step hl ⟨hc, hci, hq⟩)

/-- The endpoint coordinates count the bosons of each kind. -/
theorem bosons (h : LegRoute Λ m L) (k : Fin 3) : (L.map Assignment.kind).count k = m k := by
  induction h with
  | nil => rfl
  | @step m c i L _ _ ih =>
    by_cases e : i = k
    · subst i
      simp [LegSlice.batch, ih]
    · simp [LegSlice.batch, ih, e, Ne.symm e]

/-- The particles already assigned and the cells remaining exhaust the diagram. -/
theorem particles_remaining (h : LegRoute Λ m L) (k : Fin 3) :
    (L.flatMap Assignment.particles).count k + LegSlice.remaining Λ m k = (Λ k).card := by
  induction h with
  | nil => simp [LegSlice.remaining_zero]
  | @step m c i L _ hs ih =>
    rw [List.flatMap_cons, List.count_append]
    rw [hs.count k] at ih
    omega

/-- A route beyond the legs assigns every cell once. -/
theorem particles (h : LegRoute Λ N L) (hN : N ∉ (legs Λ).boxes) (k : Fin 3) :
    (L.flatMap Assignment.particles).count k = (Λ k).card := by
  simpa only [LegSlice.remaining_end hN, add_zero] using h.particles_remaining k

end LegRoute

end W1Infinity.Degenerate
