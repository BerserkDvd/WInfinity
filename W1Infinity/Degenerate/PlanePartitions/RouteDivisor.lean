module

public import W1Infinity.Degenerate.PlanePartitions.StackRoots
public import W1Infinity.Degenerate.PlanePartitions.LegRoute
import W1Infinity.Degenerate.PlanePartitions.LegBalance
import Mathlib.Tactic.Ring

/-!
# Recovering the divisor of the legs from the ordered Fock roots

Keep the boxes before taking their weights. Each slice removes one
pole and one zero from the description by the remaining cylinders.
The same boxes, reflected and exchanged, supply the next Fock pair.
-/

@[expose] public section

namespace W1Infinity.Degenerate.LegRoute

open VertexAlgebraTools BoxSet BosonParameters

variable {K : Type*} [Field K] (E : BosonParameters K)
  {Λ : Fin 3 → YoungDiagram} {N : Box} {A : Assignment} {L : List Assignment}

/-- The shift of the entire route is the height of the final box. -/
theorem offset_total (h : LegRoute Λ N L) (z : K) :
    E.offset (E.total z L) = E.offset z + E.height N := by
  induction h generalizing z with
  | nil => simp [height, total, boxWeight_zero]
  | @step m c i L _ _ ih =>
    change E.offset (E.total (z + E.level i) L) = _
    rw [ih, offset_step, height_step]
    ring

/-- The total level puts the vacuum zero at the prescribed corner. -/
theorem level (h : LegRoute Λ N (A :: L)) :
    E.offset (E.total (E.level A.kind) L) = E.height N := by
  simpa only [total, List.foldl_cons, zero_add, offset, mul_zero, neg_zero] using h.offset_total E 0

private theorem telescope (h : LegRoute Λ N L) :
    ∃ P Z : Multiset Box, P.card = Z.card ∧
      (∀ b, (legs Λ).pole b = (legs Λ ⊔ avoiding N).pole b +
        (P.countP (SameLine b) : ℤ) - Z.countP (SameLine b)) ∧
      ∀ t : K, ((E.pairs t L).map Prod.fst : Multiset K) = P.map (fun x => t + E.height N - E.height x) ∧
        ((E.pairs t L).map Prod.snd : Multiset K) = Z.map (fun x => t + E.height N - E.height x) := by
  induction h with
  | nil =>
    refine ⟨0, 0, rfl, ?_, fun _ => ⟨rfl, rfl⟩⟩
    rw [sup_eq_left.mpr fun _ hb => (hb zero_le).elim]
    simp
  | @step m c i L _ s ih =>
    obtain ⟨P, Z, he, hp, hq⟩ := ih
    refine ⟨c ::ₘ P, (c + Pi.single i 1) ::ₘ Z, by simp [he], fun b => ?_, fun t => ?_⟩
    · rw [hp, pole_sup_avoiding s.le s.axis s.quadrant]
      simp only [Multiset.countP_cons]
      push_cast
      ring
    · have h₁ : E.pole (LegSlice.batch m i c) = E.height m - E.height c := (LegWalk.of_slice s).balance E
      have h₂ : (LegSlice.batch m i c).kind = i := rfl
      have d : t + E.height (m + Pi.single i 1) = t + E.e i + E.height m := by
        rw [height_step]
        ring
      obtain ⟨h₃, h₄⟩ := hq (t + E.e i)
      simp only [pairs, List.map_cons, ← Multiset.cons_coe, h₂, h₁, h₃, h₄, Multiset.map_cons, d]
      simp only [height_step]
      constructor <;> congr 1 <;> ring

/-- The precise multiset description, including repeated roots. -/
theorem divisor (h : LegRoute Λ N L) (hN : N ∉ (legs Λ).boxes) :
    ∃ P Z : Multiset Box, (legs Λ).HasBoxDivisor Z (N ::ₘ P) ∧
      ((E.pairs 0 L).map Prod.fst : Multiset K) = P.map (fun x => E.height N - E.height x) ∧
      ((E.pairs 0 L).map Prod.snd : Multiset K) = Z.map (fun x => E.height N - E.height x) := by
  obtain ⟨P, Z, he, hp, hq⟩ := h.telescope E
  refine ⟨P, Z, ⟨by simp [he], fun b => ?_⟩, by simpa only [zero_add] using hq 0⟩
  rw [hp, sup_eq_right.mpr (le_avoiding_iff.mpr hN), pole_avoiding, Multiset.countP_cons]
  push_cast
  ring

end W1Infinity.Degenerate.LegRoute
