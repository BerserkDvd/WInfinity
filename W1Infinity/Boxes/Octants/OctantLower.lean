module

public import W1Infinity.Boxes.Octants.OctantLines

/-!
# Reading the occupied degrees of a family of lines

A nonzero subspace of a line is the whole line. Restriction
carries its spanning tuple to the spanning tuple below it.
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
open Submodule

variable {r : Degree} {P : Exponent → Prop}

namespace Lines

variable {w} (L : Lines w r P)

/-- All spaces of a family on this slice are contained in the indicated lines. -/
theorem le_line (F : Slice w (r none) n) (d : Degree) : F.val d ≤ K ∙ mask w.col d L.vector := by
  by_cases h : F.val d = ⊥
  · rw [h]; exact bot_le
  exact fun x hx => L.unique d (F.property.2.2 d h) x (F.property.1.valid d x hx)

/-- Each occupied degree lies at an allowed exponent and carries the whole line. -/
theorem full (F : Slice w (r none) n) {d : Degree} (hd : F.val d ≠ ⊥) :
    (∃ b, P b ∧ place r b = d) ∧ F.val d = K ∙ mask w.col d L.vector := by
  have hl := L.le_line F d
  have hn : mask w.col d L.vector ≠ 0 := fun h => hd (bot_unique (by rwa [span_singleton_eq_bot.mpr h] at hl))
  have he := finrank_mono hl
  rw [finrank_span_singleton hn] at he
  have hp : finrank K (F.val d) ≠ 0 := mt Submodule.finrank_eq_zero.mp hd
  exact ⟨(L.live d).mp hn, eq_of_le_of_finrank_eq hl (by rw [finrank_span_singleton hn]; omega)⟩

include L in
/-- All allowed predecessors of an occupied exponent are occupied. -/
theorem lower (F : Slice w (r none) n) {a b : Exponent} (hb : F.val (place r b) ≠ ⊥)
    (hab : a ≤ b) (ha : P a) : F.val (place r a) ≠ ⊥ := by
  have he := (reaches_place (r := r)).mpr hab
  have hm := F.property.1.lower he (mask w.col _ L.vector)
    (by rw [(L.full F hb).2]; exact mem_span_singleton_self _)
  rw [mask_mask _ he] at hm
  intro h
  rw [h, Submodule.mem_bot] at hm
  exact L.nonzero ha hm

/-- Only finitely many exponents are occupied. -/
theorem support (F : Slice w (r none) n) :
    ∃ s : Finset Exponent, ∀ b, b ∈ s ↔ F.val (place r b) ≠ ⊥ := by
  obtain ⟨t, ht, -⟩ := F.property.2.1
  refine ⟨(t.preimage (place r) (place_injective r).injOn).filter (fun b => F.val (place r b) ≠ ⊥), ?_⟩
  intro b
  rw [Finset.mem_filter, Finset.mem_preimage]
  exact and_iff_right_of_imp fun h => Classical.byContradiction fun he => h (Submodule.finrank_eq_zero.mp (ht _ he))

/-- The relative lower sets and the families on this slice are in bijection. -/
def equiv (n : ℕ) : Lower P n ≃ Slice w (r none) n :=
  Equiv.ofBijective (fun s => ⟨L.spaces s.val, L.invariant s, L.total s, by
    intro d hd
    unfold spaces at hd
    split at hd
    · rename_i h
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp h
      exact tag_add r b
    · exact (hd rfl).elim⟩) (by
      constructor
      · intro s t h
        have e : L.spaces s.val = L.spaces t.val := congrArg Subtype.val h
        apply Subtype.ext
        ext b
        rw [← L.occupied s, ← L.occupied t, e]
      · intro F
        obtain ⟨s, hs⟩ := support F
        have hp (b) (hb : b ∈ s) : P b := by
          obtain ⟨a, ha, he⟩ := (L.full F ((hs b).mp hb)).1
          exact place_injective r he ▸ ha
        have hl (b) (hb : b ∈ s) (a) (hab : a ≤ b) (ha : P a) : a ∈ s :=
          (hs a).mpr (L.lower F ((hs b).mp hb) hab ha)
        have he : L.spaces s = F.val := by
          funext d
          unfold spaces
          split
          · rename_i hd
            obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hd
            exact (L.full F ((hs b).mp hb)).2.symm
          · rename_i hd
            symm
            by_contra h
            obtain ⟨b, _, rfl⟩ := (L.full F h).1
            exact hd (Finset.mem_image_of_mem _ ((hs b).mpr h))
        have ht := L.total (n := s.card) ⟨s, rfl, hp, hl⟩
        change FiniteTotal (fun d => finrank K (L.spaces s d)) s.card at ht
        rw [he] at ht
        exact ⟨⟨s, ht.unique F.property.2.1, hp, hl⟩, Subtype.ext he⟩)

end Lines

end VertexAlgebraTools.Octant
