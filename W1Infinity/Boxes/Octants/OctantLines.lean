module

public import W1Infinity.Boxes.Octants.OctantEquivalence

/-!
# One-dimensional tuples and lower sets

Fix a tag. Suppose all the solutions with this tag are
multiples of a fixed tuple restricted to the available
columns. The occupied degrees then form a relative lower set.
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

/-- The tag of a degree does not change upon adding an exponent. -/
theorem tag_add (r : Degree) (u : Exponent) : (r+inc u) none = r none := add_zero _

/-- The translate of the standard octant based at r. -/
def place (r : Degree) (b : Exponent) : Degree := r + inc b

/-- A translate still distinguishes all exponents. -/
theorem place_injective (r : Degree) : Function.Injective (place r) :=
  fun _ _ h => inc_injective (add_left_cancel h)

/-- Comparing two degrees in one translate amounts to comparing the exponents. -/
theorem reaches_place {a b : Exponent} : Reaches (place r a) (place r b) ↔ a ≤ b := by
  rw [← reaches_inc]
  unfold Reaches place
  simp only [add_assoc, add_right_inj]

/-- The part of the family count contributed by one tag. -/
abbrev Slice (c : ℤ) (n : ℕ) :=
  {F : Degree → Submodule K (G → K) // Invariant w F ∧
    FiniteTotal (fun d => finrank K (F d)) n ∧ ∀ d, F d ≠ ⊥ → d none = c}

/-- A finite lower set relative to the specified allowed exponents. -/
abbrev Lower (P : Exponent → Prop) (n : ℕ) :=
  {s : Finset Exponent // s.card = n ∧ (∀ b ∈ s, P b) ∧ ∀ b ∈ s, ∀ a, a ≤ b → P a → a ∈ s}

/-- A fixed tuple spans all solutions on the given slice after masking. -/
structure Lines (r : Degree) (P : Exponent → Prop) where
  vector : G → K
  live : ∀ d, mask w.col d vector ≠ 0 ↔ ∃ b, P b ∧ place r b = d
  valid : ∀ d, ∀ x ∈ K ∙ mask w.col d vector, Valid w d x
  unique : ∀ d, d none = r none → ∀ x, Valid w d x → x ∈ K ∙ mask w.col d vector

namespace Lines

variable {w} (L : Lines w r P)

/-- Choose the whole line at selected degrees, zero elsewhere. -/
def spaces (s : Finset Exponent) (d : Degree) : Submodule K (G → K) :=
  if d ∈ s.image (place r) then K ∙ mask w.col d L.vector else ⊥

/-- At an allowed exponent the line really has dimension one. -/
theorem nonzero {b : Exponent} (hb : P b) : mask w.col (place r b) L.vector ≠ 0 :=
  (L.live _).mpr ⟨b, hb, rfl⟩

/-- A relative lower set gives a family closed under every restriction. -/
theorem invariant (s : Lower P n) : Invariant w (L.spaces s.val) := by
  constructor
  · intro d x hx
    apply L.valid d
    revert hx
    change x ∈ L.spaces s.val d → _
    unfold spaces
    split
    · exact id
    · intro h; rw [show x = 0 from h]; exact zero_mem _
  · intro d e h x hx
    unfold spaces at hx ⊢
    split at hx
    · rename_i he
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨c, rfl⟩ := mem_span_singleton.mp hx
      rw [map_smul, mask_mask _ h]
      by_cases hd : mask w.col d L.vector = 0
      · rw [hd, smul_zero]; exact zero_mem _
      obtain ⟨a, ha, rfl⟩ := (L.live d).mp hd
      have hm := s.property.2.2 b hb a (reaches_place.mp h) ha
      rw [ite_eq_left (Finset.mem_image_of_mem _ hm)]
      exact mem_span_singleton.mpr ⟨_, rfl⟩
    · rw [show x = 0 from hx, map_zero]; exact zero_mem _

/-- The total dimension is the number of selected exponents. -/
theorem total (s : Lower P n) : FiniteTotal (fun d => finrank K (L.spaces s.val d)) n := by
  apply FiniteTotal.extend (f := fun b => if b ∈ s.val then 1 else 0) _ (place_injective r)
  · intro b
    have he : place r b ∈ s.val.image (place r) ↔ b ∈ s.val := by simp [Finset.mem_image, (place_injective r).eq_iff]
    unfold spaces
    by_cases hb : b ∈ s.val
    · rw [ite_eq_left (he.mpr hb), finrank_span_singleton (L.nonzero (s.property.2.1 b hb)), ite_eq_left hb]
    · rw [ite_eq_right (mt he.mp hb), ite_eq_right hb]; simp
  · intro d hd
    have h : d ∉ s.val.image (place r) := fun he => hd (by
      obtain ⟨b, _, hh⟩ := Finset.mem_image.mp he
      exact ⟨b, hh⟩)
    unfold spaces; rw [ite_eq_right h]; simp
  · exact ⟨s.val, fun _ h => ite_eq_right h, by simp [s.property.1]⟩

/-- The selected exponents can be recovered by checking for a nonzero space. -/
theorem occupied (s : Lower P n) (b : Exponent) : L.spaces s.val (place r b) ≠ ⊥ ↔ b ∈ s.val := by
  have he := Finset.mem_image_of_mem (place r) (s := s.val) (a := b)
  by_cases hb : b ∈ s.val
  · simp [spaces, he hb, hb, L.nonzero (s.property.2.1 b hb)]
  · have hn : place r b ∉ s.val.image (place r) := by simpa [Finset.mem_image, (place_injective r).eq_iff] using hb
    simp [spaces, hn, hb]

end Lines

end VertexAlgebraTools.Octant
