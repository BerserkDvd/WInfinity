module

public import W1Infinity.Boxes.Octants.OctantPieces

/-!
# Graded subspaces and invariant families

Reading tuples and imposing membership degree by degree
are inverse operations, preserving total dimension.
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

/-- All arrays whose tuples belong to the assigned subspaces. -/
def assemble (F : Degree → Submodule K (G → K)) (m : ℕ) : Submodule K (D.arrays m) where
  carrier := {x | ∀ d, extract w.col d x.val ∈ F d}
  zero_mem' d := by simp
  add_mem' := by
    intro x y hx hy d
    change extract w.col d (x.val+y.val) ∈ _
    rw [map_add]
    exact (F d).add_mem (hx d) (hy d)
  smul_mem' := by
    intro r x hx d
    change extract w.col d (r • x.val) ∈ _
    rw [map_smul]
    exact (F d).smul_mem _ (hx d)

variable {w}

/-- Closure of the family under restrictions gives invariance under all three operators. -/
theorem Invariant.stable (h : Invariant w F) (m : ℕ) : Stable (D.target m) (assemble w F m) := by
  intro i x hx d
  change extract w.col d (fun j u => x.val j (step i + u)) ∈ F d
  rw [extract_shift]
  exact h.lower ⟨step i, rfl⟩ _ (hx _)

variable (w) (hw : w.inc = inc)
include hw

/-- The tuple restrictions are obtained by applying the array shifts. -/
theorem invariant_pieces (h : Stable (D.target m) S) : Invariant w (pieces w S) := by
  constructor
  · intro d x hx
    obtain ⟨y, _, rfl⟩ := (mem_pieces w d x).mp hx
    exact valid_extract w hw y d
  · rintro d _ ⟨t, rfl⟩ x hx
    obtain ⟨y, hy, rfl⟩ := (mem_pieces w _ x).mp hx
    exact (mem_pieces w _ _).mpr ⟨_, stable_shift h t hy, extract_shift _ _ _ _⟩

/-- For these degrees splitting is precisely closure under homogeneous components. -/
theorem split_iff : Split w S ↔
    HasComponents (D.entries m) (fun b => w.degree b.1 b.2) S := by
  constructor
  · intro h x hx d
    obtain ⟨y, hy, he⟩ := h d _ ((mem_pieces w _ _).mpr ⟨x, hx, rfl⟩)
    refine ⟨y, hy, ?_⟩
    rintro ⟨j, u⟩
    change y.val j u = if w.col j + w.inc u = d then x.val j u else 0
    rw [he, hw, pack_extract]
  · intro h d v hv
    obtain ⟨x, hx, rfl⟩ := (mem_pieces w d v).mp hv
    obtain ⟨y, hy, he⟩ := h x hx d
    refine ⟨y, hy, ?_⟩
    funext j u
    rw [pack_extract, ← hw]
    exact he (j, u)

/-- Imposing all tuple conditions recovers a given graded subspace. -/
theorem assemble_pieces (h : Split w S) : assemble w (pieces w S) m = S := by
  apply le_antisymm
  · intro x hx
    obtain ⟨y, hy⟩ := h.surjective (fun d => ⟨_, hx d.val⟩)
    have e : y.val = x :=
      eq_of_extract w hw _ _ fun d hd => congrArg Subtype.val (congrFun hy ⟨d, hd⟩)
    exact e ▸ y.property
  · intro x hx d
    exact (mem_pieces w _ _).mpr ⟨x, hx, rfl⟩

/-- Every tuple of a finite invariant family is realized separately in its own degree. -/
theorem realize (h : Invariant w F) (ht : FiniteTotal (fun d => finrank K (F d)) n)
    (d : Degree) (x : G → K) (hx : x ∈ F d) : ∃ y ∈ assemble w F n, y.val = pack w.col d x := by
  refine ⟨⟨_, h.packed hw ht hx⟩, ?_, rfl⟩
  intro e
  change extract w.col e (pack w.col d x) ∈ F e
  by_cases he : e = d
  · subst e; rwa [extract_pack _ _ (h.valid d x hx).1]
  · rw [extract_pack_ne _ _ he]; exact (F e).zero_mem

/-- Reading all tuples gives a dimension-preserving equivalence. -/
def familiesEquiv (hw : w.inc = inc) (n : ℕ) : w.Graded n n ≃ Families w n :=
  Equiv.ofBijective (fun S =>
    ⟨pieces w S.val.val, invariant_pieces w hw S.val.property.1, by
      have ht := total_pieces w hw ((split_iff w hw).mpr S.property)
      rw [S.val.property.2] at ht
      exact ht⟩) (by
    constructor
    · intro S T he
      have e : pieces w S.val.val = pieces w T.val.val := congrArg Subtype.val he
      apply Subtype.ext
      apply Subtype.ext
      exact (assemble_pieces w hw ((split_iff w hw).mpr S.property)).symm.trans
        ((congrArg (fun F => assemble w F n) e).trans (assemble_pieces w hw ((split_iff w hw).mpr T.property)))
    · rintro ⟨F, h, ht⟩
      have e : pieces w (assemble w F n) = F := by
        funext d
        apply le_antisymm
        · intro x hx
          obtain ⟨y, hy, rfl⟩ := (mem_pieces w d x).mp hx
          exact hy d
        · intro x hx
          obtain ⟨y, hy, he⟩ := realize w hw h ht d x hx
          exact (mem_pieces w d x).mpr ⟨y, hy, by rw [he, extract_pack _ _ (h.valid d x hx).1]⟩
      have hs : Split w (assemble w F n) := by
        unfold Split
        rw [e]
        exact realize w hw h ht
      have hd := total_pieces w hw hs
      rw [e] at hd
      exact ⟨⟨⟨_, h.stable n, hd.unique ht⟩, (split_iff w hw).mp hs⟩, Subtype.ext e⟩)

end VertexAlgebraTools.Octant
