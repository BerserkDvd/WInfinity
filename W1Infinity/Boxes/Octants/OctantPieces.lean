module

public import W1Infinity.Boxes.Octants.OctantFamily

/-!
# Recovering a graded subspace from its tuples

Projection realizes every tuple in its own degree. Summing
these representatives gives arbitrary choices independently.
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

/-- The tuple subspaces of an array subspace. -/
def pieces (S : Submodule K (D.arrays m)) (d : Degree) : Submodule K (G → K) :=
  S.map ((extract w.col d).comp (D.arrays m).subtype)

/-- Realization of the projection to a tuple subspace. -/
theorem mem_pieces (d : Degree) (x : G → K) :
    x ∈ pieces w S d ↔ ∃ y ∈ S, extract w.col d y.val = x := Iff.rfl

/-- Gradedness expressed by closure under packing single tuples. -/
def Split (S : Submodule K (D.arrays m)) : Prop :=
  ∀ d, ∀ x ∈ pieces w S d, ∃ y ∈ S, y.val = pack w.col d x

/-- The finite product of the tuple spaces indexed by the degree cube. -/
abbrev Components (S : Submodule K (D.arrays m)) :=
  (d : ↥(w.cube m)) → pieces w S d.val

/-- Read all tuples of an element. -/
def readAll (S : Submodule K (D.arrays m)) : S →ₗ[K] Components w S where
  toFun x d := ⟨_, (mem_pieces w _ _).mpr ⟨x.val, x.property, rfl⟩⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

variable {w}

/-- Every tuple of a subspace has the required support. -/
theorem supported_piece {d : Degree} {x : G → K} (hx : x ∈ pieces w S d) :
    Supported w.col d x := by
  obtain ⟨_, _, rfl⟩ := (mem_pieces w d x).mp hx
  exact extract_supported _ _ _

/-- Arbitrarily chosen tuples in the degree cube occur together in a graded subspace. -/
theorem Split.surjective (h : Split w S) : Function.Surjective (readAll w S) := by
  intro v
  choose y hy he using fun d : ↥(w.cube m) => h d.val (v d).val (v d).property
  refine ⟨⟨∑ d, y d, S.sum_mem fun d _ => hy d⟩, ?_⟩
  funext d
  apply Subtype.ext
  change extract w.col d.val ((D.arrays m).subtype (∑ i, y i)) = (v d).val
  rw [map_sum, map_sum, Finset.sum_eq_single d]
  · change extract w.col d.val (y d).val = _
    rw [he, extract_pack _ _ (supported_piece (v d).property)]
  · intro b _ hb
    change extract w.col d.val (y b).val = 0
    rw [he, extract_pack_ne _ _ (fun h => hb (Subtype.ext h.symm))]
  · simp

variable (w) (hw : w.inc = inc)
include hw

/-- Outside the cube all tuples of every array are zero. -/
theorem outside (d : Degree) (hd : d ∉ w.cube m) (x : D.arrays m) : extract w.col d x.val = 0 := by
  funext j
  by_cases hj : Reaches (w.col j) d
  · obtain ⟨u, rfl⟩ := hj
    rw [extract_add]
    by_contra hn
    have hm := w.degree_mem m x (j, u) hn
    rw [Triples.System.Grading.degree, hw] at hm
    exact hd hm
  · exact extract_supported _ _ _ j hj

/-- Agreement of all tuples in the cube implies equality. -/
theorem eq_of_extract (x y : D.arrays m)
    (h : ∀ d ∈ w.cube m, extract w.col d x.val = extract w.col d y.val) : x = y := by
  apply Subtype.ext
  funext j u
  have e (d) : extract w.col d x.val = extract w.col d y.val := by
    by_cases hd : d ∈ w.cube m
    · exact h _ hd
    · rw [outside w hw d hd, outside w hw d hd]
  simpa only [extract_add] using congrFun (e (w.col j + inc u)) j

/-- The product has dimension equal to the sum of the piece dimensions. -/
theorem total_pieces (h : Split w S) :
    FiniteTotal (fun d => finrank K (pieces w S d)) (finrank K S) := by
  refine ⟨w.cube m, ?_, ?_⟩
  · intro d hd
    apply Submodule.finrank_eq_zero.mpr
    apply eq_bot_iff.mpr
    intro x hx
    obtain ⟨y, _, rfl⟩ := (mem_pieces w d x).mp hx
    exact outside w hw d hd y
  · have hi : Function.Injective (readAll w S) := by
      intro x y he
      exact Subtype.ext (eq_of_extract w hw _ _ fun d hd => congrArg Subtype.val (congrFun he ⟨d, hd⟩))
    have hr := (LinearEquiv.ofBijective (readAll w S) ⟨hi, h.surjective⟩).finrank_eq
    rw [hr]
    unfold Components
    rw [finrank_pi_fintype]
    exact (Finset.sum_attach (w.cube m) (fun d => finrank K (pieces w S d))).symm

end VertexAlgebraTools.Octant
