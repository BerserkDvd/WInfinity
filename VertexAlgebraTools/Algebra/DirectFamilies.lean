module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Gluing finite families of subspaces

When joining two independent families, it is enough that their
spans meet in the span of the shared summands. The dimension
formula proves the assertion without a choice of bases.
-/

@[expose] public section

namespace VertexAlgebraTools

open Module

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  {F : ι → Submodule K V} {s t : Finset ι}

/-- The dimension of the sum of the subspaces `F i`, `i ∈ s`, is the sum of their dimensions. In a finite-dimensional
space this means that the sum is direct (`Finset.SupIndep s F` in Mathlib). -/
def DirectOn (F : ι → Submodule K V) (s : Finset ι) : Prop :=
  finrank K ↥(s.sup F) = ∑ i ∈ s, finrank K (F i)

/-- The empty sum is direct. -/
theorem directOn_empty : DirectOn F ∅ := by
  rw [DirectOn, Finset.sup_empty, finrank_bot, Finset.sum_empty]

variable [DecidableEq ι] [FiniteDimensional K V]

/-- An additional summand disjoint from the previous span. -/
theorem DirectOn.insert (h : DirectOn F s) {i : ι} (hi : i ∉ s) (hd : Disjoint (F i) (s.sup F)) :
    DirectOn F (insert i s) := by
  unfold DirectOn at *
  have e := Submodule.finrank_sup_add_finrank_inf_eq (F i) (s.sup F)
  rw [hd.eq_bot, finrank_bot, add_zero, h] at e
  rw [Finset.sup_insert, Finset.sum_insert hi, e]

/-- Join two direct families, given the intersection of their spans. -/
theorem DirectOn.union (hs : DirectOn F s) (ht : DirectOn F t) (hi : DirectOn F (s ∩ t))
    (h : s.sup F ⊓ t.sup F ≤ (s ∩ t).sup F) : DirectOn F (s ∪ t) := by
  have he := le_antisymm h (le_inf (Finset.sup_mono Finset.inter_subset_left)
    (Finset.sup_mono Finset.inter_subset_right))
  have e := Submodule.finrank_sup_add_finrank_inf_eq (s.sup F) (t.sup F)
  unfold DirectOn at *
  rw [he, hi, hs, ht, ← Finset.sum_union_inter] at e
  rw [Finset.sup_union]
  exact Nat.add_right_cancel e

/-- The union of three direct families `r`, `s`, `t` is direct if their intersections are, if the spans of `s` and `t`
meet in the span of `s ∩ t`, if those of `r ∩ s` and `r ∩ t` meet in the span of `r ∩ s ∩ t`, and if the span of `r`
meets the sum of the spans of `s` and `t` in the sum of the spans of `r ∩ s` and `r ∩ t`. -/
theorem DirectOn.three {r : Finset ι} (hr : DirectOn F r) (hs : DirectOn F s) (ht : DirectOn F t)
    (hrs : DirectOn F (r ∩ s)) (hrt : DirectOn F (r ∩ t)) (hst : DirectOn F (s ∩ t))
    (hall : DirectOn F (r ∩ s ∩ t)) (est : s.sup F ⊓ t.sup F ≤ (s ∩ t).sup F)
    (eall : (r ∩ s).sup F ⊓ (r ∩ t).sup F ≤ (r ∩ s ∩ t).sup F)
    (h : r.sup F ⊓ (s.sup F ⊔ t.sup F) ≤ (r ∩ s).sup F ⊔ (r ∩ t).sup F) :
    DirectOn F (r ∪ (s ∪ t)) := by
  have e : r ∩ s ∩ (r ∩ t) = r ∩ s ∩ t := by ext; simp; tauto
  have hst' := hs.union ht hst est
  refine hr.union hst' ?_ ?_
  · rw [Finset.inter_union_distrib_left]
    exact hrs.union hrt (by rwa [e]) (by rwa [e])
  · rwa [Finset.sup_union, Finset.inter_union_distrib_left, Finset.sup_union]

end VertexAlgebraTools
