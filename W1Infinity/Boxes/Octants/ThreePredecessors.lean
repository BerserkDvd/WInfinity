module

public import VertexAlgebraTools.Algebra.DirectFamilies
public import Mathlib.Data.Pi.Interval
import Mathlib.LinearAlgebra.Projection

/-!
# Splitting a filtration with three predecessors

Choose a complement to the earlier spaces at each index.
To prove that these complements form a direct family, cover
each strict lower interval by three smaller intervals and glue
their direct families.
-/

@[expose] public section

namespace VertexAlgebraTools

open Finset

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  [SemilatticeInf ι] [LocallyFiniteOrderBot ι] [DecidableEq ι]

/-- An initial segment with a greatest element, or the empty segment. -/
def PrincipalPart (s : Finset ι) : Prop := s = ∅ ∨ ∃ b, s = Iic b

/-- A meet gives the greatest element of the intersection. -/
theorem PrincipalPart.inter {s t : Finset ι} (hs : PrincipalPart s) (ht : PrincipalPart t) :
    PrincipalPart (s ∩ t) := by
  rcases hs with rfl | ⟨a, rfl⟩
  · exact Or.inl (by simp)
  rcases ht with rfl | ⟨b, rfl⟩
  · exact Or.inl (by simp)
  exact Or.inr ⟨a ⊓ b, by ext; simp [le_inf_iff]⟩

variable (P : ι → Submodule K V)

/-- The three pieces and the common parts needed for gluing at a given index. -/
structure ThreeParts (b : ι) (r s t : Finset ι) : Prop where
  first : PrincipalPart r
  second : PrincipalPart s
  third : PrincipalPart t
  cover : r ∪ (s ∪ t) = Iio b
  pair : s.sup P ⊓ t.sup P ≤ (s ∩ t).sup P
  triple : (r ∩ s).sup P ⊓ (r ∩ t).sup P ≤ (r ∩ s ∩ t).sup P
  distributive : r.sup P ⊓ (s.sup P ⊔ t.sup P) ≤ (r ∩ s).sup P ⊔ (r ∩ t).sup P

omit [DecidableEq ι] in
private theorem initial_sups (L : ι → Submodule K V)
    (h : ∀ b, L b ≤ P b)
    (e : ∀ b, L b ⊔ (Iio b).sup P = P b) {s : Finset ι}
    (hs : ∀ b ∈ s, ∀ a < b, a ∈ s) : s.sup L = s.sup P := by
  apply le_antisymm (Finset.sup_mono_fun fun b _ => h b)
  apply Finset.sup_le
  intro b
  induction b using (measure fun b : ι => (Iic b).card).wf.induction with
  | h b ih =>
    intro hb
    rw [← e b]
    refine sup_le (Finset.le_sup hb) (Finset.sup_le fun a ha => ?_)
    have ha' := mem_Iio.mp ha
    exact ih a (Finset.card_lt_card (Iic_ssubset_Iic.mpr ha')) (hs b hb _ ha')

variable {P}

omit [DecidableEq ι] in
private theorem on_part {L : ι → Submodule K V} {b : ι}
    (ih : ∀ a < b, DirectOn L (Iic a)) {s : Finset ι}
    (h : PrincipalPart s) (hs : s ⊆ Iio b) : DirectOn L s := by
  rcases h with rfl | ⟨a, rfl⟩
  · exact directOn_empty
  · exact ih a (mem_Iio.mp (hs (mem_Iic.mpr le_rfl)))

omit [DecidableEq ι] in
private theorem on_part_eq {L : ι → Submodule K V}
    (h : ∀ b, L b ≤ P b) (e : ∀ b, L b ⊔ (Iio b).sup P = P b)
    {s : Finset ι} (hs : PrincipalPart s) : s.sup L = s.sup P := by
  apply initial_sups P L h e
  rcases hs with rfl | ⟨b, rfl⟩
  · simp
  · exact fun _ hx _ hy => mem_Iic.mpr (hy.le.trans (mem_Iic.mp hx))

variable [FiniteDimensional K V]

private theorem glue {L : ι → Submodule K V} {b : ι} {r s t : Finset ι}
    (H : ThreeParts P b r s t) (h : ∀ a, L a ≤ P a) (e : ∀ a, L a ⊔ (Iio a).sup P = P a)
    (ih : ∀ a < b, DirectOn L (Iic a)) : DirectOn L (Iio b) := by
  have hr : r ⊆ Iio b := H.cover ▸ Finset.subset_union_left
  have hs : s ⊆ Iio b := by rw [← H.cover]; exact subset_union_left.trans subset_union_right
  have ht : t ⊆ Iio b := by rw [← H.cover]; exact subset_union_right.trans subset_union_right
  have rs := H.first.inter H.second
  have rt := H.first.inter H.third
  have st := H.second.inter H.third
  have rst := rs.inter H.third
  rw [← H.cover]
  refine (on_part ih H.first hr).three (on_part ih H.second hs) (on_part ih H.third ht)
    (on_part ih rs (inter_subset_left.trans hr)) (on_part ih rt (inter_subset_left.trans hr))
    (on_part ih st (inter_subset_left.trans hs)) (on_part ih rst (inter_subset_right.trans ht)) ?_ ?_ ?_
  · rw [on_part_eq h e H.second, on_part_eq h e H.third, on_part_eq h e st]
    exact H.pair
  · rw [on_part_eq h e rs, on_part_eq h e rt, on_part_eq h e rst]
    exact H.triple
  · rw [on_part_eq h e H.first, on_part_eq h e H.second, on_part_eq h e H.third, on_part_eq h e rs, on_part_eq h e rt]
    exact H.distributive

/-- A simultaneous direct decomposition at every principal initial segment. -/
theorem split_three (hP : Monotone P) (H : ∀ b, ∃ r s t, ThreeParts P b r s t) :
    ∃ L : ι → Submodule K V, ∀ b, (Iic b).sup L = P b ∧ DirectOn L (Iic b) := by
  choose C hc using fun b => ((Iio b).sup P).exists_isCompl
  let L b := C b ⊓ P b
  have h (b) : L b ≤ P b := inf_le_right
  have e (b) : L b ⊔ (Iio b).sup P = P b := by
    have he : (Iio b).sup P ≤ P b := Finset.sup_le fun _ ha => hP (mem_Iio.mp ha).le
    rw [sup_comm, show L b = _ from rfl, ← sup_inf_assoc_of_le _ he, (hc b).sup_eq_top, top_inf_eq]
  refine ⟨L, fun b => ⟨?_, ?_⟩⟩
  · rw [on_part_eq h e (Or.inr ⟨b, rfl⟩)]
    exact le_antisymm (Finset.sup_le fun _ ha => hP (mem_Iic.mp ha)) (Finset.le_sup (mem_Iic.mpr le_rfl))
  · induction b using (measure fun b : ι => (Iic b).card).wf.induction with
    | h b ih =>
      obtain ⟨r, s, t, Hb⟩ := H b
      have hi := glue Hb h e fun a ha => ih a (Finset.card_lt_card (Iic_ssubset_Iic.mpr ha))
      rw [← insert_Iio]
      apply hi.insert (by simp)
      exact (hc b).disjoint.symm.mono inf_le_left (Finset.sup_mono_fun fun a _ => h a)

end VertexAlgebraTools
