module

public import W1Infinity.Yangian.Cuts.ChartWords
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Multiset.Sort

/-!
# Splitting an ordered loop word at the origin

Order the signed indices by the Laurent exponent first. The negative part of
a sorted word is determined by its multiplicities. The other part consists of
a central power and an ordered word of the origin chart.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.Shifted

open VertexAlgebraTools AffineYangian

/-- The order comparing exponents first, with the order of the mode as tie breaker. -/
def loopOrder (i j : ℕ × ℤ) : Prop := i.2 < j.2 ∨ i.2 = j.2 ∧ i.1 ≤ j.1

instance : Std.Total loopOrder := ⟨by intros; unfold loopOrder; omega⟩
instance : Std.Antisymm loopOrder := ⟨by
  intro i j h k
  unfold loopOrder at h k
  exact Prod.ext (by omega) (by omega)⟩
instance : IsTrans _ loopOrder := ⟨by
  intro i j k h l
  unfold loopOrder at *
  omega⟩

/-- The negative letters: the signed modes with negative second index, indexed by two natural numbers. -/
def below (i : ℕ × ℕ) : ℕ × ℤ := (i.1, .negSucc i.2)

/-- The first chart, including exponent zero. -/
def above (i : ℕ × ℕ) : ℕ × ℤ := (i.1, .ofNat i.2)

/-- Order on the negative letters inherited from the full loop order. -/
abbrev lowerOrder := InvImage loopOrder below
/-- Order on the nonnegative letters inherited from the full loop order. -/
abbrev chartOrder := InvImage loopOrder above

instance : Std.Antisymm lowerOrder := InvImage.antisymm (by
  rintro ⟨n, m⟩ ⟨k, l⟩ h
  simpa [below] using h)

instance : Std.Antisymm chartOrder := InvImage.antisymm (by
  rintro ⟨n, m⟩ ⟨k, l⟩ h
  simpa [above] using h)

instance : DecidableRel lowerOrder := fun i j => by
  unfold lowerOrder InvImage loopOrder
  infer_instance

/-- Sorting negative labels identifies their finite multiplicities with their ordered lists. -/
def lowerLetters : ((ℕ × ℕ) →₀ ℕ) ≃ OrderedWord lowerOrder where
  toFun m := ⟨m.toMultiset.sort lowerOrder, Multiset.pairwise_sort _ _⟩
  invFun i := Multiset.toFinsupp (i.val : Multiset (ℕ × ℕ))
  left_inv m := by simp
  right_inv i := by
    apply Subtype.ext
    exact List.Perm.eq_of_pairwise' (Multiset.pairwise_sort _ _) i.property
      (Multiset.coe_eq_coe.mp (by rw [Multiset.sort_eq, Multiset.toFinsupp_toMultiset]))

/-- Concatenate the negative and nonnegative parts in the full loop order. -/
def joinLists (i : OrderedWord lowerOrder × OrderedWord chartOrder) : OrderedWord loopOrder :=
  ⟨i.1.val.map below ++ i.2.val.map above, by
    refine List.pairwise_append.mpr ⟨List.pairwise_map.mpr i.1.property, List.pairwise_map.mpr i.2.property, ?_⟩
    intro x hx y hy
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hy
    exact Or.inl (by simp [below, above]; omega)⟩

private def negPart : ℕ × ℤ → Option (ℕ × ℕ)
  | (n, .negSucc j) => some (n, j)
  | _ => none

private def posPart : ℕ × ℤ → Option (ℕ × ℕ)
  | (n, .ofNat j) => some (n, j)
  | _ => none

/-- Concatenating at the cut determines both input words. -/
theorem join_injective : Function.Injective joinLists := by
  have h₁ (i : OrderedWord lowerOrder × OrderedWord chartOrder) :
      (joinLists i).val.filterMap negPart = i.1.val := by
    rw [joinLists, List.filterMap_append, List.filterMap_map, List.filterMap_map]
    change i.1.val.filterMap some ++ i.2.val.filterMap (fun _ => none) = _
    simp
  have h₂ (i : OrderedWord lowerOrder × OrderedWord chartOrder) :
      (joinLists i).val.filterMap posPart = i.2.val := by
    rw [joinLists, List.filterMap_append, List.filterMap_map, List.filterMap_map]
    change i.1.val.filterMap (fun _ => none) ++ i.2.val.filterMap some = _
    simp
  intro i j h
  exact Prod.ext (Subtype.ext (by rw [← h₁, ← h₁ j, h])) (Subtype.ext (by rw [← h₂, ← h₂ j, h]))

/-- Every ordered word can be cut at exponent zero. -/
theorem join_surjective : Function.Surjective joinLists := by
  rintro ⟨l, hl⟩
  induction l with
  | nil => exact ⟨(⟨[], by simp⟩, ⟨[], by simp⟩), rfl⟩
  | cons x l ih =>
    rcases x with ⟨n, m | m⟩
    · have h : (n, Int.ofNat m) :: l ∈ Set.range (List.map above) := by
        rw [Set.range_list_map]
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨(n, m), rfl⟩
        have ht := (List.pairwise_cons.mp hl).1 y hy
        rcases y with ⟨k, j | j⟩
        · exact ⟨(k, j), rfl⟩
        simp [loopOrder] at ht
        omega
      obtain ⟨w, hw⟩ := h
      have hq : (w.map above).Pairwise loopOrder := hw.symm ▸ hl
      have hp := List.pairwise_map.mp hq
      exact ⟨(⟨[], by simp⟩, ⟨w, hp⟩), Subtype.ext hw⟩
    · obtain ⟨⟨u, v⟩, hv⟩ := ih (List.pairwise_cons.mp hl).2
      have he : u.val.map below ++ v.val.map above = l := congrArg Subtype.val hv
      have hp : ((n, m) :: u.val).Pairwise lowerOrder := by
        refine List.pairwise_cons.mpr ⟨fun y hy => ?_, u.property⟩
        apply (List.pairwise_cons.mp hl).1 (below y)
        rw [← he]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨_, hy, rfl⟩)
      exact ⟨(⟨_, hp⟩, v), Subtype.ext (congrArg (List.cons (n, Int.negSucc m)) he)⟩

/-- A full index consists of the negative letters and a shifted index. -/
def cutIndex : (((ℕ × ℕ) →₀ ℕ) × ℕ × OrderedWord chartOrder) ≃ (ℕ × OrderedWord loopOrder) :=
  (Equiv.prodCongr lowerLetters (Equiv.refl _)).trans
    ((Equiv.prodAssoc _ _ _).symm.trans
      ((Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.refl _)).trans
        ((Equiv.prodAssoc _ _ _).trans
          (Equiv.prodCongr (Equiv.refl _) (Equiv.ofBijective joinLists ⟨join_injective, join_surjective⟩)))))

variable {R : Type*} [CommRing R] [Algebra ℚ R] (s p : R)

/-- An ordered product of negative modes. -/
def lowerWord (m : (ℕ × ℕ) →₀ ℕ) : AffineYangian s p :=
  ((lowerLetters m).val.map (loopMode s p ∘ below)).prod

/-- The central powers times the modified words in the origin chart. -/
def shiftedWord (i : ℕ × OrderedWord chartOrder) : AffineYangian s p :=
  (-psi s p 0)^i.1 * chartWord s p i.2

/-- The empty negative word gives the unit. -/
theorem lowerWord_zero : lowerWord s p 0 = 1 := by simp [lowerWord, lowerLetters]

/-- Splitting the index expresses the basis vector as a right multiple of the negative word. -/
theorem loopWord_cut (m : (ℕ × ℕ) →₀ ℕ) (i : ℕ × OrderedWord chartOrder) :
    loopWord s p (cutIndex (m, i)) = lowerWord s p m * shiftedWord s p i := by
  change (-psi s p 0)^i.1 * (((lowerLetters m).val.map below ++ i.2.val.map above).map (loopMode s p)).prod = _
  rw [List.map_append, List.prod_append, List.map_map, List.map_map, shiftedWord, ← mul_assoc, ← mul_assoc]
  have hc : Commute (lowerWord s p m) (psi s p 0) := psi_zero_comm _
  rw [(hc.neg_right.pow_right i.1).eq]
  rfl

end W1Infinity.Yangian.Shifted
