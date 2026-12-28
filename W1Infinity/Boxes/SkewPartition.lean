module

public import W1Infinity.Boxes.BoxSet

import Mathlib.Tactic.Ring

/-!
# Finite extensions of an infinite set of boxes

Let `S₀` be a set of boxes (`BoxSet`), for example the smallest set with three given asymptotic Young diagrams. A finite
extension of `S₀` is a finite set `T` of boxes outside of `S₀` such that `S₀ ∪ T` contains with a box all smaller ones
(`SkewPartition S₀`). The set `S₀ ∪ T` is `T.toBoxSet`. For `S₀ = ∅` the finite extensions are the plane partitions. If
`S₀` is one infinite leg, they are skew plane partitions, which explains the name.

* `SkewPartition.insertBox`, `SkewPartition.eraseBox`: adding a box to `T`, and removing one of the boxes of `T`. If
  `T ≠ ∅`, then one of its boxes can be removed (`SkewPartition.exists_isRemovable`).

Suppose that `ε₁`, `ε₂` are linearly independent over `ℚ`, and let `h_b` be the weight of the box `b`.

* `SkewPartition.count_weights`: the number of the boxes of `T` with the weight `h_b` is the difference of the depths
  of `b` with respect to `S₀ ∪ T` and to `S₀`. For these are the boxes of `T` on the line of `b` in the direction
  `(1,1,1)`.
* `SkewPartition.weights_le_iff`, `SkewPartition.weights_injective`: so `T` is determined by the multiset of the
  weights of its boxes, and `T ⊆ T'` if and only if the multiset of `T` is contained in that of `T'`.
* `SkewPartition.exists_of_weights_eq_cons`: if the multiset of `T'` arises from that of `T` by adding one element, then
  `T'` arises from `T` by adding one box.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

/-- **Finite extensions of a set of boxes** `S₀`: finite sets of boxes outside of `S₀` which form together with `S₀` a
set that contains with a box all smaller ones. -/
@[ext] structure SkewPartition (S₀ : BoxSet) where
  /-- The boxes that are added to `S₀`. -/
  added : Finset Box
  /-- With a box all smaller boxes belong to `S₀` or to the added boxes. -/
  isLowerSet : IsLowerSet (S₀.boxes ∪ added)
  /-- The added boxes do not belong to `S₀`. -/
  notMem : ∀ b ∈ added, b ∉ S₀.boxes

namespace SkewPartition

variable {S₀ : BoxSet} {T T' : SkewPartition S₀} {b b' : Box}

/-- The finite extensions of `S₀` are ordered by inclusion. -/
instance : PartialOrder (SkewPartition S₀) := PartialOrder.lift added fun _ _ => SkewPartition.ext

/-- The extension without any boxes. -/
instance : EmptyCollection (SkewPartition S₀) := ⟨⟨∅, by simpa using S₀.isLowerSet, by simp⟩⟩

/-- There is a finite extension of `S₀`, for example the one without any boxes. -/
instance : Nonempty (SkewPartition S₀) := ⟨∅⟩

/-- The set `S₀ ∪ T`. -/
def toBoxSet (T : SkewPartition S₀) : BoxSet where
  boxes := S₀.boxes ∪ T.added
  isLowerSet := T.isLowerSet
  exists_notMem b := by
    -- only finitely many boxes of the line belong to `T`
    obtain ⟨k, hk⟩ := S₀.exists_notMem b
    have hinj : Function.Injective fun (n : ℕ) (i : Fin 3) => b i + (k + n) := fun n n' e => by
      simpa using congrFun e 0
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := (Set.infinite_range_of_injective hinj).exists_notMem_finset T.added
    exact ⟨k + n, not_or.mpr ⟨fun h => hk (S₀.isLowerSet (fun i => by simp) h), hn⟩⟩

/-- A box belongs to `S₀ ∪ T` if and only if it belongs to `S₀` or to `T`. -/
theorem mem_toBoxSet : b ∈ T.toBoxSet.boxes ↔ b ∈ S₀.boxes ∨ b ∈ T.added := Iff.rfl

/-- The boxes of `T` are the boxes of `S₀ ∪ T` that do not belong to `S₀`. -/
theorem mem_added : b ∈ T.added ↔ b ∈ T.toBoxSet.boxes ∧ b ∉ S₀.boxes := by
  have := T.notMem b
  rw [mem_toBoxSet]
  tauto

/-- `T ≤ T'` if and only if `S₀ ∪ T` is contained in `S₀ ∪ T'`. -/
theorem le_iff_toBoxSet : T ≤ T' ↔ T.toBoxSet ≤ T'.toBoxSet :=
  ⟨fun h _ hb => hb.imp_right fun hb => h hb, fun h _ hb =>
    mem_added.mpr ⟨h (mem_added.mp hb).1, (mem_added.mp hb).2⟩⟩

/-- The number of the added boxes. -/
def size (T : SkewPartition S₀) : ℕ := T.added.card

/-! ### Adding and removing boxes -/

/-- The extension `T` with the box `b` added, for a box `b` that can be added to `S₀ ∪ T`. -/
def insertBox (T : SkewPartition S₀) (b : Box) (h : T.toBoxSet.IsAddable b) : SkewPartition S₀ where
  added := insert b T.added
  isLowerSet := by
    rw [Finset.coe_insert, Set.union_insert]
    rintro x y hyx (rfl | hx)
    · exact hyx.eq_or_lt.imp_right (h.2 y)
    · exact .inr (T.isLowerSet hyx hx)
  notMem := (Finset.forall_mem_insert _ _ _).mpr ⟨fun h' => h.1 (.inl h'), T.notMem⟩

/-- The extension `T` with the box `b` removed, for a box `b` of `T` that can be removed from `S₀ ∪ T`. -/
def eraseBox (T : SkewPartition S₀) (b : Box) (h : T.toBoxSet.IsRemovable b) (hb : b ∈ T.added) :
    SkewPartition S₀ where
  added := T.added.erase b
  isLowerSet := by
    rw [Finset.coe_erase, ← Set.sdiff_singleton_eq_self (T.notMem b hb), ← Set.union_sdiff_distrib]
    exact T.isLowerSet.erase fun c hc hbc => (hbc.eq_or_lt.resolve_right fun h' => h.2 c h' hc).symm
  notMem c hc := T.notMem c (Finset.mem_of_mem_erase hc)

/-- If a box `b` is added, the boxes of `S₀ ∪ T` and `b` are the boxes of the new set. -/
theorem boxes_insertBox (h : T.toBoxSet.IsAddable b) :
    (T.insertBox b h).toBoxSet.boxes = insert b T.toBoxSet.boxes :=
  (congrArg (S₀.boxes ∪ ·) (Finset.coe_insert b T.added)).trans Set.union_insert

/-- A box that has been added can be removed. -/
theorem isRemovable_insertBox (h : T.toBoxSet.IsAddable b) : (T.insertBox b h).toBoxSet.IsRemovable b := by
  rw [BoxSet.IsRemovable, boxes_insertBox]
  exact ⟨.inl rfl, fun c hc hc' => h.1 (T.toBoxSet.isLowerSet hc.le (hc'.resolve_left hc.ne'))⟩

/-- A box that has been added belongs to the extension. -/
theorem mem_insertBox (h : T.toBoxSet.IsAddable b) : b ∈ (T.insertBox b h).added := Finset.mem_insert_self _ _

/-- Two different boxes that can be added can be added one after the other. -/
theorem isAddable_insertBox (h : T.toBoxSet.IsAddable b) (h' : T.toBoxSet.IsAddable b') (hb : b' ≠ b) :
    (T.insertBox b h).toBoxSet.IsAddable b' := by
  rw [BoxSet.IsAddable, boxes_insertBox]
  exact ⟨not_or.mpr ⟨hb, h'.1⟩, fun c hc => .inr (h'.2 c hc)⟩

/-- Two different boxes of `T` that can be removed can be removed one after the other. -/
theorem isRemovable_eraseBox (h : T.toBoxSet.IsRemovable b) (hb : b ∈ T.added) (h' : T.toBoxSet.IsRemovable b')
    (hb' : b' ∈ (T.eraseBox b h hb).added) : (T.eraseBox b h hb).toBoxSet.IsRemovable b' :=
  ⟨.inr hb', fun c hc hc' => h'.2 c hc (hc'.imp_right Finset.mem_of_mem_erase)⟩

/-- If `T` contains a box, then one of the boxes of `T` can be removed. -/
theorem exists_isRemovable (h : T ≠ ∅) : ∃ b ∈ T.added, T.toBoxSet.IsRemovable b := by
  obtain ⟨b₀, hb₀⟩ := Finset.nonempty_iff_ne_empty.mpr fun e => h (SkewPartition.ext e)
  obtain ⟨b, -, hb⟩ := T.added.exists_le_maximal hb₀
  refine ⟨b, hb.1, .inr hb.1, fun c hc hc' => ?_⟩
  exact hc'.elim (fun hc' => T.notMem b hb.1 (S₀.isLowerSet hc.le hc')) (hb.not_prop_of_gt hc)

/-! ### Weights -/

section Weights

variable {R : Type*} [CommRing R]

/-- The multiset of the weights of the added boxes. -/
def weights (ε₁ ε₂ : R) (T : SkewPartition S₀) : Multiset R := T.added.val.map (boxWeight ε₁ ε₂)

/-- The multiset of the weights of `T` has `|T|` elements. -/
theorem card_weights (ε₁ ε₂ : R) (T : SkewPartition S₀) : Multiset.card (T.weights ε₁ ε₂) = T.size :=
  Multiset.card_map _ _

/-- The multiset of the weights is empty for the extension without any boxes. -/
theorem weights_empty (ε₁ ε₂ : R) : (∅ : SkewPartition S₀).weights ε₁ ε₂ = 0 := rfl

/-- Adding the box `b` adds `h_b` to the multiset of the weights. -/
theorem weights_insertBox (ε₁ ε₂ : R) (h : T.toBoxSet.IsAddable b) :
    (T.insertBox b h).weights ε₁ ε₂ = boxWeight ε₁ ε₂ b ::ₘ T.weights ε₁ ε₂ := by
  rw [weights, insertBox, Finset.insert_val_of_notMem fun h' => h.1 (.inr h'), Multiset.map_cons, weights]

/-- Removing the box `b` removes `h_b` from the multiset of the weights. -/
theorem weights_eraseBox (ε₁ ε₂ : R) (h : T.toBoxSet.IsRemovable b) (hb : b ∈ T.added) :
    T.weights ε₁ ε₂ = boxWeight ε₁ ε₂ b ::ₘ (T.eraseBox b h hb).weights ε₁ ε₂ := by
  rw [weights, weights, eraseBox, Finset.erase_val, ← Multiset.map_cons, Multiset.cons_erase hb]

variable [Algebra ℚ R] {ε₁ ε₂ : R} (hε : LinearIndependent ℚ ![ε₁, ε₂])

include hε

/-- **The number of the added boxes of the weight `h_b`** is the difference of the depths of `b` with respect to
`S₀ ∪ T` and to `S₀`. -/
theorem count_weights [DecidableEq R] (T : SkewPartition S₀) (b : Box) :
    ((T.weights ε₁ ε₂).count (boxWeight ε₁ ε₂ b) : ℤ) = T.toBoxSet.depth b - S₀.depth b := by
  let F := T.added.filter fun c => boxWeight ε₁ ε₂ b = boxWeight ε₁ ε₂ c
  have hF : (T.weights ε₁ ε₂).count (boxWeight ε₁ ε₂ b) = F.card := Multiset.count_map _ _ _
  -- the boxes of `S₀ ∪ T` on the line of `b` are those of `S₀` and those of `T`
  have h : {c ∈ T.toBoxSet.boxes | BoxSet.SameLine b c} = {c ∈ S₀.boxes | BoxSet.SameLine b c} ∪ F := by
    ext c
    simp only [F, Finset.coe_filter, Set.mem_union, Set.mem_ofPred_eq, mem_toBoxSet, ← boxWeight_eq_iff_sameLine hε,
      eq_comm (a := boxWeight ε₁ ε₂ b), or_and_right]
  have hd : Disjoint {c ∈ S₀.boxes | BoxSet.SameLine b c} (F : Set Box) :=
    Set.disjoint_left.mpr fun c hc hc' => T.notMem c (Finset.mem_filter.mp hc').1 hc.1
  rw [hF, BoxSet.depth, BoxSet.depth, h, Set.ncard_union_eq hd (S₀.finite_and_mem_iff b).1 F.finite_toSet,
    Set.ncard_coe_finset]
  push_cast
  ring

/-- `T` is contained in `T'` if and only if every weight occurs in `T'` at least as often as in `T`. -/
theorem weights_le_iff : T.weights ε₁ ε₂ ≤ T'.weights ε₁ ε₂ ↔ T ≤ T' := by
  classical
  refine ⟨fun h => le_iff_toBoxSet.mpr fun b hb => ?_, fun h => Multiset.map_le_map (Finset.val_le_iff.mpr h)⟩
  have h1 := count_weights hε T b
  have h2 := count_weights hε T' b
  have h3 := Multiset.count_le_of_le (boxWeight ε₁ ε₂ b) h
  rw [← BoxSet.depth_pos_iff] at hb ⊢
  omega

/-- A finite extension of `S₀` is determined by the multiset of the weights of its boxes. -/
theorem weights_injective : Function.Injective (weights (S₀ := S₀) ε₁ ε₂) := fun _ _ h =>
  le_antisymm ((weights_le_iff hε).mp h.le) ((weights_le_iff hε).mp h.ge)

/-- If the weights of `T'` are those of `T` and one more, `s`, then `T'` is `T` with a box of the weight `s` added. -/
theorem exists_of_weights_eq_cons {s : R} (h : T'.weights ε₁ ε₂ = s ::ₘ T.weights ε₁ ε₂) :
    ∃ (b : Box) (hb : T.toBoxSet.IsAddable b), boxWeight ε₁ ε₂ b = s ∧ T' = T.insertBox b hb := by
  have hle : T.added ⊆ T'.added := (weights_le_iff hε).mp (h ▸ Multiset.le_cons_self _ s)
  obtain ⟨b, hb, e⟩ := Finset.exists_eq_insert_iff.mpr
    ⟨hle, by simpa [card_weights, size] using (congrArg Multiset.card h).symm⟩
  have hb' : b ∈ T'.added := e ▸ Finset.mem_insert_self b _
  have hadd : T.toBoxSet.IsAddable b := by
    refine ⟨fun h' => h'.elim (T'.notMem b hb') hb, fun c hc => ?_⟩
    refine (T'.isLowerSet hc.le (.inr hb')).imp_right fun h' => ?_
    rw [Finset.mem_coe, ← e] at h'
    exact Finset.mem_of_mem_insert_of_ne h' hc.ne
  obtain rfl : T' = T.insertBox b hadd := SkewPartition.ext e.symm
  rw [weights_insertBox] at h
  exact ⟨b, hadd, (Multiset.cons_inj_left _).mp h, rfl⟩

end Weights

end SkewPartition

end W1Infinity
