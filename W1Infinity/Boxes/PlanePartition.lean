module

public import W1Infinity.Parameters
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Order.Pi
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Data.Pi.Interval
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.UpperLower.Basic

import Mathlib.Algebra.Order.Sub.Prod
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Plane partitions and the weights of their boxes

A box is a triple `b = (b₁, b₂, b₃)` of integers `bᵢ ≥ 0`, and a plane partition is a finite set `π` of boxes that
contains with `b` all boxes `b' ≤ b`. A box can be added to `π` if it does not belong to `π` and all smaller boxes do
(`PlanePartition.IsAddable`), and a box of `π` can be removed if no larger box belongs to `π`
(`PlanePartition.IsRemovable`). The results are the plane partitions `π.insertBox b` and `π.eraseBox b`.

Let `ε₃ = -ε₁ - ε₂`. The weight of `b` is `h_b = b₁ε₁ + b₂ε₂ + b₃ε₃` (`boxWeight`). Suppose that `ε₁`, `ε₂` are
linearly independent over `ℚ`.

* `boxWeight_eq_iff`: two boxes have the same weight if and only if they lie on a line in the direction `(1,1,1)`.
* `eq_or_forall_lt_of_boxWeight_eq`: if two different boxes have the same weight, then all three coordinates of one of
  them are smaller than those of the other.

A plane partition is determined by the multiset of the weights of its boxes, and the boxes that can be added or removed
have different weights. These statements are proved in `W1Infinity.Boxes.PlanePartitionModel`. They are special cases of
statements about infinite sets of boxes.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

/-! ### Boxes -/

/-- A box: a triple `b = (b₁, b₂, b₃)` of integers `bᵢ ≥ 0`. In Lean the coordinates are `b 0`, `b 1`, `b 2`, and the
unit vectors `e₁`, `e₂`, `e₃` are `Pi.single 0 1`, `Pi.single 1 1`, `Pi.single 2 1`. -/
abbrev Box : Type := Fin 3 → ℕ

/-- `b < b'` if and only if `b + eᵢ ≤ b'` for one of the unit vectors `eᵢ`. -/
theorem Box.lt_iff {b b' : Box} : b < b' ↔ ∃ i, b + Pi.single i 1 ≤ b' := by
  refine ⟨fun h => ?_, fun ⟨i, h⟩ => (lt_add_of_pos_right b (Pi.single_pos.mpr one_pos)).trans_le h⟩
  obtain ⟨h, i, hi⟩ := Pi.lt_def.mp h
  refine ⟨i, fun j => ?_⟩
  obtain rfl | hj := eq_or_ne j i
  · simpa using Nat.succ_le_of_lt hi
  · simpa [hj] using h j

/-- `(1,1,1) = eᵢ + (eⱼ + eₖ)`, where `eⱼ + eₖ = (1,1,1) - eᵢ`. -/
theorem Box.single_add_compl (i : Fin 3) : (Pi.single i 1 + (1 - Pi.single i 1) : Box) = 1 :=
  add_tsub_cancel_of_le fun j => by by_cases h : j = i <;> simp [h]

/-! ### Plane partitions -/

/-- **Plane partitions**: finite sets of boxes that contain with a box `b` all boxes `b' ≤ b`. -/
@[ext] structure PlanePartition where
  /-- The set of the boxes. -/
  boxes : Finset Box
  /-- If `b` belongs to the set and `b' ≤ b`, then `b'` belongs to the set. -/
  isLowerSet : IsLowerSet (boxes : Set Box)

namespace PlanePartition

variable {π π' : PlanePartition} {b : Box}

/-- Plane partitions are ordered by inclusion. -/
instance : PartialOrder PlanePartition := PartialOrder.lift boxes fun _ _ => PlanePartition.ext

/-- `π ≤ π'` means that every box of `π` belongs to `π'`. -/
theorem le_iff : π ≤ π' ↔ π.boxes ⊆ π'.boxes := Iff.rfl

/-- The empty plane partition. -/
instance : EmptyCollection PlanePartition := ⟨⟨∅, by rw [Finset.coe_empty]; exact isLowerSet_empty⟩⟩

/-- The number of boxes. -/
def size (π : PlanePartition) : ℕ := π.boxes.card

/-- The plane partition of all boxes `b' ≤ b`, the smallest one that contains `b`. -/
def cuboid (b : Box) : PlanePartition := ⟨Finset.Iic b, by rw [Finset.coe_Iic]; exact IsLowerSet.Iic b⟩

/-- The cuboid of all boxes `≤ b` is contained in `π` if and only if `b` belongs to `π`. -/
theorem cuboid_le_iff : cuboid b ≤ π ↔ b ∈ π.boxes :=
  ⟨fun h => h (Finset.mem_Iic.mpr le_rfl), fun hb _ h => π.isLowerSet (Finset.mem_Iic.mp h) hb⟩

/-- The box `b` belongs to the cuboid with the corner `b`. -/
theorem mem_cuboid (b : Box) : b ∈ (cuboid b).boxes := cuboid_le_iff.mp le_rfl

/-- The number of boxes `≤ b` is `(b₁ + 1)(b₂ + 1)(b₃ + 1)`. -/
theorem size_cuboid : (cuboid b).size = (b 0 + 1) * (b 1 + 1) * (b 2 + 1) := by
  simp [size, cuboid, Pi.card_Iic, Fin.prod_univ_three]

/-- There are finitely many plane partitions with `n` boxes, because the coordinates of their boxes are smaller than
`n`. -/
instance finite_size (n : ℕ) : Finite {π : PlanePartition // π.size = n} := by
  refine Finite.of_injective (β := (Finset.Iic fun _ => n : Finset Box).powerset) (fun π => ⟨π.1.boxes, ?_⟩)
    fun π π' h => Subtype.ext (PlanePartition.ext (congrArg Subtype.val h))
  refine Finset.mem_powerset.mpr fun b hb => Finset.mem_Iic.mpr fun i => ?_
  have h : (cuboid b).size ≤ n := (Finset.card_le_card (cuboid_le_iff.mpr hb)).trans_eq π.2
  rw [size_cuboid, ← Fin.prod_univ_three fun i => b i + 1] at h
  exact (Nat.le_succ _).trans ((Finset.single_le_prod (fun _ _ => Nat.succ_pos _) (Finset.mem_univ i)).trans h)

/-! ### Adding and removing boxes -/

/-- The box `b` can be added to `π`: it does not belong to `π`, and all smaller boxes do. -/
def IsAddable (π : PlanePartition) (b : Box) : Prop := b ∉ π.boxes ∧ ∀ b' < b, b' ∈ π.boxes

/-- The box `b` can be removed from `π`: it belongs to `π`, and no larger box does. -/
def IsRemovable (π : PlanePartition) (b : Box) : Prop := b ∈ π.boxes ∧ ∀ b', b < b' → b' ∉ π.boxes

/-- The smallest plane partition that contains `π` and the box `b`. If `b` can be added to `π`, this is `π` with the box
`b` added (`IsAddable.boxes_insertBox`). -/
def insertBox (π : PlanePartition) (b : Box) : PlanePartition :=
  ⟨π.boxes ∪ Finset.Iic b, by
    rw [Finset.coe_union, Finset.coe_Iic]
    exact π.isLowerSet.union (IsLowerSet.Iic b)⟩

open Classical in
/-- The largest plane partition contained in `π` that does not contain the box `b`. If `b` can be removed, this is `π`
with the box `b` removed (`IsRemovable.boxes_eraseBox`). -/
def eraseBox (π : PlanePartition) (b : Box) : PlanePartition :=
  ⟨π.boxes.filter fun b' => ¬b ≤ b', fun x y hyx hx => by
    rw [Finset.mem_coe, Finset.mem_filter] at hx ⊢
    exact ⟨π.isLowerSet hyx hx.1, fun h => hx.2 (h.trans hyx)⟩⟩

/-- The boxes of `π.insertBox b` are `b` and the boxes of `π`, if `b` can be added to `π`. -/
theorem IsAddable.boxes_insertBox (h : π.IsAddable b) : (π.insertBox b).boxes = insert b π.boxes := by
  ext b'
  rw [insertBox, Finset.mem_union, Finset.mem_Iic, Finset.mem_insert, le_iff_eq_or_lt]
  have := h.2 b'
  tauto

/-- The boxes of `π.eraseBox b` are those of `π` except `b`, if `b` can be removed from `π`. -/
theorem IsRemovable.boxes_eraseBox (h : π.IsRemovable b) : (π.eraseBox b).boxes = π.boxes.erase b := by
  ext b'
  rw [eraseBox, Finset.mem_filter, Finset.mem_erase, le_iff_eq_or_lt]
  have := h.2 b'
  tauto

/-- Adding a box increases the number of boxes by one. -/
theorem IsAddable.size_insertBox (h : π.IsAddable b) : (π.insertBox b).size = π.size + 1 := by
  rw [size, h.boxes_insertBox, Finset.card_insert_of_notMem h.1, size]

/-- Removing a box decreases the number of boxes by one. -/
theorem IsRemovable.size_eraseBox (h : π.IsRemovable b) : (π.eraseBox b).size + 1 = π.size := by
  rw [size, h.boxes_eraseBox, Finset.card_erase_add_one h.1, size]

/-- A box that has been removed can be added. -/
theorem IsRemovable.isAddable (h : π.IsRemovable b) : (π.eraseBox b).IsAddable b := by
  rw [IsAddable, h.boxes_eraseBox]
  exact ⟨Finset.notMem_erase b _, fun c hc => Finset.mem_erase_of_ne_of_mem hc.ne (π.isLowerSet hc.le h.1)⟩

/-- Removing a box from `π` and adding it again gives `π`. -/
theorem IsRemovable.insertBox_eraseBox (h : π.IsRemovable b) : (π.eraseBox b).insertBox b = π :=
  PlanePartition.ext (by rw [h.isAddable.boxes_insertBox, h.boxes_eraseBox, Finset.insert_erase h.1])

/-- For every box `b` of `π` there is a box `b' ≥ b` that can be removed: a maximal one. -/
theorem exists_isRemovable_ge (hb : b ∈ π.boxes) : ∃ b', b ≤ b' ∧ π.IsRemovable b' := by
  obtain ⟨b', hle, h⟩ := π.boxes.exists_le_maximal hb
  exact ⟨b', hle, h.1, fun _ hc hc' => h.not_prop_of_gt hc hc'⟩

/-- A box can be removed from every nonempty plane partition. -/
theorem exists_isRemovable (h : π ≠ ∅) : ∃ b, π.IsRemovable b := by
  obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr fun e => h (PlanePartition.ext e)
  exact (exists_isRemovable_ge hb).imp fun _ => And.right

open Classical in
/-- The finite set of the boxes that can be added to `π` (`mem_addable`): such a box is `0` or `c + eᵢ` with a box `c`
of `π`. -/
def addable (π : PlanePartition) : Finset Box :=
  (insert 0 (π.boxes.biUnion fun b => Finset.univ.image fun i => b + Pi.single i 1)).filter π.IsAddable

open Classical in
/-- The finite set of the boxes that can be removed from `π` (`mem_removable`). -/
def removable (π : PlanePartition) : Finset Box := π.boxes.filter π.IsRemovable

/-- The elements of `π.addable` are the boxes that can be added to `π`. -/
theorem mem_addable : b ∈ π.addable ↔ π.IsAddable b := by
  classical
  rw [addable, Finset.mem_filter, and_iff_right_iff_imp]
  intro h
  obtain rfl | hb := eq_or_ne b 0
  · exact Finset.mem_insert_self _ _
  · obtain ⟨i, hi⟩ := Box.lt_iff.mp (pos_iff_ne_zero.mpr hb)
    obtain ⟨c, rfl⟩ := exists_add_of_le hi
    rw [zero_add, add_comm] at h ⊢
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨c, h.2 c (Box.lt_iff.mpr ⟨i, le_rfl⟩),
      Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)

/-- The elements of `π.removable` are the boxes that can be removed from `π`. -/
theorem mem_removable : b ∈ π.removable ↔ π.IsRemovable b := by
  classical
  rw [removable, Finset.mem_filter, and_iff_right_iff_imp]
  exact And.left

/-- Adding different boxes to `π` gives different plane partitions. -/
theorem insertBox_injOn (π : PlanePartition) : Set.InjOn π.insertBox π.addable := fun b hb b' hb' h => by
  have h' := congrArg boxes h
  rw [(mem_addable.mp hb).boxes_insertBox, (mem_addable.mp hb').boxes_insertBox] at h'
  exact (Finset.insert_inj (mem_addable.mp hb).1).mp h'

/-- Removing different boxes from `π` gives different plane partitions. -/
theorem eraseBox_injOn (π : PlanePartition) : Set.InjOn π.eraseBox π.removable := fun b hb b' hb' h => by
  have h' := congrArg boxes h
  rw [(mem_removable.mp hb).boxes_eraseBox, (mem_removable.mp hb').boxes_eraseBox] at h'
  exact (Finset.erase_inj _ (mem_removable.mp hb).1).mp h'

end PlanePartition

/-! ### The weights of the boxes -/

section Weight

variable {R : Type*} [CommRing R]

/-- The weight `h_b = b₁ε₁ + b₂ε₂ + b₃ε₃` of a box. The boxes `b` and `b + (1,1,1)` have the same weight, because
`ε₁ + ε₂ + ε₃ = 0`. -/
def boxWeight (ε₁ ε₂ : R) (b : Box) : R := b 0 * ε₁ + b 1 * ε₂ + b 2 * eps₃ ε₁ ε₂

/-- The box `0` has the weight `0`. -/
theorem boxWeight_zero (ε₁ ε₂ : R) : boxWeight ε₁ ε₂ 0 = 0 := by simp [boxWeight]

/-- The weight is additive: `h_{b+b'} = h_b + h_{b'}`. -/
theorem boxWeight_add (ε₁ ε₂ : R) (b b' : Box) :
    boxWeight ε₁ ε₂ (b + b') = boxWeight ε₁ ε₂ b + boxWeight ε₁ ε₂ b' := by
  simp only [boxWeight, Pi.add_apply, Nat.cast_add]
  ring

/-- The unit vector `eᵢ` has the weight `εᵢ`. -/
theorem boxWeight_single (ε₁ ε₂ : R) (i : Fin 3) :
    boxWeight ε₁ ε₂ (Pi.single i 1) = ![ε₁, ε₂, eps₃ ε₁ ε₂] i := by
  fin_cases i <;> simp [boxWeight]

/-- `h_{b + eᵢ} = h_b + εᵢ`. -/
theorem boxWeight_add_single (ε₁ ε₂ : R) (b : Box) (i : Fin 3) :
    boxWeight ε₁ ε₂ (b + Pi.single i 1) = boxWeight ε₁ ε₂ b + ![ε₁, ε₂, eps₃ ε₁ ε₂] i := by
  rw [boxWeight_add, boxWeight_single]

/-- `h_{b + eⱼ + eₖ} = h_b - εᵢ`. -/
theorem boxWeight_add_compl (ε₁ ε₂ : R) (b : Box) (i : Fin 3) :
    boxWeight ε₁ ε₂ (b + (1 - Pi.single i 1)) = boxWeight ε₁ ε₂ b - ![ε₁, ε₂, eps₃ ε₁ ε₂] i := by
  fin_cases i <;> simp [boxWeight, eps₃] <;> ring

/-- The multiset of the weights of the boxes of `π`. -/
def PlanePartition.weights (ε₁ ε₂ : R) (π : PlanePartition) : Multiset R := π.boxes.val.map (boxWeight ε₁ ε₂)

/-- The multiset of the weights of the boxes of `π` has `|π|` elements. -/
theorem PlanePartition.card_weights (ε₁ ε₂ : R) (π : PlanePartition) : Multiset.card (π.weights ε₁ ε₂) = π.size :=
  Multiset.card_map _ _

/-- The multiset of the weights of the empty plane partition is empty. -/
theorem PlanePartition.weights_empty (ε₁ ε₂ : R) : (∅ : PlanePartition).weights ε₁ ε₂ = 0 := rfl

/-- Adding the box `b` to `π` adds `h_b` to the multiset of the weights. -/
theorem PlanePartition.IsAddable.weights_insertBox {ε₁ ε₂ : R} {π : PlanePartition} {b : Box} (h : π.IsAddable b) :
    (π.insertBox b).weights ε₁ ε₂ = boxWeight ε₁ ε₂ b ::ₘ π.weights ε₁ ε₂ := by
  rw [weights, h.boxes_insertBox, Finset.insert_val_of_notMem h.1, Multiset.map_cons, weights]

/-- Removing the box `b` from `π` removes `h_b` from the multiset of the weights. -/
theorem PlanePartition.IsRemovable.cons_weights_eraseBox {ε₁ ε₂ : R} {π : PlanePartition} {b : Box}
    (h : π.IsRemovable b) : boxWeight ε₁ ε₂ b ::ₘ (π.eraseBox b).weights ε₁ ε₂ = π.weights ε₁ ε₂ := by
  rw [← h.isAddable.weights_insertBox, h.insertBox_eraseBox]

end Weight

/-! ### Linearly independent parameters -/

section Generic

variable {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₂ : R} (hε : LinearIndependent ℚ ![ε₁, ε₂])

include hε

/-- There are no integer relations between `ε₁` and `ε₂`: if `mε₁ + nε₂ = 0`, then `m = n = 0`. -/
theorem int_relation {m n : ℤ} (h : (m : R) * ε₁ + n * ε₂ = 0) : m = 0 ∧ n = 0 := by
  have := LinearIndependent.pair_iff.mp hε m n (by simpa [Algebra.smul_def] using h)
  exact_mod_cast this

/-- If `ε₁` and `ε₂` are linearly independent over `ℚ` and `R` has no zero divisors, then `σ₃ = ε₁ε₂ε₃ ≠ 0`. -/
theorem sigma₃_ne_zero_of_independent [NoZeroDivisors R] : sigma₃ ε₁ ε₂ ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero (fun h => ?_) fun h => ?_) fun h => ?_
  · simpa using int_relation hε (m := 1) (n := 0) (by simpa using h)
  · simpa using int_relation hε (m := 0) (n := 1) (by simpa using h)
  · simpa using int_relation hε (m := -1) (n := -1) (by push_cast; rw [eps₃] at h; linear_combination h)

variable {b b' : Box}

/-- Two boxes have the same weight if and only if they lie on a line in the direction `(1,1,1)`. -/
theorem boxWeight_eq_iff : boxWeight ε₁ ε₂ b = boxWeight ε₁ ε₂ b' ↔ ∃ k : ℤ, ∀ i, (b i : ℤ) = b' i + k := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := int_relation hε (m := b 0 - b' 0 - (b 2 - b' 2)) (n := b 1 - b' 1 - (b 2 - b' 2)) (by
      push_cast; rw [boxWeight, boxWeight, eps₃] at h; linear_combination h)
    exact ⟨b 2 - b' 2, fun i => by fin_cases i <;> simp <;> omega⟩
  · rintro ⟨k, hk⟩
    have e : ∀ i, (b i : R) = b' i + k := fun i => by exact_mod_cast congrArg (Int.cast : ℤ → R) (hk i)
    rw [boxWeight, boxWeight, e, e, e, eps₃]
    ring

/-- If two different boxes have the same weight, then all coordinates of one of them are smaller than those of the
other. -/
theorem eq_or_forall_lt_of_boxWeight_eq (h : boxWeight ε₁ ε₂ b = boxWeight ε₁ ε₂ b') :
    b = b' ∨ (∀ i, b i < b' i) ∨ ∀ i, b' i < b i := by
  obtain ⟨k, hk⟩ := (boxWeight_eq_iff hε).mp h
  obtain h | rfl | h := lt_trichotomy k 0
  · exact .inr (.inl fun i => by have := hk i; omega)
  · exact .inl (funext fun i => by have := hk i; omega)
  · exact .inr (.inr fun i => by have := hk i; omega)

end Generic

end W1Infinity
