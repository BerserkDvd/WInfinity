module

public import Mathlib.Data.Set.Card
public import W1Infinity.Boxes.PlanePartition

import Mathlib.Algebra.Order.Sub.Prod
import Mathlib.Order.Interval.Set.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Infinite sets of boxes

A plane partition with asymptotic Young diagrams is an infinite set of boxes that contains with a box all smaller ones.
`BoxSet` is the type of the sets of boxes with this property that contain only finitely many boxes of every line in the
direction `(1,1,1)`. The finite ones are the plane partitions.

* `BoxSet.depth`: the depth of a box `b` is the number of the boxes of `S` on the line of `b`, minus the smallest
  coordinate of `b`. The boxes of `S` are the first ones on the line. So a box `b + k·(1,1,1)` belongs to `S` if and
  only if `k < depth(b)` (`BoxSet.mem_iff_lt_depth`). If `b` becomes larger or `S` becomes smaller, the depth does not
  increase (`BoxSet.depth_le_depth`).
* `BoxSet.IsAddable`, `BoxSet.IsRemovable`: a box can be added to `S` if it does not belong to `S` and all smaller boxes
  do. A box of `S` can be removed if no larger one belongs to `S`. These conditions are inequalities for the depths of
  neighbouring boxes (`BoxSet.isAddable_iff`, `BoxSet.isRemovable_iff`).
* `BoxSet.eq_of_isAddable_or_isRemovable`: a line contains at most one box that can be added or removed. So these boxes
  have different weights if `ε₁`, `ε₂` are linearly independent over `ℚ` (`BoxSet.eq_of_boxWeight_eq`).
* `BoxSet.pole`: the number `1 + ∑ᵢ depth(b + eⱼ + eₖ) - ∑ᵢ depth(b + eᵢ)`, `{i, j, k} = {1, 2, 3}`. It depends only on
  the line of `b` (`BoxSet.pole_eq`). For a plane partition `S` and linearly independent `ε₁`, `ε₂` it is the order of
  the pole of the function `u⁻¹ ∏_{c ∈ S} φ(u - h_c)` at the weight `h_b` of `b`; compare the shell formula of Feigin,
  Jimbo, Miwa and Mukhin, arXiv:1110.5310, §3.3. `W1Infinity.Boxes.Model.SkewModel` has such a function for infinite
  `S`.
* `BoxSet.pole_le_one`, `BoxSet.pole_eq_one_iff`: this number is at most one, and it is one if and only if the line
  contains a box that can be added or removed.

*Proof of the last statement.* The six numbers `depth(b + eⱼ + eₖ)`, `depth(b + eᵢ)` lie between `depth(b) - 1` and
`depth(b)`, and `depth(b + eⱼ + eₖ) ≤ depth(b + eⱼ)`. Hence `pole(b) ≤ 1`, with equality if and only if the six
numbers are equal. If they are equal to `depth(b)`, then the first box of the line outside of `S` can be added. If
they are equal to `depth(b) - 1`, then the last box of the line in `S` can be removed.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

/-! ### Coordinates -/

namespace Box

variable (b : Box)

/-- The smallest coordinate of a box. -/
def minCoord : ℕ := min (b 0) (min (b 1) (b 2))

/-- The smallest coordinate is at most every coordinate. -/
theorem minCoord_le (i : Fin 3) : b.minCoord ≤ b i := by
  fin_cases i <;> simp [minCoord]

/-- One of the coordinates is the smallest one. -/
theorem exists_eq_minCoord : ∃ i, b i = b.minCoord := by
  simp only [minCoord, Fin.exists_fin_succ]
  simp
  omega

variable {b} in
/-- If the numbers `bᵢ + k` are not negative, then they are the coordinates of a box, the box `b + k·(1,1,1)`. -/
theorem exists_eq_add {k : ℤ} (h : ∀ i, 0 ≤ b i + k) : ∃ c : Box, ∀ i, (c i : ℤ) = b i + k :=
  ⟨fun i => (b i + k).toNat, fun i => Int.toNat_of_nonneg (h i)⟩

end Box

/-- A set of boxes that contains with a box all smaller ones, and that contains only finitely many boxes of every line
in the direction `(1,1,1)`. -/
@[ext] structure BoxSet where
  /-- The set of the boxes. -/
  boxes : Set Box
  /-- With a box all smaller boxes belong to the set. -/
  isLowerSet : IsLowerSet boxes
  /-- On every line in the direction `(1,1,1)` there is a box that does not belong to the set. -/
  exists_notMem : ∀ b : Box, ∃ k : ℕ, (fun i => b i + k) ∉ boxes

namespace BoxSet

variable (S : BoxSet) {b b' : Box}

/-- The sets are ordered by inclusion. -/
instance : PartialOrder BoxSet := PartialOrder.lift boxes fun _ _ => BoxSet.ext

/-- The empty set of boxes. -/
instance : EmptyCollection BoxSet := ⟨⟨∅, isLowerSet_empty, fun _ => ⟨0, Set.notMem_empty _⟩⟩⟩

/-- The empty set contains no boxes. -/
theorem boxes_empty : (∅ : BoxSet).boxes = ∅ := rfl

/-! ### Lines -/

/-- The boxes `b` and `b'` lie on a line in the direction `(1,1,1)`. -/
def SameLine (b b' : Box) : Prop := (b 0 : ℤ) - b' 0 = b 1 - b' 1 ∧ (b 1 : ℤ) - b' 1 = b 2 - b' 2

/-- It is decidable whether two boxes lie on the same line. -/
instance (b b' : Box) : Decidable (SameLine b b') := inferInstanceAs (Decidable (_ ∧ _))

/-- The boxes `b` and `b'` lie on the same line if and only if `b' = b + k·(1,1,1)` for an integer `k`. -/
theorem sameLine_iff : SameLine b b' ↔ ∃ k : ℤ, ∀ i, (b' i : ℤ) = b i + k := by
  refine ⟨fun ⟨h1, h2⟩ => ⟨b' 0 - b 0, fun i => ?_⟩, fun ⟨k, hk⟩ => ?_⟩
  · fin_cases i <;> simp <;> omega
  · have := hk 0; have := hk 1; have := hk 2
    exact ⟨by omega, by omega⟩

/-! ### The depth -/

/-- The depth of a box `b`: the number of the boxes of `S` on the line of `b` in the direction `(1,1,1)`, minus the
smallest coordinate of `b`. -/
def depth (b : Box) : ℤ := ({c ∈ S.boxes | SameLine b c}.ncard : ℤ) - b.minCoord

/-- On the line of `b` there are finitely many boxes of `S`, and they are the first ones on the line: if there are `N`
of them, then `b + k·(1,1,1)` belongs to `S` if and only if `min(b₁, b₂, b₃) + k < N`. -/
theorem finite_and_mem_iff (b : Box) : {c ∈ S.boxes | SameLine b c}.Finite ∧ ∀ {k : ℤ} {b' : Box},
    (∀ i, (b' i : ℤ) = b i + k) → (b' ∈ S.boxes ↔ b.minCoord + k < {c ∈ S.boxes | SameLine b c}.ncard) := by
  have hm := b.minCoord_le
  obtain ⟨i, hi⟩ := b.exists_eq_minCoord
  -- the boxes of the line are `g 0, g 1, …`
  let g : ℕ → Box := fun n j => b j - b.minCoord + n
  have hinj : Function.Injective g := fun n n' e => by simpa [g] using congrFun e 0
  have hg : ∀ {k : ℤ} {c : Box}, (∀ j, (c j : ℤ) = b j + k) → g (b.minCoord + k).toNat = c := fun h =>
    funext fun j => by have := h i; have := h j; have := hm j; simp only [g]; omega
  -- the boxes `g n` that belong to `S` are those with `n < N`
  obtain ⟨N, hN⟩ : ∃ N, g ⁻¹' S.boxes = Set.Iio N :=
    (S.isLowerSet.preimage (f := g) fun _ _ h _ => Nat.add_le_add_left h _).eq_univ_or_Iio.resolve_left fun h => by
      obtain ⟨n, hn⟩ := S.exists_notMem (g 0)
      exact hn (h.ge (Set.mem_univ n))
  have e : {c ∈ S.boxes | SameLine b c} = g '' Set.Iio N := by
    rw [← hN, Set.image_preimage_eq_inter_range]
    refine Set.ext fun c => and_congr_right fun _ => ⟨fun h => ?_, ?_⟩
    · obtain ⟨k, hk⟩ := sameLine_iff.mp h
      exact ⟨_, hg hk⟩
    · rintro ⟨n, rfl⟩
      exact sameLine_iff.mpr ⟨n - b.minCoord, fun j => by have := hm j; simp only [g]; omega⟩
  rw [e, Set.ncard_image_of_injective _ hinj, Set.ncard_Iio_nat]
  refine ⟨(Set.finite_Iio N).image g, fun {k b'} h => ?_⟩
  have := h i
  rw [← hg h, show g _ ∈ S.boxes ↔ _ < N from Set.ext_iff.mp hN _]
  omega

/-- **The box `b + k·(1,1,1)` belongs to `S` if and only if `k` is smaller than the depth of `b`.** -/
theorem mem_iff_lt_depth {k : ℤ} (h : ∀ i, (b' i : ℤ) = b i + k) : b' ∈ S.boxes ↔ k < S.depth b := by
  rw [(S.finite_and_mem_iff b).2 h, depth, lt_sub_iff_add_lt']

/-- A box belongs to `S` if and only if its depth is positive. -/
theorem depth_pos_iff : 0 < S.depth b ↔ b ∈ S.boxes := (S.mem_iff_lt_depth (b := b) (k := 0) (by simp)).symm

/-- The depth of `b` is at least `-bᵢ` for every `i`. -/
theorem neg_le_depth (b : Box) (i : Fin 3) : -(b i : ℤ) ≤ S.depth b := by
  have := b.minCoord_le i
  rw [depth]
  omega

/-- The depth of `b + k·(1,1,1)` is the depth of `b` minus `k`. -/
theorem depth_eq_sub {k : ℤ} (h : ∀ i, (b' i : ℤ) = b i + k) : S.depth b' = S.depth b - k := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  have e : ∀ c, SameLine b' c ↔ SameLine b c := fun c => by simp only [SameLine]; omega
  simp only [depth, e, Box.minCoord]
  omega

/-- If `b' = b + k·(1,1,1)`, then the depth of `b' + c` is the depth of `b + c` minus `k`. -/
theorem depth_add_eq_sub {k : ℤ} (h : ∀ i, (b' i : ℤ) = b i + k) (c : Box) :
    S.depth (b' + c) = S.depth (b + c) - k :=
  S.depth_eq_sub fun i => by rw [Pi.add_apply, Pi.add_apply, Nat.cast_add, Nat.cast_add, h i, add_right_comm]

/-- The depth of `b + (1,1,1)` is the depth of `b` minus one. -/
theorem depth_add_one (b : Box) : S.depth (b + 1) = S.depth b - 1 := S.depth_eq_sub fun i => by simp

/-- On the line of `b` there is a box of depth zero: the first box that does not belong to `S`. -/
theorem exists_depth_eq_zero (b : Box) : ∃ b', S.depth b' = 0 ∧ ∀ i, (b' i : ℤ) = b i + S.depth b := by
  obtain ⟨b', h⟩ := Box.exists_eq_add fun i => neg_le_iff_add_nonneg'.mp (S.neg_le_depth b i)
  exact ⟨b', by rw [S.depth_eq_sub h, sub_self], h⟩

variable {S} in
/-- If `S` is contained in `S'` and `b' ≤ b`, then the depth of `b` with respect to `S` is at most the depth of `b'`
with respect to `S'`. -/
theorem depth_le_depth {S' : BoxSet} (h : S ≤ S') (hb : b' ≤ b) : S.depth b ≤ S'.depth b' := by
  -- let `c'` be the first box of the line of `b'` outside of `S'`; then `c' + (b - b')` does not belong to `S`
  replace hb : ∀ i, b' i ≤ b i := hb
  obtain ⟨c', h0, hc'⟩ := S'.exists_depth_eq_zero b'
  have hc : ∀ i, ((b i - b' i + c' i : ℕ) : ℤ) = b i + S'.depth b' := fun i => by
    have := hb i; have := hc' i; omega
  by_contra! hlt
  have h1 := S.isLowerSet (fun i => Nat.le_add_left _ _) ((S.mem_iff_lt_depth hc).mpr hlt)
  exact (S'.depth_pos_iff.mpr (h h1)).ne' h0

/-- If `b ≤ b'`, then the depth of `b'` is at most the depth of `b`. -/
theorem depth_antitone : Antitone S.depth := fun _ _ => depth_le_depth le_rfl

/-- If `S` is contained in `S'`, then the depth with respect to `S` is at most the one with respect to `S'`. -/
theorem depth_mono {S S' : BoxSet} (h : S ≤ S') (b : Box) : S.depth b ≤ S'.depth b := depth_le_depth h le_rfl

/-- `depth(b) - 1 ≤ depth(b + eⱼ + eₖ) ≤ depth(b + eⱼ) ≤ depth(b)` for `{i, j, k} = {1, 2, 3}`. -/
theorem depth_bounds (b : Box) {i j : Fin 3} (h : i ≠ j) :
    S.depth b - 1 ≤ S.depth (b + (1 - Pi.single i 1)) ∧
      S.depth (b + (1 - Pi.single i 1)) ≤ S.depth (b + Pi.single j 1) ∧ S.depth (b + Pi.single j 1) ≤ S.depth b := by
  rw [← S.depth_add_one]
  refine ⟨S.depth_antitone (add_le_add_right tsub_le_self b), S.depth_antitone (add_le_add_right (fun l => ?_) b),
    S.depth_antitone (le_add_of_nonneg_right zero_le)⟩
  obtain rfl | hl := eq_or_ne l j
  · simp [h.symm]
  · simp [hl]

/-! ### Boxes that can be added or removed -/

/-- The box `b` can be added to `S`: it does not belong to `S`, and all smaller boxes do. -/
def IsAddable (b : Box) : Prop := b ∉ S.boxes ∧ ∀ c < b, c ∈ S.boxes

/-- The box `b` can be removed from `S`: it belongs to `S`, and no larger box does. -/
def IsRemovable (b : Box) : Prop := b ∈ S.boxes ∧ ∀ c, b < c → c ∉ S.boxes

variable {S} in
/-- **Different boxes that can be added or removed lie on different lines** in the direction `(1,1,1)`. -/
theorem eq_of_isAddable_or_isRemovable (h : S.IsAddable b ∨ S.IsRemovable b) (h' : S.IsAddable b' ∨ S.IsRemovable b')
    (hl : SameLine b b') : b = b' := by
  -- if `b' = b + k·(1,1,1)`, `k ≥ 1`, then `b < b + e₁ < b'`. So `b + e₁` belongs to `S` because of `b'`, and it does
  -- not belong to `S` because of `b`
  have key : ∀ {b b' : Box}, S.IsAddable b ∨ S.IsRemovable b → S.IsAddable b' ∨ S.IsRemovable b' →
      ¬∀ i, b i < b' i := fun {b b'} h h' hlt => by
    have h1 : b < b + Pi.single 0 1 := Box.lt_iff.mpr ⟨0, le_rfl⟩
    have h2 : b + Pi.single 0 1 < b' := Box.lt_iff.mpr ⟨1, fun i => by
      have := hlt i
      fin_cases i <;> simp at this ⊢ <;> omega⟩
    have h3 : b + Pi.single 0 1 ∈ S.boxes := h'.elim (fun h' => h'.2 _ h2) fun h' => S.isLowerSet h2.le h'.1
    exact h.elim (fun h => h.1 (S.isLowerSet h1.le h3)) fun h => h.2 _ h1 h3
  obtain ⟨k, hk⟩ := sameLine_iff.mp hl
  obtain h0 | rfl | h0 := lt_trichotomy k 0
  · exact absurd (fun i => by have := hk i; omega) (key h' h)
  · exact funext fun i => by have := hk i; omega
  · exact absurd (fun i => by have := hk i; omega) (key h h')

/-- A box `b` can be added to `S` if and only if its depth is not positive and the depths of the boxes `b + eⱼ + eₖ`
are not negative. If `b - eᵢ` is a box, then it is the box before `b + eⱼ + eₖ` on the line, and the last condition says
that it belongs to `S`. -/
theorem isAddable_iff : S.IsAddable b ↔ S.depth b ≤ 0 ∧ ∀ i, 0 ≤ S.depth (b + (1 - Pi.single i 1)) := by
  refine and_congr (S.depth_pos_iff.not.symm.trans not_lt) ⟨fun h i => ?_, fun h c hc => ?_⟩
  · -- otherwise the first box `c` of the line of `b + eⱼ + eₖ` outside of `S` is smaller than `b`
    by_contra! h1
    obtain ⟨c, h0, hc⟩ := S.exists_depth_eq_zero (b + (1 - Pi.single i 1))
    refine (S.depth_pos_iff.mpr (h c (Box.lt_iff.mpr ⟨i, Pi.le_def.mpr fun j => ?_⟩))).ne' h0
    have h2 := hc j
    have h3 := congrFun (Box.single_add_compl i) j
    rw [Pi.add_apply] at h2 h3 ⊢
    rw [Pi.one_apply] at h3
    omega
  · obtain ⟨i, hi⟩ := Box.lt_iff.mp hc
    have h1 := (h i).trans (S.depth_antitone (add_le_add_left hi (1 - Pi.single i 1)))
    rw [add_assoc, Box.single_add_compl, S.depth_add_one] at h1
    exact S.depth_pos_iff.mp (by omega)

/-- A box `b` can be removed from `S` if and only if its depth is positive and the depths of the boxes `b + eᵢ` are
not. -/
theorem isRemovable_iff : S.IsRemovable b ↔ 0 < S.depth b ∧ ∀ i, S.depth (b + Pi.single i 1) ≤ 0 := by
  refine and_congr S.depth_pos_iff.symm ⟨fun h i => ?_, fun h c hc hc' => ?_⟩
  · exact not_lt.mp fun h1 => h _ (Box.lt_iff.mpr ⟨i, le_rfl⟩) (S.depth_pos_iff.mp h1)
  · obtain ⟨i, hi⟩ := Box.lt_iff.mp hc
    exact (S.depth_pos_iff.mpr hc').not_ge ((S.depth_antitone hi).trans (h i))

/-! ### Poles -/

/-- The number `1 + ∑ᵢ depth(b + eⱼ + eₖ) - ∑ᵢ depth(b + eᵢ)`, `{i, j, k} = {1, 2, 3}`. It is the order of the pole of
the function `ψ(u)/(u + σ₃ψ)` that belongs to `S` at the weight `h_b` of `b` (`BoxSet.HasDivisor`). -/
def pole (b : Box) : ℤ := 1 + ∑ i, S.depth (b + (1 - Pi.single i 1)) - ∑ i, S.depth (b + Pi.single i 1)

/-- The order of the pole depends only on the line of `b`. -/
theorem pole_eq (h : SameLine b b') : S.pole b = S.pole b' := by
  obtain ⟨k, hk⟩ := sameLine_iff.mp h
  simp only [pole, S.depth_add_eq_sub hk, Finset.sum_sub_distrib]
  ring

/-- All poles are simple. -/
theorem pole_le_one (b : Box) : S.pole b ≤ 1 := by
  have h := fun i j => S.depth_bounds b (i := i) (j := j)
  simp [pole, Fin.sum_univ_three, Fin.forall_fin_succ] at h ⊢
  omega

/-- **The poles are the lines that contain a box that can be added or removed.** -/
theorem pole_eq_one_iff : S.pole b = 1 ↔ ∃ c, (S.IsAddable c ∨ S.IsRemovable c) ∧ SameLine b c := by
  have key : ∀ b, S.pole b = 1 ↔ (∀ i, S.depth b ≤ S.depth (b + (1 - Pi.single i 1))) ∨
      ∀ i, S.depth (b + Pi.single i 1) < S.depth b := fun b => by
    have h := fun i j => S.depth_bounds b (i := i) (j := j)
    simp [pole, Fin.sum_univ_three, Fin.forall_fin_succ] at h ⊢
    omega
  constructor
  · intro h
    obtain h | h := (key b).mp h
    · -- the first box of the line outside of `S` can be added
      obtain ⟨c, h0, hc⟩ := S.exists_depth_eq_zero b
      refine ⟨c, .inl (S.isAddable_iff.mpr ⟨h0.le, fun i => ?_⟩), sameLine_iff.mpr ⟨_, hc⟩⟩
      rw [S.depth_add_eq_sub hc]
      exact sub_nonneg.mpr (h i)
    · -- the box before it exists, because the depth of `b + eⱼ`, `j ≠ i`, is at least `-bᵢ`, and it can be removed
      obtain ⟨c, hc⟩ := Box.exists_eq_add (b := b) (k := S.depth b - 1) fun i => by
        obtain ⟨j, hj⟩ := exists_ne i
        have h1 := (S.neg_le_depth (b + Pi.single j 1) i).trans_lt (h j)
        simp [hj.symm] at h1
        omega
      refine ⟨c, .inr (S.isRemovable_iff.mpr ⟨?_, fun i => ?_⟩), sameLine_iff.mpr ⟨_, hc⟩⟩
      · rw [S.depth_eq_sub hc]
        omega
      · rw [S.depth_add_eq_sub hc]
        have := h i
        omega
  · rintro ⟨c, hc, hl⟩
    rw [S.pole_eq hl, key, S.isAddable_iff, S.isRemovable_iff] at *
    exact hc.imp (fun h i => h.1.trans (h.2 i)) fun h i => (h.2 i).trans_lt h.1

/-- The depth of `b` with respect to the empty set is `-min(b₁, b₂, b₃)`. -/
theorem depth_empty (b : Box) : (∅ : BoxSet).depth b = -b.minCoord := by simp [depth, boxes_empty]

/-- The line of the box `0` is the only pole of the empty set, and there are no zeros. -/
theorem pole_empty (b : Box) : (∅ : BoxSet).pole b = if SameLine b 0 then 1 else 0 := by
  simp only [pole, depth_empty, Fin.sum_univ_three, Box.minCoord, SameLine]
  simp
  split_ifs <;> omega

end BoxSet

/-! ### Weights -/

section Weights

open BoxSet

variable {S : BoxSet} {b b' : Box} {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₂ : R}
  (hε : LinearIndependent ℚ ![ε₁, ε₂])

include hε

/-- Two boxes have the same weight if and only if they lie on the same line. -/
theorem boxWeight_eq_iff_sameLine : boxWeight ε₁ ε₂ b' = boxWeight ε₁ ε₂ b ↔ SameLine b b' :=
  (boxWeight_eq_iff hε).trans sameLine_iff.symm

/-- The weights of the boxes that can be added or removed are different. -/
theorem BoxSet.eq_of_boxWeight_eq (h : S.IsAddable b ∨ S.IsRemovable b) (h' : S.IsAddable b' ∨ S.IsRemovable b')
    (e : boxWeight ε₁ ε₂ b = boxWeight ε₁ ε₂ b') : b = b' :=
  (eq_of_isAddable_or_isRemovable h' h ((boxWeight_eq_iff_sameLine hε).mp e)).symm

/-- A box that can be added and a box that can be removed have different weights. -/
theorem BoxSet.boxWeight_ne (h : S.IsAddable b) (h' : S.IsRemovable b') :
    boxWeight ε₁ ε₂ b ≠ boxWeight ε₁ ε₂ b' := fun e =>
  h.1 (eq_of_boxWeight_eq hε (.inl h) (.inr h') e ▸ h'.1)

/-- The weights of two boxes that can be removed do not differ by `ε₁`, `ε₂` or `ε₃`. -/
theorem BoxSet.IsRemovable.boxWeight_sub_ne (h : S.IsRemovable b) (h' : S.IsRemovable b') :
    boxWeight ε₁ ε₂ b - boxWeight ε₁ ε₂ b' ≠ ε₁ ∧ boxWeight ε₁ ε₂ b - boxWeight ε₁ ε₂ b' ≠ ε₂ ∧
      boxWeight ε₁ ε₂ b - boxWeight ε₁ ε₂ b' ≠ eps₃ ε₁ ε₂ := by
  have key : ∀ i, boxWeight ε₁ ε₂ b - boxWeight ε₁ ε₂ b' ≠ ![ε₁, ε₂, eps₃ ε₁ ε₂] i := by
    intro i e
    -- `b` lies on the line of `b' + eᵢ`, so `b' < b` or `b < b'`
    rw [sub_eq_iff_eq_add', ← boxWeight_add_single] at e
    obtain ⟨k, hk⟩ := (boxWeight_eq_iff hε).mp e
    obtain h0 | h0 := le_or_gt 0 k
    · exact h'.2 b (Box.lt_iff.mpr ⟨i, Pi.le_def.mpr fun j => by have := hk j; omega⟩) h.1
    · refine h.2 b' (Box.lt_iff.mpr ⟨i + 1, fun j => ?_⟩) h'.1
      have := hk j
      fin_cases i <;> fin_cases j <;> simp at this ⊢ <;> omega
  exact ⟨key 0, key 1, key 2⟩

end Weights

end W1Infinity
