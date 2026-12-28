module

public import W1Infinity.Boxes.VacuumBasis

import Mathlib.Tactic.Ring

/-!
# The ideals of `W_{1+∞}`

Let `K` be a field that contains `ℚ`, and let `ε₁`, `ε₂` be linearly independent over `ℚ`. For every level `ψ` the
vacuum module of `W_{1+∞}` has a basis of states labelled by plane partitions (`boxBasis`). This file determines all
ideals of the algebra in this basis. For a box `b = (b₁, b₂, b₃)`, `bᵢ ≥ 0`, let `h_b = b₁ε₁ + b₂ε₂ + b₃ε₃`, and let
`boxIdeal hε ψ b` be the span of the states whose plane partition contains `b`.

* `isIdeal_iff`: the ideals of `W_{1+∞}` are zero, the whole algebra, and the spaces `boxIdeal hε ψ b` for the boxes
  with `σ₃ψ + h_b = 0`.
* `isSimple_iff_forall_boxWeight`: the algebra is simple if and only if there is no such box.
* `boxIdeal_eq_rad_iff`: for `σ₃ψ + h_b = 0` the ideal `boxIdeal hε ψ b` is the space of all null vectors if and only if
  one of the coordinates of `b` is `0`. If there is a box with `σ₃ψ + h_b = 0`, then there is one with a coordinate `0`,
  because `h_b` does not change if one subtracts `(1,1,1)` from `b`.
* `boxIdeal_inf_wt_eq_bot`, `boxIdeal_inf_wt_eq_span`: the smallest conformal weight in `boxIdeal hε ψ b` is
  `(b₁+1)(b₂+1)(b₃+1)`, and the space of this weight is spanned by the state of the cuboid of all boxes `b' ≤ b`.
* `singular_boxState_cuboid`, `boxIdeal_eq_generated`: for `σ₃ψ + h_b = 0` this state is a singular vector and
  generates the ideal.
* `linearIndependent_map_boxState`, `range_eq_span_boxState`, `finrank_map_of_ker_eq`: let `f` be a linear map with the
  kernel `boxIdeal hε ψ b`, for example the projection to the quotient by this space. The images of the states whose
  plane partition does not contain `b` are a basis of the image of `f`, and the dimension of the image of the space of
  weight `n` is the number of plane partitions with `n` boxes that do not contain `b`.

The proof. A subspace is an ideal if and only if it is stable under the operators `e_j`, `f_j`, `ψ_j` of the affine
Yangian. The `ψ_j` act on the states by scalars, and different states have different eigenvalues, so an ideal is
spanned by the states that it contains. The `e_j` add a box, and all coefficients are different from zero. The `f_j`
remove a box `b`, and the coefficient is zero exactly for `σ₃ψ + h_b = 0`. So the ideals correspond to the sets of plane
partitions that are stable under adding boxes and under removing boxes `b` with `σ₃ψ + h_b ≠ 0` (`Ideals.IsStable`).

Let `S` be such a set, not empty and without the empty plane partition. If one removes boxes of weights `≠ -σ₃ψ` from an
element of `S` as long as possible, one arrives at a plane partition in `S` in which all boxes that can be removed have
the weight `-σ₃ψ`. These boxes have different weights, so there is only one, and the plane partition is a cuboid. The
corners of the cuboids that one finds in this way lie on one line in the direction `(1,1,1)`. The first one, `b`,
belongs to all elements of `S`, and every plane partition that contains `b` arises from the cuboid of `b` by adding
boxes. So `S` consists of the plane partitions that contain `b` (`Ideals.IsStable.exists_box`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Inf

open W1Infinity.VOA VertexSuperAlgebra

attribute [local instance] VertexModule.adjoint

variable {K : Type*} [Field K] [Algebra ℚ K] {ε₁ ε₂ : K} (hε : LinearIndependent ℚ ![ε₁, ε₂]) (ψ : K)

/-- The span of the states whose plane partition contains the box `b`. If `σ₃ψ + h_b = 0`, it is an ideal. -/
def boxIdeal (b : Box) : Submodule K (W1Inf K ε₁ ε₂ ψ) :=
  Submodule.span K (boxState hε ψ '' {π | b ∈ π.boxes})

variable {ψ}

/-! ### Stable sets of plane partitions -/

namespace Ideals

variable {S : Set PlanePartition} {π : PlanePartition} {b : Box}

/-- A set of plane partitions is stable if one can add boxes, and remove boxes `b` with `σ₃ψ + h_b ≠ 0`, without leaving
the set. -/
structure IsStable (ε₁ ε₂ ψ : K) (S : Set PlanePartition) : Prop where
  /-- Boxes can be added. -/
  insertBox : ∀ π ∈ S, ∀ b, π.IsAddable b → π.insertBox b ∈ S
  /-- Boxes with `σ₃ψ + h_b ≠ 0` can be removed. -/
  eraseBox : ∀ π ∈ S, ∀ b, π.IsRemovable b → sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b ≠ 0 → π.eraseBox b ∈ S

omit [Algebra ℚ K] in
/-- A stable set contains with `π` all plane partitions that contain `π`: they arise from `π` by adding boxes. -/
theorem IsStable.isUpperSet (hS : IsStable ε₁ ε₂ ψ S) : IsUpperSet S := fun π π' h hπ => by
  induction hn : π'.size using Nat.strong_induction_on generalizing π' with
  | _ n ih =>
    by_cases h' : π'.boxes ⊆ π.boxes
    · rwa [← le_antisymm h h']
    · -- remove a box that does not belong to `π`
      obtain ⟨b, hb, hb'⟩ := Finset.not_subset.mp h'
      obtain ⟨c, hbc, hc⟩ := PlanePartition.exists_isRemovable_ge hb
      have h1 : π ≤ π'.eraseBox c := by
        rw [PlanePartition.le_iff, hc.boxes_eraseBox]
        exact fun d hd => Finset.mem_erase.mpr ⟨fun hdc => hb' (π.isLowerSet hbc (hdc ▸ hd)), h hd⟩
      have h2 := hS.insertBox _ (ih _ (by rw [← hn, ← hc.size_eraseBox]; omega) _ h1 rfl) c hc.isAddable
      rwa [hc.insertBox_eraseBox] at h2

include hε in
/-- Let `S` be a stable set that does not contain the empty plane partition. Then every element of `S` contains a box
`b` with `σ₃ψ + h_b = 0` such that the cuboid with the corner `b` belongs to `S`. -/
theorem IsStable.exists_cuboid (hS : IsStable ε₁ ε₂ ψ S) (h0 : ∅ ∉ S) (hπ : π ∈ S) :
    ∃ b ∈ π.boxes, sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b = 0 ∧ PlanePartition.cuboid b ∈ S := by
  induction hn : π.size using Nat.strong_induction_on generalizing π with
  | _ n ih =>
    by_cases h : ∀ b, π.IsRemovable b → sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b = 0
    · -- only one box can be removed
      obtain ⟨b, hb⟩ := PlanePartition.exists_isRemovable (π := π) fun h => h0 (h ▸ hπ)
      have h1 : ∀ c, π.IsRemovable c → c = b := fun c hc =>
        PlanePartition.boxWeight_injOn hε (π := π) (Or.inr (Finset.mem_coe.mpr (PlanePartition.mem_removable.mpr hc)))
          (Or.inr (Finset.mem_coe.mpr (PlanePartition.mem_removable.mpr hb)))
          (add_left_cancel ((h c hc).trans (h b hb).symm))
      have h2 : π = .cuboid b := le_antisymm (fun c hc => by
          obtain ⟨d, hcd, hd⟩ := PlanePartition.exists_isRemovable_ge hc
          exact Finset.mem_Iic.mpr (h1 d hd ▸ hcd)) (PlanePartition.cuboid_le_iff.mpr hb.1)
      exact ⟨b, hb.1, h b hb, h2 ▸ hπ⟩
    · push Not at h
      obtain ⟨b, hb, hb0⟩ := h
      obtain ⟨c, hc, h1⟩ := ih _ (by rw [← hn, ← hb.size_eraseBox]; omega) (hS.eraseBox π hπ b hb hb0) rfl
      rw [hb.boxes_eraseBox] at hc
      exact ⟨c, Finset.mem_of_mem_erase hc, h1⟩

include hε in
/-- **The stable sets of plane partitions** that are not empty and do not contain the empty plane partition: such a set
consists of all plane partitions that contain a given box `b` with `σ₃ψ + h_b = 0`. -/
theorem IsStable.exists_box (hS : IsStable ε₁ ε₂ ψ S) (h0 : ∅ ∉ S) (h : S.Nonempty) :
    ∃ b : Box, sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b = 0 ∧ S = {π | b ∈ π.boxes} := by
  obtain ⟨π₀, hπ₀⟩ := h
  obtain ⟨b₀, _, hb₀⟩ := hS.exists_cuboid hε h0 hπ₀
  -- the first box of the weight `-σ₃ψ` whose cuboid belongs to `S`
  obtain ⟨b, ⟨hb, hbS⟩, hmin⟩ := WellFounded.has_min (measure fun b : Box => b 0).wf
    {b | sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b = 0 ∧ PlanePartition.cuboid b ∈ S} ⟨b₀, hb₀⟩
  refine ⟨b, hb, Set.ext fun π => ⟨fun hπ => ?_, fun hπ => hS.isUpperSet (PlanePartition.cuboid_le_iff.mpr hπ) hbS⟩⟩
  obtain ⟨c, hc, hc'⟩ := hS.exists_cuboid hε h0 hπ
  obtain ⟨k, hk⟩ := (boxWeight_eq_iff hε).mp (add_left_cancel (hc'.1.trans hb.symm))
  have h1 : b 0 ≤ c 0 := not_lt.mp (hmin c hc')
  have h2 : ∀ i, b i ≤ c i := fun i => by have := hk 0; have := hk i; omega
  exact π.isLowerSet h2 hc

/-! ### Spans of states -/

/-- A state lies in the span of a set of states if and only if it belongs to the set. -/
theorem boxState_mem_span : boxState hε ψ π ∈ Submodule.span K (boxState hε ψ '' S) ↔ π ∈ S := by
  rw [← coe_boxBasis]
  exact (boxBasis hε ψ).self_mem_span_image

/-- To show that an operator preserves the span of a set of states, it is enough to consider the states. -/
theorem apply_mem_span {A : Module.End K (W1Inf K ε₁ ε₂ ψ)}
    (h : ∀ π ∈ S, A (boxState hε ψ π) ∈ Submodule.span K (boxState hε ψ '' S)) :
    ∀ x ∈ Submodule.span K (boxState hε ψ '' S), A x ∈ Submodule.span K (boxState hε ψ '' S) := fun x hx =>
  (Submodule.span_le (p := (Submodule.span K (boxState hε ψ '' S)).comap A)).mpr (by
    rintro _ ⟨π, hπ, rfl⟩
    exact h π hπ) hx

end Ideals

open Ideals

/-! ### The ideal of a box -/

/-- A state belongs to `boxIdeal hε ψ b` if and only if its plane partition contains the box `b`. -/
theorem boxState_mem_boxIdeal {π : PlanePartition} {b : Box} : boxState hε ψ π ∈ boxIdeal hε ψ b ↔ b ∈ π.boxes :=
  boxState_mem_span hε

/-- The spaces `boxIdeal hε ψ b` are not zero: they contain the state of the cuboid with the corner `b`. -/
theorem boxIdeal_ne_bot (b : Box) : boxIdeal hε ψ b ≠ ⊥ := fun h => by
  have h1 : boxState hε ψ (.cuboid b) ∈ boxIdeal hε ψ b := (boxState_mem_boxIdeal hε).mpr (PlanePartition.mem_cuboid b)
  rw [h, Submodule.mem_bot, ← boxBasis_apply] at h1
  exact (boxBasis hε ψ).ne_zero _ h1

/-- The spaces `boxIdeal hε ψ b` do not contain the vacuum, which is the state of the empty plane partition. -/
theorem vac_notMem_boxIdeal (b : Box) : vac (𝕜 := K) ∉ boxIdeal hε ψ b := by
  rw [← boxState_empty hε ψ, boxState_mem_boxIdeal]
  exact Finset.notMem_empty b

/-- Larger boxes give smaller spaces: `boxIdeal hε ψ b ≤ boxIdeal hε ψ b'` if and only if `b' ≤ b`. -/
theorem boxIdeal_le_iff {b b' : Box} : boxIdeal hε ψ b ≤ boxIdeal hε ψ b' ↔ b' ≤ b := by
  refine ⟨fun h => ?_, fun h => Submodule.span_mono (Set.image_mono fun π hπ => π.isLowerSet h hπ)⟩
  exact Finset.mem_Iic.mp ((boxState_mem_boxIdeal hε).mp
    (h ((boxState_mem_boxIdeal hε).mpr (PlanePartition.mem_cuboid b))))

/-- **The ideal of a box.** If `σ₃ψ + h_b = 0`, then the states whose plane partition contains the box `b` span an
ideal: the operators `f_j` do not remove the box `b`, because the coefficient is zero. -/
theorem isIdeal_boxIdeal {b : Box} (hb : sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b = 0) : IsIdeal (boxIdeal hε ψ b) := by
  obtain ⟨a, _, ha⟩ := exists_yangianE_boxState hε ψ
  obtain ⟨c, hc, hc'⟩ := exists_yangianF_boxState hε ψ
  refine isIdeal_iff_isSubmodule.mpr (isSubmodule_of_yangian_mem (apply_mem_span hε fun π hπ => ?_)
    (apply_mem_span hε fun π hπ => ?_) (apply_mem_span hε fun π hπ => ?_))
  · rw [ha]
    refine sum_mem fun d hd => Submodule.smul_mem _ _ ((boxState_mem_span hε).mpr ?_)
    rw [Set.mem_ofPred_eq, (PlanePartition.mem_addable.mp hd).boxes_insertBox]
    exact Finset.mem_insert_of_mem hπ
  · rw [hc']
    refine sum_mem fun d hd => ?_
    rcases eq_or_ne d b with rfl | hdb
    · rw [(hc π d hd).mpr hb, mul_zero, zero_smul]
      exact zero_mem _
    · refine Submodule.smul_mem _ _ ((boxState_mem_span hε).mpr ?_)
      rw [Set.mem_ofPred_eq, (PlanePartition.mem_removable.mp hd).boxes_eraseBox]
      exact Finset.mem_erase.mpr ⟨hdb.symm, hπ⟩
  · rw [yangianPsi_boxState]
    exact Submodule.smul_mem _ _ ((boxState_mem_span hε).mpr hπ)

/-! ### All ideals -/

/-- An ideal is spanned by the states that it contains. -/
theorem IsIdeal.eq_span_boxState {I : Submodule K (W1Inf K ε₁ ε₂ ψ)} (hI : IsIdeal I) :
    I = Submodule.span K (boxState hε ψ '' {π | boxState hε ψ π ∈ I}) :=
  W1Inf.eq_span_boxState fun n _ hx => ((isIdeal_iff_isSubmodule.mp hI).yangian_mem n hx).2.2

/-- The plane partitions whose states lie in an ideal form a stable set. -/
theorem IsIdeal.isStable {I : Submodule K (W1Inf K ε₁ ε₂ ψ)} (hI : IsIdeal I) :
    IsStable ε₁ ε₂ ψ {π | boxState hε ψ π ∈ I} := by
  have h := fun j {x} (hx : x ∈ I) => (isIdeal_iff_isSubmodule.mp hI).yangian_mem j hx
  refine ⟨fun π hπ b hb => ?_, fun π hπ b hb h0 => ?_⟩
  · obtain ⟨a, ha, ha'⟩ := exists_yangianE_boxState hε ψ
    have h1 := (h 0 hπ).1
    simp only [ha', pow_zero, one_mul] at h1
    have hb' := PlanePartition.mem_addable.mpr hb
    exact boxState_mem_of_sum_mem (fun n _ hx => (h n hx).2.2) π.insertBox_injOn h1 hb' (ha π b hb')
  · obtain ⟨c, hc, hc'⟩ := exists_yangianF_boxState hε ψ
    have h1 := (h 0 hπ).2.1
    simp only [hc', pow_zero, one_mul] at h1
    have hb' := PlanePartition.mem_removable.mpr hb
    exact boxState_mem_of_sum_mem (fun n _ hx => (h n hx).2.2) π.eraseBox_injOn h1 hb' (mt (hc π b hb').mp h0)

/-- **All ideals of `W_{1+∞}`**, for `ε₁`, `ε₂` linearly independent over `ℚ`. Apart from zero and the whole algebra
they are the ideals `boxIdeal hε ψ b` for the boxes with `σ₃ψ + h_b = 0`. These boxes lie on one line in the direction
`(1,1,1)`, so the ideals form a decreasing sequence. -/
theorem isIdeal_iff {I : Submodule K (W1Inf K ε₁ ε₂ ψ)} : IsIdeal I ↔
    I = ⊥ ∨ I = ⊤ ∨ ∃ b : Box, sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b = 0 ∧ I = boxIdeal hε ψ b := by
  refine ⟨fun hI => ?_, ?_⟩
  · have hs := hI.eq_span_boxState hε
    by_cases hvac : vac (𝕜 := K) ∈ I
    · exact Or.inr (Or.inl (hI.eq_top hvac))
    rcases Set.eq_empty_or_nonempty {π | boxState hε ψ π ∈ I} with h | h
    · rw [h, Set.image_empty, Submodule.span_empty] at hs
      exact Or.inl hs
    · obtain ⟨b, hb, h'⟩ := (hI.isStable hε).exists_box hε (by rwa [Set.mem_ofPred_eq, boxState_empty]) h
      exact Or.inr (Or.inr ⟨b, hb, hs.trans (by rw [h', boxIdeal])⟩)
  · rintro (rfl | rfl | ⟨b, hb, rfl⟩)
    · exact isIdeal_iff_isSubmodule.mpr .bot
    · exact isIdeal_iff_isSubmodule.mpr .top
    · exact isIdeal_boxIdeal hε hb

/-- The states whose plane partition contains the box `b` span an ideal if and only if `σ₃ψ + h_b = 0`. -/
theorem isIdeal_boxIdeal_iff {b : Box} :
    IsIdeal (boxIdeal hε ψ b) ↔ sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b = 0 := by
  refine ⟨fun hI => ?_, isIdeal_boxIdeal hε⟩
  rcases (isIdeal_iff hε).mp hI with h | h | ⟨c, hc, h⟩
  · exact absurd h (boxIdeal_ne_bot hε b)
  · exact absurd (h ▸ Submodule.mem_top) (vac_notMem_boxIdeal hε (ψ := ψ) b)
  · rwa [le_antisymm ((boxIdeal_le_iff hε).mp h.ge) ((boxIdeal_le_iff hε).mp h.le)]

include hε in
/-- **The levels with null vectors.** For `ε₁`, `ε₂` linearly independent over `ℚ` the algebra is simple if and only if
`-σ₃ψ` is not of the form `N₁ε₁ + N₂ε₂ + N₃ε₃` with `N₁, N₂, N₃ ≥ 0`. -/
theorem isSimple_iff_forall_boxWeight : IsSimple K ε₁ ε₂ ψ ↔
    ∀ b : Box, sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b ≠ 0 := by
  refine ⟨fun h b hb => ?_, isSimple_of_forall_boxWeight hε ψ⟩
  exact (h _ (isIdeal_boxIdeal hε hb)).elim (boxIdeal_ne_bot hε b) fun h =>
    vac_notMem_boxIdeal hε (ψ := ψ) b (h ▸ Submodule.mem_top)

/-- The null vectors, for a level with `σ₃ψ + h_b = 0`, where one of the coordinates of `b` is zero. -/
theorem rad_eq_boxIdeal {b : Box} (hb : sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b = 0) (h0 : ∃ i, b i = 0) :
    rad (vacCoeff K ε₁ ε₂ ψ) = boxIdeal hε ψ b := by
  have hle := (isIdeal_boxIdeal hε hb).le_rad (vac_notMem_boxIdeal hε b)
  rcases (isIdeal_iff hε).mp (rad_isIdeal ε₁ ε₂ ψ) with h | h | ⟨c, hc, h⟩
  · exact absurd (le_bot_iff.mp (h ▸ hle)) (boxIdeal_ne_bot hε b)
  · exact absurd (h ▸ Submodule.mem_top) (vac_notMem_rad (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ))
  · -- the box `c ≤ b` lies on the line through `b`, and one of the coordinates of `b` is zero
    have hcb : c ≤ b := (boxIdeal_le_iff hε).mp (h ▸ hle)
    obtain ⟨k, hk⟩ := (boxWeight_eq_iff hε).mp (add_left_cancel (hc.trans hb.symm))
    obtain ⟨i, hi⟩ := h0
    have h1 := hk i
    have h2 : c i ≤ b i := hcb i
    rw [h, show c = b from funext fun j => by have := hk j; omega]

/-- The ideal of a box `b` is the space of all null vectors if and only if one of the coordinates of `b` is zero. -/
theorem boxIdeal_eq_rad_iff {b : Box} (hb : sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b = 0) :
    boxIdeal hε ψ b = rad (vacCoeff K ε₁ ε₂ ψ) ↔ ∃ i, b i = 0 := by
  refine ⟨fun hr => ?_, fun h0 => (rad_eq_boxIdeal hε hb h0).symm⟩
  by_contra! h0
  -- otherwise the ideal of the box `c = b - (1,1,1)` is a larger one, and it consists of null vectors as well
  let c : Box := fun i => b i - 1
  have hc : boxWeight ε₁ ε₂ b = boxWeight ε₁ ε₂ c := (boxWeight_eq_iff hε).mpr ⟨1, fun i => by
    have := h0 i
    simp only [c]
    omega⟩
  have h1 : boxIdeal hε ψ c ≤ boxIdeal hε ψ b :=
    hr ▸ (isIdeal_boxIdeal hε (hc ▸ hb)).le_rad (vac_notMem_boxIdeal hε c)
  have h2 : b 0 ≤ b 0 - 1 := (boxIdeal_le_iff hε).mp h1 0
  have := h0 0
  omega

/-! ### Singular vectors -/

/-- The vectors of conformal weight `n` in `boxIdeal hε ψ b` are spanned by the states of the plane partitions with `n`
boxes that contain `b`. -/
theorem boxIdeal_inf_wt (b : Box) (n : ℕ) : boxIdeal hε ψ b ⊓ wt K ε₁ ε₂ ψ n =
    Submodule.span K (boxState hε ψ '' {π | b ∈ π.boxes ∧ π.size = n}) := by
  rw [VacuumBasis.wt_eq_span hε, boxIdeal, ← coe_boxBasis]
  ext x
  simp only [Submodule.mem_inf, Module.Basis.mem_span_image, ← Set.subset_inter_iff]
  rfl

/-- **The first vector of the ideal** has the conformal weight `(b₁+1)(b₂+1)(b₃+1)`: there are no vectors of smaller
weight. -/
theorem boxIdeal_inf_wt_eq_bot {b : Box} {n : ℕ} (hn : n < (b 0 + 1) * (b 1 + 1) * (b 2 + 1)) :
    boxIdeal hε ψ b ⊓ wt K ε₁ ε₂ ψ n = ⊥ := by
  rw [boxIdeal_inf_wt, Submodule.span_eq_bot]
  rintro _ ⟨π, ⟨hb, rfl⟩, -⟩
  rw [← PlanePartition.size_cuboid] at hn
  exact absurd (Finset.card_le_card (PlanePartition.cuboid_le_iff.mpr hb)) hn.not_ge

/-- The space of the smallest weight is spanned by the state of the cuboid. -/
theorem boxIdeal_inf_wt_eq_span {b : Box} : boxIdeal hε ψ b ⊓ wt K ε₁ ε₂ ψ ((b 0 + 1) * (b 1 + 1) * (b 2 + 1) : ℕ) =
    Submodule.span K {boxState hε ψ (.cuboid b)} := by
  rw [boxIdeal_inf_wt, ← PlanePartition.size_cuboid, ← Set.image_singleton]
  congr 2
  ext π
  refine ⟨fun h => ?_, ?_⟩
  · exact (PlanePartition.ext (Finset.eq_of_subset_of_card_le (PlanePartition.cuboid_le_iff.mpr h.1) h.2.le)).symm
  · rintro rfl
    exact ⟨PlanePartition.mem_cuboid b, rfl⟩

/-- The state of the cuboid is a singular vector: the positive modes of all generators annihilate it, because the ideal
contains no vectors of smaller weight. -/
theorem singular_boxState_cuboid {b : Box} (hb : sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b = 0) (s : ℕ) (n : ℤ)
    (hn : 0 < n) : modeGen ε₁ ε₂ ψ (W1Inf K ε₁ ε₂ ψ) s n (boxState hε ψ (.cuboid b)) = 0 := by
  have h1 : prod (𝕜 := K) (n + s) (gen ε₁ ε₂ ψ s) (boxState hε ψ (.cuboid b)) ∈ boxIdeal hε ψ b :=
    isIdeal_boxIdeal hε hb _ _ _ ((boxState_mem_boxIdeal hε).mpr (PlanePartition.mem_cuboid b))
  have h2 := prod_mem_wt (gen_mem_wt s) (boxState_mem_wt hε ψ (.cuboid b)) (n + s)
  have e : (s : ℤ) + 1 + (PlanePartition.cuboid b).size - (n + s) - 1 = (PlanePartition.cuboid b).size - n := by ring
  rw [e] at h2
  rcases lt_or_ge (((PlanePartition.cuboid b).size : ℤ) - n) 0 with hd | hd
  · exact eq_zero_of_wt_neg hd h2
  · obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le hd
    have hd' : d < (b 0 + 1) * (b 1 + 1) * (b 2 + 1) := by rw [← PlanePartition.size_cuboid]; omega
    rw [hd] at h2
    exact (Submodule.mem_bot K).mp (boxIdeal_inf_wt_eq_bot hε hd' ▸ Submodule.mem_inf.mpr ⟨h1, h2⟩)

/-- An ideal that contains the state of the cuboid with the corner `b` contains all states whose plane partition
contains the box `b`: these plane partitions arise from the cuboid by adding boxes. -/
theorem IsIdeal.boxIdeal_le {I : Submodule K (W1Inf K ε₁ ε₂ ψ)} (hI : IsIdeal I) {b : Box}
    (hb : boxState hε ψ (.cuboid b) ∈ I) : boxIdeal hε ψ b ≤ I := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨π, hπ, rfl⟩
  exact (hI.isStable hε).isUpperSet (PlanePartition.cuboid_le_iff.mpr hπ) hb

/-- The state of the cuboid generates the ideal. -/
theorem boxIdeal_eq_generated {b : Box} (hb : sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b = 0) :
    boxIdeal hε ψ b = VertexModule.generated K (W1Inf K ε₁ ε₂ ψ) (boxState hε ψ (.cuboid b)) :=
  le_antisymm
    ((isIdeal_iff_isSubmodule.mpr (VertexModule.isSubmodule_generated _)).boxIdeal_le hε
      (VertexModule.self_mem_generated _))
    (VertexModule.generated_le (isIdeal_iff_isSubmodule.mp (isIdeal_boxIdeal hε hb))
      ((boxState_mem_boxIdeal hε).mpr (PlanePartition.mem_cuboid b)))

/-! ### Linear maps whose kernel is the space of a box -/

section Kernel

variable {W : Type*} [AddCommGroup W] [Module K W] {f : W1Inf K ε₁ ε₂ ψ →ₗ[K] W} {b : Box}

/-- Let the kernel of `f` be the space `boxIdeal hε ψ b`. Then the images of the states whose plane partition does not
contain the box `b` are linearly independent. -/
theorem linearIndependent_map_boxState (hf : LinearMap.ker f = boxIdeal hε ψ b) :
    LinearIndependent K fun π : {π : PlanePartition // b ∉ π.boxes} => f (boxState hε ψ π.1) := by
  have h := linearIndependent_boxState hε ψ
  refine (h.comp (Subtype.val : {π : PlanePartition // b ∉ π.boxes} → _) Subtype.val_injective).map (f := f) ?_
  rw [hf, Set.range_comp, Subtype.range_coe_subtype]
  exact h.disjoint_span_image (Set.disjoint_left.mpr fun _ h h' => h h')

/-- Let the kernel of `f` be the space `boxIdeal hε ψ b`. Then the image of the span of a set of states is spanned by
the images of the states in this set whose plane partition does not contain the box `b`. -/
theorem map_span_boxState (hf : LinearMap.ker f = boxIdeal hε ψ b) (S : Set PlanePartition) :
    (Submodule.span K (boxState hε ψ '' S)).map f =
      Submodule.span K ((fun π => f (boxState hε ψ π)) '' {π | π ∈ S ∧ b ∉ π.boxes}) := by
  rw [Submodule.map_span, ← Set.image_comp]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono (Set.image_mono fun π h => h.1))
  rintro _ ⟨π, hπ, rfl⟩
  by_cases hb : b ∈ π.boxes
  · -- the other states are mapped to zero
    have h : f (boxState hε ψ π) = 0 := LinearMap.mem_ker.mp (hf ▸ (boxState_mem_boxIdeal hε).mpr hb)
    exact Set.mem_of_eq_of_mem h (zero_mem _)
  · exact Submodule.subset_span ⟨π, ⟨hπ, hb⟩, rfl⟩

/-- Let the kernel of `f` be the space `boxIdeal hε ψ b`. Then the image of `f` is spanned by the images of the states
whose plane partition does not contain the box `b`. -/
theorem range_eq_span_boxState (hf : LinearMap.ker f = boxIdeal hε ψ b) : LinearMap.range f =
    Submodule.span K (Set.range fun π : {π : PlanePartition // b ∉ π.boxes} => f (boxState hε ψ π.1)) := by
  have h := map_span_boxState hε hf Set.univ
  simp only [Set.mem_univ, true_and] at h
  rwa [Set.image_univ, top_le_iff.mp (span_boxState hε ψ), Submodule.map_top, Set.image_eq_range] at h

/-- **The character of a quotient.** Let the kernel of `f` be the space `boxIdeal hε ψ b`; for example, let `f` be the
projection to the quotient by this space. Then the dimension of the image of the space of weight `n` is the number of
plane partitions with `n` boxes that do not contain `b`. -/
theorem finrank_map_of_ker_eq (hf : LinearMap.ker f = boxIdeal hε ψ b) (n : ℕ) :
    Module.finrank K ((wt K ε₁ ε₂ ψ n).map f) = Nat.card {π : PlanePartition // π.size = n ∧ b ∉ π.boxes} := by
  have h := (linearIndependent_map_boxState hε hf).comp
    (fun π : {π : PlanePartition // π.size = n ∧ b ∉ π.boxes} => ⟨π.1, π.2.2⟩)
    fun _ _ h => Subtype.ext (congrArg (fun π => π.1) h)
  rw [VacuumBasis.wt_eq_span hε, map_span_boxState hε hf, Set.image_eq_range]
  exact Module.finrank_eq_nat_card_basis (Module.Basis.span h)

end Kernel

end W1Infinity.W1Inf
