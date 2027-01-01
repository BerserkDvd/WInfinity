module

public import W1Infinity.Boxes.Legs.LegWeights
public import W1Infinity.Boxes.Legs.LegZeros
public import W1Infinity.Boxes.Counting.Slices

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The regularized number of the boxes of the legs, and conformal weights

Let `Λ = (∅, Λ₂, Λ₃)` be a triple of Young diagrams with an empty first diagram. The set `legs Λ` is infinite, but every
slice, that is the set of its boxes `b` with a given difference `c = b₂ - b₃` (`BoxSet.slice`), is finite. For large `c`
it has `|Λ₂|` elements, and for large `-c` it has `|Λ₃|` elements. The regularized number of boxes is

    w_Λ = ∑_{c ≥ 0} (|slice c| - |Λ₂|) + ∑_{c < 0} (|slice c| - |Λ₃|)      (`legsSize`).

The slices can be drawn as Young diagrams: the box `b` is the cell `(min(b₂, b₃), b₁)` (`sliceBox`). If one replaces the
numbers `|slice c|` by the numbers of the cells of these Young diagrams, the terms are natural numbers
(`BoxSet.regularizedSize_eq_natCast`). In `W1Infinity.Boxes.Legs.LegChains` this is used to compare `w_Λ` with the
weight of a chain of horizontal strips.

* `legsSize_eq_ncard`: `w_Λ` is the number of the boxes `b` of the legs such that `b₂ ≥ b₃` and `b` does not belong to
  the leg in the direction 2, or `b₂ < b₃` and `b` does not belong to the leg in the direction 3.
* `legsSize_eq`: `w_Λ = ∑_{(p,q) ∈ Λ₂} p + ∑_{(p,q) ∈ Λ₃} (q + 1) - (overlap)`, where the overlap is the number of the
  boxes that belong to both legs.
* `regularizedSize_toBoxSet`: for a finite extension `T` of the legs the regularized number of the boxes of
  `legs Λ ∪ T` is `w_Λ + |T|`.
* `legsSize_cut`: **the regularized number for a cut.** If the legs are cut at the box `a`
  (`W1Infinity.Boxes.Legs.LegCuts`), then

      w_Λ = w_outer + (number of the missing boxes) + w_inner - (a₂ - a₃)(|Λ₂''| - |Λ₃''|),

  where `Λ₂''` and `Λ₃''` are the inner legs.
* `legsWeight_eq_legsSize_add`: the conformal weight of the module of the legs `Λ` is `w_Λ` plus a sum over the cells of
  `Λ₂` and `Λ₃`, in which a cell `(p, q)` contributes a number of the form `α + β(p - q)`. The coefficients `α`, `β` are
  different for the two diagrams.

The next statement holds for all triples `Λ`, also if the three diagrams are not empty.

* `legsWeight_cut`: let `ε₁`, `ε₂` be linearly independent over `ℚ`, and let `σ₃ψ = -h_a`. The conformal weight for the
  legs `Λ` at the level `ψ + χ` is the eigenvalue of `L₀` on the tensor product of the highest weight vectors for the
  outer legs at the level `ψ` and for the inner legs at the level `χ`, plus the number of the missing boxes. This is the
  coefficient of `u⁻³` in the product formula `mulSeq_legsSeq`.

*Proof of the formula for a cut.* The boxes of the slice `c` of `legs Λ` are those of the outer legs, the missing boxes
in this slice, and the boxes `a + s` for the boxes `s` in the slice `c - (a₂ - a₃)` of the inner legs. The sum over `c`
of the differences to the numbers `|Λ₂|` and `|Λ₃|` gives the first three terms. For the inner legs the numbers
`|Λ₂''|` and `|Λ₃''|` are exchanged at `c = a₂ - a₃` and not at `c = 0`. This gives the last term.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools BoxSet

/-! ### Two finite sums -/

/-- The numbers of the elements `b` of a finite set `F` with `g b = c`, for all `c`, add up to the number of all
elements. Only finitely many of them are different from zero. -/
private theorem finsum_ncard_fiber {α β : Type*} {F : Set α} (hF : F.Finite) (g : α → β) :
    (Function.support fun c => ({b ∈ F | g b = c}.ncard : ℤ)).Finite ∧
      ∑ᶠ c, ({b ∈ F | g b = c}.ncard : ℤ) = F.ncard := by
  classical
  lift F to Finset α using hF
  have h : ∀ c, {b ∈ (F : Set α) | g b = c}.ncard = (F.filter fun b => g b = c).card := fun c => by
    rw [← Set.ncard_coe_finset, Finset.coe_filter]
    rfl
  have hs : (Function.support fun c => ({b ∈ (F : Set α) | g b = c}.ncard : ℤ)) ⊆ F.image g := fun c hc => by
    rw [Function.mem_support, h, Nat.cast_ne_zero, Finset.card_ne_zero] at hc
    obtain ⟨b, hb⟩ := hc
    rw [Finset.mem_filter] at hb
    exact Finset.mem_coe.mpr (hb.2 ▸ Finset.mem_image_of_mem g hb.1)
  refine ⟨(F.image g).finite_toSet.subset hs, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hs, Set.ncard_coe_finset,
    Finset.card_eq_sum_card_fiberwise fun b hb => Finset.mem_coe.mpr (Finset.mem_image_of_mem g hb), Nat.cast_sum]
  exact Finset.sum_congr rfl fun c _ => by rw [h]

/-- The sum over all integers `c` of the difference of the step functions at `t` and at `0` is `-t`. -/
private theorem finsum_step (t : ℤ) :
    (Function.support fun c : ℤ => ((if t ≤ c then 1 else 0) - if 0 ≤ c then 1 else 0 : ℤ)).Finite ∧
      ∑ᶠ c : ℤ, ((if t ≤ c then 1 else 0) - if 0 ≤ c then 1 else 0 : ℤ) = -t := by
  have hs : (Function.support fun c : ℤ => ((if t ≤ c then 1 else 0) - if 0 ≤ c then 1 else 0 : ℤ)) ⊆
      (Finset.Ico (min t 0) (max t 0) : Finset ℤ) := fun c hc => by
    rw [Function.mem_support] at hc
    rw [Finset.mem_coe, Finset.mem_Ico]
    split_ifs at hc <;> omega
  refine ⟨(Finset.finite_toSet _).subset hs, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hs]
  rcases le_total t 0 with h | h
  · rw [Finset.sum_congr rfl fun c hc => show _ = (1 : ℤ) by
      have := Finset.mem_Ico.mp hc
      split_ifs <;> omega]
    simp [h]
  · rw [Finset.sum_congr rfl fun c hc => show _ = (-1 : ℤ) by
      have := Finset.mem_Ico.mp hc
      split_ifs <;> omega]
    simp [h]

/-! ### Slices -/

namespace BoxSet

variable (S : BoxSet) (c : ℤ) {b : Box}

/-- **The slice `c` of a set of boxes**: the boxes `b` with `b₂ - b₃ = c`. If the set is `legs ∪ T` with the asymptotic
Young diagrams `(∅, l, mᵗ)`, then these are the boxes of the cells of the Young diagram `SkewPartition.slice`. -/
def slice : Set Box := {b ∈ S.boxes | (b 1 : ℤ) - b 2 = c}

variable {S c} in
/-- The boxes of a slice. -/
theorem mem_slice : b ∈ S.slice c ↔ b ∈ S.boxes ∧ (b 1 : ℤ) - b 2 = c := Iff.rfl

/-- The number of the boxes of the slice `c` is the number of the cells `x = (j, p)` for which the box `sliceBox c x`
belongs to `S`. This is the box `(p, j + c, j)`, if `c ≥ 0`, and the box `(p, j, j + |c|)`, if `c ≤ 0`. -/
theorem ncard_slice : (S.slice c).ncard = {x | sliceBox c x ∈ S.boxes}.ncard := by
  rw [← Set.ncard_image_of_injective _ (sliceBox_injective c)]
  refine congrArg _ (Set.ext fun b => ⟨fun ⟨hb, hc⟩ => ?_, ?_⟩)
  · have e : sliceBox c (min (b 1) (b 2), b 0) = b := sliceBox_eq_iff.mpr ⟨hc, rfl⟩
    exact ⟨_, show sliceBox c _ ∈ S.boxes from e.symm ▸ hb, e⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx, (sliceBox_eq_iff.mp rfl).1⟩

/-- **The regularized number of the boxes** of a set `S` whose slices `c` have `p` boxes for large `c` and `q` boxes for
large `-c`: the sum of the numbers `|slice c| - p` for `c ≥ 0` and `|slice c| - q` for `c < 0`. The definition is used
only for sets with finite slices for which finitely many terms are different from zero. (In Lean the number of the
elements of an infinite set and a sum with infinitely many nonzero terms are zero by convention.) -/
def regularizedSize (p q : ℕ) : ℤ := ∑ᶠ c : ℤ, ((S.slice c).ncard - if 0 ≤ c then (p : ℤ) else q)

variable {S} in
/-- **The regularized number of boxes in terms of Young diagrams.** Let the slices of `S` be drawn as Young diagrams
`D c`: a cell `(j, r)` belongs to `D c` if the box `(r, j + c, j)`, for `c ≥ 0`, or the box `(r, j, j + |c|)`, for
`c ≤ 0`, belongs to `S`. Suppose that `|D c| ≥ p` for `c ≥ 0` and `|D c| ≥ q` for `c < 0`. Then the regularized number
of boxes is the sum of the natural numbers `|D c| - p` for `c ≥ 0` and `|D c| - q` for `c < 0`. -/
theorem regularizedSize_eq_natCast {p q : ℕ} {D : ℤ → YoungDiagram} (hD : ∀ c x, x ∈ D c ↔ sliceBox c x ∈ S.boxes)
    (h : ∀ c, (if 0 ≤ c then p else q) ≤ (D c).card) :
    S.regularizedSize p q = (∑ᶠ c : ℤ, ((D c).card - if 0 ≤ c then p else q) : ℕ) := by
  have e : ∀ c, (S.slice c).ncard = (D c).card := fun c => by
    rw [ncard_slice, YoungDiagram.card, ← Set.ncard_coe_finset]
    exact congrArg _ (Set.ext fun x => (hD c x).symm)
  rw [regularizedSize, ← Nat.coe_castAddMonoidHom, AddMonoidHom.map_finsum_of_injective _ Nat.cast_injective]
  refine finsum_congr fun c => ?_
  rw [Nat.coe_castAddMonoidHom, e, Nat.cast_sub (h c)]
  split_ifs <;> rfl

end BoxSet

/-! ### The regularized number of the boxes of the legs -/

variable (Λ : Fin 3 → YoungDiagram) {b : Box}

/-- **The regularized number of the boxes of the legs** `(∅, Λ₂, Λ₃)`: the sum of the numbers `|slice c| - |Λ₂|` for
`c ≥ 0` and `|slice c| - |Λ₃|` for `c < 0`, where the slice `c` consists of the boxes `b` with `b₂ - b₃ = c`. If the
first diagram is not empty, then there are infinite slices, and the definition has no meaning. -/
def legsSize : ℤ := (legs Λ).regularizedSize (Λ 1).card (Λ 2).card

/-- The boxes that are counted by the regularized number of the boxes of the legs (`legsSize_eq_ncard`): the boxes `b`
of the legs with `b₂ ≥ b₃` that do not belong to the leg in the direction 2, and those with `b₂ < b₃` that do not belong
to the leg in the direction 3. -/
def excessBoxes : Set Box :=
  {b ∈ (legs Λ).boxes | if b 2 ≤ b 1 then (b 2, b 0) ∉ Λ 1 else (b 0, b 1) ∉ Λ 2}

variable {Λ} (h0 : Λ 0 = ⊥)

include h0

/-- The boxes of the legs `(∅, Λ₂, Λ₃)`. -/
private theorem mem_legs_of_eq_bot : b ∈ (legs Λ).boxes ↔ (b 2, b 0) ∈ Λ 1 ∨ (b 0, b 1) ∈ Λ 2 := by
  rw [mem_legs_iff, h0, or_iff_right (YoungDiagram.notMem_bot _)]

/-- There are finitely many boxes that are counted by the regularized number of boxes, and their number is
`∑_{(p,q) ∈ Λ₂} p + ∑_{(p,q) ∈ Λ₃} (q + 1)` minus the overlap of the legs. -/
theorem finite_excessBoxes : (excessBoxes Λ).Finite ∧
    (excessBoxes Λ).ncard + legsOverlap Λ = ∑ x ∈ (Λ 1).cells, x.1 + ∑ x ∈ (Λ 2).cells, (x.2 + 1) := by
  classical
  obtain ⟨f1, e1⟩ := finsum_boxes_over 1 (Λ 1) fun x => x.1
  obtain ⟨f2, e2⟩ := finsum_boxes_over 2 (Λ 2) fun x => x.2 + 1
  -- the contributions of one box
  have key : ∀ b : Box, (if b ∈ excessBoxes Λ then 1 else 0) +
      ((Finset.univ.filter fun i : Fin 3 => (b (i + 1), b (i + 2)) ∈ Λ i).card - 1) =
        (if (b (1 + 1), b (1 + 2)) ∈ Λ 1 ∧ b 1 < (b (1 + 1), b (1 + 2)).1 then 1 else 0) +
          if (b (2 + 1), b (2 + 2)) ∈ Λ 2 ∧ b 2 < (b (2 + 1), b (2 + 2)).2 + 1 then 1 else 0 := fun b => by
    have h1 : b ∈ excessBoxes Λ ↔ ((b 2, b 0) ∈ Λ 1 ∨ (b 0, b 1) ∈ Λ 2) ∧
        if b 2 ≤ b 1 then (b 2, b 0) ∉ Λ 1 else (b 0, b 1) ∉ Λ 2 := and_congr_left' (mem_legs_of_eq_bot h0)
    simp only [h1, Finset.card_filter, Fin.sum_univ_three, h0, YoungDiagram.notMem_bot, ite_false,
      (by decide : (1 : Fin 3) + 1 = 2), (by decide : (1 : Fin 3) + 2 = 0), (by decide : (2 : Fin 3) + 1 = 0),
      (by decide : (2 : Fin 3) + 2 = 1)]
    by_cases hA : (b 2, b 0) ∈ Λ 1 <;> by_cases hB : (b 0, b 1) ∈ Λ 2 <;> by_cases hC : b 2 ≤ b 1 <;>
      simp [hA, hB, hC, not_lt.mpr, not_le.mp]
  have f3 := (f1.union f2).subset (t := excessBoxes Λ) fun b hb => by
    by_contra h
    have h1 := key b
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at h
    rw [h.1, h.2, ite_eq_left hb] at h1
    omega
  have f4 : (Function.support fun b : Box =>
      (Finset.univ.filter fun i : Fin 3 => (b (i + 1), b (i + 2)) ∈ Λ i).card - 1).Finite :=
    (f1.union f2).subset fun b hb => by
      by_contra h
      have h1 := key b
      simp only [Set.mem_union, Function.mem_support, not_or, not_not] at h hb
      rw [h.1, h.2] at h1
      omega
  refine ⟨f3, ?_⟩
  have e3 : (excessBoxes Λ).ncard = ∑ᶠ b, if b ∈ excessBoxes Λ then 1 else 0 := by
    rw [finsum_eq_sum_of_support_subset (s := f3.toFinset) _ fun b hb => by simpa using hb,
      Set.ncard_eq_toFinset_card _ f3, Finset.card_eq_sum_ones]
    exact Finset.sum_congr rfl fun b hb => (ite_eq_left (f3.mem_toFinset.mp hb)).symm
  rw [e3, legsOverlap, ← finsum_add_distrib (f3.subset fun b hb => by simpa using hb) f4, finsum_congr key,
    finsum_add_distrib f1 f2, e1, e2]

/-- **The slices of the legs.** The slice `c` is finite. It has `|Λ₂|` boxes for `c ≥ 0`, respectively `|Λ₃|` boxes for
`c < 0`, and in addition the boxes of `excessBoxes Λ` in this slice. -/
theorem finite_slice_legs (c : ℤ) : ((legs Λ).slice c).Finite ∧
    (((legs Λ).slice c).ncard : ℤ) - (if 0 ≤ c then ((Λ 1).card : ℤ) else (Λ 2).card) =
      {b ∈ excessBoxes Λ | (b 1 : ℤ) - b 2 = c}.ncard := by
  have hE : {b ∈ excessBoxes Λ | (b 1 : ℤ) - b 2 = c}.Finite := (finite_excessBoxes h0).1.subset fun _ h => h.1
  -- the slice of one leg is a copy of the Young diagram
  have key : ∀ (μ : YoungDiagram) (g : ℕ × ℕ → Box), Function.Injective g →
      (∀ b, b ∈ (legs Λ).slice c ↔ b ∈ g '' (μ.cells : Set (ℕ × ℕ)) ∨
        b ∈ {b ∈ excessBoxes Λ | (b 1 : ℤ) - b 2 = c}) →
      Disjoint (g '' (μ.cells : Set (ℕ × ℕ))) {b ∈ excessBoxes Λ | (b 1 : ℤ) - b 2 = c} →
        ((legs Λ).slice c).Finite ∧ (((legs Λ).slice c).ncard : ℤ) - μ.card =
          {b ∈ excessBoxes Λ | (b 1 : ℤ) - b 2 = c}.ncard := fun μ g hg h hd => by
    have e : (legs Λ).slice c = g '' (μ.cells : Set (ℕ × ℕ)) ∪ {b ∈ excessBoxes Λ | (b 1 : ℤ) - b 2 = c} :=
      Set.ext h
    have hf := μ.cells.finite_toSet.image g
    rw [e, Set.ncard_union_eq hd hf hE, Set.ncard_image_of_injective _ hg, Set.ncard_coe_finset]
    exact ⟨hf.union hE, by push_cast; ring⟩
  split_ifs with hc
  · refine key (Λ 1) (fun x => ![x.2, x.1 + c.toNat, x.1]) (fun x y h => ?_) (fun b => ?_) ?_
    · exact Prod.ext (congrFun h 2) (congrFun h 0)
    · rw [mem_slice, mem_legs_of_eq_bot h0]
      constructor
      · rintro ⟨h, h'⟩
        by_cases h1 : (b 2, b 0) ∈ Λ 1
        · refine .inl ⟨(b 2, b 0), h1, funext fun i => ?_⟩
          fin_cases i <;> simp
          omega
        · exact .inr ⟨⟨(mem_legs_of_eq_bot h0).mpr h, by rwa [ite_eq_left (by omega)]⟩, h'⟩
      · rintro (⟨x, hx, rfl⟩ | ⟨⟨h, -⟩, h'⟩)
        · refine ⟨.inl hx, ?_⟩
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val]
          omega
        · exact ⟨(mem_legs_of_eq_bot h0).mp h, h'⟩
    · refine Set.disjoint_left.mpr ?_
      rintro _ ⟨x, hx, rfl⟩ ⟨⟨-, h⟩, h'⟩
      rw [ite_eq_left (by simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val] at h' ⊢; omega)] at h
      exact h hx
  · refine key (Λ 2) (fun x => ![x.1, x.2, x.2 + (-c).toNat]) (fun x y h => ?_) (fun b => ?_) ?_
    · exact Prod.ext (congrFun h 0) (congrFun h 1)
    · rw [mem_slice, mem_legs_of_eq_bot h0]
      constructor
      · rintro ⟨h, h'⟩
        by_cases h1 : (b 0, b 1) ∈ Λ 2
        · refine .inl ⟨(b 0, b 1), h1, funext fun i => ?_⟩
          fin_cases i <;> simp
          omega
        · exact .inr ⟨⟨(mem_legs_of_eq_bot h0).mpr h, by rwa [ite_eq_right (by omega)]⟩, h'⟩
      · rintro (⟨x, hx, rfl⟩ | ⟨⟨h, -⟩, h'⟩)
        · refine ⟨.inr hx, ?_⟩
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val]
          omega
        · exact ⟨(mem_legs_of_eq_bot h0).mp h, h'⟩
    · refine Set.disjoint_left.mpr ?_
      rintro _ ⟨x, hx, rfl⟩ ⟨⟨-, h⟩, h'⟩
      rw [ite_eq_right (by simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val] at h' ⊢; omega)] at h
      exact h hx

/-- **The regularized number of the boxes of the legs is a number of boxes.** It is the number of the boxes `b` of the
legs with `b₂ ≥ b₃` that do not belong to the leg in the direction 2, plus the number of the boxes with `b₂ < b₃` that
do not belong to the leg in the direction 3. -/
theorem legsSize_eq_ncard : legsSize Λ = (excessBoxes Λ).ncard := by
  rw [legsSize, regularizedSize, finsum_congr fun c => (finite_slice_legs h0 c).2]
  exact (finsum_ncard_fiber (finite_excessBoxes h0).1 fun b : Box => (b 1 : ℤ) - b 2).2

/-- **The regularized number of the boxes of the legs** `(∅, Λ₂, Λ₃)` is
`∑_{(p,q) ∈ Λ₂} p + ∑_{(p,q) ∈ Λ₃} (q + 1)`, minus the number of the boxes that belong to both legs. -/
theorem legsSize_eq : legsSize Λ =
    ∑ x ∈ (Λ 1).cells, (x.1 : ℤ) + ∑ x ∈ (Λ 2).cells, ((x.2 : ℤ) + 1) - legsOverlap Λ := by
  have h := congrArg (Nat.cast : ℕ → ℤ) (finite_excessBoxes h0).2
  push_cast at h
  rw [legsSize_eq_ncard h0]
  linear_combination h

/-- Only finitely many slices contribute to the regularized number of the boxes of the legs. -/
private theorem finite_support_legsSize : (Function.support fun c : ℤ =>
    (((legs Λ).slice c).ncard : ℤ) - if 0 ≤ c then ((Λ 1).card : ℤ) else (Λ 2).card).Finite := by
  simp only [(finite_slice_legs h0 _).2]
  exact (finsum_ncard_fiber (finite_excessBoxes h0).1 fun b : Box => (b 1 : ℤ) - b 2).1

/-! ### Finite extensions -/

/-- The slices of a finite extension of the legs: the slice of the legs, and the added boxes in this slice. -/
private theorem ncard_slice_toBoxSet (T : SkewPartition (legs Λ)) (c : ℤ) : (T.toBoxSet.slice c).Finite ∧
    (T.toBoxSet.slice c).ncard =
      ((legs Λ).slice c).ncard + {b ∈ (T.added : Set Box) | (b 1 : ℤ) - b 2 = c}.ncard := by
  have e : T.toBoxSet.slice c = (legs Λ).slice c ∪ {b ∈ (T.added : Set Box) | (b 1 : ℤ) - b 2 = c} :=
    Set.ext fun b => or_and_right
  have h1 := (finite_slice_legs h0 c).1
  have h2 : {b ∈ (T.added : Set Box) | (b 1 : ℤ) - b 2 = c}.Finite := T.added.finite_toSet.subset fun _ h => h.1
  rw [e]
  exact ⟨h1.union h2, Set.ncard_union_eq (Set.disjoint_left.mpr fun b hb hb' => T.notMem b hb'.1 hb.1) h1 h2⟩

/-- **The regularized number of the boxes of a finite extension** `T` of the legs is the one of the legs plus the number
of the boxes of `T`. -/
theorem regularizedSize_toBoxSet (T : SkewPartition (legs Λ)) :
    T.toBoxSet.regularizedSize (Λ 1).card (Λ 2).card = legsSize Λ + T.size := by
  obtain ⟨h1, h2⟩ := finsum_ncard_fiber T.added.finite_toSet fun b : Box => (b 1 : ℤ) - b 2
  rw [Set.ncard_coe_finset] at h2
  rw [SkewPartition.size, ← h2, legsSize, regularizedSize, regularizedSize,
    ← finsum_add_distrib (finite_support_legsSize h0) h1]
  refine finsum_congr fun c => ?_
  rw [(ncard_slice_toBoxSet h0 T c).2]
  push_cast
  ring

/-! ### The cut -/

/-- The first of the outer legs and the first of the inner legs are empty, if the first leg is empty. -/
private theorem outerLegs_innerLegs_eq_bot (a : Box) : outerLegs Λ a 0 = ⊥ ∧ innerLegs Λ a 0 = ⊥ := by
  rw [outerLegs, innerLegs, h0]
  exact (parts_bot _ _).symm

/-- **The slices of the legs that are cut at the box `a`.** The boxes in the slice `c` are those of the outer legs, the
missing boxes, and the boxes `a + s` for the boxes `s` in the slice `c - (a₂ - a₃)` of the inner legs. -/
private theorem ncard_slice_cut (a : Box) (c : ℤ) : ((legs Λ).slice c).ncard = ((legs (outerLegs Λ a)).slice c).ncard +
    {b ∈ ((missingBoxes Λ a).added : Set Box) | (b 1 : ℤ) - b 2 = c}.ncard +
      ((legs (innerLegs Λ a)).slice (c - (a 1 - a 2))).ncard := by
  obtain ⟨h1, h2⟩ := outerLegs_innerLegs_eq_bot h0 a
  obtain ⟨h3, h4⟩ := ncard_slice_toBoxSet h1 (missingBoxes Λ a) c
  rw [toBoxSet_missingBoxes] at h3 h4
  have h5 := ((finite_slice_legs h2 (c - (a 1 - a 2))).1).image (a + ·)
  have e : (legs Λ).slice c =
      (legs Λ ⊓ avoiding a).slice c ∪ (a + ·) '' (legs (innerLegs Λ a)).slice (c - (a 1 - a 2)) := by
    refine Set.ext fun b => ⟨fun ⟨hb, hc⟩ => ?_, ?_⟩
    · by_cases h : a ≤ b
      · obtain ⟨s, rfl⟩ := exists_add_of_le h
        refine .inr ⟨s, ⟨mem_legs_innerLegs.mpr hb, ?_⟩, rfl⟩
        rw [Pi.add_apply, Pi.add_apply] at hc
        push_cast at hc
        linear_combination hc
      · exact .inl ⟨⟨hb, h⟩, hc⟩
    · rintro (⟨hb, hc⟩ | ⟨s, ⟨hs, hc⟩, rfl⟩)
      · exact ⟨hb.1, hc⟩
      · refine ⟨mem_legs_innerLegs.mp hs, ?_⟩
        change ((a 1 + s 1 : ℕ) : ℤ) - (a 2 + s 2 : ℕ) = c
        push_cast
        linear_combination hc
  rw [← h4, e, Set.ncard_union_eq (Set.disjoint_left.mpr ?_) h3 h5,
    Set.ncard_image_of_injective _ (add_right_injective a)]
  rintro _ ⟨hb, -⟩ ⟨s, -, rfl⟩
  exact hb.2 (le_add_of_nonneg_right zero_le)

/-- **The regularized number of the boxes of the legs that are cut at the box `a`** is the sum of the regularized
numbers for the outer legs and for the inner legs and of the number of the missing boxes, minus
`(a₂ - a₃)(|Λ₂''| - |Λ₃''|)`, where `Λ₂''` and `Λ₃''` are the inner legs. -/
theorem legsSize_cut (a : Box) : legsSize Λ = legsSize (outerLegs Λ a) + (missingBoxes Λ a).size +
    legsSize (innerLegs Λ a) - ((a 1 : ℤ) - a 2) * (((innerLegs Λ a 1).card : ℤ) - (innerLegs Λ a 2).card) := by
  obtain ⟨h1, h2⟩ := outerLegs_innerLegs_eq_bot h0 a
  let t : ℤ := a 1 - a 2
  -- the contributions of the slices, and the sums over the slices
  let f1 : ℤ → ℤ := fun c =>
    ((legs (outerLegs Λ a)).slice c).ncard - if 0 ≤ c then ((outerLegs Λ a 1).card : ℤ) else (outerLegs Λ a 2).card
  let f2 : ℤ → ℤ := fun c => {b ∈ ((missingBoxes Λ a).added : Set Box) | (b 1 : ℤ) - b 2 = c}.ncard
  let f3 : ℤ → ℤ := fun c =>
    ((legs (innerLegs Λ a)).slice c).ncard - if 0 ≤ c then ((innerLegs Λ a 1).card : ℤ) else (innerLegs Λ a 2).card
  let f4 : ℤ → ℤ := fun c => ((if t ≤ c then 1 else 0) - if 0 ≤ c then 1 else 0)
  let x : ℤ := (innerLegs Λ a 1).card - (innerLegs Λ a 2).card
  have g1 : f1.support.Finite := finite_support_legsSize h1
  obtain ⟨g2, e2⟩ : f2.support.Finite ∧ ∑ᶠ c, f2 c = (missingBoxes Λ a).size := by
    have h := finsum_ncard_fiber (missingBoxes Λ a).added.finite_toSet fun b : Box => (b 1 : ℤ) - b 2
    rwa [Set.ncard_coe_finset] at h
  have g3 : f3.support.Finite := finite_support_legsSize h2
  have g3' : (Function.support fun c => f3 (Equiv.subRight t c)).Finite :=
    g3.preimage (Equiv.subRight t).injective.injOn
  obtain ⟨g4, e4⟩ : f4.support.Finite ∧ ∑ᶠ c, f4 c = -t := finsum_step t
  have g4' : (Function.support fun c => f4 c * x).Finite := g4.subset fun c hc h => hc (by simp [h])
  have key : ∀ c, (((legs Λ).slice c).ncard : ℤ) - (if 0 ≤ c then ((Λ 1).card : ℤ) else (Λ 2).card) =
      f1 c + f2 c + f3 (Equiv.subRight t c) + f4 c * x := fun c => by
    have h3 : ((Λ 1).card : ℤ) = (outerLegs Λ a 1).card + (innerLegs Λ a 1).card :=
      mod_cast (card_outerPart_add_card_innerPart (Λ 1) (a (1 + 1)) (a (1 + 2))).symm
    have h4 : ((Λ 2).card : ℤ) = (outerLegs Λ a 2).card + (innerLegs Λ a 2).card :=
      mod_cast (card_outerPart_add_card_innerPart (Λ 2) (a (2 + 1)) (a (2 + 2))).symm
    have h5 : (0 ≤ c - t) = (t ≤ c) := propext sub_nonneg
    simp only [f1, f2, f3, f4, x, t, ncard_slice_cut h0 a c, h3, h4, h5, Equiv.subRight_apply]
    push_cast
    split_ifs <;> ring
  rw [legsSize, regularizedSize, finsum_congr key, finsum_add_distrib ((g1.union g2).union g3' |>.subset ?_) g4',
    finsum_add_distrib ((g1.union g2).subset ?_) g3', finsum_add_distrib g1 g2, finsum_comp_equiv (Equiv.subRight t),
    ← finsum_mul, e2, e4]
  · change legsSize (outerLegs Λ a) + _ + legsSize (innerLegs Λ a) + _ = _
    ring
  · exact Function.support_add f1 f2
  · exact (Function.support_add (fun c => f1 c + f2 c) _).trans
      (Set.union_subset_union_left _ (Function.support_add f1 f2))

/-! ### The conformal weight -/

/-- **The conformal weight and the regularized number of boxes.** Let the first Young diagram be empty, and let
`σ₃ ≠ 0` and `2 ≠ 0` in the field `K`. The conformal weight of the module of the legs `Λ` at the level `ψ` is

    w_Λ + ∑_{(p,q) ∈ Λ₂} ((1 + λ₂)/2 + (p - q)ε₁/ε₂) - ∑_{(p,q) ∈ Λ₃} ((1 - λ₃)/2 + (p - q)ε₁/ε₃),

with `λᵢ = -σ₃ψ/εᵢ`. -/
theorem legsWeight_eq_legsSize_add {K : Type*} [Field K] (h20 : (2 : K) ≠ 0) {ε₁ ε₂ : K} (hσ : sigma₃ ε₁ ε₂ ≠ 0)
    (ψ : K) : legsWeight ε₁ ε₂ ψ Λ = legsSize Λ +
      ∑ x ∈ (Λ 1).cells, ((1 - ψ * sigma₃ ε₁ ε₂ / ε₂) / 2 + ((x.1 : K) - x.2) * ε₁ / ε₂) -
        ∑ x ∈ (Λ 2).cells, ((1 + ψ * sigma₃ ε₁ ε₂ / eps₃ ε₁ ε₂) / 2 + ((x.1 : K) - x.2) * ε₁ / eps₃ ε₁ ε₂) := by
  obtain ⟨⟨-, h2⟩, h3⟩ : (ε₁ ≠ 0 ∧ ε₂ ≠ 0) ∧ eps₃ ε₁ ε₂ ≠ 0 := by simpa [sigma₃] using hσ
  have e : ε₁ = -ε₂ - eps₃ ε₁ ε₂ := by rw [eps₃]; ring
  -- the contributions of the cells of the two Young diagrams
  have key1 : ∀ x : ℕ × ℕ, (1 - ψ * sigma₃ ε₁ ε₂ / ε₂) / 2 - (x.1 * eps₃ ε₁ ε₂ + x.2 * ε₁) / ε₂ =
      x.1 + ((1 - ψ * sigma₃ ε₁ ε₂ / ε₂) / 2 + ((x.1 : K) - x.2) * ε₁ / ε₂) := fun x => by
    have h : ((x.1 : K) - x.2) * ε₁ / ε₂ = -(x.1 * eps₃ ε₁ ε₂ + x.2 * ε₁) / ε₂ - x.1 := by
      field_simp
      linear_combination (x.1 : K) * e
    rw [h]
    ring
  have key2 : ∀ x : ℕ × ℕ, (1 - ψ * sigma₃ ε₁ ε₂ / eps₃ ε₁ ε₂) / 2 - (x.1 * ε₁ + x.2 * ε₂) / eps₃ ε₁ ε₂ =
      (x.2 + 1) - ((1 + ψ * sigma₃ ε₁ ε₂ / eps₃ ε₁ ε₂) / 2 + ((x.1 : K) - x.2) * ε₁ / eps₃ ε₁ ε₂) := fun x => by
    have h : ((x.1 : K) - x.2) * ε₁ / eps₃ ε₁ ε₂ = (x.1 * ε₁ + x.2 * ε₂) / eps₃ ε₁ ε₂ + x.2 := by
      field_simp
      linear_combination -(x.2 : K) * e
    rw [h]
    field_simp
    ring
  rw [legsSize_eq h0, legsWeight, Fin.sum_univ_three, h0, YoungDiagram.cells_bot, Finset.sum_empty, zero_add]
  simp only [(by decide : (1 : Fin 3) + 1 = 2), (by decide : (1 : Fin 3) + 2 = 0), (by decide : (2 : Fin 3) + 1 = 0),
    (by decide : (2 : Fin 3) + 2 = 1), Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, key1, key2,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  push_cast
  ring

omit h0

/-- The charge of the module of the legs `Λ` is the sum of the charges for the outer legs and for the inner legs. -/
theorem legsCharge_cut {K : Type*} [Field K] (ε₁ ε₂ : K) (Λ : Fin 3 → YoungDiagram) (a : Box) :
    legsCharge ε₁ ε₂ Λ = legsCharge ε₁ ε₂ (outerLegs Λ a) + legsCharge ε₁ ε₂ (innerLegs Λ a) := by
  have h : ∀ i, ((Λ i).cells.card : K) = (outerLegs Λ a i).cells.card + (innerLegs Λ a i).cells.card := fun i => by
    rw [← Nat.cast_add]
    exact congrArg _ (card_outerPart_add_card_innerPart (Λ i) (a (i + 1)) (a (i + 2))).symm
  simp only [legsCharge, h, add_div, Finset.sum_add_distrib, neg_add]

/-- **The conformal weight of the module of the legs that are cut at the box `a`.** Let `ε₁`, `ε₂` be linearly
independent over `ℚ`, let `σ₃ψ = -h_a`, and let `χ` be a level. The conformal weight for `Λ` at the level `ψ + χ` is

    h_outer + h_inner + (σ₃/2)(χ q_outer - ψ q_inner) + (number of the missing boxes),

where `h_outer`, `q_outer` are the conformal weight and the charge for the outer legs at the level `ψ`, and `h_inner`,
`q_inner` are those for the inner legs at the level `χ`. The sum of the first three terms is the eigenvalue of `L₀` on
the tensor product of the two highest weight vectors (`modeL_tmul`). -/
theorem legsWeight_cut {K : Type*} [Field K] [Algebra ℚ K] {ε₁ ε₂ : K} (hε : LinearIndependent ℚ ![ε₁, ε₂])
    (Λ : Fin 3 → YoungDiagram) {a : Box} {ψ : K} (hψ : sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ a = 0) (χ : K) :
    legsWeight ε₁ ε₂ (ψ + χ) Λ = legsWeight ε₁ ε₂ ψ (outerLegs Λ a) + legsWeight ε₁ ε₂ χ (innerLegs Λ a) +
      sigma₃ ε₁ ε₂ * (χ * legsCharge ε₁ ε₂ (outerLegs Λ a) - ψ * legsCharge ε₁ ε₂ (innerLegs Λ a)) / 2 +
        (missingBoxes Λ a).size := by
  have _ : CharZero K := algebraRat.charZero K
  have hσ := sigma₃_ne_zero_of_independent hε
  have h20 : (2 : K) ≠ 0 := two_ne_zero
  -- compare the eigenvalues of `ψ₂` for the two sides of `mulSeq_legsSeq`
  have h := congrFun (mulSeq_legsSeq hε Λ hψ χ) 2
  obtain ⟨e0, e1, e2⟩ := Yangian.boxPsi_low hσ (legsSeq ε₁ ε₂ ψ (outerLegs Λ a)) ((missingBoxes Λ a).weights ε₁ ε₂)
  simp only [GeneratingFunctions.mulSeq, GeneratingFunctions.shiftSeq, Finset.sum_range_succ, Finset.sum_range_zero, e0,
    e1, e2, SkewPartition.card_weights, legsSeq_zero hσ, legsSeq_one _ _ hσ, legsSeq_two _ _ hσ h20] at h
  simp at h
  refine mul_left_cancel₀ h20 ?_
  field_simp
  linear_combination -h

end W1Infinity
