module

public import W1Infinity.Boxes.Flow.FlowSlices
public import W1Infinity.Boxes.Legs.LegWeights

/-!
# The number of the boxes of a plane partition with three legs

Let `ν`, `l` and `m` be Young diagrams, and let `S` be a chain of slices `κ_c`, `c ∈ ℤ`, for the legs `ν`, `l`, `mᵗ`
(`SliceChain`). The set of boxes of `S` has these asymptotic Young diagrams. So it is the set `legs ∪ T` for a finite
set `T` of boxes outside of the legs. This file expresses the number `|T|` by the numbers `|κ_c|` of the cells of the
diagrams.

* `SliceChain.size_add`: let `B` be a natural number with `κ_c = l` for `c ≤ -B` and `κ_c = m` for `c ≥ B`, such that
  the three Young diagrams have at most `B` rows and `ν` has at most `B` columns. Then

      |T| + ∑_{(r,s) ∈ l} (r + B + 1) + ∑_{(r,s) ∈ m} (r + B) = ∑_{-B ≤ c < B} |κ_c| + (overlap).

  The overlap of the legs (`legsOverlap`) is a sum over all boxes: a box that belongs to `k ≥ 2` of the three legs
  contributes `k - 1`.

*Proof.* Consider the slices `-B ≤ c < B`. The number `|κ_c|` is the number of the boxes `b` with `b₃ - b₂ = c` that
belong to `legs ∪ T` but not to the leg `ν`. The boxes over the cell `(r, s)` of `l` are the boxes `(s, b₂, r)`,
`b₂ = 0, 1, 2, …`, and `r + B + 1` of them satisfy `r - b₂ ≥ -B`. The condition `r - b₂ < B` holds for all of them. The
boxes over the cell `(r, s)` of `m` are the boxes `(s, r, b₃)`, `b₃ = 0, 1, 2, …`, and `r + B` of them satisfy
`b₃ - r < B`. The condition `b₃ - r ≥ -B` holds for all of them. So all terms of the formula are numbers of boxes, and
it is sufficient to compare the contributions of every box `b` to the two sides.

A box that lies in one of the slices `-B ≤ c < B`, does not belong to `ν` and belongs to `k ≥ 1` of the other two legs
contributes `k` to the left side and `1 + (k - 1)` to the right side. A box that belongs to `ν` and to `k` of the other
two legs contributes `k` to both sides. A box of `T` contributes one to both sides. In the slices `c < -B` the set
`legs ∪ T` is the leg `l`, and in the slices `c ≥ B` it is the leg `mᵗ`. So the boxes in these slices do not contribute.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools

variable {ν l m : YoungDiagram}

/-- The number of the elements of a finite set, written as an infinite sum with finitely many nonzero terms. -/
private theorem finsum_indicator {α : Type*} [DecidableEq α] (s : Finset α) :
    (Function.support fun b => if b ∈ s then 1 else 0).Finite ∧ ∑ᶠ b, (if b ∈ s then 1 else 0) = s.card := by
  have h : (Function.support fun b => if b ∈ s then 1 else 0) ⊆ s := fun b hb => by simpa using hb
  refine ⟨s.finite_toSet.subset h, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ h, Finset.sum_ite_mem, Finset.inter_self, Finset.card_eq_sum_ones]

/-! ### The boxes of finitely many slices -/

/-- The boxes outside of the leg `ν` in the slices `-B ≤ c < B` of the set of boxes of a chain. -/
private def sliceBoxes (S : SliceChain ν l m) (B : ℕ) : Finset Box :=
  ((Finset.range (2 * B)).sigma fun k => (S (k - B)).cells).map
    ⟨fun s => legSliceBox ν (s.1 - B) s.2, fun s s' h => by
      obtain ⟨h1, h2⟩ := legSliceBox_inj.mp h
      exact Sigma.ext (by omega) (heq_of_eq h2)⟩

/-- The boxes outside of the leg `ν` in the slices `-B ≤ c < B`. -/
private theorem mem_sliceBoxes {S : SliceChain ν l m} {B : ℕ} {b : Box} : b ∈ sliceBoxes S B ↔ (b 1, b 2) ∉ ν ∧
    (b 1 - exitRow ν (b 2 - b 1), b 0) ∈ S (b 2 - b 1) ∧ -(B : ℤ) ≤ b 2 - b 1 ∧ (b 2 : ℤ) - b 1 < B := by
  rw [sliceBoxes, Finset.mem_map]
  constructor
  · rintro ⟨⟨k, x⟩, h1, h2⟩
    obtain ⟨h1, h1'⟩ := Finset.mem_sigma.mp h1
    obtain ⟨h3, h4, h5⟩ := legSliceBox_eq_iff.mp (h2 : legSliceBox ν (k - B) x = b)
    dsimp only at h1 h1' h4 h5
    rw [Finset.mem_range] at h1
    rw [YoungDiagram.mem_cells, ← h5, ← h4] at h1'
    exact ⟨h3, h1', by omega, by omega⟩
  · rintro ⟨h1, h2, h3, h4⟩
    have e : (((b 2 : ℤ) - b 1 + B).toNat : ℤ) - B = b 2 - b 1 := by omega
    refine ⟨⟨((b 2 : ℤ) - b 1 + B).toNat, (b 1 - exitRow ν (b 2 - b 1), b 0)⟩, Finset.mem_sigma.mpr
      ⟨Finset.mem_range.mpr (by dsimp only; omega), (YoungDiagram.mem_cells _).mpr ?_⟩, ?_⟩
    · rwa [e]
    · exact legSliceBox_eq_iff.mpr ⟨h1, e.symm, by dsimp only; rw [e]⟩

/-- The number of the boxes outside of the leg `ν` in the slices `-B ≤ c < B` is the sum of the numbers `|κ_c|`. -/
private theorem card_sliceBoxes (S : SliceChain ν l m) (B : ℕ) :
    (sliceBoxes S B).card = ∑ k ∈ Finset.range (2 * B), (S (k - B)).card := by
  rw [sliceBoxes, Finset.card_map, Finset.card_sigma]

/-! ### The number of the boxes outside of the legs -/

/-- **The contributions of one box** to the two sides of the formula `SliceChain.size_add`. The letters stand for the
following statements about a box `b` in the slice `c = b₃ - b₂`: it belongs to the leg `ν` (`N`), to the leg `l` (`P`),
to the leg `mᵗ` (`Q`); its cell belongs to the diagram `κ_c` (`X`); `c ≥ -B` (`A`); `c < B` (`C`). -/
private theorem count_box {N P Q X A C : Prop} [Decidable N] [Decidable P] [Decidable Q] [Decidable X] [Decidable A]
    [Decidable C] (h0 : N ∨ P ∨ Q → N ∨ X) (h1 : N → A ∧ C) (h2 : P → C) (h3 : Q → A) (h4 : ¬A → (X ↔ P))
    (h5 : ¬C → (X ↔ Q)) : (if (N ∨ X) ∧ ¬(N ∨ P ∨ Q) then 1 else 0) + (if P ∧ A then 1 else 0) +
      (if Q ∧ C then 1 else 0) = (if ¬N ∧ X ∧ A ∧ C then 1 else 0) +
        ((if N then 1 else 0) + (if P then 1 else 0) + (if Q then 1 else 0) - 1) := by
  by_cases hN : N <;> by_cases hP : P <;> by_cases hQ : Q <;> by_cases hX : X <;> by_cases hA : A <;>
    by_cases hC : C <;> simp_all

/-- **The number of the boxes outside of the legs.** Let `T` be the extension of the legs `ν`, `l`, `mᵗ` that belongs to
a chain of slices `κ_c`. Suppose that `κ_c = l` for `c ≤ -B` and `κ_c = m` for `c ≥ B`, that the Young diagrams `ν`,
`l`, `m` have at most `B` rows, and that `ν` has at most `B` columns. Then
`|T| + ∑_{(r,s) ∈ l} (r + B + 1) + ∑_{(r,s) ∈ m} (r + B)` is the sum of the numbers `|κ_c|` for `-B ≤ c < B` plus the
overlap of the legs. The summation variable in Lean is `k = c + B`. -/
theorem SliceChain.size_add (S : SliceChain ν l m) {T : SkewPartition (legs ![ν, l, m.transpose])}
    (hT : T.toBoxSet = S.boxSet) {B : ℕ} (hl : ∀ c, c ≤ -(B : ℤ) → S c = l) (hm : ∀ c, (B : ℤ) ≤ c → S c = m)
    (hB : ν.colLen 0 ≤ B ∧ ν.rowLen 0 ≤ B ∧ l.colLen 0 ≤ B ∧ m.colLen 0 ≤ B) :
    T.size + ∑ x ∈ l.cells, (x.1 + B + 1) + ∑ x ∈ m.cells, (x.1 + B) =
      ∑ k ∈ Finset.range (2 * B), (S (k - B)).card + legsOverlap ![ν, l, m.transpose] := by
  classical
  obtain ⟨hB1, hB2, hB3, hB4⟩ := hB
  obtain ⟨f1, e1⟩ := finsum_indicator T.added
  obtain ⟨f2, e2⟩ := finsum_boxes_over 1 l fun x => x.1 + B + 1
  obtain ⟨f3, e3⟩ := finsum_boxes_over 2 m.transpose fun x => x.2 + B
  obtain ⟨f4, e4⟩ := finsum_indicator (sliceBoxes S B)
  have hc : ∀ {μ : YoungDiagram} {i j : ℕ}, (i, j) ∈ μ → i < μ.colLen 0 ∧ j < μ.rowLen 0 := fun h =>
    ⟨YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.up_left_mem _ le_rfl (Nat.zero_le _) h),
      YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.up_left_mem _ (Nat.zero_le _) le_rfl h)⟩
  -- the contributions of one box
  have key : ∀ b : Box, (if b ∈ T.added then 1 else 0) +
      (if (b (1 + 1), b (1 + 2)) ∈ l ∧ b 1 < (b (1 + 1), b (1 + 2)).1 + B + 1 then 1 else 0) +
        (if (b (2 + 1), b (2 + 2)) ∈ m.transpose ∧ b 2 < (b (2 + 1), b (2 + 2)).2 + B then 1 else 0) =
      (if b ∈ sliceBoxes S B then 1 else 0) +
        ((Finset.univ.filter fun i : Fin 3 => (b (i + 1), b (i + 2)) ∈ ![ν, l, m.transpose] i).card - 1) := by
    intro b
    simp only [Finset.card_filter, Fin.sum_univ_three, mem_sliceBoxes, SkewPartition.mem_added, hT, S.mem_boxSet,
      mem_legs_iff, YoungDiagram.mem_transpose, Prod.swap_prod_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, (by decide : (0 : Fin 3) + 1 = 1), (by decide : (0 : Fin 3) + 2 = 2),
      (by decide : (1 : Fin 3) + 1 = 2), (by decide : (1 : Fin 3) + 2 = 0), (by decide : (2 : Fin 3) + 1 = 0),
      (by decide : (2 : Fin 3) + 2 = 1)]
    -- all boxes of the legs belong to the set of boxes of the chain
    have h0 : b ∈ (legs ![ν, l, m.transpose]).boxes → b ∈ S.boxSet.boxes := fun h => hT ▸ Or.inl h
    simp only [S.mem_boxSet, mem_legs_iff, YoungDiagram.mem_transpose, Prod.swap_prod_mk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h0
    -- the slices that meet the legs
    have h1 : (b 1, b 2) ∈ ν → -(B : ℤ) ≤ b 2 - b 1 ∧ (b 2 : ℤ) - b 1 < B := fun h => by have := hc h; omega
    have h2 : (b 2, b 0) ∈ l → (b 2 : ℤ) - b 1 < B := fun h => by have := hc h; omega
    have h3 : (b 1, b 0) ∈ m → -(B : ℤ) ≤ b 2 - b 1 := fun h => by have := hc h; omega
    -- the slices `c < -B` consist of boxes of the leg `l`, and the slices `c ≥ B` of boxes of the leg `mᵗ`
    have h4 : ¬-(B : ℤ) ≤ b 2 - b 1 →
        ((b 1 - exitRow ν (b 2 - b 1), b 0) ∈ S (b 2 - b 1) ↔ (b 2, b 0) ∈ l) := fun h => by
      have := exitRow_of_colLen_le (ν := ν) (c := b 2 - b 1) (by omega)
      rw [hl _ (by omega), show b 1 - exitRow ν (b 2 - b 1) = b 2 by omega]
    have h5 : ¬(b 2 : ℤ) - b 1 < B →
        ((b 1 - exitRow ν (b 2 - b 1), b 0) ∈ S (b 2 - b 1) ↔ (b 1, b 0) ∈ m) := fun h => by
      rw [hm _ (by omega), exitRow_of_rowLen_le (by omega), Nat.sub_zero]
    have h6 : b 1 < b 2 + B + 1 ↔ -(B : ℤ) ≤ b 2 - b 1 := by omega
    have h7 : b 2 < b 1 + B ↔ (b 2 : ℤ) - b 1 < B := by omega
    simp only [h6, h7]
    exact count_box h0 h1 h2 h3 h4 h5
  have f5 : (Function.support fun b : Box =>
      (Finset.univ.filter fun i : Fin 3 => (b (i + 1), b (i + 2)) ∈ ![ν, l, m.transpose] i).card - 1).Finite :=
    ((f1.union f2).union f3).subset fun b hb => by
      by_contra h
      have h1 := key b
      simp only [Set.mem_union, Function.mem_support, not_or, not_not] at h hb
      rw [h.1.1, h.1.2, h.2] at h1
      omega
  -- the sum over all boxes
  have e5 : ∑ x ∈ m.cells, (x.1 + B) = ∑ x ∈ m.transpose.cells, (x.2 + B) := by
    rw [sum_cells_transpose]
    rfl
  rw [← card_sliceBoxes, SkewPartition.size, ← e1, ← e2, ← e4, legsOverlap, ← finsum_add_distrib f1 f2, e5, ← e3,
    ← finsum_add_distrib ((f1.union f2).subset (Function.support_add _ _)) f3, ← finsum_add_distrib f4 f5]
  exact finsum_congr key

end W1Infinity
