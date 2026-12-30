module

public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Young diagrams: cuts and horizontal strips

A Young diagram is a finite set of cells `(row, column)` that contains with a cell all cells above it and to the left of
it. Rows and columns are counted from zero. `μ.rowLen i` is the length of the row `i` of `μ`, `μ.colLen j` is the length
of the column `j`, and `μ.card` is the number of the cells. The empty Young diagram is `⊥`.

**Cuts.** A pair `(m, n)` cuts a Young diagram `μ` into two parts.

* `innerPart μ m n`: the cells `(p, q)` of `μ` with `p ≥ m` and `q ≥ n`, moved by `-(m, n)`. This is the diagram that is
  left if one removes the first `m` rows and the first `n` columns.
* `outerPart μ m n`: the other cells of `μ`, that is, those in the first `m` rows and those in the first `n` columns.
* `sum_outerPart_add_sum_innerPart`, `card_outerPart_add_card_innerPart`: a sum over the cells of `μ` is the sum over
  the cells of the two parts. So the numbers of the cells add up. The special cases `sum_cells_row` and `sum_cells_col`
  separate the first row and the first column.
* `exists_innerPart_eq`: every Young diagram arises by the removal of the first row from a Young diagram whose first row
  has a given length, if this length is not smaller than the one of the first row of the original diagram.

**Horizontal strips.**

* `IsHorizontalStrip r s`: the difference `s/r` of two Young diagrams is a horizontal strip, that is, `r ⊆ s`, and every
  column of `s` has at most one cell that does not belong to `r`.
* `isHorizontalStrip_iff_rowLen`: in terms of the lengths of the rows this means `s_{i+1} ≤ r_i ≤ s_i` for all `i`.
* `isHorizontalStrip_iff_mem`: it also means that `r ⊆ s`, and that for every cell of `s` outside of the first row the
  cell above it belongs to `r`.

*Source.* Horizontal strips: I. G. Macdonald, *Symmetric functions and Hall polynomials*, second edition, Oxford
University Press, 1995, Chapter I, Section 1. The condition on the lengths of the rows is (0.2) in J. Bouttier,
arXiv:1912.06855.
-/

@[expose] public section

namespace VertexAlgebraTools

/-! ### Rows and columns -/

section Lengths

variable {μ ν : YoungDiagram}

/-- A Young diagram is contained in another one if and only if its rows are not longer. -/
theorem youngDiagram_le_iff_rowLen : μ ≤ ν ↔ ∀ i, μ.rowLen i ≤ ν.rowLen i := by
  refine ⟨fun h i => not_lt.mp fun h' => ?_, fun h x hx => ?_⟩
  · exact lt_irrefl _ (YoungDiagram.mem_iff_lt_rowLen.mp (h (YoungDiagram.mem_iff_lt_rowLen.mpr h')))
  · exact YoungDiagram.mem_iff_lt_rowLen.mpr ((YoungDiagram.mem_iff_lt_rowLen.mp hx).trans_le (h _))

/-- The number of the cells of a Young diagram is the sum of the lengths of its columns. The sum is over the columns
`p < P`, where `P` is at least the length of the first row. -/
theorem youngDiagram_card_eq_sum_colLen {P : ℕ} (h : μ.rowLen 0 ≤ P) : μ.card = ∑ p ∈ Finset.range P, μ.colLen p := by
  rw [YoungDiagram.card, Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.range P) fun x hx =>
    Finset.mem_coe.mpr (Finset.mem_range.mpr
      ((YoungDiagram.mem_iff_lt_rowLen.mp (μ.up_left_mem (Nat.zero_le _) le_rfl hx)).trans_le h))]
  exact Finset.sum_congr rfl fun p _ => (μ.colLen_eq_card).symm

/-- The rows of the empty Young diagram have the length zero. -/
theorem rowLen_bot (i : ℕ) : (⊥ : YoungDiagram).rowLen i = 0 :=
  Nat.eq_zero_of_not_pos fun h => YoungDiagram.notMem_bot _ (YoungDiagram.mem_iff_lt_rowLen.mpr h)

/-- The columns of the empty Young diagram have the length zero. -/
theorem colLen_bot (j : ℕ) : (⊥ : YoungDiagram).colLen j = 0 :=
  Nat.eq_zero_of_not_pos fun h => YoungDiagram.notMem_bot _ (YoungDiagram.mem_iff_lt_colLen.mpr h)

/-- The transposed empty Young diagram is empty. -/
theorem transpose_bot : (⊥ : YoungDiagram).transpose = ⊥ := SetLike.ext fun x => iff_of_false
  (fun hx => YoungDiagram.notMem_bot x.swap (YoungDiagram.mem_transpose.mp hx)) (YoungDiagram.notMem_bot x)

/-- A sum over the cells of the transposed Young diagram is the sum over the cells of the Young diagram with exchanged
coordinates. -/
theorem sum_cells_transpose {M : Type*} [AddCommMonoid M] (m : YoungDiagram) (f : ℕ × ℕ → M) :
    ∑ x ∈ m.transpose.cells, f x = ∑ x ∈ m.cells, f x.swap :=
  Finset.sum_nbij' Prod.swap Prod.swap (fun _ h => YoungDiagram.mem_transpose.mp h)
    (fun x h => YoungDiagram.mem_transpose.mpr (by rwa [Prod.swap_swap])) (fun _ _ => Prod.swap_swap _)
    (fun _ _ => Prod.swap_swap _) fun _ _ => by rw [Prod.swap_swap]

end Lengths

/-! ### Cutting a Young diagram -/

section Cuts

variable (μ : YoungDiagram) (m n : ℕ) {x : ℕ × ℕ}

/-- **The inner part** of the Young diagram `μ` for the cut at `(m, n)`: the cells `(p, q)` of `μ` with `p ≥ m` and
`q ≥ n`, moved by `-(m, n)`. A cell `(p, q)` belongs to this Young diagram if `(p + m, q + n)` belongs to `μ`. -/
def innerPart : YoungDiagram where
  cells := (μ.cells.image fun x => (x.1 - m, x.2 - n)).filter fun x => (x.1 + m, x.2 + n) ∈ μ
  isLowerSet := fun x y h hx => by
    have h1 := μ.up_left_mem (Nat.add_le_add_right h.1 m) (Nat.add_le_add_right h.2 n) (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨_, h1, by simp⟩, h1⟩

/-- **The outer part** of the Young diagram `μ` for the cut at `(m, n)`: the cells `(p, q)` of `μ` except those with
`p ≥ m` and `q ≥ n`. -/
def outerPart : YoungDiagram where
  cells := μ.cells.filter fun x => ¬(m ≤ x.1 ∧ n ≤ x.2)
  isLowerSet := fun x y h hx => by
    rw [Finset.mem_coe, Finset.mem_filter, YoungDiagram.mem_cells] at hx ⊢
    exact ⟨μ.up_left_mem h.1 h.2 hx.1, fun h' => hx.2 ⟨h'.1.trans h.1, h'.2.trans h.2⟩⟩

variable {μ m n}

/-- The cells of the inner part. -/
theorem mem_innerPart : x ∈ innerPart μ m n ↔ (x.1 + m, x.2 + n) ∈ μ :=
  ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨_, h, by simp⟩, h⟩⟩

/-- The cells of the outer part. -/
theorem mem_outerPart : x ∈ outerPart μ m n ↔ x ∈ μ ∧ ¬(m ≤ x.1 ∧ n ≤ x.2) := Finset.mem_filter

variable (μ m n)

/-- A sum over the cells of a Young diagram is the sum over the cells of the two parts. -/
theorem sum_outerPart_add_sum_innerPart {A : Type*} [AddCommMonoid A] (f : ℕ × ℕ → A) :
    ∑ x ∈ (outerPart μ m n).cells, f x + ∑ x ∈ (innerPart μ m n).cells, f (x + (m, n)) = ∑ x ∈ μ.cells, f x := by
  rw [← Finset.sum_filter_not_add_sum_filter μ.cells (fun x => m ≤ x.1 ∧ n ≤ x.2) f]
  refine congrArg _ (Finset.sum_nbij' (· + (m, n)) (fun x => (x.1 - m, x.2 - n)) (fun x hx => ?_) (fun x hx => ?_)
    (fun x _ => ?_) (fun x hx => ?_) fun _ _ => rfl)
  · exact Finset.mem_filter.mpr ⟨mem_innerPart.mp hx, Nat.le_add_left _ _, Nat.le_add_left _ _⟩
  · obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp hx
    exact mem_innerPart.mpr (by rwa [Nat.sub_add_cancel h2, Nat.sub_add_cancel h3])
  · exact Prod.ext (Nat.add_sub_cancel _ _) (Nat.add_sub_cancel _ _)
  · obtain ⟨-, h2, h3⟩ := Finset.mem_filter.mp hx
    exact Prod.ext (Nat.sub_add_cancel h2) (Nat.sub_add_cancel h3)

/-- The number of the cells is the sum of the numbers for the two parts. -/
theorem card_outerPart_add_card_innerPart : (outerPart μ m n).card + (innerPart μ m n).card = μ.card := by
  simpa only [YoungDiagram.card, Finset.card_eq_sum_ones] using
    sum_outerPart_add_sum_innerPart μ m n fun _ => (1 : ℕ)

/-- A sum over the cells of a Young diagram is the sum over the first row plus the sum over the diagram without this
row, whose cells `(r, s)` are the cells `(r + 1, s)` of the given diagram. -/
theorem sum_cells_row {A : Type*} [AddCommMonoid A] (f : ℕ × ℕ → A) : ∑ x ∈ μ.cells, f x =
    ∑ s ∈ Finset.range (μ.rowLen 0), f (0, s) + ∑ x ∈ (innerPart μ 1 0).cells, f (x.1 + 1, x.2) := by
  have h : (outerPart μ 1 0).cells = μ.row 0 := Finset.ext fun x => by
    rw [YoungDiagram.mem_row_iff, YoungDiagram.mem_cells, mem_outerPart]
    exact and_congr_right fun _ => by omega
  rw [← sum_outerPart_add_sum_innerPart μ 1 0 f, h, YoungDiagram.row_eq_prod, Finset.sum_product, Finset.sum_singleton]
  rfl

/-- A sum over the cells of a Young diagram is the sum over the first column plus the sum over the diagram without this
column, whose cells `(r, s)` are the cells `(r, s + 1)` of the given diagram. -/
theorem sum_cells_col {A : Type*} [AddCommMonoid A] (f : ℕ × ℕ → A) : ∑ x ∈ μ.cells, f x =
    ∑ r ∈ Finset.range (μ.colLen 0), f (r, 0) + ∑ x ∈ (innerPart μ 0 1).cells, f (x.1, x.2 + 1) := by
  have h : (outerPart μ 0 1).cells = μ.col 0 := Finset.ext fun x => by
    rw [YoungDiagram.mem_col_iff, YoungDiagram.mem_cells, mem_outerPart]
    exact and_congr_right fun _ => by omega
  rw [← sum_outerPart_add_sum_innerPart μ 0 1 f, h, YoungDiagram.col_eq_prod, Finset.sum_product_right,
    Finset.sum_singleton]
  rfl

/-- The inner part of the transposed Young diagram. -/
theorem innerPart_transpose : innerPart μ.transpose m n = (innerPart μ n m).transpose :=
  SetLike.ext fun x => by simp only [mem_innerPart, YoungDiagram.mem_transpose, Prod.swap]

/-- The outer part of the transposed Young diagram. -/
theorem outerPart_transpose : outerPart μ.transpose m n = (outerPart μ n m).transpose :=
  SetLike.ext fun x => by
    simp only [mem_outerPart, YoungDiagram.mem_transpose, Prod.swap, and_comm (a := m ≤ _)]

/-- The two parts of the empty Young diagram are empty. -/
theorem parts_bot : innerPart ⊥ m n = ⊥ ∧ outerPart ⊥ m n = ⊥ :=
  ⟨SetLike.ext fun x => by simp [mem_innerPart], SetLike.ext fun x => by simp [mem_outerPart]⟩

/-- The rows of the inner part: `m` rows and the first `n` cells of the other rows are removed. -/
theorem rowLen_innerPart (i : ℕ) : (innerPart μ m n).rowLen i = μ.rowLen (i + m) - n := by
  refine eq_of_forall_lt_iff fun j => ?_
  rw [← YoungDiagram.mem_iff_lt_rowLen, mem_innerPart, YoungDiagram.mem_iff_lt_rowLen]
  exact Nat.lt_sub_iff_add_lt.symm

/-- The columns of the inner part: `n` columns and the first `m` cells of the other columns are removed. -/
theorem colLen_innerPart (j : ℕ) : (innerPart μ m n).colLen j = μ.colLen (j + n) - m := by
  refine eq_of_forall_lt_iff fun i => ?_
  rw [← YoungDiagram.mem_iff_lt_colLen, mem_innerPart, YoungDiagram.mem_iff_lt_colLen]
  exact Nat.lt_sub_iff_add_lt.symm

variable {μ} {p q : ℕ}

/-- A Young diagram that does not contain the cell `(p, q)` is its own outer part for the cut at this cell. -/
theorem outerPart_of_notMem (h : (p, q) ∉ μ) : outerPart μ p q = μ := SetLike.ext fun _ =>
  mem_outerPart.trans (and_iff_left_of_imp fun hx h1 => h (μ.up_left_mem h1.1 h1.2 hx))

/-- The inner part is empty if and only if the Young diagram does not contain the cell of the cut. -/
theorem innerPart_eq_bot_iff : innerPart μ p q = ⊥ ↔ (p, q) ∉ μ := by
  refine ⟨fun h hx => YoungDiagram.notMem_bot (0, 0) (h ▸ mem_innerPart.mpr (by rwa [zero_add, zero_add])), fun h =>
    SetLike.ext fun x => iff_of_false (fun hx => h ?_) (YoungDiagram.notMem_bot x)⟩
  exact μ.up_left_mem (Nat.le_add_left _ _) (Nat.le_add_left _ _) (mem_innerPart.mp hx)

/-- For a Young diagram that does not contain the cell `(p, q)` the inner part for the cut at this cell is empty. -/
theorem innerPart_of_notMem (h : (p, q) ∉ μ) : innerPart μ p q = ⊥ := innerPart_eq_bot_iff.mpr h

/-- The outer part for the cut at the cell `(0, 0)` is empty. -/
theorem outerPart_zero : outerPart μ 0 0 = ⊥ := SetLike.ext fun x =>
  iff_of_false (fun hx => (mem_outerPart.mp hx).2 ⟨Nat.zero_le _, Nat.zero_le _⟩) (YoungDiagram.notMem_bot x)

/-- The inner part for the cut at the cell `(0, 0)` is the Young diagram itself. -/
theorem innerPart_zero : innerPart μ 0 0 = μ := SetLike.ext fun _ => mem_innerPart

/-- If one removes `r` rows and `s` columns and then `r'` rows and `s'` columns, then one removes `r + r'` rows and
`s + s'` columns. -/
theorem innerPart_innerPart (r s r' s' : ℕ) :
    innerPart (innerPart μ r s) r' s' = innerPart μ (r + r') (s + s') := SetLike.ext fun x => by
  rw [mem_innerPart, mem_innerPart, mem_innerPart, add_assoc, add_assoc, add_comm r' r, add_comm s' s]

/-- **Adding a first row.** For every Young diagram `l` and every number `k` that is at least the length of the first
row of `l` there is a Young diagram with a first row of the length `k`, from which `l` arises by removing the first
row. -/
theorem exists_innerPart_eq (l : YoungDiagram) {k : ℕ} (hk : l.rowLen 0 ≤ k) :
    ∃ l' : YoungDiagram, innerPart l' 1 0 = l ∧ l'.rowLen 0 = k := by
  let l' : YoungDiagram :=
    { cells := (Finset.range k).image (fun j => (0, j)) ∪ l.cells.image fun x => (x.1 + 1, x.2)
      isLowerSet := by
        rintro ⟨p, q⟩ ⟨p', q'⟩ ⟨hp, hq⟩ hx
        simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_image, Finset.mem_range, Prod.mk.injEq,
          YoungDiagram.mem_cells, Prod.exists] at hx ⊢ hp hq
        rcases p' with _ | p'
        · refine .inl ⟨q', ?_, rfl, rfl⟩
          rcases hx with ⟨j, hj, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩
          · omega
          · have := YoungDiagram.mem_iff_lt_rowLen.mp (l.up_left_mem (Nat.zero_le _) hq hij)
            omega
        · rcases hx with ⟨j, hj, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩
          · omega
          · exact .inr ⟨p', q', l.up_left_mem (by omega) hq hij, rfl, rfl⟩ }
  have h0 : ∀ q, (0, q) ∈ l' ↔ q < k := fun q => by
    change (0, q) ∈ l'.cells ↔ _
    simp [l']
  have h1 : ∀ p q, (p + 1, q) ∈ l' ↔ (p, q) ∈ l := fun p q => by
    change (p + 1, q) ∈ l'.cells ↔ _
    simp [l']
  refine ⟨l', SetLike.ext fun x => mem_innerPart.trans (h1 x.1 x.2), eq_of_forall_lt_iff fun q => ?_⟩
  rw [← YoungDiagram.mem_iff_lt_rowLen, h0]

end Cuts

/-! ### Horizontal strips -/

section Strips

variable {r s : YoungDiagram}

/-- **Horizontal strips.** Let `r` and `s` be Young diagrams. The difference `s/r` is a horizontal strip if `r ⊆ s` and
every column of `s` has at most one cell that does not belong to `r`. -/
def IsHorizontalStrip (r s : YoungDiagram) : Prop := r ≤ s ∧ ∀ j, s.colLen j ≤ r.colLen j + 1

/-- The difference `s/r` is a horizontal strip if and only if `r ⊆ s` and every column of `s` is at most one cell longer
than the same column of `r`. This is the definition. -/
theorem isHorizontalStrip_iff_colLen : IsHorizontalStrip r s ↔ r ≤ s ∧ ∀ j, s.colLen j ≤ r.colLen j + 1 := Iff.rfl

/-- The difference `s/r` is a horizontal strip if and only if `r ⊆ s`, and for every cell of `s` outside of the first
row the cell above it belongs to `r`. -/
theorem isHorizontalStrip_iff_mem : IsHorizontalStrip r s ↔ r ≤ s ∧ ∀ i j, (i + 1, j) ∈ s → (i, j) ∈ r := by
  rw [isHorizontalStrip_iff_colLen, forall_comm (α := ℕ)]
  refine and_congr_right fun _ => forall_congr' fun j => ?_
  simp only [YoungDiagram.mem_iff_lt_colLen]
  exact ⟨fun h i hi => by omega, fun h => not_lt.mp fun h' => lt_irrefl _ (h _ h')⟩

/-- The difference `s/r` is a horizontal strip if and only if `s_{i+1} ≤ r_i ≤ s_i` for the lengths of the rows. -/
theorem isHorizontalStrip_iff_rowLen :
    IsHorizontalStrip r s ↔ ∀ i, r.rowLen i ≤ s.rowLen i ∧ s.rowLen (i + 1) ≤ r.rowLen i := by
  rw [isHorizontalStrip_iff_mem, youngDiagram_le_iff_rowLen, forall_and]
  refine and_congr_right fun _ => forall_congr' fun i => ?_
  simp only [YoungDiagram.mem_iff_lt_rowLen]
  exact ⟨fun h => not_lt.mp fun h' => lt_irrefl _ (h _ h'), fun h j hj => hj.trans_le h⟩

/-- The empty difference `r/r` is a horizontal strip. -/
theorem IsHorizontalStrip.refl (r : YoungDiagram) : IsHorizontalStrip r r := ⟨le_rfl, fun _ => Nat.le_succ _⟩

/-- If `s/r` is a horizontal strip, then `|r| ≤ |s|`. -/
theorem IsHorizontalStrip.card_le (h : IsHorizontalStrip r s) : r.card ≤ s.card := Finset.card_le_card h.1

end Strips

end VertexAlgebraTools
