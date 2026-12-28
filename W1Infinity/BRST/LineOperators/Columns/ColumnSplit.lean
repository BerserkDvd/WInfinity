module

public import W1Infinity.BRST.Hook.Basic

import Mathlib.Tactic.Ring

/-!
# The decomposition of the columns into two groups

In the Drinfeld–Sokolov reduction of `𝔤𝔩(M+n|L)` the rows of the matrices are the `n` rows of the block and the rows of
the index set `I` of `𝔤𝔩(M|L)`. They are divided into the columns `0, …, n - 1`: the row `i` of the block belongs to the
column `i`, and all rows of `I` belong to the column `q` (`Hook/Basic`). This file contains the decompositions of the
columns into the first `n₂` columns and the other `n₁` columns.

* `ColumnSplit p q p₁ q₁ p₂ q₂`: a decomposition of the columns. The first group has the columns `n₂, …, n₂ + n₁ - 1`,
  and the second group has the columns `0, …, n₂ - 1`. The rows of `I` belong to the group that contains the column `q`.
* `ColumnSplit.rows`: the bijection from the rows of the two groups to all rows. It is compatible with the columns, the
  parities and the degrees of the matrix units (`col_inl`, `par_inl`, `deg_inl` and the following statements).
* `ColumnSplit.gen`: the injective map from the generators `Ê_rs`, `c^{rs}` for the two groups to those for all columns.
  A generator belongs to its image if and only if its two rows belong to the same group (`mem_range_gen`).
* `ColumnSplit.sdim_add`: the superdimension `M - L` is the sum of the superdimensions for the two groups.

The first group is the first factor of the tensor products in the files that use these decompositions. The reason is the
order of the columns in the coproduct formula for the fields `J`, `T`, `V`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra

namespace Hook

variable {I I₁ I₂ : Type*} {n n₁ n₂ : ℕ}

/-! ### The decomposition -/

/-- **A decomposition of the columns into two groups.** The second group consists of the first `n₂` columns, and the
first group of the other `n₁` columns. The set `I` is the disjoint union of `I₁` and `I₂`. Here `I₁ = ∅` if the column
`q` belongs to the second group, and `I₂ = ∅` if it belongs to the first group. The columns of the rows of `I₁` and `I₂`
in the two groups are `q₁` and `q₂`. If `I₁` is empty, then `q₁` is an arbitrary column of the first group, and in the
same way for `I₂` and `q₂`. So both groups contain at least one column. For `I = ∅` there is no condition on `q`. -/
structure ColumnSplit (p : I → Parity) (q : Fin n) (p₁ : I₁ → Parity) (q₁ : Fin n₁) (p₂ : I₂ → Parity)
    (q₂ : Fin n₂) where
  /-- The number of the columns. -/
  add : n₂ + n₁ = n
  /-- The set `I` is the disjoint union of `I₁` and `I₂`. -/
  inner : I₁ ⊕ I₂ ≃ I
  /-- The parities of the indices of `I₁`. -/
  par₁ : ∀ a, p (inner (.inl a)) = p₁ a
  /-- The parities of the indices of `I₂`. -/
  par₂ : ∀ a, p (inner (.inr a)) = p₂ a
  /-- If `I₁` is not empty, then the column `q` is the column `q₁` of the first group. -/
  col₁ : I₁ → (q : ℕ) = n₂ + q₁
  /-- If `I₂` is not empty, then the column `q` is the column `q₂` of the second group. -/
  col₂ : I₂ → (q : ℕ) = q₂

namespace ColumnSplit

variable {p : I → Parity} {q : Fin n} {p₁ : I₁ → Parity} {q₁ : Fin n₁} {p₂ : I₂ → Parity} {q₂ : Fin n₂}
  (S : ColumnSplit p q p₁ q₁ p₂ q₂)

/-- **The rows of the two groups as rows of all columns.** The row `i` of the block in the first group is the row
`n₂ + i`, and the row `i` of the block in the second group is the row `i`. -/
def rows : Row n₁ I₁ ⊕ Row n₂ I₂ ≃ Row n I :=
  (Equiv.sumSumSumComm _ _ _ _).trans
    (Equiv.sumCongr (((Equiv.sumComm _ _).trans finSumFinEquiv).trans (finCongr S.add)) S.inner)

/-- The columns of the rows of the first group. -/
theorem col_inl (r : Row n₁ I₁) : (col q (S.rows (.inl r)) : ℕ) = n₂ + col q₁ r := by
  rcases r with i | a
  · rfl
  · exact S.col₁ a

/-- The columns of the rows of the second group. -/
theorem col_inr (r : Row n₂ I₂) : (col q (S.rows (.inr r)) : ℕ) = col q₂ r := by
  rcases r with i | a
  · rfl
  · exact S.col₂ a

/-- The parities of the rows of the first group. -/
theorem par_inl (r : Row n₁ I₁) : rowParity p (S.rows (.inl r)) = rowParity p₁ r := by
  rcases r with i | a
  · rfl
  · exact S.par₁ a

/-- The parities of the rows of the second group. -/
theorem par_inr (r : Row n₂ I₂) : rowParity p (S.rows (.inr r)) = rowParity p₂ r := by
  rcases r with i | a
  · rfl
  · exact S.par₂ a

/-- The degrees of the matrix units of the first group. -/
theorem deg_inl (r s : Row n₁ I₁) : deg q (S.rows (.inl r), S.rows (.inl s)) = deg q₁ (r, s) := by
  unfold deg
  dsimp only
  rw [S.col_inl, S.col_inl]
  push_cast
  ring

/-- The degrees of the matrix units of the second group. -/
theorem deg_inr (r s : Row n₂ I₂) : deg q (S.rows (.inr r), S.rows (.inr s)) = deg q₂ (r, s) := by
  unfold deg
  dsimp only
  rw [S.col_inr, S.col_inr]

/-- A matrix unit with the first row in the first group and the second row in the second group has a negative degree. -/
theorem deg_inl_inr (r : Row n₁ I₁) (s : Row n₂ I₂) : deg q (S.rows (.inl r), S.rows (.inr s)) < 0 := by
  have := (col q₂ s).2
  unfold deg
  dsimp only
  rw [S.col_inl, S.col_inr]
  omega

/-- A matrix unit with the first row in the second group and the second row in the first group has a positive degree. -/
theorem deg_inr_inl (r : Row n₂ I₂) (s : Row n₁ I₁) : 0 < deg q (S.rows (.inr r), S.rows (.inl s)) := by
  have := (col q₂ r).2
  unfold deg
  dsimp only
  rw [S.col_inl, S.col_inr]
  omega

/-- A row belongs to the first group if and only if its column is not smaller than `n₂`. -/
theorem exists_inl_iff (r : Row n I) : (∃ a, S.rows (.inl a) = r) ↔ n₂ ≤ col q r := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨a, rfl⟩
    rw [S.col_inl]
    exact Nat.le_add_right _ _
  · obtain ⟨a | a, rfl⟩ := S.rows.surjective r
    · exact ⟨a, rfl⟩
    · rw [S.col_inr] at h
      exact absurd (col q₂ a).2 (by omega)

/-- A row belongs to the second group if and only if its column is smaller than `n₂`. -/
theorem exists_inr_iff (r : Row n I) : (∃ a, S.rows (.inr a) = r) ↔ (col q r : ℕ) < n₂ := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨a, rfl⟩
    rw [S.col_inr]
    exact (col q₂ a).2
  · obtain ⟨a | a, rfl⟩ := S.rows.surjective r
    · rw [S.col_inl] at h
      omega
    · exact ⟨a, rfl⟩

/-! ### The superdimension -/

include S in
/-- **The superdimensions are additive**: the superdimension of `I` is the sum of those of `I₁` and `I₂`. -/
theorem sdim_add {K : Type*} [CommRing K] [Fintype I] [Fintype I₁] [Fintype I₂] :
    sdim K p = sdim K p₁ + sdim K p₂ := by
  simp only [sdim, ← S.inner.sum_comp, Fintype.sum_sum_type, S.par₁, S.par₂]

/-! ### The generators -/

/-- **The generators of the two groups as generators for all columns**: the matrix unit with the rows `r`, `s` of one
group is mapped to the matrix unit with the same rows. -/
def gen : (Neg I₁ q₁ ⊕ Pos I₁ q₁) ⊕ (Neg I₂ q₂ ⊕ Pos I₂ q₂) → Neg I q ⊕ Pos I q
  | .inl (.inl x) => .inl ⟨(S.rows (.inl x.1.1), S.rows (.inl x.1.2)), (S.deg_inl _ _).trans_le x.2⟩
  | .inl (.inr x) => .inr ⟨(S.rows (.inl x.1.1), S.rows (.inl x.1.2)), x.2.trans_eq (S.deg_inl _ _).symm⟩
  | .inr (.inl x) => .inl ⟨(S.rows (.inr x.1.1), S.rows (.inr x.1.2)), (S.deg_inr _ _).trans_le x.2⟩
  | .inr (.inr x) => .inr ⟨(S.rows (.inr x.1.1), S.rows (.inr x.1.2)), x.2.trans_eq (S.deg_inr _ _).symm⟩

/-- The two rows `r`, `s` of a generator `Ê_rs` or `c^{rs}`. -/
def rowPair : Neg I q ⊕ Pos I q → Row n I × Row n I := Sum.elim (fun x => x.1) fun x => x.1

/-- **The generators of the two groups** are those with two rows in the same group. A row belongs to the first group if
its column is not smaller than `n₂`. -/
theorem mem_range_gen (x : Neg I q ⊕ Pos I q) :
    x ∈ Set.range S.gen ↔ (n₂ ≤ col q (rowPair x).1 ↔ n₂ ≤ col q (rowPair x).2) := by
  constructor
  · rintro ⟨(x | x) | (x | x), rfl⟩
    · exact iff_of_true ((S.exists_inl_iff _).mp ⟨_, rfl⟩) ((S.exists_inl_iff _).mp ⟨_, rfl⟩)
    · exact iff_of_true ((S.exists_inl_iff _).mp ⟨_, rfl⟩) ((S.exists_inl_iff _).mp ⟨_, rfl⟩)
    · exact iff_of_false (not_le.mpr ((S.exists_inr_iff _).mp ⟨_, rfl⟩)) (not_le.mpr ((S.exists_inr_iff _).mp ⟨_, rfl⟩))
    · exact iff_of_false (not_le.mpr ((S.exists_inr_iff _).mp ⟨_, rfl⟩)) (not_le.mpr ((S.exists_inr_iff _).mp ⟨_, rfl⟩))
  · intro h
    by_cases h1 : n₂ ≤ col q (rowPair x).1
    · obtain ⟨a, ha⟩ := (S.exists_inl_iff _).mpr h1
      obtain ⟨b, hb⟩ := (S.exists_inl_iff _).mpr (h.mp h1)
      rcases x with ⟨⟨r, s⟩, hx⟩ | ⟨⟨r, s⟩, hx⟩
      · change _ = r at ha
        change _ = s at hb
        subst ha hb
        exact ⟨.inl (.inl ⟨(a, b), (S.deg_inl _ _).symm.trans_le hx⟩), rfl⟩
      · change _ = r at ha
        change _ = s at hb
        subst ha hb
        exact ⟨.inl (.inr ⟨(a, b), hx.trans_eq (S.deg_inl _ _)⟩), rfl⟩
    · obtain ⟨a, ha⟩ := (S.exists_inr_iff _).mpr (not_le.mp h1)
      obtain ⟨b, hb⟩ := (S.exists_inr_iff _).mpr (not_le.mp (h.not.mp h1))
      rcases x with ⟨⟨r, s⟩, hx⟩ | ⟨⟨r, s⟩, hx⟩
      · change _ = r at ha
        change _ = s at hb
        subst ha hb
        exact ⟨.inr (.inl ⟨(a, b), (S.deg_inr _ _).symm.trans_le hx⟩), rfl⟩
      · change _ = r at ha
        change _ = s at hb
        subst ha hb
        exact ⟨.inr (.inr ⟨(a, b), hx.trans_eq (S.deg_inr _ _)⟩), rfl⟩

/-- A hatted current belongs to one of the two groups if and only if its two rows belong to the same group. -/
theorem mem_range_gen_iff {x : Neg I q} :
    (.inl x : Neg I q ⊕ Pos I q) ∈ Set.range S.gen ↔ (n₂ ≤ col q x.1.1 ↔ n₂ ≤ col q x.1.2) := S.mem_range_gen (.inl x)

/-- A ghost belongs to one of the two groups if and only if its two rows belong to the same group. -/
theorem mem_range_gen_iff' {x : Pos I q} :
    (.inr x : Neg I q ⊕ Pos I q) ∈ Set.range S.gen ↔ (n₂ ≤ col q x.1.1 ↔ n₂ ≤ col q x.1.2) := S.mem_range_gen (.inr x)

/-- Different generators of the two groups are different generators for all columns. -/
theorem gen_injective : Function.Injective S.gen := by
  have h : ∀ x y, S.rows x = S.rows y ↔ x = y := fun x y => S.rows.injective.eq_iff
  rintro ((⟨⟨a, b⟩, _⟩ | ⟨⟨a, b⟩, _⟩) | (⟨⟨a, b⟩, _⟩ | ⟨⟨a, b⟩, _⟩))
    ((⟨⟨c, d⟩, _⟩ | ⟨⟨c, d⟩, _⟩) | (⟨⟨c, d⟩, _⟩ | ⟨⟨c, d⟩, _⟩)) hxy <;>
    simp_all [gen]

end ColumnSplit

end Hook

end W1Infinity.BRST
