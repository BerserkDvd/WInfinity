module

public import W1Infinity.Boxes.Legs.Asymptotics
public import VertexAlgebraTools.Algebra.YoungDiagrams

import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FinCases

/-!
# Diagonal slices of plane partitions with three legs

Let `ν`, `l` and `m` be Young diagrams. A cell of a Young diagram is a pair `(row, column)`, and rows and columns are
counted from zero. The legs with the asymptotic Young diagrams `ν`, `l`, `mᵗ` in the directions 1, 2, 3 consist of the
boxes `b` with `(b₂, b₃) ∈ ν` or `(b₃, b₁) ∈ l` or `(b₂, b₁) ∈ m`. This file constructs sets of boxes with these
asymptotic Young diagrams from chains of horizontal strips. For `ν = ∅` every set of boxes with these asymptotic Young
diagrams arises in this way (`W1Infinity.Boxes.Counting.Slices`, where the slices are numbered by `b₂ - b₃`).

For an integer `c` the slice `c` of a set of boxes consists of its boxes `b` with `b₃ - b₂ = c`. The pairs `(b₂, b₃)` of
natural numbers with `b₃ - b₂ = c` form a diagonal. The first ones are cells of `ν`, and the others are not. Let `h_c`
be the row in which the diagonal leaves `ν` (`exitRow ν c`). One removes the boxes of the leg `ν` from the slice and
draws every other box `b` as the cell in the row `b₂ - h_c` and the column `b₁` (`legSliceBox`). For a set that contains
with a box all smaller ones this gives a Young diagram `κ_c` (Okounkov, Reshetikhin, Vafa, arXiv:hep-th/0309208, §3.4).

* `exitRow_add_one`: either `h_{c+1} = h_c` or `h_c = h_{c+1} + 1`.
* `exitRow_add_one_eq_iff`: `h_{c+1} = h_c` holds if and only if `c = j - ν'_j` for some `j = 0, 1, 2, …`, where `ν'_j`
  is the length of the column `j` of `ν`.
* `SliceChain ν l m`: the chains of Young diagrams `κ_c`, `c ∈ ℤ`, with `κ_c = l` for large `-c` and `κ_c = m` for large
  `c`, in which any two neighbours differ by a horizontal strip. At the step from `κ_c` to `κ_{c+1}` the diagram becomes
  smaller if `h_{c+1} = h_c`, and larger if `h_c = h_{c+1} + 1`.
* `SliceChain.boxSet`: the set of the boxes `b` with `(b₂, b₃) ∈ ν` or `(b₂ - h_c, b₁) ∈ κ_c`, where `c = b₃ - b₂`.
* `SliceChain.hasAsymptotics_boxSet`: **this set of boxes has the asymptotic Young diagrams** `ν`, `l`, `mᵗ`.
* `SliceChain.boxSet_injective`: **different chains have different sets of boxes.**

*Proof.* The first pair on the diagonal `c` that does not belong to `ν` is `(h_c, h_c + c)`. Its neighbour
`(h_c, h_c + c + 1)` on the diagonal `c + 1` does not belong to `ν` either, so `h_{c+1} ≤ h_c`. In the same way one step
downwards shows that `h_c ≤ h_{c+1} + 1`. Let `j = h_c + c` be the column of the first pair. Then `ν'_j ≤ h_c`. Let
`h_{c+1} = h_c`. If `h_c = 0`, then `ν'_j = 0`. If `h_c > 0`, then the pair `(h_c - 1, j)` on the diagonal `c + 1`
belongs to `ν`, so `ν'_j = h_c`. In both cases `c = j - ν'_j`. Conversely, if `c = j - ν'_j`, then `(ν'_j, j)` is the
first pair outside of `ν` on the diagonal `c`, and `(ν'_j, j + 1)` is the first one on the diagonal `c + 1`.

A set of boxes contains with a box `b` all smaller ones if it contains the boxes `b - eᵢ`. Suppose that `b` belongs to
the set of the chain, and that the smaller box does not belong to the leg `ν`. The box `b - e₁` is the cell to the left
of the cell of `b` in the same diagram. The box `b - e₂` lies in the slice `c + 1`. If `h_c = h_{c+1} + 1`, then it is
the same cell in `κ_{c+1} ⊇ κ_c`. If `h_{c+1} = h_c`, then it is the cell above the cell of `b`, and it belongs to
`κ_{c+1}`, because `κ_c/κ_{c+1}` is a horizontal strip. The box `b - e₃` lies in the slice `c - 1`, and the two cases
are exchanged.

For large `-c` the diagonal starts below `ν` in the column zero. So `h_c = -c`, and the box `b` is the cell `(b₃, b₁)`
of `κ_c = l`. For large `c` one has `h_c = 0`, and `b` is the cell `(b₂, b₁)` of `κ_c = m`. All diagrams of the chain
are contained in one square. So for large `b₁` only the boxes of the leg `ν` are left.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools

/-! ### The boundary of a Young diagram -/

section Boundary

variable (ν : YoungDiagram) (c : ℤ)

/-- On every diagonal `column - row = c` there are pairs of natural numbers that are not cells of `ν`. -/
theorem exists_notMem_diagonal : ∃ i : ℕ, 0 ≤ i + c ∧ (i, (i + c).toNat) ∉ ν :=
  ⟨c.natAbs + ν.colLen 0, by omega, fun h => by
    have := YoungDiagram.mem_iff_lt_colLen.mp (ν.up_left_mem le_rfl (Nat.zero_le _) h)
    omega⟩

/-- **The row `h_c` in which a diagonal leaves a Young diagram** `ν`: the smallest number `i` such that `(i, i + c)` is
a pair of natural numbers that is not a cell of `ν`. -/
def exitRow : ℕ := Nat.find (exists_notMem_diagonal ν c)

variable {ν} in
/-- The pair `(i, j)` is a cell of `ν` if and only if `i` is smaller than the row in which the diagonal of this pair
leaves `ν`. -/
theorem lt_exitRow_iff {i j : ℕ} : i < exitRow ν (j - i) ↔ (i, j) ∈ ν := by
  rw [exitRow, Nat.lt_find_iff]
  refine ⟨fun h => ?_, fun h k hk hk' => hk'.2 (ν.up_left_mem hk (by omega) h)⟩
  by_contra h'
  exact h i le_rfl ⟨by omega, by simpa using h'⟩

/-- `h_c ≥ -c`, because the column `h_c + c` is not negative. -/
theorem neg_le_exitRow : -c ≤ exitRow ν c := by
  have h : 0 ≤ (exitRow ν c : ℤ) + c := (Nat.find_spec (exists_notMem_diagonal ν c)).1
  omega

/-- The first pair `(h_c, j)`, `j = h_c + c`, on the diagonal `c` that is not a cell of `ν`. -/
theorem exists_exitRow : ∃ j : ℕ, (j : ℤ) - exitRow ν c = c ∧ (exitRow ν c, j) ∉ ν := by
  have h := neg_le_exitRow ν c
  refine ⟨(exitRow ν c + c).toNat, by omega, fun h' => ?_⟩
  rw [← lt_exitRow_iff, show (((exitRow ν c + c).toNat : ℕ) : ℤ) - exitRow ν c = c by omega] at h'
  exact h'.false

/-- **Two neighbouring diagonals** leave `ν` in the same row or in neighbouring rows: `h_{c+1} = h_c` or
`h_c = h_{c+1} + 1`. -/
theorem exitRow_add_one : exitRow ν (c + 1) = exitRow ν c ∨ exitRow ν c = exitRow ν (c + 1) + 1 := by
  -- the pair to the right of `(h_c, h_c + c)` is not a cell of `ν`
  have h1 : exitRow ν (c + 1) ≤ exitRow ν c := by
    obtain ⟨j, hj, h⟩ := exists_exitRow ν c
    refine not_lt.mp fun h' => h ?_
    rw [show c + 1 = (j + 1 : ℕ) - (exitRow ν c : ℤ) by omega, lt_exitRow_iff] at h'
    exact ν.up_left_mem le_rfl j.le_succ h'
  -- the pair below `(h_{c+1}, h_{c+1} + c + 1)` is not a cell of `ν`
  have h2 : exitRow ν c ≤ exitRow ν (c + 1) + 1 := by
    obtain ⟨j, hj, h⟩ := exists_exitRow ν (c + 1)
    refine not_lt.mp fun h' => h ?_
    have e : c = j - ((exitRow ν (c + 1) + 1 : ℕ) : ℤ) := by push_cast; omega
    generalize exitRow ν (c + 1) = i at *
    rw [e, lt_exitRow_iff] at h'
    exact ν.up_left_mem i.le_succ le_rfl h'
  omega

/-- **The diagonals `c` and `c + 1` leave `ν` in the same row** if and only if `c = j - ν'_j` for some column `j`, where
`ν'_j` is the length of the column `j`. -/
theorem exitRow_add_one_eq_iff : exitRow ν (c + 1) = exitRow ν c ↔ ∃ j : ℕ, c = j - ν.colLen j := by
  constructor
  · intro h
    obtain ⟨j, hj, h1⟩ := exists_exitRow ν c
    rw [YoungDiagram.mem_iff_lt_colLen, not_lt] at h1
    -- the pair above `(h_c, j)` lies on the diagonal `c + 1`, and it is a cell of `ν`
    have h2 : exitRow ν c ≤ ν.colLen j := by
      obtain h0 | h0 := Nat.eq_zero_or_pos (exitRow ν c)
      · omega
      · have h3 : (exitRow ν c - 1, j) ∈ ν := by
          rw [← lt_exitRow_iff, show (j : ℤ) - (exitRow ν c - 1 : ℕ) = c + 1 by omega, h]
          omega
        have := YoungDiagram.mem_iff_lt_colLen.mp h3
        omega
    exact ⟨j, by omega⟩
  · rintro ⟨j, rfl⟩
    have h1 : exitRow ν (j - ν.colLen j) ≤ ν.colLen j :=
      not_lt.mp fun h => (YoungDiagram.mem_iff_lt_colLen.mp (lt_exitRow_iff.mp h)).false
    have h2 : ν.colLen j ≤ exitRow ν (j - ν.colLen j + 1) := by
      obtain h0 | h0 := Nat.eq_zero_or_pos (ν.colLen j)
      · omega
      · have h3 := lt_exitRow_iff.mpr (YoungDiagram.mem_iff_lt_colLen.mpr (Nat.sub_one_lt h0.ne'))
        rw [show (j : ℤ) - (ν.colLen j - 1 : ℕ) = j - ν.colLen j + 1 by omega] at h3
        omega
    have h3 := exitRow_add_one ν (j - ν.colLen j)
    omega

/-- `h_c ≤ max(-c, 0) + ν'_0`, where `ν'_0` is the number of the rows of `ν`. -/
theorem exitRow_le : exitRow ν c ≤ (-c).toNat + ν.colLen 0 := by
  refine not_lt.mp fun h => ?_
  rw [show c = (((-c).toNat + ν.colLen 0 + c).toNat : ℤ) - ((-c).toNat + ν.colLen 0 : ℕ) by omega] at h
  have h1 := YoungDiagram.mem_iff_lt_colLen.mp
    (ν.up_left_mem le_rfl (Nat.zero_le _) (lt_exitRow_iff.mp (h.trans_eq' (by omega))))
  omega

variable {ν c}

/-- `h_c = 0` if `c` is at least the number of the columns of `ν`. -/
theorem exitRow_of_rowLen_le (h : (ν.rowLen 0 : ℤ) ≤ c) : exitRow ν c = 0 := by
  refine Nat.eq_zero_of_not_pos fun h' => ?_
  rw [show c = (c.toNat : ℤ) - (0 : ℕ) by omega, lt_exitRow_iff, YoungDiagram.mem_iff_lt_rowLen] at h'
  omega

/-- `h_c = -c` if `-c` is at least the number of the rows of `ν`. -/
theorem exitRow_of_colLen_le (h : (ν.colLen 0 : ℤ) ≤ -c) : (exitRow ν c : ℤ) = -c := by
  refine le_antisymm (not_lt.mp fun h' => ?_) (neg_le_exitRow ν c)
  have h1 : (-c).toNat < exitRow ν ((0 : ℕ) - ((-c).toNat : ℕ)) := by
    rw [show ((0 : ℕ) : ℤ) - ((-c).toNat : ℕ) = c by omega]
    omega
  rw [lt_exitRow_iff, YoungDiagram.mem_iff_lt_colLen] at h1
  omega

variable (c) in
/-- `h_c = max(-c, 0)` for the empty Young diagram. -/
theorem exitRow_bot : exitRow ⊥ c = (-c).toNat := by
  obtain h | h := le_total 0 c
  · rw [exitRow_of_rowLen_le (by rwa [rowLen_bot]), Int.toNat_eq_zero.mpr (by omega)]
  · have := exitRow_of_colLen_le (ν := ⊥) (c := c) (by rw [colLen_bot]; omega)
    omega

end Boundary

/-! ### Chains -/

variable {ν l m : YoungDiagram}

/-- **A chain of slices for the legs `ν`, `l`, `mᵗ`** consists of Young diagrams `κ_c`, `c ∈ ℤ`, with `κ_c = l` for
large `-c` and `κ_c = m` for large `c`, such that any two neighbours differ by a horizontal strip. The Young diagram `ν`
determines which of them is the larger one: `κ_{c+1} ⊆ κ_c` if the diagonals `c` and `c + 1` leave `ν` in the same row,
and `κ_c ⊆ κ_{c+1}` if they leave `ν` in different rows. -/
@[ext] structure SliceChain (ν l m : YoungDiagram) where
  /-- The Young diagram `κ_c`. -/
  diagram : ℤ → YoungDiagram
  /-- If `h_{c+1} = h_c`, then the difference `κ_c/κ_{c+1}` is a horizontal strip. -/
  strip_down : ∀ c, exitRow ν (c + 1) = exitRow ν c → IsHorizontalStrip (diagram (c + 1)) (diagram c)
  /-- If `h_c = h_{c+1} + 1`, then the difference `κ_{c+1}/κ_c` is a horizontal strip. -/
  strip_up : ∀ c, exitRow ν c = exitRow ν (c + 1) + 1 → IsHorizontalStrip (diagram c) (diagram (c + 1))
  /-- `κ_c = l` for all large `-c`. -/
  exists_left : ∃ A : ℕ, ∀ c, c ≤ -(A : ℤ) → diagram c = l
  /-- `κ_c = m` for all large `c`. -/
  exists_right : ∃ B : ℕ, ∀ c, (B : ℤ) ≤ c → diagram c = m

namespace SliceChain

/-- The Young diagram `κ_c` of the chain `S` is denoted by `S c`. -/
instance : CoeFun (SliceChain ν l m) fun _ => ℤ → YoungDiagram := ⟨diagram⟩

variable (S : SliceChain ν l m)

/-- All diagrams of a chain are contained in one square. -/
theorem exists_bound : ∃ P : ℕ, ∀ c i j, (i, j) ∈ S c → i < P ∧ j < P := by
  obtain ⟨A, hA⟩ := S.exists_left
  obtain ⟨B, hB⟩ := S.exists_right
  -- every diagram of the chain is one of the diagrams `κ_c` for `-A ≤ c ≤ B`
  have h1 : ∀ c, ∃ c' ∈ Finset.Icc (-A : ℤ) B, S c = S c' := fun c => by
    obtain h | h := le_or_gt c (-A : ℤ)
    · exact ⟨-A, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by rw [hA c h, hA _ le_rfl]⟩
    · obtain h' | h' := le_or_gt (B : ℤ) c
      · exact ⟨B, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, by rw [hB c h', hB _ le_rfl]⟩
      · exact ⟨c, Finset.mem_Icc.mpr ⟨h.le, h'.le⟩, rfl⟩
  refine ⟨(Finset.Icc (-A : ℤ) B).sup fun c => max ((S c).colLen 0) ((S c).rowLen 0), fun c i j h => ?_⟩
  obtain ⟨c', hc', e⟩ := h1 c
  have h2 := max_le_iff.mp (Finset.le_sup (f := fun c => max ((S c).colLen 0) ((S c).rowLen 0)) hc')
  rw [e] at h
  exact ⟨(YoungDiagram.mem_iff_lt_colLen.mp ((S c').up_left_mem le_rfl (Nat.zero_le _) h)).trans_le h2.1,
    (YoungDiagram.mem_iff_lt_rowLen.mp ((S c').up_left_mem (Nat.zero_le _) le_rfl h)).trans_le h2.2⟩

/-! ### The set of boxes of a chain -/

/-- The box `(p, x, y)` belongs to the set of the chain if the box `(p, x + 1, y)` does. -/
private theorem mem_of_mem_succ_left {x y p : ℕ}
    (h : (x + 1, y) ∈ ν ∨ (x + 1 - exitRow ν (y - (x + 1 : ℕ)), p) ∈ S (y - (x + 1 : ℕ))) :
    (x, y) ∈ ν ∨ (x - exitRow ν (y - x), p) ∈ S (y - x) := by
  refine or_iff_not_imp_left.mpr fun h0 => ?_
  have h1 := h.resolve_left fun h' => h0 (ν.up_left_mem x.le_succ le_rfl h')
  have h2 : exitRow ν (y - x) ≤ x := not_lt.mp fun h' => h0 (lt_exitRow_iff.mp h')
  rw [show (y : ℤ) - x = y - (x + 1 : ℕ) + 1 by omega] at h2 ⊢
  obtain e | e := exitRow_add_one ν (y - (x + 1 : ℕ))
  · -- the cell above
    refine (isHorizontalStrip_iff_mem.mp (S.strip_down _ e)).2 _ _ ?_
    rwa [← Nat.sub_add_comm h2, e]
  · -- the same cell
    refine (S.strip_up _ e).1 ?_
    rwa [e, Nat.add_sub_add_right] at h1

/-- The box `(p, x, y)` belongs to the set of the chain if the box `(p, x, y + 1)` does. -/
private theorem mem_of_mem_succ_right {x y p : ℕ}
    (h : (x, y + 1) ∈ ν ∨ (x - exitRow ν ((y + 1 : ℕ) - x), p) ∈ S ((y + 1 : ℕ) - x)) :
    (x, y) ∈ ν ∨ (x - exitRow ν (y - x), p) ∈ S (y - x) := by
  refine or_iff_not_imp_left.mpr fun h0 => ?_
  have h1 := h.resolve_left fun h' => h0 (ν.up_left_mem le_rfl y.le_succ h')
  have h2 : exitRow ν (y - x) ≤ x := not_lt.mp fun h' => h0 (lt_exitRow_iff.mp h')
  rw [show ((y + 1 : ℕ) : ℤ) - x = y - x + 1 by omega] at h1
  obtain e | e := exitRow_add_one ν (y - x)
  · -- the same cell
    rw [e] at h1
    exact (S.strip_down _ e).1 h1
  · -- the cell above
    refine (isHorizontalStrip_iff_mem.mp (S.strip_up _ e)).2 _ _ ?_
    rwa [show x - exitRow ν (y - x) + 1 = x - exitRow ν (y - x + 1) by omega]

/-- **The set of boxes of a chain**: the boxes `b` with `(b₂, b₃) ∈ ν`, and the boxes `b` such that the cell in the row
`b₂ - h_c` and the column `b₁` belongs to `κ_c`, where `c = b₃ - b₂`. (If `(b₂, b₃)` is not a cell of `ν`, then
`b₂ ≥ h_c`.) -/
def boxSet : BoxSet where
  boxes := {b | (b 1, b 2) ∈ ν ∨ (b 1 - exitRow ν (b 2 - b 1), b 0) ∈ S (b 2 - b 1)}
  isLowerSet b b' h hb := by
    -- decrease the coordinates one after the other, by one in every step
    have key : ∀ {x y p x' y' : ℕ}, x' ≤ x → y' ≤ y → ((x, y) ∈ ν ∨ (x - exitRow ν (y - x), p) ∈ S (y - x)) →
        (x', y') ∈ ν ∨ (x' - exitRow ν (y' - x'), p) ∈ S (y' - x') := by
      intro x y p x' y' hx hy h
      induction hx with
      | refl =>
        induction hy with
        | refl => exact h
        | step _ ih => exact ih (S.mem_of_mem_succ_right h)
      | step _ ih => exact ih (S.mem_of_mem_succ_left h)
    exact key (h 1) (h 2) (hb.imp_right ((S _).up_left_mem le_rfl (h 0)))
  exists_notMem b := by
    -- far away on the line of `b` the row lies below `ν` and below the diagram `κ_c`
    obtain ⟨P, hP⟩ := S.exists_bound
    set c : ℤ := b 2 - b 1 with hc
    refine ⟨exitRow ν c + P, fun h => ?_⟩
    have e : ((b 2 + (exitRow ν c + P) : ℕ) : ℤ) - (b 1 + (exitRow ν c + P) : ℕ) = c := by omega
    change (b 1 + (exitRow ν c + P), b 2 + (exitRow ν c + P)) ∈ ν ∨
      (b 1 + (exitRow ν c + P) - exitRow ν _, _) ∈ S _ at h
    rw [← lt_exitRow_iff, e] at h
    obtain h | h := h
    · omega
    · have := (hP _ _ _ h).1
      omega

/-- The boxes of the set of boxes of a chain. -/
theorem mem_boxSet {b : Box} : b ∈ S.boxSet.boxes ↔
    (b 1, b 2) ∈ ν ∨ (b 1 - exitRow ν (b 2 - b 1), b 0) ∈ S (b 2 - b 1) := Iff.rfl

/-- **The set of boxes of a chain has the asymptotic Young diagrams** `ν`, `l`, `mᵗ`. -/
theorem hasAsymptotics_boxSet : S.boxSet.HasAsymptotics ![ν, l, m.transpose] := by
  obtain ⟨P, hP⟩ := S.exists_bound
  obtain ⟨A, hA⟩ := S.exists_left
  obtain ⟨B, hB⟩ := S.exists_right
  -- the numbers of the rows and columns of `ν`
  have hν : ∀ {i j : ℕ}, (i, j) ∈ ν → i < ν.colLen 0 ∧ j < ν.rowLen 0 := fun h =>
    ⟨YoungDiagram.mem_iff_lt_colLen.mp (ν.up_left_mem le_rfl (Nat.zero_le _) h),
      YoungDiagram.mem_iff_lt_rowLen.mp (ν.up_left_mem (Nat.zero_le _) le_rfl h)⟩
  intro i
  fin_cases i
  · -- large `b₁`
    refine ⟨P, fun b hb => or_iff_left fun h => ?_⟩
    have h1 := (hP _ _ _ h).2
    change P ≤ b 0 at hb
    omega
  · -- large `b₂`: either `-c` is large, or `b₃` is large
    refine ⟨A + 2 * ν.colLen 0 + P, fun b hb => ?_⟩
    change (b 1, b 2) ∈ ν ∨ (b 1 - exitRow ν (b 2 - b 1), b 0) ∈ S (b 2 - b 1) ↔ (b 2, b 0) ∈ l
    change _ ≤ b 1 at hb
    rw [or_iff_right fun h => by have := (hν h).1; omega]
    obtain h | h := le_or_gt ((b 2 : ℤ) - b 1) (-(A + ν.colLen 0 : ℕ))
    · have h1 := exitRow_of_colLen_le (ν := ν) (c := b 2 - b 1) (by omega)
      rw [hA _ (by omega), show b 1 - exitRow ν (b 2 - b 1) = b 2 by omega]
    · refine iff_of_false (fun h' => ?_) fun h' => ?_
      · have h1 := (hP _ _ _ h').1
        have h2 := exitRow_le ν (b 2 - b 1)
        omega
      · rw [← hA _ le_rfl] at h'
        have h1 := (hP _ _ _ h').1
        omega
  · -- large `b₃`: either `c` is large, or `b₂` is large
    refine ⟨B + ν.rowLen 0 + ν.colLen 0 + P, fun b hb => ?_⟩
    change (b 1, b 2) ∈ ν ∨ (b 1 - exitRow ν (b 2 - b 1), b 0) ∈ S (b 2 - b 1) ↔ (b 0, b 1) ∈ m.transpose
    change _ ≤ b 2 at hb
    rw [or_iff_right fun h => by have := (hν h).2; omega, YoungDiagram.mem_transpose, Prod.swap_prod_mk]
    obtain h | h := le_or_gt ((B + ν.rowLen 0 : ℕ) : ℤ) (b 2 - b 1)
    · rw [exitRow_of_rowLen_le (ν := ν) (c := b 2 - b 1) (by omega), hB _ (by omega), Nat.sub_zero]
    · refine iff_of_false (fun h' => ?_) fun h' => ?_
      · have h1 := (hP _ _ _ h').1
        have h2 := exitRow_le ν (b 2 - b 1)
        omega
      · rw [← hB _ le_rfl] at h'
        have h1 := (hP _ _ _ h').1
        omega

end SliceChain

/-! ### The boxes of a slice -/

/-- **The box of a cell in the slice `c`** outside of the leg `ν`: the cell in the row `j` and the column `p` is the box
`(p, h_c + j, h_c + j + c)`. -/
def legSliceBox (ν : YoungDiagram) (c : ℤ) (x : ℕ × ℕ) : Box :=
  ![x.2, exitRow ν c + x.1, (exitRow ν c + x.1 + c).toNat]

/-- Every box `b` outside of the leg `ν` lies in exactly one slice, `c = b₃ - b₂`, and there it is the cell in the row
`b₂ - h_c` and the column `b₁`. -/
theorem legSliceBox_eq_iff {c : ℤ} {x : ℕ × ℕ} {b : Box} : legSliceBox ν c x = b ↔
    (b 1, b 2) ∉ ν ∧ (b 2 : ℤ) - b 1 = c ∧ (b 1 - exitRow ν c, b 0) = x := by
  have h0 := neg_le_exitRow ν c
  constructor
  · rintro rfl
    have e : (((exitRow ν c + x.1 + c).toNat : ℕ) : ℤ) - (exitRow ν c + x.1 : ℕ) = c := by omega
    refine ⟨fun h => ?_, e, Prod.ext (Nat.add_sub_cancel_left _ _) rfl⟩
    change (exitRow ν c + x.1, (exitRow ν c + x.1 + c).toNat) ∈ ν at h
    rw [← lt_exitRow_iff, e] at h
    omega
  · rintro ⟨h, rfl, rfl⟩
    rw [← lt_exitRow_iff] at h
    funext i
    fin_cases i
    · rfl
    · change exitRow ν _ + (b 1 - exitRow ν _) = b 1
      omega
    · change (exitRow ν _ + (b 1 - exitRow ν _ : ℕ) + ((b 2 : ℤ) - b 1)).toNat = b 2
      omega

/-- Different cells of the slices are different boxes. -/
theorem legSliceBox_inj {c c' : ℤ} {x x' : ℕ × ℕ} : legSliceBox ν c x = legSliceBox ν c' x' ↔ c = c' ∧ x = x' := by
  refine ⟨fun h => ?_, fun ⟨h, h'⟩ => h ▸ h' ▸ rfl⟩
  obtain ⟨-, h1, h2⟩ := legSliceBox_eq_iff.mp h
  obtain ⟨-, h3, h4⟩ := legSliceBox_eq_iff.mp (rfl : legSliceBox ν c' x' = _)
  obtain rfl := h1.symm.trans h3
  exact ⟨rfl, h2.symm.trans h4⟩

namespace SliceChain

/-- The box of a cell in the slice `c` belongs to the set of boxes of a chain if and only if the cell belongs to
`κ_c`. -/
theorem legSliceBox_mem_boxSet {S : SliceChain ν l m} {c : ℤ} {x : ℕ × ℕ} :
    legSliceBox ν c x ∈ S.boxSet.boxes ↔ x ∈ S c := by
  obtain ⟨h1, h2, h3⟩ := legSliceBox_eq_iff.mp (rfl : legSliceBox ν c x = _)
  rw [mem_boxSet, or_iff_right h1, h2, h3]

/-- **A chain is determined by its set of boxes.** -/
theorem boxSet_injective : Function.Injective (boxSet (ν := ν) (l := l) (m := m)) := fun S S' h =>
  SliceChain.ext (funext fun c => SetLike.ext fun x => by
    rw [← legSliceBox_mem_boxSet, h, legSliceBox_mem_boxSet])

end SliceChain

end W1Infinity
