module

public import VertexAlgebraTools.Algebra.YoungDiagrams
public import Mathlib.Algebra.BigOperators.Fin

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Chains of horizontal strips for plane partitions with three legs

Let `ν`, `l`, `m` be Young diagrams. The plane partitions with the asymptotic Young diagrams `ν`, `l`, `mᵗ` in the
directions 1, 2, 3 are cut into the diagonal slices `b₃ - b₂ = c`. One removes the leg in the direction 1 from the
slices. Then neighbouring slices differ by horizontal strips. If `c` grows by one, then the slice becomes larger or
smaller, and the diagram `ν` determines which of the two happens. The step from `c` to `c + 1` makes the slice smaller
if `c = j - ν'_j` for some `j = 0, 1, 2, …`, where `ν'_j` is the length of the column `j` of `ν`, and all other steps
make it larger.

Let `ν` have at most `n` columns. We number the steps by `w = n - 1 - c`. The steps with `w < 0` all make the slices
smaller. Among the steps with `w ≥ 0` there are `n` steps that make the slices smaller. Their numbers are the *gaps*
`γ_r = g_r + r`, `r = 0, …, n - 1`, where `g_r = ν'_{n-1-r}`. So `g_0 ≤ g_1 ≤ ⋯ ≤ g_{n-1}` are the lengths of the
columns of `ν` in the opposite order.

* `flowDiagram g`: the Young diagram `ν` for given numbers `g_0 ≤ ⋯ ≤ g_{n-1}`. The column `n - 1 - r` has the length
  `g_r` (`colLen_flowDiagram`), and the columns `j ≥ n` are empty (`colLen_flowDiagram_of_le`).
* `gap g r`, `gaps g`: the numbers `γ_r` and the set of these numbers. A number `w ≥ 0` is a gap if and only if
  `n - 1 - w = j - ν'_j` for some `j` (`mem_gaps_iff`).
* `innerPart_flowDiagram`, `outerPart_flowDiagram`: the Young diagram of `g_0 ≤ ⋯ ≤ g_n` without its first column is the
  Young diagram of `g_0 ≤ ⋯ ≤ g_{n-1}`, and the first column has the length `g_n`.
* `FlowChain G l m D E`: the finite chains of horizontal strips

      l = r_D, r_{D-1}, …, r_1, r_0 = s_0 ⊇ s_1 ⊇ ⋯ ⊇ s_E = m,

  where `r_w ⊆ r_{w+1}` for `w ∈ G`, and `r_{w+1} ⊆ r_w` for `w ∉ G`.
* `FlowChain.weight`: the weight `∑_w w (|r_w| - |r_{w+1}|) + ∑_i (i + 1) (|s_i| - |s_{i+1}|)`.
* `FlowChains G l m D E w c`: the chains of the weight `w` such that the cell `c` does not belong to `r_0`.

In `W1Infinity.Boxes.Flow.FlowLegs` the chains for the gaps of `g` are compared with the plane partitions.
-/

@[expose] public section

namespace W1Infinity

open VertexAlgebraTools

/-! ### The Young diagram of a flow -/

section Flow

variable {n : ℕ}

/-- **The gaps** `γ_r = g_r + r`. -/
def gap (g : Fin n → ℕ) (r : Fin n) : ℕ := g r + r

/-- The set of the gaps. -/
def gaps (g : Fin n → ℕ) : Finset ℕ := Finset.univ.image (gap g)

/-- The elements of the set of the gaps are the numbers `γ_r`. -/
theorem mem_gaps {g : Fin n → ℕ} {w : ℕ} : w ∈ gaps g ↔ ∃ r, gap g r = w := by simp [gaps]

/-- The gaps `γ_0, …, γ_{n-1}` are strictly increasing, if `g_0 ≤ ⋯ ≤ g_{n-1}`. So they are `n` different numbers. -/
theorem gap_strictMono {g : Fin n → ℕ} (hg : Monotone g) : StrictMono (gap g) := fun _ _ h =>
  Nat.add_lt_add_of_le_of_lt (hg h.le) h

/-- **The Young diagram of a flow** `g_0 ≤ ⋯ ≤ g_{n-1}`: it has at most `n` columns, and the column `j` has the length
`g_{n-1-j}`. If the numbers `g_r` are not in this order, then the column `j` has the length `min_{r ≥ n-1-j} g_r`. -/
def flowDiagram (g : Fin n → ℕ) : YoungDiagram where
  cells := (Finset.range (∑ r, g r) ×ˢ Finset.range n).filter fun x => ∀ r : Fin n, n ≤ r + x.2 + 1 → x.1 < g r
  isLowerSet := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h hx
    obtain ⟨h1, h2⟩ : i' ≤ i ∧ j' ≤ j := h
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_ofPred_eq] at hx ⊢
    exact ⟨⟨by omega, by omega⟩, fun r hr => h1.trans_lt (hx.2 r (by omega))⟩

variable {g : Fin n → ℕ}

/-- The cell `(i, j)` belongs to the Young diagram of `g_0, …, g_{n-1}` if and only if `j < n`, and `i < g_r` for all
`r ≥ n - 1 - j`. -/
theorem mem_flowDiagram {x : ℕ × ℕ} : x ∈ flowDiagram g ↔ x.2 < n ∧ ∀ r : Fin n, n ≤ r + x.2 + 1 → x.1 < g r := by
  rw [← YoungDiagram.mem_cells]
  simp only [flowDiagram, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  refine ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨?_, h.1⟩, h.2⟩⟩
  exact (h.2 ⟨n - 1 - x.2, by omega⟩ (by simp only; omega)).trans_le
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))

/-- The Young diagram of `g_0, …, g_{n-1}` has at most `n` columns. -/
theorem rowLen_flowDiagram_le (g : Fin n → ℕ) (i : ℕ) : (flowDiagram g).rowLen i ≤ n :=
  not_lt.mp fun h => (mem_flowDiagram.mp (YoungDiagram.mem_iff_lt_rowLen.mpr h)).1.false

/-- The columns `j ≥ n` of the Young diagram of `g_0, …, g_{n-1}` are empty. -/
theorem colLen_flowDiagram_of_le (g : Fin n → ℕ) {j : ℕ} (hj : n ≤ j) : (flowDiagram g).colLen j = 0 :=
  Nat.eq_zero_of_not_pos fun h => (mem_flowDiagram.mp (YoungDiagram.mem_iff_lt_colLen.mpr h)).1.not_ge hj

/-- **The columns of the Young diagram of a flow** `g_0 ≤ ⋯ ≤ g_{n-1}`: the column `n - 1 - r` has the length `g_r`. -/
theorem colLen_flowDiagram (hg : Monotone g) (r : Fin n) : (flowDiagram g).colLen (n - 1 - r) = g r := by
  refine eq_of_forall_lt_iff fun i => YoungDiagram.mem_iff_lt_colLen.symm.trans (mem_flowDiagram.trans ?_)
  refine ⟨fun h => h.2 r (by simp only; omega), fun h => ⟨by simp only; omega, fun s hs => h.trans_le (hg ?_)⟩⟩
  exact Fin.le_def.mpr (by simp only at hs; omega)

/-- **A sum over the cells of the Young diagram of a flow** `g_0 ≤ ⋯ ≤ g_{n-1}`, column by column. -/
theorem sum_cells_flowDiagram {A : Type*} [AddCommMonoid A] (hg : Monotone g) (f : ℕ × ℕ → A) :
    ∑ x ∈ (flowDiagram g).cells, f x = ∑ r : Fin n, ∑ i ∈ Finset.range (g r), f (i, n - 1 - r) := by
  rw [Finset.sum_finset_product_right' _ (Finset.univ.image fun r : Fin n => n - 1 - (r : ℕ))
    (fun j => Finset.range ((flowDiagram g).colLen j)) (fun x => ?_) (f := fun i j => f (i, j)),
    Finset.sum_image fun r _ s _ h => Fin.ext (by omega)]
  · exact Finset.sum_congr rfl fun r _ => by rw [colLen_flowDiagram hg]
  · rw [Finset.mem_range, ← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_cells, iff_and_self]
    intro h
    have h1 := (mem_flowDiagram.mp h).1
    exact Finset.mem_image.mpr ⟨⟨n - 1 - x.2, by omega⟩, Finset.mem_univ _, by simp only; omega⟩

/-- **The gaps and the columns of the Young diagram** of `g_0 ≤ ⋯ ≤ g_{n-1}`: a number `w` is a gap if and only if
`n - 1 - w = j - ν'_j` for some `j = 0, 1, 2, …`, where `ν'_j` is the length of the column `j`. -/
theorem mem_gaps_iff (hg : Monotone g) {w : ℕ} :
    w ∈ gaps g ↔ ∃ j : ℕ, (n : ℤ) - 1 - w = j - (flowDiagram g).colLen j := by
  simp only [mem_gaps, gap]
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨n - 1 - r, by rw [colLen_flowDiagram hg]; omega⟩
  · rintro ⟨j, hj⟩
    obtain h | h := lt_or_ge j n
    · have h1 := colLen_flowDiagram hg ⟨n - 1 - j, by omega⟩
      rw [show n - 1 - (n - 1 - j) = j by omega] at h1
      exact ⟨⟨n - 1 - j, by omega⟩, by simp only; omega⟩
    · rw [colLen_flowDiagram_of_le g h] at hj
      omega

/-- The Young diagram of the flow zero is empty. -/
theorem flowDiagram_zero : flowDiagram (0 : Fin n → ℕ) = ⊥ :=
  SetLike.ext fun x => iff_of_false (fun h => by
    have h1 := mem_flowDiagram.mp h
    exact Nat.not_lt_zero _ (h1.2 ⟨n - 1 - x.2, by omega⟩ (by simp only; omega))) (YoungDiagram.notMem_bot x)

/-- **Removing the first column** of the Young diagram of `g_0 ≤ ⋯ ≤ g_n` gives the Young diagram of
`g_0 ≤ ⋯ ≤ g_{n-1}`. -/
theorem innerPart_flowDiagram {g : Fin (n + 1) → ℕ} (hg : Monotone g) :
    innerPart (flowDiagram g) 0 1 = flowDiagram (g ∘ Fin.castSucc) := by
  refine SetLike.ext fun x => mem_innerPart.trans (mem_flowDiagram.trans (Iff.trans ?_ mem_flowDiagram.symm))
  simp only [Nat.add_lt_add_iff_right, Function.comp_apply, add_zero]
  refine and_congr_right fun h => ⟨fun h1 r hr => h1 _ (by simp only [Fin.val_castSucc]; omega), fun h1 r hr => ?_⟩
  refine (h1 ⟨n - 1 - x.2, by omega⟩ (by simp only; omega)).trans_le (hg (Fin.le_def.mpr ?_))
  simp only [Fin.val_castSucc]
  omega

/-- **The first column** of the Young diagram of `g_0 ≤ ⋯ ≤ g_n` is the Young diagram with one column of the length
`g_n`. -/
theorem outerPart_flowDiagram (g : Fin (n + 1) → ℕ) :
    outerPart (flowDiagram g) 0 1 = flowDiagram ![g (Fin.last n)] := by
  refine SetLike.ext fun x => mem_outerPart.trans ?_
  rw [mem_flowDiagram, mem_flowDiagram]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, fun r _ => by simpa using h1.2 (Fin.last n) (by simp)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨by omega, fun r hr => ?_⟩, by omega⟩
    obtain rfl : r = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
    simpa using h2 0 (by simp)

end Flow

/-! ### Finite chains -/

/-- **A finite chain of horizontal strips with given directions**: Young diagrams

    l = r_D, r_{D-1}, …, r_1, r_0 = s_0 ⊇ s_1 ⊇ ⋯ ⊇ s_E = m.

Two neighbours differ by a horizontal strip. For `w ∈ G` the step from `r_{w+1}` to `r_w` makes the diagram smaller, and
for `w ∉ G` it makes it larger. -/
@[ext] structure FlowChain (G : Finset ℕ) (l m : YoungDiagram) (D E : ℕ) where
  /-- The Young diagrams `r_0, …, r_D`. -/
  right : Fin (D + 1) → YoungDiagram
  /-- The Young diagrams `s_0, …, s_E`. -/
  left : Fin (E + 1) → YoungDiagram
  /-- `r_0 = s_0`. -/
  zero : right 0 = left 0
  /-- `r_D = l`. -/
  right_last : right (Fin.last D) = l
  /-- `s_E = m`. -/
  left_last : left (Fin.last E) = m
  /-- The steps that make the diagram smaller. -/
  strip_down : ∀ w : Fin D, (w : ℕ) ∈ G → IsHorizontalStrip (right w.castSucc) (right w.succ)
  /-- The steps that make the diagram larger. -/
  strip_up : ∀ w : Fin D, (w : ℕ) ∉ G → IsHorizontalStrip (right w.succ) (right w.castSucc)
  /-- The difference `s_i/s_{i+1}` is a horizontal strip. -/
  strip_left : ∀ i : Fin E, IsHorizontalStrip (left i.succ) (left i.castSucc)

/-- **The weight of a chain**: `∑_{w < D} w (|r_w| - |r_{w+1}|) + ∑_{i < E} (i + 1) (|s_i| - |s_{i+1}|)`. It can be
negative. -/
def FlowChain.weight {G : Finset ℕ} {l m : YoungDiagram} {D E : ℕ} (F : FlowChain G l m D E) : ℤ :=
  ∑ w : Fin D, (w : ℤ) * ((F.right w.castSucc).card - (F.right w.succ).card) +
    ∑ i : Fin E, ((i : ℤ) + 1) * ((F.left i.castSucc).card - (F.left i.succ).card)

/-- **The chains of the weight `w`** for which the cell `c` does not belong to the diagram `r_0`. -/
abbrev FlowChains (G : Finset ℕ) (l m : YoungDiagram) (D E : ℕ) (w : ℤ) (c : ℕ × ℕ) : Type :=
  {F : FlowChain G l m D E // F.weight = w ∧ c ∉ F.right 0}

end W1Infinity
