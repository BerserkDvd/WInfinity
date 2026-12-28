module

public import W1Infinity.Boxes.FlowLegs

/-!
# The gaps of a Young diagram on the two sides of a diagonal

Let `ν` be a Young diagram, and let `n ≥ 0`. A cell of a Young diagram is a pair `(row, column)`, and rows and columns
are counted from zero. `ν_r` is the length of the row `r`, and `ν'_j` the length of the column `j`. Let `h_c` be the row
in which the diagonal `{(i, i + c)}` leaves `ν` (`exitRow ν c`). The plane partitions with the asymptotic Young diagrams
`ν`, `l`, `mᵗ` are cut into the slices `b₃ - b₂ = c` (`W1Infinity.Boxes.FlowSlices`). The step from the slice `c` to the
slice `c + 1` makes the slice smaller if `h_{c+1} = h_c`, which holds if and only if `c = j - ν'_j` for a column `j`
(`exitRow_add_one_eq_iff`), and larger otherwise, which holds if and only if `c + 1 = ν_r - r` for a row `r`
(`exitRow_eq_add_one_iff`). This file describes these steps on the two sides of the slice `n`.

**The data of `ν`.** Let `p = h_n` be the number of the cells `(t, n + t)` of `ν` on the diagonal `n`
(`mem_diagonal_iff_lt`). If `(M, M + n) ∉ ν`, then `p ≤ M`.

* `leftFlow ν n p`: the numbers `g_i = ν'_{n+p-1-i} - p`, `i = 0, …, n + p - 1`. They are weakly increasing, and their
  gaps `γ_i = g_i + i` are the numbers `n - 1 - j + ν'_j`, `j = n + p - 1 - i` (`gap_leftFlow`). These are the `n + p`
  steps on the side of the slices `c < n` that make the slices smaller (`mem_gaps_leftFlow`). The smallest gap is
  `α = ν'_{n+p-1} - p`. The `n` rows `i = p, …, p + n - 1` belong to the columns `j < n` of `ν`, and the `p` rows
  `i = p - 1 - t` to the cells `(t, n + t)` of the diagonal: their gaps are the legs `ν'_{n+t} - t - 1` of these cells.
* `rightFlow ν n p`: the numbers `ν_{p-1-i} - n - p`, `i = 0, …, p - 1`. They are weakly increasing, and their gaps are
  the numbers `ν_r - r - n - 1`, `r = p - 1 - i` (`gap_rightFlow`), the arms of the cells `(r, n + r)`. These are the
  `p` steps on the side of the slices `c ≥ n` that make the slices larger: the step from `n + k` to `n + k + 1` makes
  the slice larger if and only if `k` is one of these gaps (`mem_gaps_rightFlow`).
* `IsBiGaps ν n G G'`: the two finite sets `G`, `G'` describe these steps. This holds for the gaps of the two flows
  (`isBiGaps_flows`), and for the diagram of a flow with at most `n` columns and `G' = ∅` (`isBiGaps_flowDiagram`), the
  case of `W1Infinity.Boxes.FlowLegs`.
* `leftFlow_flowDiagram`: for the diagram of a flow `g` with at most `n` columns, `p = 0` and the left flow is `g`.
* `exitRow_innerPart`, `leftFlow_innerPart`, `rightFlow_innerPart`: removing the first row and the first column of `ν`
  removes one cell of the diagonal and the last number of both flows: the row `n + p - 1` of the left flow, which comes
  from the column `0` of `ν`, and the row `p - 1` of the right flow, which comes from the row `0` of `ν`. This is the
  step of an induction on the cells of the diagonal.

*Proof of `exitRow_eq_add_one_iff`.* The diagonal `-c` of the transposed diagram leaves it in the row `h_c + c`
(`exitRow_transpose`). So the statement is `exitRow_add_one_eq_iff` for `νᵗ`, whose columns are the rows of `ν`.

*Proof of `mem_gaps_leftFlow`.* Let `n - 1 - w = j - ν'_j`. Then `ν'_j ≥ j - n + 1`, so `j < n` or `(j - n, j) ∈ ν`.
In the second case `j - n < p`. In both cases `j ≤ n + p - 1`, and `w` is the gap of the row `n + p - 1 - j`. Every
column `j ≤ n + p - 1` has at least `p` cells, because the cell `(p - 1, n + p - 1)` belongs to `ν` if `p > 0`. So the
numbers `ν'_j - p` are the true differences.

*Proof of `mem_gaps_rightFlow`.* By `exitRow_eq_add_one_iff` the step is a step upwards if and only if
`n + k + 1 = ν_r - r` for a row `r`. Then `ν_r > n + r`, so `(r, n + r) ∈ ν` and `r < p`, and `k = ν_r - r - n - 1`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

/-! ### Steps upwards -/

section Transpose

/-- One half of `exitRow_transpose`: the first pair `(h_c, j)` on the diagonal `c` outside of `ν` gives the pair
`(j, h_c)` on the diagonal `-c` outside of `νᵗ`. -/
private theorem exitRow_transpose_le (ν : YoungDiagram) (c : ℤ) :
    (exitRow ν.transpose (-c) : ℤ) ≤ exitRow ν c + c := by
  obtain ⟨j, hj, h⟩ := exists_exitRow ν c
  have h1 : ¬ j < exitRow ν.transpose ((exitRow ν c : ℕ) - (j : ℤ)) := by
    rw [lt_exitRow_iff, YoungDiagram.mem_transpose]
    exact h
  rw [show ((exitRow ν c : ℕ) : ℤ) - j = -c by omega] at h1
  omega

variable (ν : YoungDiagram) (c : ℤ)

/-- **The transposed diagram**: the diagonal `-c` of `νᵗ` leaves it in the row `h_c + c`, where `h_c` is the row in
which the diagonal `c` leaves `ν`. -/
theorem exitRow_transpose : (exitRow ν.transpose (-c) : ℤ) = exitRow ν c + c := by
  have h1 := exitRow_transpose_le ν c
  have h2 := exitRow_transpose_le ν.transpose (-c)
  rw [YoungDiagram.transpose_transpose, neg_neg] at h2
  omega

/-- **The diagonal `c + 1` leaves `ν` one row earlier than the diagonal `c`** if and only if `c + 1 = ν_r - r` for some
row `r = 0, 1, 2, …`, where `ν_r` is the length of the row `r`. -/
theorem exitRow_eq_add_one_iff : exitRow ν c = exitRow ν (c + 1) + 1 ↔ ∃ r : ℕ, c + 1 = ν.rowLen r - r := by
  -- the statement `exitRow_add_one_eq_iff` for the columns of the transposed diagram
  have h := exitRow_add_one_eq_iff ν.transpose (-(c + 1))
  have h1 := exitRow_transpose ν c
  have h2 := exitRow_transpose ν (c + 1)
  rw [show -(c + 1) + 1 = -c by ring] at h
  simp only [YoungDiagram.colLen_transpose] at h
  constructor
  · intro e
    obtain ⟨r, hr⟩ := h.mp (by omega)
    exact ⟨r, by omega⟩
  · rintro ⟨r, hr⟩
    have := h.mpr ⟨r, by omega⟩
    omega

end Transpose

/-! ### The cells of the diagonal `n` -/

section Diagonal

variable {ν : YoungDiagram} {n p : ℕ}

/-- **The cells of the diagonal `n`**: if `p` is the row in which the diagonal `n` leaves `ν`, then `(t, n + t)` is a
cell of `ν` if and only if `t < p`. -/
theorem mem_diagonal_iff_lt (hp : exitRow ν n = p) {t : ℕ} : (t, n + t) ∈ ν ↔ t < p := by
  rw [← lt_exitRow_iff, show ((n + t : ℕ) : ℤ) - t = n by omega, hp]

/-- If `(M, M + n)` is not a cell of `ν`, then the diagonal `n` leaves `ν` in a row `≤ M`. -/
theorem exitRow_le_of_notMem {M : ℕ} (h : (M, M + n) ∉ ν) : exitRow ν n ≤ M :=
  not_lt.mp fun h' => h (by rw [add_comm]; exact (mem_diagonal_iff_lt rfl).mpr h')

/-- Every column `j < n + p` of `ν` has at least `p` cells, because the cell `(p - 1, n + p - 1)` belongs to `ν`. -/
private theorem le_colLen (hp : exitRow ν n = p) {j : ℕ} (hj : j < n + p) : p ≤ ν.colLen j := by
  obtain _ | p := p
  · exact Nat.zero_le _
  · have h := (mem_diagonal_iff_lt hp).mpr (Nat.lt_succ_self p)
    have h' : (p, j) ∈ ν := ν.up_left_mem le_rfl (show j ≤ n + p by omega) h
    have := YoungDiagram.mem_iff_lt_colLen.mp h'
    omega

/-- Every row `r < p` of `ν` has at least `n + p` cells, because the cell `(p - 1, n + p - 1)` belongs to `ν`. -/
private theorem le_rowLen (hp : exitRow ν n = p) {r : ℕ} (hr : r < p) : n + p ≤ ν.rowLen r := by
  have h := (mem_diagonal_iff_lt hp).mpr (show p - 1 < p by omega)
  have := YoungDiagram.mem_iff_lt_rowLen.mp (ν.up_left_mem (show r ≤ p - 1 by omega) le_rfl h)
  omega

end Diagonal

/-! ### The two flows -/

/-- **The flow on the side of the slices `c < n`**: the numbers `g_i = ν'_{n+p-1-i} - p`, `i = 0, …, n + p - 1`. -/
def leftFlow (ν : YoungDiagram) (n p : ℕ) : Fin (n + p) → ℕ := fun i => ν.colLen (n + p - 1 - i) - p

/-- **The flow on the side of the slices `c ≥ n`**: the numbers `ν_{p-1-i} - n - p`, `i = 0, …, p - 1`. -/
def rightFlow (ν : YoungDiagram) (n p : ℕ) : Fin p → ℕ := fun i => ν.rowLen (p - 1 - i) - (n + p)

variable {ν : YoungDiagram} {n p : ℕ}

variable (ν n p) in
/-- The numbers of the left flow are weakly increasing. -/
theorem monotone_leftFlow : Monotone (leftFlow ν n p) := fun i i' h =>
  Nat.sub_le_sub_right (ν.colLen_anti _ _ (by have := Fin.le_iff_val_le_val.mp h; omega)) p

variable (ν n p) in
/-- The numbers of the right flow are weakly increasing. -/
theorem monotone_rightFlow : Monotone (rightFlow ν n p) := fun i i' h =>
  Nat.sub_le_sub_right (ν.rowLen_anti _ _ (by have := Fin.le_iff_val_le_val.mp h; omega)) (n + p)

/-- **The gaps of the left flow**: the gap of the row `i` is `n - 1 - j + ν'_j` for the column `j = n + p - 1 - i`. For
`j < n` this is `g_c + c` with `c = n - 1 - j` and `g_c = ν'_{n-1-c}`, the gap of the row `c` of the block in
`W1Infinity.Boxes.FlowLegs`. For `j = n + t`, `t < p`, it is the leg `ν'_{n+t} - t - 1` of the cell `(t, n + t)`. -/
theorem gap_leftFlow (hp : exitRow ν n = p) (i : Fin (n + p)) :
    (gap (leftFlow ν n p) i : ℤ) = n - 1 - (n + p - 1 - i : ℕ) + ν.colLen (n + p - 1 - i) := by
  have h := le_colLen hp (j := n + p - 1 - i) (by omega)
  have := i.isLt
  simp only [gap, leftFlow]
  omega

/-- **The gaps of the right flow**: the gap of the row `i` is `ν_r - r - n - 1` for the row `r = p - 1 - i` of `ν`, the
arm of the cell `(r, n + r)`. -/
theorem gap_rightFlow (hp : exitRow ν n = p) (i : Fin p) :
    (gap (rightFlow ν n p) i : ℤ) = ν.rowLen (p - 1 - i) - (p - 1 - i : ℕ) - n - 1 := by
  have h := le_rowLen hp (r := p - 1 - i) (by omega)
  have := i.isLt
  simp only [gap, rightFlow]
  omega

/-- **The steps on the side of the slices `c < n`.** A number `w ≥ 0` is a gap of the left flow if and only if
`n - 1 - w = j - ν'_j` for a column `j`: then the step from the slice `n - 1 - w` to the slice `n - w` makes the slice
smaller. -/
theorem mem_gaps_leftFlow (hp : exitRow ν n = p) {w : ℕ} :
    w ∈ gaps (leftFlow ν n p) ↔ ∃ j : ℕ, (n : ℤ) - 1 - w = j - ν.colLen j := by
  rw [mem_gaps]
  constructor
  · rintro ⟨i, rfl⟩
    have := gap_leftFlow hp i
    exact ⟨n + p - 1 - i, by omega⟩
  · rintro ⟨j, hj⟩
    -- the column `j` reaches the diagonal `n`, so `j < n + p`
    have h1 : j < n + p := by
      by_contra h
      have h2 : (j - n, n + (j - n)) ∈ ν := by
        rw [show n + (j - n) = j by omega, YoungDiagram.mem_iff_lt_colLen]
        omega
      have := (mem_diagonal_iff_lt hp).mp h2
      omega
    refine ⟨⟨n + p - 1 - j, by omega⟩, ?_⟩
    have := gap_leftFlow hp ⟨n + p - 1 - j, by omega⟩
    simp only [show n + p - 1 - (n + p - 1 - j) = j by omega] at this
    omega

/-- **The steps on the side of the slices `c ≥ n`.** A number `k ≥ 0` is a gap of the right flow if and only if the
diagonal `n + k + 1` leaves `ν` one row earlier than the diagonal `n + k`: then the step from the slice `n + k` to the
slice `n + k + 1` makes the slice larger. -/
theorem mem_gaps_rightFlow (hp : exitRow ν n = p) {k : ℕ} :
    k ∈ gaps (rightFlow ν n p) ↔ exitRow ν (n + k) = exitRow ν (n + k + 1) + 1 := by
  rw [exitRow_eq_add_one_iff, mem_gaps]
  constructor
  · rintro ⟨i, rfl⟩
    have := gap_rightFlow hp i
    exact ⟨p - 1 - i, by omega⟩
  · rintro ⟨r, hr⟩
    -- the row `r` reaches the diagonal `n`, so `r < p`
    have h1 : r < p := (mem_diagonal_iff_lt hp).mp (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
    refine ⟨⟨p - 1 - r, by omega⟩, ?_⟩
    have := gap_rightFlow hp ⟨p - 1 - r, by omega⟩
    simp only [show p - 1 - (p - 1 - r) = r by omega] at this
    omega

/-! ### The two sets of gaps -/

/-- **The two sets of steps of a Young diagram `ν` around the slice `n`.** A number `w ≥ 0` belongs to `G` if and only
if the step from the slice `n - 1 - w` to the slice `n - w` makes the slices smaller, and a number `k ≥ 0` belongs to
`G'` if and only if the step from the slice `n + k` to the slice `n + k + 1` makes the slices larger. -/
structure IsBiGaps (ν : YoungDiagram) (n : ℕ) (G G' : Finset ℕ) : Prop where
  /-- The steps on the side of the slices `c < n`. -/
  left : ∀ w : ℕ, w ∈ G ↔ ∃ j : ℕ, (n : ℤ) - 1 - w = j - ν.colLen j
  /-- The steps on the side of the slices `c ≥ n`. -/
  right : ∀ k : ℕ, k ∈ G' ↔ exitRow ν (n + k) = exitRow ν (n + k + 1) + 1

/-- **The gaps of the two flows** describe the steps of `ν` around the slice `n`. -/
theorem isBiGaps_flows (hp : exitRow ν n = p) : IsBiGaps ν n (gaps (leftFlow ν n p)) (gaps (rightFlow ν n p)) :=
  ⟨fun _ => mem_gaps_leftFlow hp, fun _ => mem_gaps_rightFlow hp⟩

/-- **The diagram of a flow with at most `n` columns**: the steps on the side of the slices `c < n` are the gaps of the
flow, and on the side of the slices `c ≥ n` all steps make the slices smaller. -/
theorem isBiGaps_flowDiagram {g : Fin n → ℕ} (hg : Monotone g) : IsBiGaps (flowDiagram g) n (gaps g) ∅ := by
  refine ⟨fun w => mem_gaps_iff hg, fun k => iff_of_false (Finset.notMem_empty k) fun h => ?_⟩
  have h0 := rowLen_flowDiagram_le g 0
  rw [exitRow_of_rowLen_le (by omega), exitRow_of_rowLen_le (by omega)] at h
  omega

/-- For the diagram of a flow `g` with at most `n` columns the diagonal `n` contains no cell. -/
theorem exitRow_flowDiagram (g : Fin n → ℕ) : exitRow (flowDiagram g) n = 0 :=
  exitRow_of_rowLen_le (Nat.cast_le.mpr (rowLen_flowDiagram_le g 0))

/-- **For the diagram of a flow `g` with at most `n` columns the left flow is `g`**, with `p = 0`. -/
theorem leftFlow_flowDiagram {g : Fin n → ℕ} (hg : Monotone g) : leftFlow (flowDiagram g) n 0 = g :=
  funext fun i => by simpa [leftFlow] using colLen_flowDiagram hg i

/-! ### Removing the first row and the first column -/

/-- **One cell less on the diagonal.** If the diagonal `n` contains the `p + 1` cells `(t, n + t)`, `t ≤ p`, then the
diagram without its first row and its first column contains `p` cells of the diagonal `n`. -/
theorem exitRow_innerPart (hp : exitRow ν n = p + 1) : exitRow (innerPart ν 1 1) n = p := by
  refine eq_of_forall_lt_iff fun t => (mem_diagonal_iff_lt rfl).symm.trans ?_
  rw [mem_innerPart]
  dsimp only
  rw [show n + t + 1 = n + (t + 1) by omega, mem_diagonal_iff_lt hp]
  omega

variable (ν n p) in
/-- **The left flow without the first row and the first column.** The numbers `leftFlow (innerPart ν 1 1) n p` are the
first `n + p` numbers of `leftFlow ν n (p + 1)`. If `ν` has `p + 1` cells on the diagonal `n`, then these are the left
flows of the two diagrams (`exitRow_innerPart`), and the last number of the left flow of `ν` is removed. -/
theorem leftFlow_innerPart :
    leftFlow (innerPart ν 1 1) n p = leftFlow ν n (p + 1) ∘ Fin.castSucc := by
  funext i
  have := i.isLt
  simp only [leftFlow, Function.comp_apply, Fin.val_castSucc, colLen_innerPart]
  rw [show n + p - 1 - (i : ℕ) + 1 = n + (p + 1) - 1 - i by omega]
  omega

variable (ν n p) in
/-- **The right flow without the first row and the first column.** The numbers `rightFlow (innerPart ν 1 1) n p` are
the first `p` numbers of `rightFlow ν n (p + 1)`. If `ν` has `p + 1` cells on the diagonal `n`, then these are the right
flows of the two diagrams (`exitRow_innerPart`), and the last number of the right flow of `ν` is removed. -/
theorem rightFlow_innerPart :
    rightFlow (innerPart ν 1 1) n p = rightFlow ν n (p + 1) ∘ Fin.castSucc := by
  funext i
  have := i.isLt
  simp only [rightFlow, Function.comp_apply, Fin.val_castSucc, rowLen_innerPart]
  rw [show p - 1 - (i : ℕ) + 1 = p + 1 - 1 - i by omega]
  omega

/-! ### The weight of the legs -/

/-- **The weight of the legs** `(ν, l, mᵗ)` around the slice `n`: the number
`∑_{(r,s) ∈ l} (r + 1 - n) + ∑_{(r,s) ∈ m} (r + n)`, minus the overlap of the three legs. It can be negative. The weight
of every two-sided chain for the gaps of `ν` is at least this number (`W1Infinity.BiChain.biLegsWeight_le`). -/
def biLegsWeight (ν : YoungDiagram) (n : ℕ) (l m : YoungDiagram) : ℤ :=
  ∑ x ∈ l.cells, ((x.1 : ℤ) + 1 - n) + ∑ x ∈ m.cells, ((x.1 : ℤ) + n) - legsOverlap ![ν, l, m.transpose]

/-- For the diagram of a flow the weight of the legs is the one of `W1Infinity.Boxes.FlowLegs`. -/
theorem biLegsWeight_flowDiagram (g : Fin n → ℕ) (l m : YoungDiagram) :
    biLegsWeight (flowDiagram g) n l m = flowLegsWeight g l m := rfl

end W1Infinity
