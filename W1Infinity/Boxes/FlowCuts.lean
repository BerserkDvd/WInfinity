module

public import W1Infinity.Boxes.FlowChains
public import W1Infinity.Boxes.TightBoxes

/-!
# Cuts and tight boxes for three legs

Let `g_0 ≤ ⋯ ≤ g_{n-1}` be natural numbers, let `ν` be the Young diagram with the columns `g_{n-1}, …, g_0`
(`flowDiagram g`), and let `l` and `m` be Young diagrams. The cells of a Young diagram are the pairs (row, column),
counted from zero. The modules of line operators with three labels belong to the plane partitions with the asymptotic
Young diagrams `Λ = (ν, l, mᵗ)` that do not contain the box `(L, M, M + n)`. This file contains the statements on these
legs and on these boxes that are needed for an induction on `n`. The case `ν = ∅` is in `W1Infinity.Boxes.TightBoxes`.

**The box `(L, M, M + n)`.** The leg in the direction 1 consists of the boxes `b` with `(b₂, b₃) ∈ ν`. The diagram `ν`
has at most `n` columns, so all these boxes satisfy `b₃ < n`. The boxes `(L, M, M + n) - k(1,1,1)`, `0 ≤ k ≤ M`, have a
third coordinate `≥ n`. So the leg in the direction 1 contains none of them.

* `corner_notMem_flowLegs_iff`: the box `(L, M, M + n)` lies outside of the legs `(ν, l, mᵗ)` if and only if
  `(M + n, L)` is not a cell of `l` and `(M, L)` is not a cell of `m`.
* `isTight_flowLegs_iff`: **the box is tight for the legs `(ν, l, mᵗ)` if and only if it is tight for the legs
  `(∅, l, mᵗ)`.** For a box outside of the legs the condition is `L = 0`, or `M = 0`, or `(M + n - 1, L - 1) ∈ l`, or
  `(M - 1, L - 1) ∈ m` (`isTight_flowLegs_iff_mem`).
* `exists_isTight_flowLegs`: if the box `(L, M, M + n)` lies outside of the legs, then there is a number `k ≥ 0` such
  that the box `(L - k, M - k, M - k + n)` is tight.

**Cuts.** A box `a` cuts the legs into the outer legs and the inner legs (`W1Infinity.Boxes.LegCuts`). In the following
statements the flow consists of the numbers `g_0 ≤ ⋯ ≤ g_n`, so `ν` has at most `n + 1` columns.

* `outerLegs_flow_e₃`, `innerLegs_flow_e₃`: **the cut at the box `(0, 0, 1)`** separates the first column of `ν` and the
  first row of `l` from the remaining columns of `ν`, from the remaining rows of `l`, and from `m`. The first column of
  `ν` has the length `g_n`, and the remaining columns form the Young diagram of `g_0 ≤ ⋯ ≤ g_{n-1}`.
* `outerLegs_flow_corner`, `innerLegs_flow_corner`: **the cut at the box `(L, M, M + n)`**, if `(M, L)` is not a cell of
  `m`, and if `M = 0` or `g_0 = 0`. It separates the column number `n` of `ν` and the part of `l` with the rows
  `≥ M + n` and the columns `≥ L` from the rest. The column number `n` of `ν` has the length `g_0`, and the remaining
  columns form the Young diagram of `g_1 ≤ ⋯ ≤ g_n`.
* `flowDiagram_cons_zero`: the Young diagram does not change if one puts the number zero in front of `g_0, …, g_{n-1}`.
  So the boxes `(L, M, M + n + s)`, `s = 0, 1, 2, …`, can be considered for the same legs.
-/

@[expose] public section

namespace W1Infinity

open BoxSet

variable {l m : YoungDiagram}

/-! ### The legs `(ν, l, mᵗ)` -/

/-- The boxes of the legs with the asymptotic Young diagrams `ν`, `l`, `mᵗ`. -/
theorem mem_threeLegs_iff {ν : YoungDiagram} {b : Box} : b ∈ (legs ![ν, l, m.transpose]).boxes ↔
    (b 1, b 2) ∈ ν ∨ (b 2, b 0) ∈ l ∨ (b 1, b 0) ∈ m := by
  simp [mem_legs_iff]

/-- **The outer legs** of the legs `(ν, l, mᵗ)` for the cut at the box `(a, b, c)`: the diagram `ν` is cut at the cell
`(b, c)`, the diagram `l` at the cell `(c, a)`, and `m` at the cell `(b, a)`. -/
theorem outerLegs_threeLegs (ν l m : YoungDiagram) (a b c : ℕ) : outerLegs ![ν, l, m.transpose] ![a, b, c] =
    ![outerPart ν b c, outerPart l c a, (outerPart m b a).transpose] := by
  refine funext fun i => ?_
  fin_cases i
  · rfl
  · rfl
  · exact outerPart_transpose m _ _

/-- **The inner legs** of the legs `(ν, l, mᵗ)` for the cut at the box `(a, b, c)`: the diagram `ν` is cut at the cell
`(b, c)`, the diagram `l` at the cell `(c, a)`, and `m` at the cell `(b, a)`. -/
theorem innerLegs_threeLegs (ν l m : YoungDiagram) (a b c : ℕ) : innerLegs ![ν, l, m.transpose] ![a, b, c] =
    ![innerPart ν b c, innerPart l c a, (innerPart m b a).transpose] := by
  refine funext fun i => ?_
  fin_cases i
  · rfl
  · rfl
  · exact innerPart_transpose m _ _

/-! ### The Young diagram of a flow -/

section Diagram

variable {n : ℕ}

/-- **A zero in front of the flow.** The Young diagram of the numbers `0, g_0, …, g_{n-1}` is the Young diagram of
`g_0, …, g_{n-1}`. -/
theorem flowDiagram_cons_zero (g : Fin n → ℕ) : flowDiagram (Fin.cons 0 g : Fin (n + 1) → ℕ) = flowDiagram g := by
  refine SetLike.ext fun x => mem_flowDiagram.trans (Iff.trans ?_ mem_flowDiagram.symm)
  rw [Fin.forall_fin_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, Nat.not_lt_zero, imp_false]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by omega, fun r hr => h3 r (by omega)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, by omega, fun r hr => h2 r (by omega)⟩

variable {g : Fin (n + 1) → ℕ} {M : ℕ}

/-- **Removing the column number `n`.** Let `ν` be the Young diagram of `g_0 ≤ ⋯ ≤ g_n`, and let `M = 0` or `g_0 = 0`.
The outer part of `ν` for the cut at the cell `(M, M + n)` is the Young diagram of `g_1 ≤ ⋯ ≤ g_n`. For `M = 0` this is
`ν` without the column number `n`. For `M > 0` this column is empty. -/
theorem outerPart_flowDiagram_corner (h : M = 0 ∨ g 0 = 0) :
    outerPart (flowDiagram g) M (M + n) = flowDiagram (g ∘ Fin.succ) := by
  refine SetLike.ext fun x => mem_outerPart.trans ?_
  simp only [mem_flowDiagram, Fin.forall_fin_succ, Fin.val_zero, Fin.val_succ, Function.comp_apply]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    refine ⟨?_, fun r hr => h3 r (by omega)⟩
    by_contra h5
    have h6 := h2 (by omega)
    omega
  · rintro ⟨h1, h2⟩
    exact ⟨⟨by omega, fun h => by omega, fun r hr => h2 r (by omega)⟩, by omega⟩

/-- **The column number `n`.** Let `ν` be the Young diagram of `g_0 ≤ ⋯ ≤ g_n`, and let `M = 0` or `g_0 = 0`. The inner
part of `ν` for the cut at the cell `(M, M + n)` is the Young diagram with one column of the length `g_0`. -/
theorem innerPart_flowDiagram_corner (hg : Monotone g) (h : M = 0 ∨ g 0 = 0) :
    innerPart (flowDiagram g) M (M + n) = flowDiagram ![g 0] := by
  refine SetLike.ext fun x => mem_innerPart.trans ?_
  simp only [mem_flowDiagram]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by omega, fun r _ => ?_⟩
    have h3 := h2 0 (by simp only [Fin.val_zero]; omega)
    rw [Matrix.cons_val_fin_one]
    omega
  · rintro ⟨h1, h2⟩
    have h3 : x.1 < g 0 := h2 0 (by simp)
    obtain rfl := h.resolve_right (by omega)
    exact ⟨by omega, fun r _ => h3.trans_le (hg (Fin.zero_le r))⟩

end Diagram

/-! ### The Young diagram of a flow as the first leg -/

section Flow

variable {n : ℕ}

/-- The leg in the direction 1 with the Young diagram of `g_0, …, g_{n-1}` contains no box with a third coordinate
`≥ n`, because this Young diagram has at most `n` columns. -/
theorem mem_flowLegs_iff {g : Fin n → ℕ} {b : Box} (hb : n ≤ b 2) :
    b ∈ (legs ![flowDiagram g, l, m.transpose]).boxes ↔ b ∈ (legs ![⊥, l, m.transpose]).boxes := by
  rw [mem_threeLegs_iff, mem_legs_bot_iff, or_iff_right fun h => (mem_flowDiagram.mp h).1.not_ge hb]

variable {g : Fin n → ℕ} {L M : ℕ}

/-- **The box outside of the legs.** The box `(L, M, M + n)` lies outside of the legs `(ν, l, mᵗ)`, where `ν` is the
Young diagram of `g_0, …, g_{n-1}`, if and only if `(M + n, L)` is not a cell of `l` and `(M, L)` is not a cell of `m`.
-/
theorem corner_notMem_flowLegs_iff :
    ![L, M, M + n] ∉ (legs ![flowDiagram g, l, m.transpose]).boxes ↔ (M + n, L) ∉ l ∧ (M, L) ∉ m :=
  (mem_flowLegs_iff (b := ![L, M, M + n]) (Nat.le_add_left n M)).not.trans corner_notMem_legs_iff

/-- **Tight boxes.** The box `(L, M, M + n)` is tight for the legs `(ν, l, mᵗ)`, where `ν` is the Young diagram of
`g_0, …, g_{n-1}`, if and only if it is tight for the legs `(∅, l, mᵗ)`. -/
theorem isTight_flowLegs_iff :
    IsTight ![flowDiagram g, l, m.transpose] ![L, M, M + n] ↔ IsTight ![⊥, l, m.transpose] ![L, M, M + n] := by
  rw [isTight_iff, isTight_iff, mem_flowLegs_iff (b := ![L, M, M + n]) (Nat.le_add_left n M)]
  refine and_congr_right fun _ => forall_congr' fun c => imp_congr_right fun hc => mem_flowLegs_iff ?_
  -- the second coordinate of the box `c = (L, M, M + n) - (1,1,1)` is `M - 1 ≥ 0`
  have h1 : M = c 1 + 1 := hc 1
  have h2 : M + n = c 2 + 1 := hc 2
  omega

/-- **Tight boxes, written out.** The box `(L, M, M + n)` is tight for the legs `(ν, l, mᵗ)`, where `ν` is the Young
diagram of `g_0, …, g_{n-1}`, if and only if it lies outside of the legs, and `L = 0`, or `M = 0`, or
`(M + n - 1, L - 1)` is a cell of `l`, or `(M - 1, L - 1)` is a cell of `m`. -/
theorem isTight_flowLegs_iff_mem : IsTight ![flowDiagram g, l, m.transpose] ![L, M, M + n] ↔
    ((M + n, L) ∉ l ∧ (M, L) ∉ m) ∧ (L = 0 ∨ M = 0 ∨ (M + n - 1, L - 1) ∈ l ∨ (M - 1, L - 1) ∈ m) :=
  isTight_flowLegs_iff.trans isTight_transpose_iff

variable (g) in
/-- **The first box outside of the legs.** Let the box `(L, M, M + n)` lie outside of the legs `(ν, l, mᵗ)`, where `ν`
is the Young diagram of `g_0, …, g_{n-1}`. Then there is a number `k ≥ 0` with `L = L' + k` and `M = M' + k` such that
the box `(L', M', M' + n)` is tight for these legs. -/
theorem exists_isTight_flowLegs (hl : (M + n, L) ∉ l) (hm : (M, L) ∉ m) : ∃ k L' M', L = L' + k ∧ M = M' + k ∧
    IsTight ![flowDiagram g, l, m.transpose] ![L', M', M' + n] := by
  obtain ⟨k, L', M', h1, h2, -, h3⟩ := exists_isTight_sub hl hm
  exact ⟨k, L', M', h1, h2, isTight_flowLegs_iff.mpr h3⟩

end Flow

/-! ### Cuts of the legs of a flow -/

section FlowCuts

variable {n : ℕ} (g : Fin (n + 1) → ℕ) (l m : YoungDiagram)

/-- **The outer legs for the cut at the box `(0, 0, 1)`** of the legs `(ν, l, mᵗ)`, where `ν` is the Young diagram of
`g_0, …, g_n`: the column of the length `g_n` and the first row of `l`. -/
theorem outerLegs_flow_e₃ : outerLegs ![flowDiagram g, l, m.transpose] ![0, 0, 1] =
    ![flowDiagram ![g (Fin.last n)], outerPart l 1 0, (⊥ : YoungDiagram).transpose] := by
  rw [outerLegs_threeLegs, outerPart_flowDiagram, outerPart_zero]

variable {g}

/-- **The inner legs for the cut at the box `(0, 0, 1)`** of the legs `(ν, l, mᵗ)`, where `ν` is the Young diagram of
`g_0 ≤ ⋯ ≤ g_n`: the Young diagram of `g_0 ≤ ⋯ ≤ g_{n-1}`, the diagram `l` without the first row, and `mᵗ`. -/
theorem innerLegs_flow_e₃ (hg : Monotone g) : innerLegs ![flowDiagram g, l, m.transpose] ![0, 0, 1] =
    ![flowDiagram (g ∘ Fin.castSucc), innerPart l 1 0, m.transpose] := by
  rw [innerLegs_threeLegs, innerPart_flowDiagram hg, innerPart_zero]

variable {m} {L M : ℕ} (hm : (M, L) ∉ m) (h : M = 0 ∨ g 0 = 0)
include hm h

/-- **The outer legs for the cut at the box `(L, M, M + n)`** of the legs `(ν, l, mᵗ)`, where `ν` is the Young diagram
of `g_0 ≤ ⋯ ≤ g_n`, if `(M, L)` is not a cell of `m`, and `M = 0` or `g_0 = 0`: the Young diagram of `g_1 ≤ ⋯ ≤ g_n`,
the diagram `l`, where only the first `L` cells of the rows `≥ M + n` are left, and `mᵗ`. -/
theorem outerLegs_flow_corner : outerLegs ![flowDiagram g, l, m.transpose] ![L, M, M + n] =
    ![flowDiagram (g ∘ Fin.succ), outerPart l (M + n) L, m.transpose] := by
  rw [outerLegs_threeLegs, outerPart_flowDiagram_corner h, outerPart_of_notMem hm]

/-- **The inner legs for the cut at the box `(L, M, M + n)`** of the legs `(ν, l, mᵗ)`, where `ν` is the Young diagram
of `g_0 ≤ ⋯ ≤ g_n`, if `(M, L)` is not a cell of `m`, and `M = 0` or `g_0 = 0`: the column of the length `g_0`, and the
diagram `l` without the first `M + n` rows and the first `L` columns. -/
theorem innerLegs_flow_corner (hg : Monotone g) : innerLegs ![flowDiagram g, l, m.transpose] ![L, M, M + n] =
    ![flowDiagram ![g 0], innerPart l (M + n) L, (⊥ : YoungDiagram).transpose] := by
  rw [innerLegs_threeLegs, innerPart_flowDiagram_corner hg h, innerPart_of_notMem hm]

end FlowCuts

end W1Infinity
