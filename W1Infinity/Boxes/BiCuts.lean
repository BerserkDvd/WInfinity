module

public import W1Infinity.Boxes.BiGaps
public import W1Infinity.Boxes.FlowCuts

/-!
# The box `(L, M, N)`, tight boxes and the cut along the first hook, for every diagram `ν`

Let `ν`, `l` and `m` be Young diagrams. Cells are pairs `(row, column)`, counted from zero. The legs with the asymptotic
Young diagrams `ν`, `l`, `mᵗ` consist of the boxes `b` with `(b₂, b₃) ∈ ν` or `(b₃, b₁) ∈ l` or `(b₂, b₁) ∈ m`. For the
diagrams `ν` with at most `N - M` columns the statements on the box `(L, M, N)` are in `W1Infinity.Boxes.FlowCuts`. This
file contains the statements for every Young diagram `ν`.

* `corner_notMem_threeLegs_iff`: **the box `(L, M, N)` lies outside of the legs if and only if `(M, N) ∉ ν`,
  `(N, L) ∉ l` and `(M, L) ∉ m`.**
* `isTight_threeLegs_iff`: **the box is tight if and only if it lies outside of the legs, and one of the numbers `L`,
  `M`, `N` is zero, or `(M - 1, N - 1) ∈ ν`, or `(N - 1, L - 1) ∈ l`, or `(M - 1, L - 1) ∈ m`.** For `M ≥ 1` and `ν`
  with at most `N - M` columns the condition on `ν` never holds (compare `isTight_flowLegs_iff`). For `N = M ≥ 1` it
  holds if and only if `ν` contains all cells `(i, j)` with `i, j < N`; for `M = N = 1` this means `ν ≠ ∅`.
* `exists_isTight_threeLegs`: if the box `(L, M, N)` lies outside of the legs, then the box `(L - k, M - k, N - k)` is
  tight for some `k ≥ 0`.
* `outerLegs_hook`, `innerLegs_hook`: **the cut at the box `(0, 1, 1)`** separates the first hook of `ν` (its first row
  and its first column), the first row of `l` and the first row of `m` from the rest. The inner legs are `ν` without its
  first row and its first column, `l` without its first row, and `m` without its first row. By `exitRow_innerPart` the
  inner diagram has one cell less on the diagonal `n`. This is the cut that splits off one broken index.

*Proof.* The first three statements are `mem_threeLegs_iff`, `isTight_box_iff` and `isTight_firstOutside` with
`exists_eq_firstOutside_add`. The cut is `outerLegs_threeLegs` and `innerLegs_threeLegs` for `(a, b, c) = (0, 1, 1)`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

variable {ν l m : YoungDiagram} {L M N : ℕ}

/-- **The box `(L, M, N)` outside of the legs** `(ν, l, mᵗ)`: this holds if and only if `(M, N)` is not a cell of `ν`,
`(N, L)` is not a cell of `l` and `(M, L)` is not a cell of `m`. -/
theorem corner_notMem_threeLegs_iff :
    ![L, M, N] ∉ (legs ![ν, l, m.transpose]).boxes ↔ (M, N) ∉ ν ∧ (N, L) ∉ l ∧ (M, L) ∉ m := by
  rw [mem_threeLegs_iff, not_or, not_or]
  rfl

/-- **Tight boxes for every diagram `ν`.** The box `(L, M, N)` is tight for the legs `(ν, l, mᵗ)` if and only if it lies
outside of the legs, and one of the numbers `L`, `M`, `N` is zero, or `(M - 1, N - 1)` is a cell of `ν`, or
`(N - 1, L - 1)` is a cell of `l`, or `(M - 1, L - 1)` is a cell of `m`. -/
theorem isTight_threeLegs_iff : IsTight ![ν, l, m.transpose] ![L, M, N] ↔
    ((M, N) ∉ ν ∧ (N, L) ∉ l ∧ (M, L) ∉ m) ∧
      (L = 0 ∨ M = 0 ∨ N = 0 ∨ (M - 1, N - 1) ∈ ν ∨ (N - 1, L - 1) ∈ l ∨ (M - 1, L - 1) ∈ m) := by
  rw [isTight_box_iff, corner_notMem_threeLegs_iff]
  change _ ∧ (_ ∨ _ ∨ _ ∨ _ ∈ ν ∨ _ ∈ l ∨ _ ∈ m.transpose) ↔ _
  rw [YoungDiagram.mem_transpose]
  rfl

/-- **The first box outside of the legs.** Let the box `(L, M, N)` lie outside of the legs `(ν, l, mᵗ)`. Then there is
a number `k ≥ 0` with `L = L' + k`, `M = M' + k` and `N = N' + k` such that the box `(L', M', N')` is tight. -/
theorem exists_isTight_threeLegs (h : ![L, M, N] ∉ (legs ![ν, l, m.transpose]).boxes) :
    ∃ k L' M' N', L = L' + k ∧ M = M' + k ∧ N = N' + k ∧ IsTight ![ν, l, m.transpose] ![L', M', N'] := by
  -- the first box outside of the legs on the line of `(L, M, N)` is tight
  obtain ⟨k, hk⟩ := BoxSet.exists_eq_firstOutside_add h
  have ht := isTight_firstOutside ![ν, l, m.transpose] ![L, M, N]
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  generalize (legs ![ν, l, m.transpose]).firstOutside ![L, M, N] = B at ht h0 h1 h2
  have e : B = ![B 0, B 1, B 2] := funext fun i => by fin_cases i <;> rfl
  exact ⟨k, B 0, B 1, B 2, h0, h1, h2, e ▸ ht⟩

variable (ν l m)

/-- **The outer legs for the cut at the box `(0, 1, 1)`**: the first hook of `ν` (its first row and its first column),
the first row of `l`, and the first row of `m`. -/
theorem outerLegs_hook : outerLegs ![ν, l, m.transpose] ![0, 1, 1] =
    ![outerPart ν 1 1, outerPart l 1 0, (outerPart m 1 0).transpose] :=
  outerLegs_threeLegs ν l m 0 1 1

/-- **The inner legs for the cut at the box `(0, 1, 1)`**: `ν` without its first row and its first column, `l` without
its first row, and `m` without its first row. -/
theorem innerLegs_hook : innerLegs ![ν, l, m.transpose] ![0, 1, 1] =
    ![innerPart ν 1 1, innerPart l 1 0, (innerPart m 1 0).transpose] :=
  innerLegs_threeLegs ν l m 0 1 1

end W1Infinity
