module

public import W1Infinity.Boxes.Legs.LegCuts
public import W1Infinity.Boxes.Counting.Slices

import Mathlib.Tactic.FinCases

/-!
# Tight boxes and cuts of the legs

Let `Λ` be a triple of Young diagrams. A box `N` is called tight for the legs `Λ` if it is the first box of its line
`N + ℤ(1,1,1)` that does not belong to the legs (`IsTight`). This means that `N` lies outside of the legs, and that
`N - (1,1,1)` has a negative coordinate or belongs to the legs (`isTight_iff`). For example this holds if `N` lies
outside of the legs and has a zero coordinate (`isTight_of_eq_zero`). `isTight_box_iff` is the condition in terms of the
three Young diagrams. At the level of the box `N` the module of the plane partitions with the legs `Λ` that do not
contain `N` is irreducible if and only if `N` is tight (`IsPlanePartitionModule.isIrreducible_iff` in
`W1Infinity.Boxes.Modules.PlanePartitionModules`).

**Cuts.** A box `a` cuts the legs into the outer legs and the inner legs (`W1Infinity.Boxes.Legs.LegCuts`).

* `IsTight.outerLegs`, `IsTight.innerLegs`: if `N = a + a'` is tight for the legs `Λ`, then `a` is tight for the outer
  legs, and `a'` is tight for the inner legs.
* `outerLegs_of_notMem`, `innerLegs_of_notMem`, `missingBoxes_of_notMem`: if `a` lies outside of the legs `Λ`, then the
  outer legs are `Λ`, the inner legs are empty, and there are no missing boxes.

**The legs of a line module.** Let `l` and `m` be Young diagrams, and let `Λ = (∅, l, mᵗ)`. The cells of a Young diagram
are the pairs `(row, column)`, counted from zero. In the following statements `L`, `M`, `N` and `n` are natural numbers.

* `corner_notMem_legs_iff`: the box `(L, M, N)` lies outside of the legs if and only if `(N, L)` is not a cell of `l`
  and `(M, L)` is not a cell of `m`. So `l` belongs to the hook of `𝔤𝔩(N|L)`, and `m` belongs to the hook of `𝔤𝔩(M|L)`.
* `isTight_corner_iff`: such a box is tight if and only if one of the numbers `L`, `M`, `N` is zero, or
  `(N - 1, L - 1)` is a cell of `l`, or `(M - 1, L - 1)` is a cell of `m`. This is applied to the boxes `(L, M, M + n)`
  (`isTight_transpose_iff`).
* `exists_isTight_sub`: if the box `(L, M, M + n)` lies outside of the legs, then the first box outside of the legs on
  its line is `(L - k, M - k, M - k + n)` for some `k ≤ min(L, M)`.
* `outerLegs_transpose`, `innerLegs_transpose`: the outer and the inner legs for the cut at a box `(a, b, c)`.
* `outerLegs_e₃`, `innerLegs_e₃`: the cut at the box `(0, 0, 1)` separates the first row of `l` from the remaining rows
  and from `m`.
* `outerLegs_last_row`, `innerLegs_last_row`: the cut at the box `(L, M, M + n)`, if `(M, L)` is not a cell of `m`. The
  inner legs come from the cells `(p, q)` of `l` with `p ≥ M + n` and `q ≥ L`. If `(M + n + 1, L)` is not a cell of `l`,
  then these cells form the part of the row `M + n` of `l` that begins at the column `L`.
* `missingBoxes_e₃`: if the first row of `m` is not longer than the first row of `l`, then there are no missing boxes
  for the cut at the box `(0, 0, 1)`.

*Proof of the statement on tight boxes and cuts.* Let `N = a + a'` be tight. A box `a' - (1,1,1)` belongs to the inner
legs if and only if `N - (1,1,1)` belongs to `Λ`. If `c = a - (1,1,1)` is a box, then so is `N - (1,1,1) = c + a'`. It
belongs to the legs, so `c` does as well. The box `c` lies on the line of `a`, and `c ≥ a` does not hold. No missing box
lies on the line of `a`. So `c` belongs to the outer legs.
-/

@[expose] public section

namespace W1Infinity

open VertexAlgebraTools BoxSet

variable {Λ : Fin 3 → YoungDiagram} {N a a' : Box}

/-! ### Tight boxes -/

/-- **Tight boxes.** The box `N` is tight for the legs `Λ` if it is the first box of its line `N + ℤ(1,1,1)` that does
not belong to the legs. -/
def IsTight (Λ : Fin 3 → YoungDiagram) (N : Box) : Prop := (legs Λ).firstOutside N = N

/-- A box `N` is tight if and only if it lies outside of the legs, and the box `N - (1,1,1)` belongs to the legs, if it
exists. -/
theorem isTight_iff : IsTight Λ N ↔ N ∉ (legs Λ).boxes ∧ ∀ c : Box, (∀ i, N i = c i + 1) → c ∈ (legs Λ).boxes :=
  firstOutside_eq_self_iff

/-- A tight box lies outside of the legs. -/
theorem IsTight.notMem (h : IsTight Λ N) : N ∉ (legs Λ).boxes := (isTight_iff.mp h).1

/-- If `N` is tight, then the boxes `N - k(1,1,1)`, `k ≥ 1`, belong to the legs. -/
theorem IsTight.mem_legs (h : IsTight Λ N) {c : Box} {k : ℕ} (hc : ∀ i, N i = c i + (k + 1)) : c ∈ (legs Λ).boxes :=
  (legs Λ).isLowerSet (fun i => Nat.le_add_right (c i) k) ((isTight_iff.mp h).2 (fun i => c i + k) fun i => by
    rw [hc, add_assoc])

/-- A box outside of the legs with a zero coordinate is tight. -/
theorem isTight_of_eq_zero (hN : N ∉ (legs Λ).boxes) (h0 : ∃ i, N i = 0) : IsTight Λ N :=
  firstOutside_eq_self hN h0

/-- The first box outside of the legs on the line of an arbitrary box is tight. -/
theorem isTight_firstOutside (Λ : Fin 3 → YoungDiagram) (N : Box) : IsTight Λ ((legs Λ).firstOutside N) :=
  funext fun i => by
    have h1 := (legs Λ).coe_firstOutside ((legs Λ).firstOutside N) i
    have h2 := (legs Λ).depth_eq_sub ((legs Λ).coe_firstOutside N)
    omega

/-- **The tight boxes.** The box `(L, M, N)` is tight for the legs `Λ` if and only if it lies outside of the legs, and
one of the numbers `L`, `M`, `N` is zero, or the box `(L - 1, M - 1, N - 1)` belongs to the legs, that is
`(M - 1, N - 1) ∈ Λ₁` or `(N - 1, L - 1) ∈ Λ₂` or `(L - 1, M - 1) ∈ Λ₃`. -/
theorem isTight_box_iff {L M N : ℕ} : IsTight Λ ![L, M, N] ↔ ![L, M, N] ∉ (legs Λ).boxes ∧
    (L = 0 ∨ M = 0 ∨ N = 0 ∨ (M - 1, N - 1) ∈ Λ 0 ∨ (N - 1, L - 1) ∈ Λ 1 ∨ (L - 1, M - 1) ∈ Λ 2) := by
  rw [isTight_iff]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h c hc => ?_⟩
  · refine or_iff_not_imp_left.mpr fun hL => or_iff_not_imp_left.mpr fun hM => or_iff_not_imp_left.mpr fun hN => ?_
    refine mem_legs_iff.mp (h ![L - 1, M - 1, N - 1] ((forall_fin_three 0).mpr ⟨?_, ?_, ?_⟩))
    · exact (Nat.sub_add_cancel (Nat.pos_of_ne_zero hL)).symm
    · exact (Nat.sub_add_cancel (Nat.pos_of_ne_zero hM)).symm
    · exact (Nat.sub_add_cancel (Nat.pos_of_ne_zero hN)).symm
  · have h0 : L = c 0 + 1 := hc 0
    have h1 : M = c 1 + 1 := hc 1
    have h2 : N = c 2 + 1 := hc 2
    rw [mem_legs_iff, show c 0 = L - 1 by omega, show c 1 = M - 1 by omega, show c 2 = N - 1 by omega]
    exact ((h.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)

/-! ### Cuts -/

/-- **The inner legs.** If the box `a + a'` is tight for the legs `Λ`, then the box `a'` is tight for the inner legs of
the cut at `a`. -/
theorem IsTight.innerLegs (h : IsTight Λ (a + a')) : IsTight (innerLegs Λ a) a' := by
  obtain ⟨h1, h2⟩ := isTight_iff.mp h
  refine isTight_iff.mpr ⟨fun h3 => h1 (mem_legs_innerLegs.mp h3),
    fun c hc => mem_legs_innerLegs.mpr (h2 _ fun i => ?_)⟩
  rw [Pi.add_apply, Pi.add_apply, hc, add_assoc]

/-- **The outer legs.** If the box `a + a'` is tight for the legs `Λ`, then the box `a` is tight for the outer legs of
the cut at `a`. -/
theorem IsTight.outerLegs (h : IsTight Λ (a + a')) : IsTight (outerLegs Λ a) a := by
  refine isTight_iff.mpr ⟨notMem_legs_outerLegs le_rfl, fun c hc => ?_⟩
  -- the box `c` belongs to the legs, because `c + a' = a + a' - (1,1,1)` does
  have h1 : c ∈ (legs Λ).boxes := (legs Λ).isLowerSet (le_add_of_nonneg_right zero_le : c ≤ c + a')
    ((isTight_iff.mp h).2 _ fun i => by rw [Pi.add_apply, Pi.add_apply, hc, add_right_comm])
  have h2 : ¬a ≤ c := fun h2 => by
    have := hc 0; have : a 0 ≤ c 0 := h2 0
    omega
  -- it is not a missing box, because it lies on the line of `a`
  by_contra h3
  exact not_sameLine_of_mem_missingBoxes (mem_missingBoxes.mpr ⟨h1, h2, h3⟩) (sameLine_iff.mpr ⟨-1, fun i => by
    have := hc i
    omega⟩)

/-- If the box `a` lies outside of the legs `Λ`, then the outer legs of the cut at `a` are `Λ`. -/
theorem outerLegs_of_notMem (h : a ∉ (legs Λ).boxes) : outerLegs Λ a = Λ := funext fun i => SetLike.ext fun x => by
  rw [show x = (x.1, x.2) from rfl, mem_outerLegs]
  exact and_iff_left_of_imp fun hx h1 => h ⟨i, (Λ i).up_left_mem h1.1 h1.2 hx⟩

/-- If the box `a` lies outside of the legs `Λ`, then the inner legs of the cut at `a` are empty. -/
theorem innerLegs_of_notMem (h : a ∉ (legs Λ).boxes) : innerLegs Λ a = fun _ => ⊥ := funext fun i =>
  SetLike.ext fun x => by
    rw [show x = (x.1, x.2) from rfl, mem_innerLegs]
    exact iff_of_false (fun hx => h ⟨i, (Λ i).up_left_mem (Nat.le_add_left _ _) (Nat.le_add_left _ _) hx⟩)
      (YoungDiagram.notMem_bot _)

/-- There are no missing boxes if every box of the legs that is not `≥ a` belongs to the outer legs. -/
private theorem missingBoxes_eq_empty (h : ∀ b ∈ (legs Λ).boxes, ¬a ≤ b → b ∈ (legs (outerLegs Λ a)).boxes) :
    missingBoxes Λ a = ∅ := SkewPartition.ext (Finset.eq_empty_of_forall_notMem fun b hb => by
  obtain ⟨h1, h2, h3⟩ := mem_missingBoxes.mp hb
  exact h3 (h b h1 h2))

/-- If the box `a` lies outside of the legs `Λ`, then there are no missing boxes for the cut at `a`. -/
theorem missingBoxes_of_notMem (h : a ∉ (legs Λ).boxes) : missingBoxes Λ a = ∅ :=
  missingBoxes_eq_empty fun b hb _ => by rwa [outerLegs_of_notMem h]

/-! ### The legs `(∅, l, mᵗ)` -/

section Transpose

variable {l m : YoungDiagram} {L M N n : ℕ}

/-- **The boxes outside of the legs.** The box `(L, M, N)` lies outside of the legs `(∅, l, mᵗ)` if and only if `(N, L)`
is not a cell of `l` and `(M, L)` is not a cell of `m`. -/
theorem corner_notMem_legs_iff : ![L, M, N] ∉ (legs ![⊥, l, m.transpose]).boxes ↔ (N, L) ∉ l ∧ (M, L) ∉ m :=
  mem_legs_bot_iff.not.trans not_or

/-- **The tight boxes.** The box `(L, M, N)` is tight for the legs `(∅, l, mᵗ)` if and only if it lies outside of the
legs, and one of the numbers `L`, `M`, `N` is zero, or `(N - 1, L - 1)` is a cell of `l`, or `(M - 1, L - 1)` is a cell
of `m`. -/
theorem isTight_corner_iff : IsTight ![⊥, l, m.transpose] ![L, M, N] ↔ ((N, L) ∉ l ∧ (M, L) ∉ m) ∧
    (L = 0 ∨ M = 0 ∨ N = 0 ∨ (N - 1, L - 1) ∈ l ∨ (M - 1, L - 1) ∈ m) := by
  rw [isTight_box_iff, corner_notMem_legs_iff]
  change _ ∧ (_ ∨ _ ∨ _ ∨ _ ∈ (⊥ : YoungDiagram) ∨ _ ∈ l ∨ _ ∈ m.transpose) ↔ _
  rw [or_iff_right (YoungDiagram.notMem_bot _), YoungDiagram.mem_transpose]
  rfl

/-- The box `(L, M, M + n)` is tight for the legs `(∅, l, mᵗ)` if and only if it lies outside of the legs, and `L = 0`,
or `M = 0`, or `(M + n - 1, L - 1)` is a cell of `l`, or `(M - 1, L - 1)` is a cell of `m`. -/
theorem isTight_transpose_iff : IsTight ![⊥, l, m.transpose] ![L, M, M + n] ↔
    ((M + n, L) ∉ l ∧ (M, L) ∉ m) ∧ (L = 0 ∨ M = 0 ∨ (M + n - 1, L - 1) ∈ l ∨ (M - 1, L - 1) ∈ m) := by
  rw [isTight_corner_iff, ← or_assoc (a := M = 0), or_iff_left_of_imp (a := M = 0) (b := M + n = 0) fun h => by omega]

/-- **The first box outside of the legs.** Let the box `(L, M, M + n)` lie outside of the legs `(∅, l, mᵗ)`. The first
box on its line outside of the legs is `(L', M', M' + n)` with `L = L' + k` and `M = M' + k` for some `k ≥ 0`. It is
tight. If `k = 0`, then the box `(L, M, M + n)` itself is tight. -/
theorem exists_isTight_sub (hl : (M + n, L) ∉ l) (hm : (M, L) ∉ m) : ∃ k L' M', L = L' + k ∧ M = M' + k ∧
    (legs ![⊥, l, m.transpose]).firstOutside ![L, M, M + n] = ![L', M', M' + n] ∧
      IsTight ![⊥, l, m.transpose] ![L', M', M' + n] := by
  obtain ⟨k, hk⟩ := exists_eq_firstOutside_add (corner_notMem_legs_iff.mpr ⟨hl, hm⟩)
  have h := isTight_firstOutside ![⊥, l, m.transpose] ![L, M, M + n]
  have h0 := hk 0; have h1 := hk 1; have h2 := hk 2
  generalize (legs ![⊥, l, m.transpose]).firstOutside ![L, M, M + n] = N at h h0 h1 h2
  change L = N 0 + k at h0
  change M = N 1 + k at h1
  change M + n = N 2 + k at h2
  have e : N = ![N 0, N 1, N 1 + n] := funext fun i => by
    fin_cases i
    · rfl
    · rfl
    · change N 2 = N 1 + n
      omega
  exact ⟨k, N 0, N 1, h0, h1, e, e ▸ h⟩

/-- The legs `(∅, l, mᵗ)` for `l = m = ∅` are empty. -/
theorem bot_legs_transpose : ![⊥, ⊥, (⊥ : YoungDiagram).transpose] = fun _ => ⊥ := funext fun i => by
  fin_cases i
  · rfl
  · rfl
  · exact transpose_bot

/-- **The outer legs** of the legs `(∅, l, mᵗ)` for the cut at the box `(a, b, c)`: the diagram `l` is cut at the cell
`(c, a)`, and `m` is cut at the cell `(b, a)`. -/
theorem outerLegs_transpose (l m : YoungDiagram) (a b c : ℕ) : outerLegs ![⊥, l, m.transpose] ![a, b, c] =
    ![⊥, outerPart l c a, (outerPart m b a).transpose] := by rw [outerLegs_threeLegs, (parts_bot _ _).2]

/-- **The inner legs** of the legs `(∅, l, mᵗ)` for the cut at the box `(a, b, c)`: the diagram `l` is cut at the cell
`(c, a)`, and `m` is cut at the cell `(b, a)`. -/
theorem innerLegs_transpose (l m : YoungDiagram) (a b c : ℕ) : innerLegs ![⊥, l, m.transpose] ![a, b, c] =
    ![⊥, innerPart l c a, (innerPart m b a).transpose] := by rw [innerLegs_threeLegs, (parts_bot _ _).1]

/-- **The outer legs for the cut at the box `(0, 0, 1)`** are the first row of `l`. -/
theorem outerLegs_e₃ (l m : YoungDiagram) :
    outerLegs ![⊥, l, m.transpose] ![0, 0, 1] = ![⊥, outerPart l 1 0, (⊥ : YoungDiagram).transpose] := by
  rw [outerLegs_transpose, outerPart_zero]

/-- **The inner legs for the cut at the box `(0, 0, 1)`**: the first row of `l` is removed. -/
theorem innerLegs_e₃ (l m : YoungDiagram) :
    innerLegs ![⊥, l, m.transpose] ![0, 0, 1] = ![⊥, innerPart l 1 0, m.transpose] := by
  rw [innerLegs_transpose, innerPart_zero]

/-- **The outer legs for the cut at the box `(L, M, M + n)`**, if `(M, L)` is not a cell of `m`: from the row `M + n` on
only the first `L` cells of the rows of `l` are left. The diagram `m` does not change. -/
theorem outerLegs_last_row (hm : (M, L) ∉ m) :
    outerLegs ![⊥, l, m.transpose] ![L, M, M + n] = ![⊥, outerPart l (M + n) L, m.transpose] := by
  rw [outerLegs_transpose, outerPart_of_notMem hm]

/-- **The inner legs for the cut at the box `(L, M, M + n)`**, if `(M, L)` is not a cell of `m`: the first `M + n` rows
and the first `L` columns of `l` are removed, and nothing is left of `m`. -/
theorem innerLegs_last_row (hm : (M, L) ∉ m) : innerLegs ![⊥, l, m.transpose] ![L, M, M + n] =
    ![⊥, innerPart l (M + n) L, (⊥ : YoungDiagram).transpose] := by
  rw [innerLegs_transpose, innerPart_of_notMem hm]

/-- **There are no missing boxes for the cut at the box `(0, 0, 1)`**, if the first row of `m` is not longer than the
first row of `l`. -/
theorem missingBoxes_e₃ (h : m.rowLen 0 ≤ l.rowLen 0) : missingBoxes ![⊥, l, m.transpose] ![0, 0, 1] = ∅ :=
  missingBoxes_eq_empty fun b hb hb' => by
    have h0 : b 2 = 0 := by
      by_contra h0
      refine hb' fun i => ?_
      fin_cases i
      · exact Nat.zero_le _
      · exact Nat.zero_le _
      · exact Nat.pos_of_ne_zero h0
    -- the first coordinate of the box is smaller than the length of the first row of `l`
    have h1 : (0, b 0) ∈ l := by
      rcases mem_legs_bot_iff.mp hb with h1 | h1
      · rwa [h0] at h1
      · exact YoungDiagram.mem_iff_lt_rowLen.mpr ((YoungDiagram.mem_iff_lt_rowLen.mp
          (m.up_left_mem (Nat.zero_le _) le_rfl h1)).trans_le h)
    rw [outerLegs_e₃, mem_legs_bot_iff, h0]
    exact .inl (mem_outerPart.mpr ⟨h1, fun h2 => by have : 1 ≤ 0 := h2.1; omega⟩)

end Transpose

end W1Infinity
