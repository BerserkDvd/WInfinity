module

public import W1Infinity.BRST.Hook.Reduction
public import W1Infinity.Boxes.FlowChains
public import W1Infinity.Boxes.LegCuts
public import W1Infinity.Boxes.SkewStates
public import W1Infinity.Boxes.TightBoxes

import Mathlib.Tactic.FinCases
import W1Infinity.Boxes.FlowCuts

/-!
# The cut at the box `(0, 0, 1)` for the modules with the twist

Let `0 < n`, let `g_0 ≤ ⋯ ≤ g_{n-1}` be a flow of `n` columns with `α = g_0`, let `ν = flowDiagram g` (its column `j`
has the length `g_{n-1-j}`), and let `l`, `m` be Young diagrams. The rows and the columns of a Young diagram are counted
from zero, and `l_i` is the length of the row `i` of `l`. The induction on the number of columns for the modules with
the twist cuts the legs `(ν, l, mᵗ)` at the box `(0, 0, 1)`: the outer legs are the labels of one column, the inner legs
are the labels for `n - 1` columns. This file proves the two combinatorial conditions of the criterion for boxes that
are not tight (`IsBounded.isPlanePartitionModule_of_tensor`) for this cut.

* `missingBoxes_flow_e₃_eq_empty`: **no boxes are missing at the cut `(0, 0, 1)`** if `m_α ≤ l_{n-1}`. The missing
  boxes are the boxes `(b₀, b₁, 0)` with `(b₁, b₀) ∈ m`, `(b₁, 0) ∉ ν` and `(0, b₀) ∉ l`. The condition does not change
  along the induction: the inner legs have the flow `g_0 ≤ ⋯ ≤ g_{n-2}` and the diagram `l` without its first row.
* `isTight_add_firstOutside_flow`: **the box `(0, 0, 1) + N₀` is tight** for the legs `(ν, l, mᵗ)`, where `N₀` is the
  first box on the line of `(L, M, M + n - 1)` outside of the inner legs, for all `l` and `m`. Here `M` and `L` are the
  numbers of the even and of the odd indices in `p`, and the box is `hookBox p (n - 1)`.

*Proof.* A box that is not `≥ (0, 0, 1)` lies in the plane `b₂ = 0`. The outer legs are the first column of `ν` and the
first row of `l` (`outerLegs_threeLegs`). So a box `(b₀, b₁, 0)` of the legs is missing only if it comes from a cell
`(b₁, b₀)` of `m` with `(b₁, 0) ∉ ν` and `(0, b₀) ∉ l`. The cell `(b₁, 0)` is not in `ν` only if `b₁ ≥ g_{n-1} ≥ α`;
then `b₀ < m_{b₁} ≤ m_α ≤ l_{n-1} ≤ l_0`, and `(0, b₀)` is a cell of `l`. (No boxes are missing if and only if
`m_{g_{n-1}} ≤ l_0`; the stronger condition `m_α ≤ l_{n-1}` is the one that does not change along the induction.) For
the second statement, `N₀` is tight for the inner legs (`isTight_firstOutside`), and a box `(0, 0, 1) + s` belongs to
the legs if and only if `s` belongs to the inner legs (`mem_legs_innerLegs`). On the line of `(L, M, M + n - 1)` the
third coordinate is not smaller than the second one. So if the second coordinate of `(0, 0, 1) + N₀` is positive, then
so is the third coordinate of `N₀`, and the box `(0, 0, 1) + N₀ - (1, 1, 1)` is `(0, 0, 1) + (N₀ - (1, 1, 1))`, which
belongs to the legs.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA BoxSet

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity} (hn : 0 < n) {g : Fin n → ℕ}
  (hg : Monotone g) {l m : YoungDiagram}

include hg in
/-- **No boxes are missing at the cut `(0, 0, 1)`** of the legs `(ν, l, mᵗ)`, if the row `α = g_0` of `m` is not longer
than the row `n - 1` of `l`, that is `m_α ≤ l_{n-1}`. The missing boxes are the boxes `(b₀, b₁, 0)` with
`(b₁, b₀) ∈ m`, `(b₁, 0) ∉ ν` and `(0, b₀) ∉ l`. -/
theorem missingBoxes_flow_e₃_eq_empty (hNM : m.rowLen (g ⟨0, hn⟩) ≤ l.rowLen (n - 1)) :
    missingBoxes ![flowDiagram g, l, m.transpose] ![0, 0, 1] = ∅ :=
  SkewPartition.ext (Finset.eq_empty_of_forall_notMem fun b hb => by
    obtain ⟨h1, h2, h3⟩ := mem_missingBoxes.mp hb
    -- a box that is not `≥ (0, 0, 1)` lies in the plane `b₂ = 0`
    have h0 : b 2 = 0 := by
      by_contra h0
      refine h2 fun i => ?_
      fin_cases i
      · exact Nat.zero_le _
      · exact Nat.zero_le _
      · exact Nat.pos_of_ne_zero h0
    -- the outer legs are the first column of `ν` and the first row of `l`
    refine h3 ?_
    rw [outerLegs_threeLegs, mem_threeLegs_iff, mem_outerPart, mem_outerPart]
    rcases mem_threeLegs_iff.mp h1 with h | h | h
    · exact .inl ⟨h, fun h' => by omega⟩
    · exact .inr (.inl ⟨h, fun h' => by omega⟩)
    by_cases hν : (b 1, b 2) ∈ flowDiagram g
    · exact .inl ⟨hν, fun h' => by omega⟩
    -- the cell `(b₁, 0)` is not in `ν`, so `b₁ ≥ g_r ≥ α` for some column `r`
    obtain ⟨r, hr⟩ : ∃ r : Fin n, g r ≤ b 1 := by
      by_contra hc
      exact hν (mem_flowDiagram.mpr ⟨by omega, fun r _ => not_le.mp fun h => hc ⟨r, h⟩⟩)
    -- so `b₀ < m_{b₁} ≤ m_α ≤ l_{n-1} ≤ l_0`, and `(0, b₀)` is a cell of `l`
    have h4 : b 0 < l.rowLen 0 := ((YoungDiagram.mem_iff_lt_rowLen.mp h).trans_le (m.rowLen_anti _ _
      ((hg (Fin.le_def.mpr (Nat.zero_le r.1))).trans hr))).trans_le (hNM.trans (l.rowLen_anti 0 _ (Nat.zero_le _)))
    refine .inr (.inl ⟨?_, fun h' => by omega⟩)
    rw [h0]
    exact YoungDiagram.mem_iff_lt_rowLen.mpr h4)

omit [DecidableEq I] in
/-- **The box of the criterion for boxes that are not tight is tight**: `(0, 0, 1) + N₀` is tight for the legs
`(ν, l, mᵗ)`, where `N₀` is the first box on the line of `(L, M, M + n - 1)` outside of the inner legs of the cut at
`(0, 0, 1)`. This holds for all Young diagrams `l` and `m`. -/
theorem isTight_add_firstOutside_flow :
    IsTight ![flowDiagram g, l, m.transpose] (![0, 0, 1] +
      (legs (innerLegs ![flowDiagram g, l, m.transpose] ![0, 0, 1])).firstOutside (hookBox p (n - 1))) := by
  set S := legs (innerLegs ![flowDiagram g, l, m.transpose] ![0, 0, 1])
  set N₀ := S.firstOutside (hookBox p (n - 1))
  -- `N₀` is tight for the inner legs, and `(0, 0, 1) + s` is in the legs if and only if `s` is in the inner legs
  obtain ⟨h1, h2⟩ := isTight_iff.mp (isTight_firstOutside (innerLegs ![flowDiagram g, l, m.transpose] ![0, 0, 1])
    (hookBox p (n - 1)))
  refine isTight_iff.mpr ⟨fun h => h1 (mem_legs_innerLegs.mpr h), fun c hc => ?_⟩
  -- on the line of `(L, M, M + n - 1)` the third coordinate is not smaller than the second one
  have e1 : (N₀ 1 : ℤ) = hookBox p (n - 1) 1 + S.depth (hookBox p (n - 1)) := S.coe_firstOutside _ 1
  have e2 : (N₀ 2 : ℤ) = hookBox p (n - 1) 2 + S.depth (hookBox p (n - 1)) := S.coe_firstOutside _ 2
  have e3 : hookBox p (n - 1) 2 = hookBox p (n - 1) 1 + (n - 1) := rfl
  have c0 : 0 + N₀ 0 = c 0 + 1 := hc 0
  have c1 : 0 + N₀ 1 = c 1 + 1 := hc 1
  have c2 : 1 + N₀ 2 = c 2 + 1 := hc 2
  -- so `c = (0, 0, 1) + c'` with `N₀ = c' + (1, 1, 1)`
  have e : c = ![0, 0, 1] + ![c 0, c 1, c 2 - 1] := funext fun i => by
    fin_cases i
    · exact (zero_add _).symm
    · exact (zero_add _).symm
    · change c 2 = 1 + (c 2 - 1)
      omega
  rw [e]
  refine mem_legs_innerLegs.mp (h2 _ fun i => ?_)
  fin_cases i
  · exact (zero_add _).symm.trans c0
  · exact (zero_add _).symm.trans c1
  · change N₀ 2 = c 2 - 1 + 1
    omega

end W1Infinity.BRST.Hook
