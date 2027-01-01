module

public import W1Infinity.Boxes.Modules.PlanePartitionModules

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import W1Infinity.Boxes.Fock.BosonStep
import W1Infinity.Boxes.BoxPermutations
import W1Infinity.Boxes.Legs.LegSteps

/-!
# Shifts of the function of three legs

Let `ε₁`, `ε₂` be linearly independent over `ℚ`, let `ε₃ = -ε₁ - ε₂`, and let `h_b = b₁ε₁ + b₂ε₂ + b₃ε₃` be the weight
of the box `b`. Fix a box `B` and the level `ψ` with `σ₃ψ = -h_B`. Let `Λ = (Λ₁, Λ₂, Λ₃)` be a triple of Young diagrams.
Their cells are the pairs (row, column), counted from zero. The set `legs Λ` consists of the boxes `(b₁, b₂, b₃)` with
`(b₂, b₃) ∈ Λ₁` or `(b₃, b₁) ∈ Λ₂` or `(b₁, b₂) ∈ Λ₃`. To every triple `Λ` belongs a function `ψ_Λ(u)`, the function of
`legs Λ` at this level (`legsSeq`). It describes the action of the affine Yangian on the lowest vector of the modules of
plane partitions with the asymptotic Young diagrams `Λ` that do not contain the box `B`. If one shifts a module of
`W_{1+∞}` by the current `cJ`, then `ψ(u)` is replaced by `ψ(u - c)`. This file is about the question whether a shifted
function `ψ_Λ'(u - c)` is again the function of a triple of Young diagrams. Here `c` is the weight of a box `a`.

**The depths.** Let `d(b)` and `d'(b)` be the depths of the box `b` with respect to `legs Λ` and `legs Λ'`
(`BoxSet.depth`). A box belongs to a set of boxes if and only if its depth is positive, and the depth of `b + j(1,1,1)`
is the depth of `b` minus `j`. Let `M_B(b) = max(B₁ - b₁, B₂ - b₂, B₃ - b₃)`.

* `depth_legs_of_shift`: if `ψ_Λ(u) = ψ_Λ'(u - h_a)`, then `M_B(a + c) - d(a + c) = M_B(c) - d'(c)` for all boxes `c`.
  So `Λ` is determined by `Λ'` and `a`.

**Shifts that do not give Young diagrams.** Let `B = (L, M, N)`, and let `k ≥ 1`.

* `legsSeq_ne_shiftSeq_snd`: let `0 < M ≤ N`, and let `Λ' = (ν, l, mᵗ)`, where `ν` has at most `N - M` columns,
  `(N, L) ∉ l`, and the first row of `m` has at least `L + k` cells. Then `ψ_Λ'(u - kε₂)` is not the function of a
  triple of Young diagrams.
* `legsSeq_ne_shiftSeq_thd`: let `0 < N ≤ M`, and let `Λ' = (ν, l, mᵗ)`, where `ν` has at most `M - N` rows,
  `(M, L) ∉ m`, and the first row of `l` has at least `L + k` cells. Then `ψ_Λ'(u - kε₃)` is not the function of a
  triple of Young diagrams.

The assumption on the first row of `m` in the first theorem is needed. For example, let `L = M` and `n = N - M`, and let
the three diagrams in `Λ'` be empty. Then `ψ_Λ'(u) = (u - nε₃)/u`, and `ψ_Λ'(u - kε₂) = (u - kε₂ - nε₃)/(u - kε₂)` is
the function of the triple `(ν, ∅, ∅)`, where `ν` has `k` rows of the length `n`. For `M = 0`, if the box `(L, 0, N)`
lies outside of `legs Λ'`, the shifted function is always the function of a triple of Young diagrams: one puts `k` rows
of the length `N` on top of `ν` and `k` rows of the length `L` on top of `m`. This is explained at the end of the
description of `W1Infinity.BRST.SpectralFlow.ConstantFlowLines`.

**Modules.**

* `IsPlanePartitionModule.legsSeq_eq_shiftSeq`: suppose that `U` is a module of plane partitions with the asymptotic
  Young diagrams `Λ`, and that `U`, shifted by the current `cJ`, is a module of plane partitions with the asymptotic
  Young diagrams `Λ'`. Then `ψ_Λ'(u) = ψ_Λ(u - c)`.

So a module of plane partitions for the box `(L, M, N)` and the legs `(ν, l, mᵗ)` in the first theorem, shifted by the
current `kε₂J`, is not a module of plane partitions. In `W1Infinity.BRST.SpectralFlow.ConstantFlowLabels` this is
applied to the modules that are defined by a Drinfeld–Sokolov reduction with a spectral flow.

*Proof for the depths.* The order of the pole of `ψ_Λ(u)` at the point `h_b` is `pole(b) - [b ~ B]`. Here `pole(b)` is
the order that belongs to the set `legs Λ`, and `[b ~ B]` is one if `b` lies on the line of `B` in the direction
`(1,1,1)`, and zero otherwise. The second number is the order of the pole for the set `avoiding B`, the set of all boxes
`b` except those with `b ≥ B`, and `M_B` is the depth with respect to this set. So the assumption is an equation between
orders of poles at `h_a + h_c` and at `h_c`. Let `E(c)` be the difference of the two sides of the claim. It depends only
on the line of `c`. The order of the pole is the third difference `D₁D₂D₃` of the depth, where
`(Dᵢf)(b) = f(b) - f(b + eᵢ)`, so `D₁D₂D₃E = 0`. Let `b` be a box, and let `j` be large. Then the depth of the box
`b + j(e₂ + e₃)` with respect to `legs Λ` and to `legs Λ'` is `-b₁`, and `M_B` has the value `B₁ - b₁` there. So for
`c = b + j(e₂ + e₃)` both sides of the claim are equal to `B₁`, and `E(c) = 0`. The same is true for the other two
directions. These properties imply `E = 0` (`VanishesFar.eq_zero_of_sum_eq`).

*Proof for the shifts by `kε₂`.* Suppose that `ψ_Λ(u) = ψ_Λ'(u - kε₂)`. Let `n = N - M`, and let `p + k` be the length
of the first row of `m`, so `p ≥ L`. The equation for the depths with `a = (0, k, 0)` can be written in two ways:

    (1)  d(x, y + k, z) = d'(x, y, z) - (max(L-x, M-y, N-z) - max(L-x, M-y-k, N-z)),
    (2)  d(x, y, z) = k + d'(x + k, y, z + k) - (max(L-x-k, M-y, N-z-k) - max(L-x-k, M-y-k, N-z-k)).

For (2) one applies (1) to `(x + k, y, z + k)`.

*First case:* `(n, p) ∈ l`. Since `(N, L) ∉ l`, there is a number `J` with `0 ≤ J < M` such that `(n + J, p + J) ∈ l`
and `(n + J + 1, p + J + 1) ∉ l`. By (1) the box `(p + J, J + k, n + J)` has the same depth with respect to `legs Λ` as
the box `(p + J, J, n + J)` with respect to `legs Λ'`. The latter belongs to `legs Λ'`. So `(p + J, J + k, n + J)`
belongs to `legs Λ`, and also the smaller box `(p + J, J, n + J)`. By (2) the depth of this box is
`d'(p + J + k, J, n + J + k)`. But the box `(p + J + k, J, n + J + k)` does not belong to `legs Λ'`: `ν` has at most `n`
columns, `l` does not contain `(n + J + k, p + J + k)` by the choice of `J`, and the rows of `m` have at most `p + k`
cells. This is a contradiction.

*Second case:* `(n, p) ∉ l`. By (2) the depth of the box `(p, 1, n)` with respect to `legs Λ` is
`1 + d'(p + k, 1, n + k) = d'(p + k - 1, 0, n + k - 1)`. This is positive, because `(0, p + k - 1) ∈ m`. So the box
`(p, 1, n)` belongs to one of the three legs `Λ`, and this leg contains a whole row of boxes.

* If `(n, p) ∈ Λ₂`, then `(p, y + k, n)` belongs to `legs Λ` for all `y`, and by (1) `(p, y, n)` belongs to `legs Λ'`.
  For large `y` this means `(n, p) ∈ l`, a contradiction.
* If `(p, 1) ∈ Λ₃`, then `(p, 1, z)` belongs to `legs Λ` for all `z`, and by (2) `(p + k, 1, z + k)` belongs to
  `legs Λ'` for large `z`. This means `(1, p + k) ∈ m`. But the first row of `m` has only `p + k` cells, a
  contradiction.
* If `(1, n) ∈ Λ₁`, then `(x, 1, n)` belongs to `legs Λ` for all `x`. By (2) its depth for large `x` is
  `d'(x + k - 1, 0, n + k - 1)`. This is not positive, because `ν` has at most `n` columns, a contradiction.

The statement for `kε₃` follows by the exchange of the directions 2 and 3.

*Proof for the modules.* A highest weight vector of `U` is also a highest weight vector of the shifted module, and the
two modules have the same submodules. So the lowest vectors of both modules are highest weight vectors of the shifted
module, and both of them generate it. Therefore they are proportional (`IsHighestWeight.unique_of_generated`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools GeneratingFunctions W1Infinity.W1Inf BoxSet

/-! ### The relation of the depths -/

section Depths

/-- Far away in the direction `-e_l` the depth with respect to `avoiding B` is the depth with respect to the legs plus
the coordinate `B_l`. -/
private theorem exists_depth_avoiding_sub_eq (Λ : Fin 3 → YoungDiagram) (B b : Box) (l : Fin 3) :
    ∃ m : ℕ, ∀ j : ℕ, m ≤ j → (avoiding B).depth (b + j • (1 - Pi.single l 1 : Box)) -
      (legs Λ).depth (b + j • (1 - Pi.single l 1 : Box)) = B l := by
  obtain ⟨m, hm⟩ := exists_depth_legs_eq Λ b l
  refine ⟨m + b l + ∑ i, B i, fun j hj => ?_⟩
  rw [hm j (by omega), depth_avoiding, depth_empty, Box.minCoord]
  rw [Fin.sum_univ_three] at hj
  fin_cases l <;> simp at hj ⊢ <;> omega

variable {K : Type*} [Field K] [Algebra ℚ K] {ε₁ ε₂ : K} (hε : LinearIndependent ℚ ![ε₁, ε₂]) {ψ : K}
  {Λ Λ' : Fin 3 → YoungDiagram} {B a : Box}

include hε

/-- If `ψ_Λ(u) = ψ_Λ'(u - h_a)`, then the order of the pole of `ψ_Λ(u)` at `h_a + h_c` is the order of the pole of
`ψ_Λ'(u)` at `h_c`. The set `avoiding B` contributes the zero of the factor `u + σ₃ψ = u - h_B`. -/
private theorem pole_legs_of_shift (hB : sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ B = 0)
    (h : legsSeq ε₁ ε₂ ψ Λ = GeneratingFunctions.shiftSeq (boxWeight ε₁ ε₂ a) (legsSeq ε₁ ε₂ ψ Λ')) (c : Box) :
    (legs Λ).pole (a + c) - (avoiding B).pole (a + c) = (legs Λ').pole c - (avoiding B).pole c := by
  classical
  have hσ := sigma₃_ne_zero_of_independent hε
  have h1 := (isUnionOfRows_legs Λ).hasDivisor hε
  have h1' := (isUnionOfRows_legs Λ').hasDivisor hε
  have h2 := (hasDivisor_divisorSeq hσ ψ h1'.card_eq).shiftSeq (boxWeight ε₁ ε₂ a)
  rw [← legsSeq, ← h] at h2
  -- compare the multiplicities of the point `h_a + h_c` in the zeros and in the poles
  have h3 := congrArg (Multiset.count (boxWeight ε₁ ε₂ (a + c)))
    ((hasDivisor_divisorSeq hσ ψ h1.card_eq).iff_add_eq_add.mp h2)
  have h4 : ∀ M : Multiset K, (M.map (· + boxWeight ε₁ ε₂ a)).count (boxWeight ε₁ ε₂ (a + c)) =
      M.count (boxWeight ε₁ ε₂ c) := fun M => by
    rw [boxWeight_add, add_comm]
    exact Multiset.count_map_eq_count' _ _ (add_left_injective _) _
  rw [Multiset.count_add, Multiset.count_add, h4, h4, Multiset.count_cons, Multiset.count_cons,
    ← eq_neg_of_add_eq_zero_right hB] at h3
  have h5 : ∀ b, (avoiding B).pole b = if boxWeight ε₁ ε₂ b = boxWeight ε₁ ε₂ B then 1 else 0 := fun b =>
    (pole_avoiding B b).trans (ite_cond_congr (propext (eq_comm.trans (boxWeight_eq_iff_sameLine hε)).symm))
  rw [h5, h5, ← h1.count_boxWeight (a + c), ← h1'.count_boxWeight c]
  split_ifs at h3 ⊢ <;> omega

/-- **The depths for a shifted function.** Let `ψ` be the level with `σ₃ψ = -h_B`, and let `ψ_Λ(u) = ψ_Λ'(u - h_a)` for
the functions of two triples of Young diagrams and for a box `a`. Then `M_B(a + c) - d(a + c) = M_B(c) - d'(c)` for all
boxes `c`. Here `d` and `d'` are the depths with respect to `legs Λ` and `legs Λ'`, and
`M_B(b) = max(B₁ - b₁, B₂ - b₂, B₃ - b₃)` is the depth with respect to `avoiding B` (`BoxSet.depth_avoiding`). -/
theorem depth_legs_of_shift (hB : sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ B = 0)
    (h : legsSeq ε₁ ε₂ ψ Λ = GeneratingFunctions.shiftSeq (boxWeight ε₁ ε₂ a) (legsSeq ε₁ ε₂ ψ Λ')) (c : Box) :
    (avoiding B).depth (a + c) - (legs Λ).depth (a + c) = (avoiding B).depth c - (legs Λ').depth c := by
  have h1 : VanishesFar fun c => ((avoiding B).depth (a + c) - (legs Λ).depth (a + c)) -
      ((avoiding B).depth c - (legs Λ').depth c) := ⟨fun c => ?_, fun c l => ?_⟩
  · refine sub_eq_zero.mp (h1.eq_zero_of_sum_eq (fun c => ?_) c)
    have h2 := pole_legs_of_shift hε hB h c
    simp only [pole, add_assoc, Finset.sum_sub_distrib] at h2 ⊢
    linear_combination -h2
  · rw [← add_assoc, depth_add_one, depth_add_one, depth_add_one, depth_add_one]
    ring
  · obtain ⟨m, hm⟩ := exists_depth_avoiding_sub_eq Λ B (a + c) l
    obtain ⟨m', hm'⟩ := exists_depth_avoiding_sub_eq Λ' B c l
    exact ⟨m + m', fun j hj => by rw [← add_assoc, hm j (by omega), hm' j (by omega), sub_self]⟩

end Depths

/-! ### Shifts that do not give Young diagrams -/

section Combinatorics

/-- **The combinatorial part of the proof** for the shift by `(k + 1)ε₂` and the box `B = (L, M, M + n)`. Let `M > 0`,
let `ν` have at most `n` columns, let `(M + n, L) ∉ l`, and let the first row of `m` have more than `L + k` cells. Then
no triple `Λ` of Young diagrams satisfies the equation for the depths in `depth_legs_of_shift` with the triple
`(ν, l, mᵗ)` and the box `a = (0, k + 1, 0)`. The proof is described at the beginning of the file. -/
private theorem false_of_depth_legs {L M n k : ℕ} (hM : M ≠ 0) {ν l m : YoungDiagram} (hν : (0, n) ∉ ν)
    (hl : (M + n, L) ∉ l) (hm : L + k < m.rowLen 0) {Λ : Fin 3 → YoungDiagram}
    (h : ∀ c : Box, (avoiding ![L, M, M + n]).depth (![0, k + 1, 0] + c) - (legs Λ).depth (![0, k + 1, 0] + c) =
      (avoiding ![L, M, M + n]).depth c - (legs ![ν, l, m.transpose]).depth c) : False := by
  set S := legs Λ
  set S' := legs ![ν, l, m.transpose]
  -- the two forms of the equation for the depths
  have h1 : ∀ x y z : ℕ, S.depth ![x, y + (k + 1), z] = S'.depth ![x, y, z] -
      (max (L - x : ℤ) (max (M - y) (M + n - z)) - max (L - x : ℤ) (max (M - (y + (k + 1))) (M + n - z))) :=
    fun x y z => by
      have h2 := h ![x, y, z]
      rw [show (![0, k + 1, 0] + ![x, y, z] : Box) = ![x, y + (k + 1), z] by simp [add_comm], depth_avoiding,
        depth_avoiding] at h2
      simp at h2
      omega
  have h2 : ∀ x y z : ℕ, S.depth ![x, y, z] = k + 1 + S'.depth ![x + (k + 1), y, z + (k + 1)] -
      (max (L - (x + (k + 1)) : ℤ) (max (M - y) (M + n - (z + (k + 1)))) -
        max (L - (x + (k + 1)) : ℤ) (max (M - (y + (k + 1))) (M + n - (z + (k + 1))))) := fun x y z => by
    have h3 := h1 (x + (k + 1)) y (z + (k + 1))
    rw [S.depth_eq_sub (b := ![x, y, z]) (k := k + 1) fun i => by fin_cases i <;> simp] at h3
    push_cast at h3
    omega
  have hmem : ∀ x y z : ℕ, 0 < S.depth ![x, y, z] ↔ (y, z) ∈ Λ 0 ∨ (z, x) ∈ Λ 1 ∨ (x, y) ∈ Λ 2 := fun x y z =>
    S.depth_pos_iff.trans mem_legs_iff
  have hmem' : ∀ x y z : ℕ, 0 < S'.depth ![x, y, z] ↔ (y, z) ∈ ν ∨ (z, x) ∈ l ∨ (y, x) ∈ m := fun x y z =>
    S'.depth_pos_iff.trans (mem_legs_iff.trans (or_congr_right (or_congr_right YoungDiagram.mem_transpose)))
  -- the first row of `m` has the length `p + k + 1` with `p ≥ L`
  obtain ⟨p, hp⟩ : ∃ p, m.rowLen 0 = p + (k + 1) := ⟨m.rowLen 0 - (k + 1), by omega⟩
  have hm0 : ∀ r s : ℕ, p + (k + 1) ≤ s → (r, s) ∉ m := fun r s hs h3 => by
    have := YoungDiagram.mem_iff_lt_rowLen.mp (m.up_left_mem (Nat.zero_le r) le_rfl h3)
    omega
  have hν0 : ∀ r s : ℕ, n ≤ s → (r, s) ∉ ν := fun r s hs h3 => hν (ν.up_left_mem (Nat.zero_le r) hs h3)
  by_cases hnp : (n, p) ∈ l
  · -- the last cell of `l` on the diagonal through `(n, p)`
    obtain ⟨J, hJM, hJ, hJ'⟩ : ∃ J < M, (n + J, p + J) ∈ l ∧ (n + J + 1, p + J + 1) ∉ l := by
      by_contra! h3
      have h4 : ∀ j ≤ M, (n + j, p + j) ∈ l := fun j => by
        induction j with
        | zero => exact fun _ => hnp
        | succ j ih => exact fun hj => h3 j hj (ih (by omega))
      exact hl (l.up_left_mem (by omega) (by omega) (h4 M le_rfl))
    -- the box `(p + J, J, n + J)` belongs to the legs `Λ`
    have h3 := (hmem' (p + J) J (n + J)).mpr (.inr (.inl hJ))
    have h4 := h1 (p + J) J (n + J)
    have h5 := S.depth_antitone (show (![p + J, J, n + J] : Box) ≤ ![p + J, J + (k + 1), n + J] from
      (forall_fin_three 0).mpr ⟨le_rfl, Nat.le_add_right _ _, le_rfl⟩)
    -- so the box `(p + J + k + 1, J, n + J + k + 1)` belongs to the other legs
    have h6 := h2 (p + J) J (n + J)
    rcases (hmem' (p + J + (k + 1)) J (n + J + (k + 1))).mp (by push_cast at h4 h6; omega) with h7 | h7 | h7
    · exact hν0 _ _ (by omega) h7
    · exact hJ' (l.up_left_mem (by omega) (by omega) h7)
    · exact hm0 _ _ (by omega) h7
  · -- the box `(p, 1, n)` belongs to the legs `Λ`
    have h3 := (hmem' (p + k) 0 (n + k)).mpr (.inr (.inr (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))))
    have h4 : ∀ x z : ℕ, S'.depth ![x + (k + 1), 1, z + (k + 1)] = S'.depth ![x + k, 0, z + k] - 1 := fun x z =>
      S'.depth_eq_sub fun i => by fin_cases i <;> simp <;> ring
    have h5 := h2 p 1 n
    have h6 := h4 p n
    rcases (hmem p 1 n).mp (by push_cast at h5; omega) with h7 | h7 | h7
    · -- the case `(1, n) ∈ Λ 0`
      let x := L + l.rowLen 0 + m.rowLen 0
      have h8 := h2 x 1 n
      have h9 := h4 x n
      have h10 := (hmem x 1 n).mpr (.inl h7)
      rcases (hmem' (x + k) 0 (n + k)).mp (by push_cast at h8; omega) with h11 | h11 | h11
      · exact hν0 _ _ (by omega) h11
      · have := YoungDiagram.mem_iff_lt_rowLen.mp (l.up_left_mem (Nat.zero_le _) le_rfl h11)
        omega
      · have := YoungDiagram.mem_iff_lt_rowLen.mp h11
        omega
    · -- the case `(n, p) ∈ Λ 1`
      have h8 := h1 p (m.colLen 0) n
      have h9 := (hmem p (m.colLen 0 + (k + 1)) n).mpr (.inr (.inl h7))
      rcases (hmem' p (m.colLen 0) n).mp (by omega) with h11 | h11 | h11
      · exact hν0 _ _ le_rfl h11
      · exact hnp h11
      · exact lt_irrefl _ (YoungDiagram.mem_iff_lt_colLen.mp (m.up_left_mem le_rfl (Nat.zero_le _) h11))
    · -- the case `(p, 1) ∈ Λ 2`
      let z := M + n + l.colLen 0
      have h8 := h2 p 1 z
      have h9 := (hmem p 1 z).mpr (.inr (.inr h7))
      rcases (hmem' (p + (k + 1)) 1 (z + (k + 1))).mp (by push_cast at h8; omega) with h11 | h11 | h11
      · exact hν0 _ _ (by omega) h11
      · have := YoungDiagram.mem_iff_lt_colLen.mp (l.up_left_mem le_rfl (Nat.zero_le _) h11)
        omega
      · exact hm0 _ _ le_rfl h11

variable {K : Type*} [Field K] [Algebra ℚ K] {ε₁ ε₂ : K} (hε : LinearIndependent ℚ ![ε₁, ε₂]) {ψ : K} {L M N k : ℕ}
  (hB : sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ ![L, M, N] = 0) (hk : k ≠ 0) {ν l m : YoungDiagram}

include hε hB hk

/-- **Shifts by multiples of `ε₂` that do not give Young diagrams.** Let `ψ` be the level that belongs to the box
`(L, M, N)`, let `0 < M ≤ N`, and let `k ≥ 1`. Let `ν` be a Young diagram with at most `N - M` columns, let
`(N, L) ∉ l`, and let the first row of `m` have at least `L + k` cells. Let `ψ_Λ'(u)` be the function of the legs
`Λ' = (ν, l, mᵗ)`. Then `ψ_Λ'(u - kε₂)` is not the function of a triple `Λ` of Young diagrams. -/
theorem legsSeq_ne_shiftSeq_snd (hM : M ≠ 0) (hMN : M ≤ N) (hν : (0, N - M) ∉ ν) (hl : (N, L) ∉ l)
    (hm : L + k ≤ m.rowLen 0) (Λ : Fin 3 → YoungDiagram) :
    legsSeq ε₁ ε₂ ψ Λ ≠ GeneratingFunctions.shiftSeq (k * ε₂) (legsSeq ε₁ ε₂ ψ ![ν, l, m.transpose]) := fun h => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hMN
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have h1 : ((k + 1 : ℕ) : K) * ε₂ = boxWeight ε₁ ε₂ ![0, k + 1, 0] := by simp [boxWeight]
  rw [h1] at h
  exact false_of_depth_legs hM (by rwa [Nat.add_sub_cancel_left] at hν) hl (by omega) (depth_legs_of_shift hε hB h)

/-- **Shifts by multiples of `ε₃` that do not give Young diagrams.** This is the statement of `legsSeq_ne_shiftSeq_snd`
with the directions 2 and 3 exchanged. Let `ψ` be the level that belongs to the box `(L, M, N)`, let `0 < N ≤ M`, and
let `k ≥ 1`. Let `ν` be a Young diagram with at most `M - N` rows, let the first row of `l` have at least `L + k` cells,
and let `(M, L) ∉ m`. Let `ψ_Λ'(u)` be the function of the legs `Λ' = (ν, l, mᵗ)`. Then `ψ_Λ'(u - kε₃)` is not the
function of a triple `Λ` of Young diagrams. -/
theorem legsSeq_ne_shiftSeq_thd (hN : N ≠ 0) (hNM : N ≤ M) (hν : (M - N, 0) ∉ ν) (hl : L + k ≤ l.rowLen 0)
    (hm : (M, L) ∉ m) (Λ : Fin 3 → YoungDiagram) :
    legsSeq ε₁ ε₂ ψ Λ ≠ GeneratingFunctions.shiftSeq (k * eps₃ ε₁ ε₂) (legsSeq ε₁ ε₂ ψ ![ν, l, m.transpose]) := fun h =>
      by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hNM
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have h1 : ((k + 1 : ℕ) : K) * eps₃ ε₁ ε₂ = boxWeight ε₁ ε₂ ![0, 0, k + 1] := by simp [boxWeight]
  rw [h1] at h
  have h2 := depth_legs_of_shift hε hB h
  -- exchange the last two coordinates of the boxes
  let π : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have h3 : ∀ (B b : Box), (avoiding (B ∘ π)).depth (b ∘ π) = (avoiding B).depth b := fun B =>
    depth_comp fun b => not_congr (π.forall_congr_right (q := fun i => B i ≤ b i))
  have h4 : ∀ (Λ : Fin 3 → YoungDiagram) (b : Box), (legs (permLegs π Λ)).depth (b ∘ π) = (legs Λ).depth b := fun Λ =>
    depth_comp (comp_mem_legs_iff π Λ)
  have h5 : permLegs π ![ν, l, m.transpose] = ![ν.transpose, m, l.transpose] := by
    rw [permLegs_swap_one_two]
    exact congrArg (![ν.transpose, ·, l.transpose]) m.transpose_transpose
  have h6 : ∀ x y z : ℕ, (![x, y, z] : Box) ∘ π = ![x, z, y] := fun x y z => funext fun i => by fin_cases i <;> rfl
  refine false_of_depth_legs (L := L) (n := n) (k := k) (ν := ν.transpose) (l := m) (m := l) hN ?_ hm (by omega)
    (Λ := permLegs π Λ) fun c => ?_
  · rwa [YoungDiagram.mem_transpose, Prod.swap_prod_mk, ← Nat.add_sub_cancel_left (n := N) (m := n)]
  · obtain ⟨c, rfl⟩ := (permBox π).surjective c
    rw [← h5, ← h6 L (N + n) N, ← h6 0 0 (k + 1)]
    exact (congrArg₂ (· - ·) (h3 _ (![0, 0, k + 1] + c)) (h4 Λ (![0, 0, k + 1] + c))).trans
      ((h2 c).trans (congrArg₂ (· - ·) (h3 _ c) (h4 _ c)).symm)

end Combinatorics

/-! ### Modules of plane partitions -/

section Modules

universe u

variable {K : Type u} [Field K] [Algebra ℚ K] {ε₁ ε₂ : K} (hε : LinearIndependent ℚ ![ε₁, ε₂]) {ψ c : K}
  {Λ Λ' : Fin 3 → YoungDiagram} {B B' : Box} {U : Type*} [AddCommGroup U] [Module K U]
  [VertexModule K (W1Inf K ε₁ ε₂ ψ) U]

include hε in
/-- **The functions of a module and of the shifted module.** Let `U` be a module of plane partitions with the asymptotic
Young diagrams `Λ`, and let the module `U`, shifted by the current `cJ`, be a module of plane partitions with the
asymptotic Young diagrams `Λ'`. Then `ψ_Λ'(u) = ψ_Λ(u - c)` for the functions of the legs. For `c = 0` this is the main
step in the proof that the module determines its labels (`IsPlanePartitionModule.labels_unique`). -/
theorem IsPlanePartitionModule.legsSeq_eq_shiftSeq (hU : IsPlanePartitionModule ε₁ ε₂ ψ Λ B U)
    (hU' : letI := shiftModule ε₁ ε₂ ψ U c; IsPlanePartitionModule ε₁ ε₂ ψ Λ' B' U) :
    legsSeq ε₁ ε₂ ψ Λ' = GeneratingFunctions.shiftSeq c (legsSeq ε₁ ε₂ ψ Λ) := by
  obtain ⟨v, hv⟩ := hU.hasLowest
  obtain ⟨v', hv'⟩ := letI := shiftModule ε₁ ε₂ ψ U c; hU'.hasLowest
  -- `v` is a highest weight vector of the shifted module, too, and it generates this module
  obtain ⟨ω, hω, -⟩ := hv.2
  obtain ⟨ω₁, hω₁⟩ := hω.shift c
  have hgen : (letI := shiftModule ε₁ ε₂ ψ U c; VertexModule.generated K (W1Inf K ε₁ ε₂ ψ) v) = ⊤ := by
    refine top_le_iff.mp ((hU.generated_eq_top hε hv).ge.trans
      (VertexModule.generated_le (isSubmodule_of_shift c ?_) ?_))
    · exact letI := shiftModule ε₁ ε₂ ψ U c; VertexModule.isSubmodule_generated v
    · exact letI := shiftModule ε₁ ε₂ ψ U c; VertexModule.self_mem_generated v
  -- so it is proportional to the lowest vector `v'` of the shifted module
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (letI := shiftModule ε₁ ε₂ ψ U c
    (hω₁.unique_of_generated hv.1 hv'.2.choose_spec.1 hv'.1 hgen (hU'.generated_eq_top hε hv')).1)
  -- compare the eigenvalues of the operators `ψ_n` of the shifted module
  refine funext fun n => smul_left_injective K hv'.1 ?_
  refine (letI := shiftModule ε₁ ε₂ ψ U c; hv'.yangianPsi_apply n).symm.trans ?_
  exact shift_yangianPsi_apply ε₁ ε₂ ψ c (fun n => by rw [map_smul, hv.yangianPsi_apply, smul_comm]) n

end Modules

end W1Infinity
