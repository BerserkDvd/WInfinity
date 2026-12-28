module

public import W1Infinity.BRST.SpectralFlow.Twist.TwistHypotheses
public import W1Infinity.Boxes.LowestPieceProjection
public import W1Infinity.Boxes.LowestPieceSteps

import W1Infinity.Boxes.FlowCuts
import W1Infinity.BRST.LineOperators.LineFamily
import W1Infinity.BRST.LineOperators.LineRepresentations
import W1Infinity.BRST.LineOperators.LineTheorem
import W1Infinity.BRST.LineOperators.Weights.LineLevels
import W1Infinity.BRST.SpectralFlow.FlowTheorem

/-!
# The modules with the twist for cuts with missing boxes

Let `Ψ` be irrational, `0 < n`, `q = 0`, `g` a monotone flow of `n` columns with `α = g q`, and `ρ` and `σ` of
contravariant types `l` and `m` with finite bases. The induction on the number of columns cuts the legs `(ν, l, mᵗ)` at
the box `(0, 0, 1)`. If `m_α ≤ l_{n-1}`, no boxes are missing at any cut (`missingBoxes_flow_e₃_eq_empty`), and
`TwistHypotheses` gives the theorem. Otherwise boxes can be missing at some step. There the criterion needs the lowest
piece of the tensor product of the cut (`W1Infinity.Boxes.LegTypeMissing`): the image of a vector of the lowest
conformal weight under the injective column map must be a lowest vector. This holds under a condition on the poles of
the functions of the candidates (`W1Infinity.Boxes.LowestPiecePoles`, `W1Infinity.Boxes.LowestPieceProjection`).

* `OuterPolesCondition`, `LowestPieceCondition`: **the condition on the lowest piece at a cut**: no boxes are missing,
  or the poles of the candidates are more than the plane partitions with one box (`CutPolesCondition`), or there is one
  missing box and the poles of the candidate and the outer legs are different and together more than these partitions.
* `missingBoxes_threeLegs_e₃_eq_empty`: **no boxes are missing at the cut `(0, 0, 1)`** of the legs `(ν, l, mᵗ)` if
  every cell `(i, k)` of `m` has `(i, 0) ∈ ν` or `(0, k) ∈ l`.
* `outerPolesCondition_projection`: the condition on the poles of both factors at the two cuts of
  `W1Infinity.Boxes.LowestPieceProjection`.
* `IsBounded.isPlanePartitionModule_of_lowestPieceCondition`: **the criterion at the cut `(0, 0, 1)` under this
  condition**: a bounded module with an injective homomorphism to the tensor product of the cut and a vector `Ω ≠ 0`
  with `L₀Ω = h_Λ Ω` is the module of plane partitions.
* `TwistCutCondition`, `TwistStepsCut`: the condition for the legs `(ν, l, mᵗ)` and the inner box `(L, M, M + n - 1)`,
  and **the condition at every step of the induction**; `twistStepsCut_of_rowLen`: it holds if `m_α ≤ l_{n-1}`;
  `twistStepsCut_columnFlow`: for the flow of a Young diagram `ν` the legs at the step `j` are `ν` without its first
  `j` columns, `l` without its first `j` rows, and `mᵗ`.
* `isPlanePartitionModule_twistLine_of_cuts`: **the line space with the twist is the module of plane partitions** with
  the legs `(ν, l, mᵗ)` that do not contain the box `(L, M, M + n)`, if the condition holds at every step.
* `isPlanePartitionModule_twistFlowLineCohomology_of_cuts`, `CornerTwistStepsCut`,
  `isCornerPlanePartitionModule_twistFlowLine_of_cuts`: the same for the cohomology and for the module with the twist
  of `Y_{L,M,N}[Ψ]`; `cornerTwistStepsCut_of_last`: the condition at every step if boxes are missing only at the last
  step.
* `twistMissingLabels`, `cornerTwistStepsCut_of_mem_twistMissingLabels`,
  `isCornerPlanePartitionModule_twistFlowLine_of_mem_twistMissingLabels`: **twenty labels with missing boxes**: for the
  labels `(L, M, N; ν, l, m)` of the list the condition holds at every step, so the module with the twist is the module
  of plane partitions.

| `(L, M, N)` | `ν / l / m` (lengths of the rows) | the step with missing boxes |
|---|---|---|
| `(3, 1, 3)` | `21/1/21`, `211/1/21` | `(3,1,2)`, `1/∅/21` |
| `(3, 1, 3)` | `21/1/211`, `211/1/211` | `(3,1,2)`, `1/∅/211` |
| `(3, 1, 3)` | `211/1/22` | `(3,1,2)`, `1/∅/22` |
| `(3, 1, 3)` | `211/11/22`; `211/111/22`; `211/1111/22` | `(3,1,2)`, `1/1/22`; `1/11/22`; `1/111/22` |
| `(3, 1, 3)` | `22/k/211`, `k = 1, …, 4` (`l` one row of the length `k`) | `(3,1,2)`, `11/∅/211` |
| `(3, 1, 4)` | `31/11/21`; `31/11/211` | `(3,1,2)`, `1/∅/21`; `1/∅/211` |
| `(3, 2, 3)` | `1/1^k/22`, `k = 1, …, 4` | `(3,2,3)`, `1/1^k/22` |
| `(4, 1, 3)` | `21/2/31`, `211/2/31` | `(4,1,2)`, `1/∅/31` |

*Proofs.* The criterion: with no missing boxes it is `IsBounded.isPlanePartitionModule_of_tensor`, with
`CutPolesCondition` it is `IsBounded.isPlanePartitionModule_of_cutPolesCondition`, and with one missing box and the
poles of the outer legs `IsBounded.isPlanePartitionModule_of_outerPoles`; the condition on the lines of the missing
boxes holds since the inner box `(L, M, M + n - 1)` has `M ≤ M + n - 1`.

The theorem: the induction of `isPlanePartitionModule_twistLine_of_lowest`, with the criterion under the condition at
every step in place of the cut without missing boxes. The line space is bounded (`isBounded_twistLine`), the column map
is injective (`exists_twistLine_embedsInTensor_last`, `exists_twistLine_embedsInTensor_row`), and the line weight
`w_Λ + c₀'` is not zero at every step (`twistStepsLowest`), which gives `Ω`. For `m_α ≤ l_{n-1}` the condition holds
at every step because no boxes are missing (`missingBoxes_flow_e₃_eq_empty`), and `m_α ≤ l_{n-1}` does not change
along the induction.

*Proof for the twenty labels.* For each label the flow of `ν` has `N - M` columns, and the induction has `N - M`
steps. At each step the flow loses its last number, the length of the first column of `ν` (`columnFlow_comp_castSucc`),
and `l` loses its first row. So at the step `j` the legs are `ν` without its first `j` columns, `l` without its first
`j` rows, and `mᵗ` (`twistStepsCut_columnFlow`). The boxes that are missing at the cut `(0, 0, 1)` lie in the plane
`b 2 = 0`: they are the boxes `(k, i, 0)` for the cells `(i, k)` of `m` with `(i, j) ∉ ν` and `(j, k) ∉ l`. At every
step but the last there is no such cell. At the last step the legs are the legs `rowLegs` of the table, and the
condition is `cutPolesCondition_…` of `W1Infinity.Boxes.LowestPieceSteps`, or for the two cuts of
`W1Infinity.Boxes.LowestPieceProjection` the condition on the poles of both factors, with the finite computations of
the proofs there (`missingBoxes_size_eq`, `card_states_one_le`). The cells of the diagrams, the legs at the last step
and the conditions `M < N`, `(0, N - M) ∉ ν`, `(N, L) ∉ l`, `(M, L) ∉ m` are checked by `decide +kernel`.
-/

@[expose] public section

noncomputable section

universe u

namespace W1Infinity

open W1Infinity.VOA W1Inf BoxSet
open VertexModule (IsHom)
open scoped TensorProduct

attribute [local instance] tensorModule

/-! ### The condition on the lowest piece at a cut -/

/-- **The condition on the poles of both factors**, for a cut with one missing box: the poles in lowest terms of the
function of the candidate `W = {a + N₀}` and of the function of the outer legs are different, and together they are
more than the plane partitions with the legs `Λ` without `a + N₂` that have one box outside of the legs. Here `N₀` is
the first box on the line of `N₂` outside of the inner legs. -/
def OuterPolesCondition (Λ : Fin 3 → YoungDiagram) (a N₂ : Box) : Prop :=
  (missingBoxes Λ a).size = 1 ∧
    (∀ z ∈ reducedPoles (cutZeros Λ a N₂ {a + (legs (innerLegs Λ a)).firstOutside N₂})
      (cutPoles Λ a {a + (legs (innerLegs Λ a)).firstOutside N₂}), z ∉ outerPoles Λ a) ∧
    Nat.card {U : AvoidStates (legs Λ) (a + N₂) // U.1.size = 1} <
      cutPoleCount Λ a N₂ {a + (legs (innerLegs Λ a)).firstOutside N₂} + Multiset.card (outerPoles Λ a)

/-- **The condition on the lowest piece at a cut**: no boxes are missing, or the condition on the poles of the
candidates (`CutPolesCondition`), or the condition on the poles of both factors with one missing box
(`OuterPolesCondition`). -/
def LowestPieceCondition (Λ : Fin 3 → YoungDiagram) (a N₂ : Box) : Prop :=
  missingBoxes Λ a = ∅ ∨ CutPolesCondition Λ a N₂ ∨ OuterPolesCondition Λ a N₂

/-- **No boxes are missing at the cut `(0, 0, 1)`** of the legs `(ν, l, mᵗ)` if every cell `(i, k)` of `m` has
`(i, 0) ∈ ν` or `(0, k) ∈ l`. The missing boxes are the boxes `(k, i, 0)` for the cells `(i, k)` of `m` with
`(i, 0) ∉ ν` and `(0, k) ∉ l`. -/
theorem missingBoxes_threeLegs_e₃_eq_empty {ν l m : YoungDiagram}
    (h : ∀ x ∈ m.cells, (x.1, 0) ∈ ν ∨ (0, x.2) ∈ l) : missingBoxes ![ν, l, m.transpose] ![0, 0, 1] = ∅ :=
  SkewPartition.ext (Finset.eq_empty_of_forall_notMem fun b hb => by
    obtain ⟨h1, h2, h3⟩ := mem_missingBoxes.mp hb
    -- a box that is not `≥ (0, 0, 1)` lies in the plane `b 2 = 0`
    have h0 : b 2 = 0 := by
      by_contra h0
      refine h2 fun i => ?_
      fin_cases i
      · exact Nat.zero_le _
      · exact Nat.zero_le _
      · exact Nat.pos_of_ne_zero h0
    -- the outer legs are the first column of `ν` and the first row of `l`
    refine h3 ?_
    rw [outerLegs_threeLegs, mem_threeLegs_iff, mem_outerPart, mem_outerPart, h0]
    rw [mem_threeLegs_iff, h0] at h1
    rcases h1 with h1 | h1 | h1
    · exact .inl ⟨h1, fun h' => by omega⟩
    · exact .inr (.inl ⟨h1, fun h' => by omega⟩)
    -- the box `(b 0, b 1, 0)` comes from the cell `(b 1, b 0)` of `m`
    rcases h _ h1 with h4 | h4
    · exact .inl ⟨h4, fun h' => by omega⟩
    · exact .inr (.inl ⟨h4, fun h' => by omega⟩))

/-- **The condition on the poles of both factors at the two cuts of `W1Infinity.Boxes.LowestPieceProjection`**: the
cuts at `(0, 0, 1)` of the legs `(1,1)`, `∅`, `(2,1,1)ᵗ` and of the legs `(1)`, `(1)`, `(2,2)ᵗ`, with `N₂ = (3,1,1)`.
In both cases one box is missing, the first box on the line of `N₂` outside of the inner legs is `N₀ = (2,0,0)`, and
there are at most four plane partitions with one box. The function of the candidate has four poles in lowest terms, the
function of the outer legs one more, and these poles are different. -/
theorem outerPolesCondition_projection :
    OuterPolesCondition (rowLegs [1, 1] [] [2, 1, 1]) ![0, 0, 1] ![3, 1, 1] ∧
      OuterPolesCondition (rowLegs [1] [1] [2, 2]) ![0, 0, 1] ![3, 1, 1] := by
  constructor
  · -- the missing box `(0, 2, 0)`
    have hN₀ : (legs (innerLegs (rowLegs [1, 1] [] [2, 1, 1]) ![0, 0, 1])).firstOutside ![3, 1, 1] = ![2, 0, 0] := by
      rw [show (![3, 1, 1] : Box) = ![2, 0, 0] + 1 by decide]
      exact BoxSet.firstOutside_add_one (by rw [mem_legs_iff_legsMem]; decide +kernel) ⟨1, rfl⟩
    refine ⟨missingBoxes_size_eq [![0, 2, 0]] (by decide) (by decide +kernel) (by decide +kernel), ?_,
      (card_states_one_le [![0, 3, 0], ![1, 1, 1], ![1, 2, 0], ![2, 0, 1]] (by decide +kernel)).trans_lt ?_⟩ <;>
      rw [hN₀]
    · simp only [outerPoles, reducedPoles, cutZeros, cutPoles, legsRows_eq]
      decide +kernel
    · simp only [outerPoles, cutPoleCount, reducedPoles, cutZeros, cutPoles, legsRows_eq]
      decide +kernel
  · -- the missing box `(1, 1, 0)`
    have hN₀ : (legs (innerLegs (rowLegs [1] [1] [2, 2]) ![0, 0, 1])).firstOutside ![3, 1, 1] = ![2, 0, 0] := by
      rw [show (![3, 1, 1] : Box) = ![2, 0, 0] + 1 by decide]
      exact BoxSet.firstOutside_add_one (by rw [mem_legs_iff_legsMem]; decide +kernel) ⟨1, rfl⟩
    refine ⟨missingBoxes_size_eq [![1, 1, 0]] (by decide) (by decide +kernel) (by decide +kernel), ?_,
      (card_states_one_le [![0, 2, 1], ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]] (by decide +kernel)).trans_lt ?_⟩ <;>
      rw [hN₀]
    · simp only [outerPoles, reducedPoles, cutZeros, cutPoles, legsRows_eq]
      decide +kernel
    · simp only [outerPoles, cutPoleCount, reducedPoles, cutZeros, cutPoles, legsRows_eq]
      decide +kernel

section Criterion

variable {K : Type*} [Field K] [Algebra ℚ K] {ε₁ ε₂ : K} (hε : LinearIndependent ℚ ![ε₁, ε₂]) {ψ χ : K}
  {Λ : Fin 3 → YoungDiagram} {N₂ : Box} {R P : Type*} [AddCommGroup R] [Module K R]
  [VertexModule K (W1Inf K ε₁ ε₂ ψ) R] [AddCommGroup P] [Module K P] [VertexModule K (W1Inf K ε₁ ε₂ χ) P]

include hε in
/-- **The criterion at the cut `(0,0,1)` under the condition on the lowest piece.** Let `ε₂/ε₁` be irrational,
`N = (0,0,1) + N₂` with `N₂ 1 ≤ N₂ 2`, and `κ = ψ + χ`. Let `R` be the irreducible module for the outer legs of the cut
at `(0,0,1)`, `P` a module of plane partitions for the inner legs and `N₂`, and let `(0,0,1) + N₀` be tight. Let `U` be
bounded by `(Λ, N)`, `g : U → R ⊗ P` an injective homomorphism and `Ω ≠ 0` a vector of `U` with `L₀Ω = h_Λ Ω`. If
`LowestPieceCondition Λ (0,0,1) N₂` holds, then `U` is the module of plane partitions for `Λ` and `N`. -/
theorem IsBounded.isPlanePartitionModule_of_lowestPieceCondition {κ : K} (hκ : κ = ψ + χ) {N : Box}
    (hN : ![0, 0, 1] + N₂ = N) (hR : IsTightModule ε₁ ε₂ ψ (outerLegs Λ ![0, 0, 1]) ![0, 0, 1] R)
    (hP : IsPlanePartitionModule ε₁ ε₂ χ (innerLegs Λ ![0, 0, 1]) N₂ P) (hN₂ : N₂ 1 ≤ N₂ 2)
    (hNt : IsTight Λ (![0, 0, 1] + (legs (innerLegs Λ ![0, 0, 1])).firstOutside N₂))
    (hc : LowestPieceCondition Λ ![0, 0, 1] N₂) {U : Type*} [AddCommGroup U] [Module K U]
    [VertexModule K (W1Inf K ε₁ ε₂ κ) U] (hU : IsBounded ε₁ ε₂ κ Λ N U) {g : U →ₗ[K] R ⊗[K] P}
    (hg : letI := castModule ε₁ ε₂ hκ (R ⊗[K] P); IsHom K (W1Inf K ε₁ ε₂ κ) g) (hgi : Function.Injective g)
    {Ω : U} (hΩ0 : Ω ≠ 0) (hΩ : modeL ε₁ ε₂ κ U 0 Ω = legsWeight ε₁ ε₂ κ Λ • Ω) :
    IsPlanePartitionModule ε₁ ε₂ κ Λ N U := by
  rcases hc with h | h | ⟨hm, hdisj, hp⟩
  · -- no missing boxes: the image of `Ω` is not zero
    exact hU.isPlanePartitionModule_of_tensor hε hκ hN h hNt hR hP hg hΩ
      fun h0 => hΩ0 (hgi (h0.trans (map_zero g).symm))
  · exact hU.isPlanePartitionModule_of_cutPolesCondition hε hκ hN hR hP hN₂ hNt h hg hgi hΩ0 hΩ
  · exact hU.isPlanePartitionModule_of_outerPoles hε hκ hN hR hP hN₂ hNt hm rfl le_rfl hdisj hp hg hgi hΩ0 hΩ

end Criterion

namespace BRST

open W1Infinity.Algebra VertexSuperAlgebra LinearOPE W1Infinity.Fock Hook

/-- **The flow of a Young diagram without its last number.** For the flow `g_0 ≤ ⋯ ≤ g_n` of a Young diagram `ν` with
`n + 1` columns the last number `g_n` is the length of the first column, and `g_0, …, g_{n-1}` is the flow of `ν`
without its first column. -/
theorem columnFlow_comp_castSucc (n : ℕ) (ν : YoungDiagram) :
    columnFlow (n + 1) ν ∘ Fin.castSucc = columnFlow n (innerPart ν 0 1) := by
  funext i
  have := i.2
  simp only [Function.comp_apply, columnFlow, Fin.val_castSucc, colLen_innerPart, Nat.sub_zero]
  congr 1
  omega

namespace Hook

/-! ### The condition at every step of the induction -/

section Steps

variable {I : Type} [Fintype I] [DecidableEq I] (p : I → Parity)

/-- **The condition on the lowest piece at the cut `(0, 0, 1)` of the line spaces with the twist**, for the flow `g`
of `n` columns and the labels `l`, `m`: the condition for the legs `(ν, l, mᵗ)` and the inner box
`(L, M, M + n - 1)`. -/
def TwistCutCondition (n : ℕ) (g : Fin n → ℕ) (l m : YoungDiagram) : Prop :=
  LowestPieceCondition ![flowDiagram g, l, m.transpose] ![0, 0, 1] (hookBox p (n - 1))

/-- **The condition on the lowest piece at every step of the induction** for the flow `g` of `n` columns and the
labels `l`, `m`: at each step the last value of the flow (the first column of `ν`) and the first row of `l` are
removed. -/
def TwistStepsCut (m : YoungDiagram) : (n : ℕ) → (Fin n → ℕ) → YoungDiagram → Prop
  | 0, _, _ => True
  | n + 1, g, l => TwistCutCondition p (n + 1) g l m ∧ TwistStepsCut m n (g ∘ Fin.castSucc) (innerPart l 1 0)

variable {p}

omit [DecidableEq I] in
/-- **For `m_α ≤ l_{n-1}` the condition holds at every step**: no boxes are missing at the cuts, and the condition
`m_α ≤ l_{n-1}` does not change along the induction. -/
theorem twistStepsCut_of_rowLen (m : YoungDiagram) :
    ∀ (n : ℕ) (hn : 0 < n) (g : Fin n → ℕ), Monotone g → ∀ l : YoungDiagram,
      m.rowLen (g ⟨0, hn⟩) ≤ l.rowLen (n - 1) → TwistStepsCut p m n g l
  | 0, hn, _, _, _, _ => absurd hn (Nat.lt_irrefl 0)
  | 1, _, _, hg, _, hNM => ⟨.inl (missingBoxes_flow_e₃_eq_empty _ hg hNM), trivial⟩
  | n + 2, hn, g, hg, l, hNM => by
    refine ⟨.inl (missingBoxes_flow_e₃_eq_empty hn hg hNM), twistStepsCut_of_rowLen m (n + 1) (Nat.succ_pos n) _
      (hg.comp Fin.strictMono_castSucc.monotone) _ ?_⟩
    -- the first row of `l` is removed, and `α` is the value of the flow on the first column
    rw [rowLen_innerPart, Nat.sub_zero]
    exact hNM

omit [DecidableEq I] in
/-- **The condition at every step for the flow of a Young diagram.** Let `ν` have at most `n` columns, and let
`columnFlow n ν` be its flow. At the step `j` of the induction the legs are `ν` without its first `j` columns, `l`
without its first `j` rows, and `mᵗ`, and the inner box is `(L, M, M + n - 1 - j)`. If the condition on the lowest
piece holds for these legs and boxes for all `j < n`, then it holds at every step. -/
theorem twistStepsCut_columnFlow (m : YoungDiagram) :
    ∀ (n : ℕ) (ν l : YoungDiagram), (0, n) ∉ ν →
      (∀ j < n, LowestPieceCondition ![innerPart ν 0 j, innerPart l j 0, m.transpose] ![0, 0, 1]
        (hookBox p (n - 1 - j))) →
      TwistStepsCut p m n (columnFlow n ν) l
  | 0, _, _, _, _ => trivial
  | n + 1, ν, l, hν, h => by
    refine ⟨?_, ?_⟩
    · -- the first step: the legs `(ν, l, mᵗ)`
      have h0 := h 0 n.succ_pos
      rw [innerPart_zero, innerPart_zero] at h0
      rw [TwistCutCondition, flowDiagram_columnFlow hν]
      exact h0
    · -- the other steps: `ν` without its first column, `l` without its first row
      rw [columnFlow_comp_castSucc]
      refine twistStepsCut_columnFlow m n _ _ (fun h' => hν ?_) fun j hj => ?_
      · simpa only [mem_innerPart, Nat.add_zero] using h'
      · have h1 := h (j + 1) (by omega)
        rw [show n + 1 - 1 - (j + 1) = n - 1 - j by omega] at h1
        rwa [innerPart_innerPart, innerPart_innerPart, Nat.add_zero, add_comm 1 j]

end Steps

/-! ### The line spaces -/

section Lines

variable {K : Type u} [Field K] [Algebra ℚ K] {I J J' : Type} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  {Ψ : K} (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) (hn : 0 < n) {g : Fin n → ℕ} (hg : Monotone g) {l m : YoungDiagram}
  {ρ : GlRep K (rowParity (n := n) p) J} (hρ : ρ.IsContravariant l) {σ : GlRep K p J'}
include hΨ hg hρ

/-- **The line spaces with the twist are modules of plane partitions** with the legs `(ν, l, mᵗ)` that do not contain
the box `(L, M, M + n)`, if the condition on the lowest piece holds at every step of the induction (`TwistStepsCut`).
-/
theorem isPlanePartitionModule_twistLine_of_cuts [Finite J'] (hσ : σ.IsContravariant m)
    (hC : TwistStepsCut p m n g l) {ψ : K} {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (hookCoset p ⟨0, hn⟩ Ψ).carrier}
    (hφ : ∀ i, (φ (W1Inf.lowSpin 1 (-Ψ) ψ i)).1 = hookField p ⟨0, hn⟩ Ψ i) :
    letI := twistLineAct ⟨0, hn⟩ rfl Ψ g ρ φ σ
    IsPlanePartitionModule 1 (-Ψ) ψ ![flowDiagram g, l, m.transpose] (hookBox p n) (twistLine ⟨0, hn⟩ rfl Ψ g ρ σ) := by
  have hε := linearIndependent_of_irrational hΨ
  induction n generalizing J l ψ with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ n ih =>
    have : CharZero K := algebraRat.charZero K
    have := hρ.finite
    obtain ⟨hC₁, hC₂⟩ := hC
    have hg' : IsFlowShape ⟨0, hn⟩ g := isFlowShape_zero hn hg
    have hB := isBounded_twistLine rfl hΨ hg' hρ hσ hφ
    -- the box `(0, 0, 1) + N₀` is tight, and the inner box has `M ≤ M + n`
    have hNt := isTight_add_firstOutside_flow (p := p) (g := g) (m := m) (l := l)
    have hN : (![0, 0, 1] + hookBox p n : Box) = hookBox p (n + 1) :=
      box_add (Nat.zero_add _) (Nat.zero_add _) (by omega)
    have hN₂ : hookBox p n 1 ≤ hookBox p n 2 := Nat.le_add_right _ _
    have hi := innerLegs_flow_e₃ l m hg
    -- an element of the lowest conformal weight
    obtain ⟨Ω, hΩ0, hΩ⟩ := exists_modeL_zero_twistLine rfl hΨ hg' hρ hσ hφ
      ((twistStepsLowest hΨ m (n + 1) g l).1 hn hg' ρ σ hρ hσ)
    let := twistLineAct ⟨0, hn⟩ rfl Ψ g ρ φ σ
    cases n with
    | zero =>
      -- one column: the inner factor is the line space for `N = M`
      obtain ⟨α, rfl⟩ : ∃ α, g = ![α] := ⟨g 0, funext fun i => by fin_cases i; rfl⟩
      obtain ⟨A, _, _, _, hA, d, ρ₂, φ₂, hρ₂, hφ₂, hκ, G, hG, hGi⟩ := exists_twistLine_embedsInTensor_row hΨ α hρ σ hφ
      let := matterLineAct ρ₂ σ φ₂
      have hM : IsTightModule 1 (-Ψ) (hookLevel (blockParity 0 0) 1 Ψ)
          (outerLegs ![flowDiagram ![α], l, m.transpose] ![0, 0, 1]) ![0, 0, 1] A := by
        rw [outerLegs_flow_e₃]
        exact hA
      have hP : IsPlanePartitionModule 1 (-Ψ) (-(sdim K p) / (Ψ * (Ψ - 1)))
          (innerLegs ![flowDiagram ![α], l, m.transpose] ![0, 0, 1]) (cosetBox p) (matterLine Ψ ρ₂ σ) := by
        rw [hi, Subsingleton.elim (![α] ∘ Fin.castSucc : Fin 0 → ℕ) 0, flowDiagram_zero]
        exact isPlanePartitionModule_matterLine hΨ hρ₂ hσ hφ₂
      exact hB.isPlanePartitionModule_of_lowestPieceCondition hε hκ hN hM hP hN₂ hNt hC₁ hG hGi hΩ0 hΩ
    | succ n =>
      -- `n + 2` columns: the inner factor is a module of plane partitions by induction
      obtain ⟨A, _, _, _, hA, d, ρ₂, φ₂, hρ₂, hφ₂, hκ, G, hG, hGi⟩ :=
        exists_twistLine_embedsInTensor_last hΨ (Nat.succ_pos n) hg hρ σ hφ
      let := twistLineAct ⟨0, Nat.succ_pos n⟩ rfl Ψ (g ∘ Fin.castSucc) ρ₂ φ₂ σ
      have hM : IsTightModule 1 (-Ψ) (hookLevel (blockParity 0 0) 1 Ψ)
          (outerLegs ![flowDiagram g, l, m.transpose] ![0, 0, 1]) ![0, 0, 1] A := by
        rw [outerLegs_flow_e₃]
        exact hA
      have hP : IsPlanePartitionModule 1 (-Ψ) (hookLevel p (n + 1) Ψ)
          (innerLegs ![flowDiagram g, l, m.transpose] ![0, 0, 1]) (hookBox p (n + 1))
          (twistLine ⟨0, Nat.succ_pos n⟩ rfl Ψ (g ∘ Fin.castSucc) ρ₂ σ) := by
        rw [hi]
        exact ih (Nat.succ_pos n) (hg.comp Fin.strictMono_castSucc.monotone) hρ₂ hC₂ hφ₂
      exact hB.isPlanePartitionModule_of_lowestPieceCondition hε hκ hN hM hP hN₂ hNt hC₁ hG hGi hΩ0 hΩ

end Lines

/-! ### The cohomology -/

section Cohomology

variable {K : Type u} [Field K] [Algebra ℚ K] {I J J' : Type} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  {Ψ : K} (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) (hn : 0 < n) {g : Fin n → ℕ} (hg : Monotone g) {l m : YoungDiagram}
  {ρ : GlRep K (rowParity (n := n) p) J} (hρ : ρ.IsContravariant l) {μ : GlRep K p J'}
include hΨ hg hρ

/-- **The cohomology with the twist is a module of plane partitions** with the legs `(ν, l, mᵗ)` that do not contain the
box `(L, M, M + n)`, if `μ` is of covariant type `m` and the condition on the lowest piece holds at every step. -/
theorem isPlanePartitionModule_twistFlowLineCohomology_of_cuts (hμ : μ.IsCovariant m) (hC : TwistStepsCut p m n g l)
    {ψ : K} {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (hookBRSTH0 p ⟨0, hn⟩ Ψ)}
    (hφ : ∀ i, φ (W1Inf.lowSpin 1 (-Ψ) ψ i) =
      hookBRSTField p ⟨0, hn⟩ (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) i) :
    letI := twistFlowLineCohomologyAct ⟨0, hn⟩ rfl Ψ g ρ μ φ 0
    IsPlanePartitionModule 1 (-Ψ) ψ ![flowDiagram g, l, m.transpose] (hookBox p n)
      (twistFlowLineCohomology ⟨0, hn⟩ rfl Ψ g ρ μ 0) := by
  have : CharZero K := algebraRat.charZero K
  have := hρ.finite
  have := hμ.finite
  have := Fintype.ofFinite J'
  exact isPlanePartitionModule_twistFlowLineCohomology_of_twistLine hΨ hn hg hμ.1 (fun φ₀ hφ₀ =>
    isPlanePartitionModule_twistLine_of_cuts hΨ hn hg hρ hμ.dual hC hφ₀) hφ

end Cohomology

end Hook

/-! ### The corner algebra -/

section Corner

variable {K : Type u} [Field K] [Algebra ℚ K] {Ψ : K} (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ)

/-- **The condition on the lowest piece at every step of the induction**, for the labels `(ν, l, m)` of
`Y_{L,M,N}[Ψ]`: `TwistStepsCut` for the flow of `ν` with `N - M` columns and the parities of `𝔤𝔩(M|L)`. -/
def CornerTwistStepsCut (L M N : ℕ) (ν l m : YoungDiagram) : Prop :=
  TwistStepsCut (blockParity M L) m (N - M) (columnFlow (N - M) ν) l

variable {L M N : ℕ} {ν l m : YoungDiagram}

/-- **The condition at every step if boxes are missing only at the last step.** Let `ν` have at most `N - M` columns.
At the step `j` of the induction the legs are `ν` without its first `j` columns, `l` without its first `j` rows, and
`mᵗ`, and no boxes are missing at the cut if every cell `(i, k)` of `m` has `(i, j) ∈ ν` or `(j, k) ∈ l`. If this holds
for all `j < N - M - 1`, and if the condition on the lowest piece holds at the last step `j = N - M - 1`, for its legs
`Λ` and the inner box `(L, M, M)`, then the condition holds at every step. -/
theorem cornerTwistStepsCut_of_last (hν : (0, N - M) ∉ ν)
    (h₀ : ∀ j < N - M - 1, ∀ x ∈ m.cells, (x.1, j) ∈ ν ∨ (j, x.2) ∈ l) {Λ : Fin 3 → YoungDiagram}
    (hΛ : ![innerPart ν 0 (N - M - 1), innerPart l (N - M - 1) 0, m.transpose] = Λ)
    (h₁ : LowestPieceCondition Λ ![0, 0, 1] ![L, M, M]) : CornerTwistStepsCut L M N ν l m := by
  refine twistStepsCut_columnFlow m (N - M) ν l hν fun j hj => ?_
  rcases Nat.lt_or_ge j (N - M - 1) with hj' | hj'
  · -- no boxes are missing before the last step
    refine .inl (missingBoxes_threeLegs_e₃_eq_empty fun x hx => ?_)
    simpa only [mem_innerPart, Nat.add_zero, Nat.zero_add] using h₀ j hj' x hx
  · -- the last step
    obtain rfl : j = N - M - 1 := by omega
    rw [hΛ, hookBox_blockParity, Nat.sub_self, Nat.add_zero]
    exact h₁

include hΨ

/-- **The main theorem for cuts with missing boxes.** Let `Ψ` be irrational, `M < N`, let `ν` have at most `N - M`
columns, `(N, L) ∉ l` and `(M, L) ∉ m`. If the condition on the lowest piece holds at every step of the induction
(`CornerTwistStepsCut`), then the module with the twist is the module of plane partitions of `Y_{L,M,N}[Ψ]` with the
legs `(ν, l, mᵗ)` that do not contain the box `(L, M, N)`. -/
theorem isCornerPlanePartitionModule_twistFlowLine_of_cuts (h : M < N) (hν : (0, N - M) ∉ ν) (hl : (N, L) ∉ l)
    (hm : (M, L) ∉ m) (hC : CornerTwistStepsCut L M N ν l m) :
    IsCornerPlanePartitionModule hΨ L M N ![ν, l, m.transpose] (twistFlowLine hΨ L M N ν l m 0).carrier := by
  have : CharZero K := algebraRat.charZero K
  exact isCornerPlanePartitionModule_twistFlowLine_of_cohomology hΨ h hν fun φ hφ =>
    isPlanePartitionModule_twistFlowLineCohomology_of_cuts hΨ (Nat.sub_pos_of_lt h) (monotone_columnFlow _ ν)
      (isContravariant_contraRep K (by rwa [inHook_rowParity, Nat.add_sub_cancel' h.le]))
      (isCovariant_coRep K (inHook_blockParity.mpr hm)) hC hφ

omit hΨ in
/-- **Twenty labels with missing boxes**: labels `(L, M, N; ν, l, m)` of `Y_{L,M,N}[Ψ]`, the diagrams given by the
lengths of their rows, such that `ν` has at most `N - M` columns, `m_α > l_{N-M-1}`, and boxes are missing at the last
cut of the induction (the table of the module docstring). The theorems on the list check and use `M < N`,
`(0, N - M) ∉ ν`, `(N, L) ∉ l`, `(M, L) ∉ m` and the condition on the lowest piece at every step; the other two
properties only describe the choice of the labels and are not stated as theorems. -/
def twistMissingLabels : List (ℕ × ℕ × ℕ × YoungDiagram × YoungDiagram × YoungDiagram) :=
  [(3, 1, 3, .ofRowLens [2, 1] (by decide), .ofRowLens [1] (by decide), .ofRowLens [2, 1] (by decide)),
    (3, 1, 3, .ofRowLens [2, 1, 1] (by decide), .ofRowLens [1] (by decide), .ofRowLens [2, 1] (by decide)),
    (3, 1, 3, .ofRowLens [2, 1] (by decide), .ofRowLens [1] (by decide), .ofRowLens [2, 1, 1] (by decide)),
    (3, 1, 3, .ofRowLens [2, 1, 1] (by decide), .ofRowLens [1] (by decide), .ofRowLens [2, 1, 1] (by decide)),
    (3, 1, 3, .ofRowLens [2, 1, 1] (by decide), .ofRowLens [1] (by decide), .ofRowLens [2, 2] (by decide)),
    (3, 1, 3, .ofRowLens [2, 1, 1] (by decide), .ofRowLens [1, 1] (by decide), .ofRowLens [2, 2] (by decide)),
    (3, 1, 3, .ofRowLens [2, 1, 1] (by decide), .ofRowLens [1, 1, 1] (by decide), .ofRowLens [2, 2] (by decide)),
    (3, 1, 3, .ofRowLens [2, 1, 1] (by decide), .ofRowLens [1, 1, 1, 1] (by decide), .ofRowLens [2, 2] (by decide)),
    (3, 1, 3, .ofRowLens [2, 2] (by decide), .ofRowLens [1] (by decide), .ofRowLens [2, 1, 1] (by decide)),
    (3, 1, 3, .ofRowLens [2, 2] (by decide), .ofRowLens [2] (by decide), .ofRowLens [2, 1, 1] (by decide)),
    (3, 1, 3, .ofRowLens [2, 2] (by decide), .ofRowLens [3] (by decide), .ofRowLens [2, 1, 1] (by decide)),
    (3, 1, 3, .ofRowLens [2, 2] (by decide), .ofRowLens [4] (by decide), .ofRowLens [2, 1, 1] (by decide)),
    (3, 1, 4, .ofRowLens [3, 1] (by decide), .ofRowLens [1, 1] (by decide), .ofRowLens [2, 1] (by decide)),
    (3, 1, 4, .ofRowLens [3, 1] (by decide), .ofRowLens [1, 1] (by decide), .ofRowLens [2, 1, 1] (by decide)),
    (3, 2, 3, .ofRowLens [1] (by decide), .ofRowLens [1] (by decide), .ofRowLens [2, 2] (by decide)),
    (3, 2, 3, .ofRowLens [1] (by decide), .ofRowLens [1, 1] (by decide), .ofRowLens [2, 2] (by decide)),
    (3, 2, 3, .ofRowLens [1] (by decide), .ofRowLens [1, 1, 1] (by decide), .ofRowLens [2, 2] (by decide)),
    (3, 2, 3, .ofRowLens [1] (by decide), .ofRowLens [1, 1, 1, 1] (by decide), .ofRowLens [2, 2] (by decide)),
    (4, 1, 3, .ofRowLens [2, 1] (by decide), .ofRowLens [2] (by decide), .ofRowLens [3, 1] (by decide)),
    (4, 1, 3, .ofRowLens [2, 1, 1] (by decide), .ofRowLens [2] (by decide), .ofRowLens [3, 1] (by decide))]

omit hΨ in
/-- **The condition on the lowest piece holds at every step for the twenty labels.** For each label of
`twistMissingLabels` no boxes are missing at the steps before the last one, and at the last step the legs are those of
one of the twelve cuts of `W1Infinity.Boxes.LowestPieceSteps` and `W1Infinity.Boxes.LowestPieceProjection`, where the
condition on the poles holds (`cutPolesCondition_…`, `outerPolesCondition_projection`). -/
theorem cornerTwistStepsCut_of_mem_twistMissingLabels
    {x : ℕ × ℕ × ℕ × YoungDiagram × YoungDiagram × YoungDiagram} (hx : x ∈ twistMissingLabels) :
    CornerTwistStepsCut x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 := by
  simp only [twistMissingLabels, List.mem_cons, List.not_mem_nil, or_false] at hx
  -- in each case: `ν` has at most `N - M` columns, the cells of `m` before the last step, the legs at the last step
  -- and the condition there
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · -- `(3, 1, 3)`, `21/1/21`: the last cut is `1/∅/21`
    exact cornerTwistStepsCut_of_last (by decide +kernel) (by decide +kernel)
      (funext fun i => YoungDiagram.ext (by revert i; decide +kernel)) (.inr (.inl cutPolesCondition_312_1_0_21))
  · -- `(3, 1, 3)`, `211/1/21`: the last cut is `1/∅/21`
    exact cornerTwistStepsCut_of_last (by decide +kernel) (by decide +kernel)
      (funext fun i => YoungDiagram.ext (by revert i; decide +kernel)) (.inr (.inl cutPolesCondition_312_1_0_21))
  · -- `(3, 1, 3)`, `21/1/211`: the last cut is `1/∅/211`
    exact cornerTwistStepsCut_of_last (by decide +kernel) (by decide +kernel)
      (funext fun i => YoungDiagram.ext (by revert i; decide +kernel)) (.inr (.inl cutPolesCondition_312_1_0_211))
  · -- `(3, 1, 3)`, `211/1/211`: the last cut is `1/∅/211`
    exact cornerTwistStepsCut_of_last (by decide +kernel) (by decide +kernel)
      (funext fun i => YoungDiagram.ext (by revert i; decide +kernel)) (.inr (.inl cutPolesCondition_312_1_0_211))
  · -- `(3, 1, 3)`, `211/1/22`: the last cut is `1/∅/22`
    exact cornerTwistStepsCut_of_last (by decide +kernel) (by decide +kernel)
      (funext fun i => YoungDiagram.ext (by revert i; decide +kernel)) (.inr (.inl cutPolesCondition_312_1_0_22))
  · -- `(3, 1, 3)`, `211/11/22`: the last cut is `1/1/22`, with the poles of the outer legs
    exact cornerTwistStepsCut_of_last (by decide +kernel) (by decide +kernel)
      (funext fun i => YoungDiagram.ext (by revert i; decide +kernel)) (.inr (.inr outerPolesCondition_projection.2))
  · -- `(3, 1, 3)`, `211/111/22`: the last cut is `1/11/22`
    exact cornerTwistStepsCut_of_last (by decide +kernel) (by decide +kernel)
      (funext fun i => YoungDiagram.ext (by revert i; decide +kernel)) (.inr (.inl cutPolesCondition_312_1_11_22))
  · -- `(3, 1, 3)`, `211/1111/22`: the last cut is `1/111/22`
    exact cornerTwistStepsCut_of_last (by decide +kernel) (by decide +kernel)
      (funext fun i => YoungDiagram.ext (by revert i; decide +kernel)) (.inr (.inl cutPolesCondition_312_1_111_22))
  · -- `(3, 1, 3)`, `22/1/211`: the last cut is `11/∅/211`, with the poles of the outer legs
    exact cornerTwistStepsCut_of_last (by decide +kernel) (by decide +kernel)
      (funext fun i => YoungDiagram.ext (by revert i; decide +kernel)) (.inr (.inr outerPolesCondition_projection.1))
  · -- `(3, 1, 3)`, `22/2/211`: the last cut is `11/∅/211`, with the poles of the outer legs
    exact cornerTwistStepsCut_of_last (by decide +kernel) (by decide +kernel)
      (funext fun i => YoungDiagram.ext (by revert i; decide +kernel)) (.inr (.inr outerPolesCondition_projection.1))
  · -- `(3, 1, 3)`, `22/3/211`: the last cut is `11/∅/211`, with the poles of the outer legs
    exact cornerTwistStepsCut_of_last (by decide +kernel) (by decide +kernel)
      (funext fun i => YoungDiagram.ext (by revert i; decide +kernel)) (.inr (.inr outerPolesCondition_projection.1))
  · -- `(3, 1, 3)`, `22/4/211`: the last cut is `11/∅/211`, with the poles of the outer legs
    exact cornerTwistStepsCut_of_last (by decide +kernel) (by decide +kernel)
      (funext fun i => YoungDiagram.ext (by revert i; decide +kernel)) (.inr (.inr outerPolesCondition_projection.1))
  · -- `(3, 1, 4)`, `31/11/21`: the last cut is `1/∅/21`
    exact cornerTwistStepsCut_of_last (by decide +kernel) (by decide +kernel)
      (funext fun i => YoungDiagram.ext (by revert i; decide +kernel)) (.inr (.inl cutPolesCondition_312_1_0_21))
  · -- `(3, 1, 4)`, `31/11/211`: the last cut is `1/∅/211`
    exact cornerTwistStepsCut_of_last (by decide +kernel) (by decide +kernel)
      (funext fun i => YoungDiagram.ext (by revert i; decide +kernel)) (.inr (.inl cutPolesCondition_312_1_0_211))
  · -- `(3, 2, 3)`, `1/1/22`: one step, the cut `1/1/22`
    exact cornerTwistStepsCut_of_last (by decide +kernel) (by decide +kernel)
      (funext fun i => YoungDiagram.ext (by revert i; decide +kernel)) (.inr (.inl cutPolesCondition_323_1_1_22))
  · -- `(3, 2, 3)`, `1/11/22`: one step, the cut `1/11/22`
    exact cornerTwistStepsCut_of_last (by decide +kernel) (by decide +kernel)
      (funext fun i => YoungDiagram.ext (by revert i; decide +kernel)) (.inr (.inl cutPolesCondition_323_1_11_22))
  · -- `(3, 2, 3)`, `1/111/22`: one step, the cut `1/111/22`
    exact cornerTwistStepsCut_of_last (by decide +kernel) (by decide +kernel)
      (funext fun i => YoungDiagram.ext (by revert i; decide +kernel)) (.inr (.inl cutPolesCondition_323_1_111_22))
  · -- `(3, 2, 3)`, `1/1111/22`: one step, the cut `1/1111/22`
    exact cornerTwistStepsCut_of_last (by decide +kernel) (by decide +kernel)
      (funext fun i => YoungDiagram.ext (by revert i; decide +kernel)) (.inr (.inl cutPolesCondition_323_1_1111_22))
  · -- `(4, 1, 3)`, `21/2/31`: the last cut is `1/∅/31`
    exact cornerTwistStepsCut_of_last (by decide +kernel) (by decide +kernel)
      (funext fun i => YoungDiagram.ext (by revert i; decide +kernel)) (.inr (.inl cutPolesCondition_412_1_0_31))
  · -- `(4, 1, 3)`, `211/2/31`: the last cut is `1/∅/31`
    exact cornerTwistStepsCut_of_last (by decide +kernel) (by decide +kernel)
      (funext fun i => YoungDiagram.ext (by revert i; decide +kernel)) (.inr (.inl cutPolesCondition_412_1_0_31))

/-- **The main theorem for the twenty labels with missing boxes.** Let `Ψ` be irrational and `(L, M, N; ν, l, m)` one
of the labels of `twistMissingLabels`. Then the module with the twist is the module of plane partitions of
`Y_{L,M,N}[Ψ]` with the legs `(ν, l, mᵗ)` that do not contain the box `(L, M, N)`. The labels satisfy `M < N`,
`(0, N - M) ∉ ν`, `(N, L) ∉ l` and `(M, L) ∉ m`, so this is `isCornerPlanePartitionModule_twistFlowLine_of_cuts` with
the condition of `cornerTwistStepsCut_of_mem_twistMissingLabels`. -/
theorem isCornerPlanePartitionModule_twistFlowLine_of_mem_twistMissingLabels
    {x : ℕ × ℕ × ℕ × YoungDiagram × YoungDiagram × YoungDiagram} (hx : x ∈ twistMissingLabels) :
    IsCornerPlanePartitionModule hΨ x.1 x.2.1 x.2.2.1 ![x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.transpose]
      (twistFlowLine hΨ x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 0).carrier := by
  -- the conditions on the labels, for all twenty labels at once
  have h : ∀ y ∈ twistMissingLabels, y.2.1 < y.2.2.1 ∧ (0, y.2.2.1 - y.2.1) ∉ y.2.2.2.1 ∧
      (y.2.2.1, y.1) ∉ y.2.2.2.2.1 ∧ (y.2.1, y.1) ∉ y.2.2.2.2.2 := by
    decide +kernel
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h x hx
  exact isCornerPlanePartitionModule_twistFlowLine_of_cuts hΨ h₁ h₂ h₃ h₄
    (cornerTwistStepsCut_of_mem_twistMissingLabels hx)

end Corner

end BRST

end W1Infinity
