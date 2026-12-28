module

public import W1Infinity.BRST.SpectralFlow.Twist.TwistDiagonal
public import W1Infinity.BRST.SpectralFlow.Twist.TwistTight
public import W1Infinity.BRST.SpectralFlow.Twist.TwistCuts
public import W1Infinity.Boxes.LegTypeNontight

import W1Infinity.Boxes.FlowCuts
import W1Infinity.BRST.LineOperators.LineFamily
import W1Infinity.BRST.LineOperators.LineTheorem
import W1Infinity.BRST.LineOperators.Weights.LineLevels
import W1Infinity.BRST.SpectralFlow.FlowTheorem

/-!
# The modules with the twist for boxes that are not tight, and the diagonal labels

Let `Ψ` be irrational, `0 < n`, `q = 0`, `g` a monotone flow of `n` columns with `α = g q`, `ρ` of contravariant type
`l` and `σ` of contravariant type `m`, both with finite bases. For a box that is not tight a nonzero homomorphism to the
tensor product of the cut is not enough: the criterion `IsBounded.isPlanePartitionModule_of_tensor` needs a homomorphism
that does not annihilate a vector of the lowest conformal weight, and a cut without missing boxes (`TwistCuts`). The
column maps are injective (`TwistInjective`, `TwistInjectiveRow`), so the first condition holds as soon as the line
weight `w_Λ + c₀'` of the line space is not zero; on this line weight `L₀` is the conformal weight `h_Λ` of the legs.

* `TwistLowestNonzero`: **the line weight `w_Λ + c₀'` of the line spaces with the twist is not zero**, for every `ρ` of
  contravariant type `l` and every `σ` of contravariant type `m`. `TwistStepsLowest`: **this holds at every step of the
  induction.**
* `exists_modeL_zero_twistLine`: if the line weight `w_Λ + c₀'` is not zero, the line space contains an element
  `Ω ≠ 0` with `L₀ Ω = h_Λ Ω`.
* `isPlanePartitionModule_twistLine_of_lowest`: **the line space with the twist is the module of the plane partitions**
  with the legs `(ν, l, mᵗ)` that do not contain the box `(L, M, M + n)`, under the condition `m_α ≤ l_{n-1}`, if the
  line weight `w_Λ + c₀'` is not zero at every step of the induction; for tight boxes and for boxes that are not tight.
* `isPlanePartitionModule_twistLine_of_nonzero`: the same for tight boxes, if the line spaces are not zero at every
  step of the induction. Both hypotheses are proved for all labels in `TwistHypotheses`.
* `twistStepsLowest_diag`: **the hypothesis holds for the diagonal labels** `m = innerPart l n 0`.

The theorem for the diagonal labels without hypotheses, `isPlanePartitionModule_twistLine_diag`, is in `TwistDiagonal`;
its proof does not use the injectivity of the maps that remove the last column, only that of the map for one column.

*Proofs.* `exists_modeL_zero_twistLine`: on the line weight `w_Λ + c₀'` the operator `L₀` is `h_Λ`
(`modeL_zero_twistLineWeight`).

`isPlanePartitionModule_twistLine_of_lowest`: induction on `n`, for all representations at the same time, with
`IsBounded.isPlanePartitionModule_of_tensor` at each step. The line space is bounded (`isBounded_twistLine`). The line
space embeds into the tensor product of the irreducible module of one free boson for the box `(0, 0, 1)` and of the line
space for one column less (`exists_twistLine_embedsInTensor_last`) or the line space for `N = M`
(`exists_twistLine_embedsInTensor_row`); the inner module is a module of plane partitions by induction or by
`isPlanePartitionModule_matterLine`. The cut has no missing boxes (`missingBoxes_flow_e₃_eq_empty`) and its box is tight
(`isTight_add_firstOutside_flow`). The embedding is injective, so it does not annihilate the element `Ω` of
`exists_modeL_zero_twistLine`. The condition `m_α ≤ l_{n-1}` does not change along the induction, since the first row of
`l` is removed and `α` is the value of the flow on the first column.

For the tight boxes `isTightModule_twistLine_of_nonzero` applies. `twistStepsLowest_diag`: for the diagonal labels the
lowest vectors `w₀[t₀]` give a nonzero element of the line weight `w_Λ + c₀'` (`exists_lowestTwist_mem_twistLine`), and
the labels stay diagonal along the induction (`innerPart_innerPart`).

The theorem for the diagonal labels is proved in `TwistDiagonal` by the same induction, with this element as the vector
of the lowest conformal weight. Its components are lowest vectors, and removing the last column does not annihilate
such an element. This needs the injectivity of the projection to the last column modulo the operators of the twist
only for the closed vectors `∏ Ê_{a,r₀}(-d) · t₀` whose classes give the lowest vectors
(`lastBase_lowestClosed_not_mem`), and not the injectivity of the maps that remove the last column.
-/

@[expose] public section

noncomputable section

universe u

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE W1Inf W1Infinity.Fock

/-! ### The hypothesis on the lowest line weight -/

section Lowest

variable {K : Type u} [Field K] [Algebra ℚ K] {I : Type} [Fintype I] [DecidableEq I] (p : I → Parity) (Ψ : K)

/-- **The line weight `w_Λ + c₀'` of the line spaces with the twist is not zero**, for the flow `g` of `n` columns and
the labels `l`, `m`: for every representation `ρ` of `𝔤𝔩(M+n|L)` of contravariant type `l` and every representation
`σ` of `𝔤𝔩(M|L)` of contravariant type `m` (on any finite index types) the elements of the line weight
`flowLegsWeight g l m + c₀'` of the line space with the twist are not all zero. On this line weight `L₀` is the
conformal weight of the legs (`modeL_zero_twistLineWeight`). -/
def TwistLowestNonzero (n : ℕ) (g : Fin n → ℕ) (l m : YoungDiagram) : Prop :=
  ∀ (hn : 0 < n) (hg : IsFlowShape ⟨0, hn⟩ g) ⦃J J' : Type⦄ [Finite J] [Finite J']
    (ρ : GlRep K (rowParity (n := n) p) J) (σ : GlRep K p J'), ρ.IsContravariant l → σ.IsContravariant m →
      twistLineWeight rfl Ψ ρ hg σ (flowLegsWeight g l m + twistShift p (g ⟨0, hn⟩)) ≠ ⊥

/-- **The line weight `w_Λ + c₀'` is not zero at every step of the induction** for the flow `g` of `n` columns and the
labels `l`, `m`: at each step the last value of the flow (the first column of `ν`) and the first row of `l` are
removed. -/
def TwistStepsLowest (m : YoungDiagram) : (n : ℕ) → (Fin n → ℕ) → YoungDiagram → Prop
  | 0, _, _ => True
  | n + 1, g, l => TwistLowestNonzero p Ψ (n + 1) g l m ∧ TwistStepsLowest m n (g ∘ Fin.castSucc) (innerPart l 1 0)

variable {p Ψ}

/-- **The hypothesis holds for the diagonal labels**: for `m = innerPart l n 0` the line weight `w_Λ + c₀'` is not zero
at every step of the induction, for irrational `Ψ`. -/
theorem twistStepsLowest_diag (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) :
    ∀ (n : ℕ) (g : Fin n → ℕ) (l : YoungDiagram), TwistStepsLowest p Ψ (innerPart l n 0) n g l
  | 0, _, _ => trivial
  | n + 1, g, l => by
    refine ⟨?_, ?_⟩
    · -- the lowest vectors give a nonzero element of the line weight `w_Λ + c₀'`
      intro hn hg J J' _ _ ρ σ hρ hσ hbot
      obtain ⟨Φ, h0, hΦ, -⟩ := exists_lowestTwist_mem_twistLine rfl Ψ ρ hg hΨ hρ hσ
      exact h0 ((Submodule.eq_bot_iff _).mp hbot Φ hΦ)
    · -- the labels stay diagonal: `innerPart (innerPart l 1 0) n 0 = innerPart l (n + 1) 0`
      have h := twistStepsLowest_diag hΨ n (g ∘ Fin.castSucc) (innerPart l 1 0)
      have e : innerPart (innerPart l 1 0) n 0 = innerPart l (n + 1) 0 := by
        rw [innerPart_innerPart, Nat.add_comm 1 n]
      rwa [e] at h

end Lowest

/-! ### A vector of the lowest conformal weight -/

section Vector

variable {K : Type u} [Field K] [Algebra ℚ K] {I J J' : Type} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  {q : Fin n} (hq : (q : ℕ) = 0) {Ψ : K} (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) {g : Fin n → ℕ}
  {ρ : GlRep K (rowParity (n := n) p) J} [Finite J] (hg : IsFlowShape q g) {l m : YoungDiagram}
  (hρ : ρ.IsContravariant l) {σ : GlRep K p J'} (hσ : σ.IsContravariant m) {ψ : K}
  {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (hookCoset p q Ψ).carrier}
  (hφ : ∀ i, (φ (W1Inf.lowSpin 1 (-Ψ) ψ i)).1 = hookField p q Ψ i)
include hΨ hρ hσ hφ

/-- **A vector of the lowest conformal weight.** If the line weight `w_Λ + c₀'` of the line space with the twist is not
zero, then the line space contains an element `Ω ≠ 0` with `L₀ Ω = h_Λ Ω`, where `h_Λ` is the conformal weight of the
legs `(ν, l, mᵗ)`. -/
theorem exists_modeL_zero_twistLine [Finite J']
    (hL : twistLineWeight hq Ψ ρ hg σ (flowLegsWeight g l m + twistShift p (g q)) ≠ ⊥) :
    letI := twistLineAct q hq Ψ g ρ φ σ
    ∃ Ω : twistLine q hq Ψ g ρ σ, Ω ≠ 0 ∧
      modeL 1 (-Ψ) ψ (twistLine q hq Ψ g ρ σ) 0 Ω = legsWeight 1 (-Ψ) ψ ![flowDiagram g, l, m.transpose] • Ω := by
  obtain ⟨Ω, hΩ, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL
  refine ⟨Ω, hne, ?_⟩
  -- on the line weight `w_Λ + c₀'` the operator `L₀` is the conformal weight of the legs
  have h1 : legsWeight 1 (-Ψ) ψ ![flowDiagram g, l, m.transpose] + ((flowLegsWeight g l m + twistShift p (g q) -
      twistShift p (g q) - flowLegsWeight g l m : ℤ) : K) = legsWeight 1 (-Ψ) ψ ![flowDiagram g, l, m.transpose] := by
    rw [add_sub_cancel_right, sub_self, Int.cast_zero, add_zero]
  exact (modeL_zero_twistLineWeight hq hΨ hg hρ hσ hφ hΩ).trans (congrArg (fun c : K => c • Ω) h1)

end Vector

/-! ### The theorems -/

section Theorems

variable {K : Type u} [Field K] [Algebra ℚ K] {I J J' : Type} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  {Ψ : K} (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) (hn : 0 < n) {g : Fin n → ℕ} (hg : Monotone g) {l m : YoungDiagram}
  {ρ : GlRep K (rowParity (n := n) p) J} (hρ : ρ.IsContravariant l) {σ : GlRep K p J'}
include hΨ hg hρ

/-- **The line spaces with the twist are modules of plane partitions**, for tight boxes and for boxes that are not
tight, under the condition `m_α ≤ l_{n-1}`, if the line weight `w_Λ + c₀'` of the line spaces is not zero at every step
of the induction (`TwistStepsLowest`). -/
theorem isPlanePartitionModule_twistLine_of_lowest [Finite J'] (hσ : σ.IsContravariant m)
    (hNM : m.rowLen (g ⟨0, hn⟩) ≤ l.rowLen (n - 1)) (hL : TwistStepsLowest p Ψ m n g l) {ψ : K}
    {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (hookCoset p ⟨0, hn⟩ Ψ).carrier}
    (hφ : ∀ i, (φ (W1Inf.lowSpin 1 (-Ψ) ψ i)).1 = hookField p ⟨0, hn⟩ Ψ i) :
    letI := twistLineAct ⟨0, hn⟩ rfl Ψ g ρ φ σ
    IsPlanePartitionModule 1 (-Ψ) ψ ![flowDiagram g, l, m.transpose] (hookBox p n) (twistLine ⟨0, hn⟩ rfl Ψ g ρ σ) := by
  have hε := linearIndependent_of_irrational hΨ
  induction n generalizing J l ψ with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ n ih =>
    have : CharZero K := algebraRat.charZero K
    have := hρ.finite
    obtain ⟨hL₁, hL₂⟩ := hL
    have hg' : IsFlowShape ⟨0, hn⟩ g := ⟨hg, fun _ hi => congrArg g (Fin.ext (Nat.le_zero.mp hi))⟩
    have hB := isBounded_twistLine rfl hΨ hg' hρ hσ hφ
    -- the cut at the box `(0, 0, 1)` has no missing boxes, and its box is tight
    have hmiss := missingBoxes_flow_e₃_eq_empty hn hg hNM
    have hNt := isTight_add_firstOutside_flow (p := p) (g := g) (m := m) (l := l)
    have hN : (![0, 0, 1] + hookBox p n : Box) = hookBox p (n + 1) :=
      box_add (Nat.zero_add _) (Nat.zero_add _) (by omega)
    have hi := innerLegs_flow_e₃ l m hg
    -- an element of the lowest conformal weight
    obtain ⟨Ω, hΩ0, hΩ⟩ := exists_modeL_zero_twistLine rfl hΨ hg' hρ hσ hφ (hL₁ hn hg' ρ σ hρ hσ)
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
      exact hB.isPlanePartitionModule_of_tensor hε hκ hN hmiss hNt hM hP hG hΩ
        fun h0 => hΩ0 (hGi (h0.trans (map_zero G).symm))
    | succ n =>
      -- `n + 2` columns: the inner factor is a module of plane partitions by induction
      obtain ⟨A, _, _, _, hA, d, ρ₂, φ₂, hρ₂, hφ₂, hκ, G, hG, hGi⟩ :=
        exists_twistLine_embedsInTensor_last hΨ (Nat.succ_pos n) hg hρ σ hφ
      let := twistLineAct ⟨0, Nat.succ_pos n⟩ rfl Ψ (g ∘ Fin.castSucc) ρ₂ φ₂ σ
      -- the condition `m_α ≤ l_{n-1}` for the inner labels
      have hNM₂ : m.rowLen ((g ∘ Fin.castSucc) ⟨0, Nat.succ_pos n⟩) ≤ (innerPart l 1 0).rowLen (n + 1 - 1) := by
        rw [rowLen_innerPart, Nat.sub_zero]
        exact hNM
      have hM : IsTightModule 1 (-Ψ) (hookLevel (blockParity 0 0) 1 Ψ)
          (outerLegs ![flowDiagram g, l, m.transpose] ![0, 0, 1]) ![0, 0, 1] A := by
        rw [outerLegs_flow_e₃]
        exact hA
      have hP : IsPlanePartitionModule 1 (-Ψ) (hookLevel p (n + 1) Ψ)
          (innerLegs ![flowDiagram g, l, m.transpose] ![0, 0, 1]) (hookBox p (n + 1))
          (twistLine ⟨0, Nat.succ_pos n⟩ rfl Ψ (g ∘ Fin.castSucc) ρ₂ σ) := by
        rw [hi]
        exact ih (Nat.succ_pos n) (hg.comp Fin.strictMono_castSucc.monotone) hρ₂ hNM₂ hL₂ hφ₂
      exact hB.isPlanePartitionModule_of_tensor hε hκ hN hmiss hNt hM hP hG hΩ
        fun h0 => hΩ0 (hGi (h0.trans (map_zero G).symm))

/-- **The line spaces with the twist for tight boxes are modules of plane partitions**, if the line spaces are not zero
at every step of the induction (`TwistStepsNonzero`). -/
theorem isPlanePartitionModule_twistLine_of_nonzero [Finite J'] (hσ : σ.IsContravariant m)
    (ht : IsTight ![flowDiagram g, l, m.transpose] (hookBox p n)) (hU : TwistStepsNonzero p Ψ m n g l) {ψ : K}
    {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (hookCoset p ⟨0, hn⟩ Ψ).carrier}
    (hφ : ∀ i, (φ (W1Inf.lowSpin 1 (-Ψ) ψ i)).1 = hookField p ⟨0, hn⟩ Ψ i) :
    letI := twistLineAct ⟨0, hn⟩ rfl Ψ g ρ φ σ
    IsPlanePartitionModule 1 (-Ψ) ψ ![flowDiagram g, l, m.transpose] (hookBox p n) (twistLine ⟨0, hn⟩ rfl Ψ g ρ σ) := by
  let := twistLineAct ⟨0, hn⟩ rfl Ψ g ρ φ σ
  exact (isTightModule_twistLine_of_nonzero hΨ hn hg hρ hσ ht hU hφ).isPlanePartitionModule
    (linearIndependent_of_irrational hΨ)

end Theorems

end W1Infinity.BRST.Hook
