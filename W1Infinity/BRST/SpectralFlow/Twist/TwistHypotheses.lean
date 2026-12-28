module

public import W1Infinity.BRST.SpectralFlow.Twist.TwistLineTheorem
public import W1Infinity.BRST.SpectralFlow.Count.BiNonzero
public import W1Infinity.BRST.SpectralFlow.Count.BiLower

import W1Infinity.BRST.SpectralFlow.FlowTheorem
import W1Infinity.BRST.SpectralFlow.CornerFlowLines

/-!
# The hypotheses on the line spaces with the twist hold for all labels

Let `Ψ` be irrational, `0 < n`, `q = 0`, `g` a monotone flow of `n` columns with `α = g q`, and `ρ` and `σ`
representations of `𝔤𝔩(M+n|L)` and `𝔤𝔩(M|L)` with finite bases. The theorems of `TwistTight`, `TwistNontight` and
`TwistLineTheorem` for tight boxes and for `m_α ≤ l_{n-1}` have hypotheses on the line spaces with the twist at every
step of the induction on `n`: the line spaces are not zero (`TwistStepsNonzero`), or their line weight `w_Λ + c₀'` is
not zero (`TwistStepsLowest`). This file proves both for all labels, and so the theorems without these hypotheses.

* `twistLine_ne_bot_of_weight`, `twistLineWeight_ne_bot_of_biMaps`: **from the table to the line space.** A nonzero
  equivariant map of the two-sided table with `k = 0` of the weight `w` gives a nonzero element of the line weight
  `w + c₀'` of the line space with the twist, `c₀' = (M - L) α(α - 1)/2`, and so a nonzero line space.
* `twistLineNonzero`, `twistStepsNonzero`: **the line spaces with the twist are not zero**, for every monotone flow and
  all labels, at every step of the induction.
* `twistLowestNonzero`, `twistStepsLowest`: **the line weight `w_Λ + c₀'` is not zero**, for all labels, at every step
  of the induction.
* `cornerTwistStepsNonzero`, `cornerTwistStepsLowest`: the same for the labels of `Y_{L,M,N}[Ψ]`.
* `isPlanePartitionModule_twistLine_of_tight`, `isPlanePartitionModule_twistLine_of_rowLen`: **the line spaces with the
  twist are modules of plane partitions** for tight boxes, and for all boxes with `m_α ≤ l_{n-1}`.
* `isCornerPlanePartitionModule_twistFlowLine_of_tight`, `isCornerPlanePartitionModule_twistFlowLine_of_rowLen`:
  **the modules with the twist of `Y_{L,M,N}[Ψ]` are modules of plane partitions** with the legs `(ν, l, mᵗ)` that do
  not contain the box `(L, M, N)`, for tight boxes, and for all boxes with `m_α ≤ l_{n-1}`, where `n = N - M` and `α`
  is the length of the column `n - 1` of `ν` (the last column if `ν` has `n` columns, and `α = 0` otherwise).

*Proof.* The line weight `w` of the line space with the twist is isomorphic to the space of the equivariant maps of the
two-sided table of the weight `w - c₀'` (`nonempty_twistLineWeight_equiv_biMaps`). These maps are not zero for some
weight (`exists_biMaps_ne_bot`), and for the weight `w_Λ` of the legs if the box `(L, M, M + n)` does not belong to the
legs (`biMaps_legs_ne_bot`, with `hookBox_notMem_flowLegs`). Along the induction the flow loses its last value and `l`
its first row; the hypotheses are statements for all representations of the given types, so they hold at every step.
For `q = 0` a monotone flow satisfies the conditions `IsFlowShape` (`isFlowShape_zero`).
-/

@[expose] public section

noncomputable section

universe u

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE W1Inf W1Infinity.Fock Hook

namespace Hook

/-! ### From the table to the line space -/

section Transport

variable {K : Type u} [Field K] [Algebra ℚ K] {I J J' : Type} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  {q : Fin n} (hq : (q : ℕ) = 0) {Ψ : K} (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) {g : Fin n → ℕ}
  (ρ : GlRep K (rowParity (n := n) p) J) [Finite J] (hg : IsFlowShape q g)

/-- **A nonzero line weight gives a nonzero line space**: if the line weight `w` of the line space with the twist is
not zero, then the line space is not zero. -/
theorem twistLine_ne_bot_of_weight {σ : GlRep K p J'} {w : ℤ} (h : twistLineWeight hq Ψ ρ hg σ w ≠ ⊥) :
    twistLine q hq Ψ g ρ σ ≠ ⊥ := by
  obtain ⟨Φ, -, hΦ⟩ := (Submodule.ne_bot_iff _).mp h
  exact (Submodule.ne_bot_iff _).mpr ⟨Φ.1, Φ.2, fun h0 => hΦ (Subtype.ext h0)⟩

include hΨ in
/-- **From the table to the line weight.** Let `Ψ` be irrational. A nonzero equivariant map of the weight `w` of the
two-sided table with `k = 0` (for the gaps of the flow `g` and the restriction of `σ`) gives a nonzero element of the
line weight `w + c₀'` of the line space with the twist, `c₀' = (M - L) α(α - 1)/2`. -/
theorem twistLineWeight_ne_bot_of_biMaps (σ : GlRep K p J') [Finite J'] {w : ℤ}
    (h : biMaps (leftFlow (flowDiagram g) n 0) (rightFlow (flowDiagram g) n 0) ρ σ.rowZero w ≠ ⊥) :
    twistLineWeight hq Ψ ρ hg σ (w + twistShift p (g q)) ≠ ⊥ := by
  -- the line weight `w + c₀'` is isomorphic to the equivariant maps of the weight `w`
  obtain ⟨e⟩ := nonempty_twistLineWeight_equiv_biMaps hq hΨ ρ hg σ (w + twistShift p (g q))
  rw [add_sub_cancel_right] at e
  obtain ⟨f, hf, hf0⟩ := (Submodule.ne_bot_iff _).mp h
  refine (Submodule.ne_bot_iff _).mpr ⟨(e.symm ⟨f, hf⟩).1, (e.symm ⟨f, hf⟩).2, fun h0 => hf0 ?_⟩
  have h1 : e.symm ⟨f, hf⟩ = 0 := Subtype.ext h0
  have h2 : (⟨f, hf⟩ : biMaps (leftFlow (flowDiagram g) n 0) (rightFlow (flowDiagram g) n 0) ρ σ.rowZero w) = 0 := by
    simpa using congrArg e h1
  exact congrArg Subtype.val h2

end Transport

/-! ### The hypotheses at every step of the induction -/

section Discharge

variable {K : Type u} [Field K] [Algebra ℚ K] {I : Type} [Fintype I] [DecidableEq I] {p : I → Parity} {Ψ : K}
  (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ)

/-- **For the first column a monotone flow satisfies the conditions `IsFlowShape`**: the flow is constant on the
columns up to `q = 0`. -/
theorem isFlowShape_zero {n : ℕ} (hn : 0 < n) {g : Fin n → ℕ} (hg : Monotone g) : IsFlowShape ⟨0, hn⟩ g :=
  ⟨hg, fun _ hi => congrArg g (Fin.ext (Nat.le_zero.mp hi))⟩

include hΨ

/-- **The line spaces with the twist are not zero**, for every monotone flow `g` and all labels `l`, `m`: for every
representation of contravariant type `l` and every finite representation of contravariant type `m`. -/
theorem twistLineNonzero {n : ℕ} {g : Fin n → ℕ} (hg : Monotone g) (l m : YoungDiagram) :
    TwistLineNonzero p Ψ n g l m := by
  intro hn J J' _ ρ σ hρ hσ
  have : CharZero K := algebraRat.charZero K
  have := hρ.finite
  -- an equivariant map of the table that is not zero, for some weight
  obtain ⟨w, hw⟩ := exists_biMaps_ne_bot (flowDiagram g) hρ (σ := σ.rowZero)
    (isContravariant_innerRep_zero.mpr hσ.rowZero)
  exact twistLine_ne_bot_of_weight rfl ρ (isFlowShape_zero hn hg)
    (twistLineWeight_ne_bot_of_biMaps rfl hΨ ρ (isFlowShape_zero hn hg) σ hw)

/-- **The line spaces with the twist are not zero at every step of the induction**, for every monotone flow and all
labels. -/
theorem twistStepsNonzero (m : YoungDiagram) :
    ∀ (n : ℕ) (g : Fin n → ℕ), Monotone g → ∀ l : YoungDiagram, TwistStepsNonzero p Ψ m n g l
  | 0, _, _, _ => trivial
  | n + 1, _, hg, l =>
    ⟨twistLineNonzero hΨ hg l m, twistStepsNonzero m n _ (hg.comp Fin.strictMono_castSucc.monotone) _⟩

/-- **The line weight `w_Λ + c₀'` of the line spaces with the twist is not zero**, for all labels: the box
`(L, M, M + n)` does not belong to the legs, so the equivariant maps of the table of the weight `w_Λ` of the legs are
not zero. -/
theorem twistLowestNonzero (n : ℕ) (g : Fin n → ℕ) (l m : YoungDiagram) : TwistLowestNonzero p Ψ n g l m := by
  intro hn hg J J' _ _ ρ σ hρ hσ
  exact twistLineWeight_ne_bot_of_biMaps rfl hΨ ρ hg σ
    (biMaps_legs_ne_bot (exitRow_flowDiagram g) hρ hσ.rowZero (hookBox_notMem_flowLegs hρ hσ g))

/-- **The line weight `w_Λ + c₀'` is not zero at every step of the induction**, for all flows and all labels. -/
theorem twistStepsLowest (m : YoungDiagram) :
    ∀ (n : ℕ) (g : Fin n → ℕ) (l : YoungDiagram), TwistStepsLowest p Ψ m n g l
  | 0, _, _ => trivial
  | n + 1, g, l => ⟨twistLowestNonzero hΨ _ g l m, twistStepsLowest m n _ _⟩

end Discharge

/-! ### The line spaces -/

section Lines

variable {K : Type u} [Field K] [Algebra ℚ K] {I J J' : Type} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  {Ψ : K} (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) (hn : 0 < n) {g : Fin n → ℕ} (hg : Monotone g) {l m : YoungDiagram}
  {ρ : GlRep K (rowParity (n := n) p) J} (hρ : ρ.IsContravariant l) {σ : GlRep K p J'}
include hΨ hg hρ

/-- **The line spaces with the twist for tight boxes are modules of plane partitions**: for a tight box `(L, M, M + n)`,
and for `ρ` and `σ` of contravariant types `l` and `m`, the line space is the module of the plane partitions with the
legs `(ν, l, mᵗ)` that do not contain the box. This module is irreducible (`IsPlanePartitionModule.isTightModule`). -/
theorem isPlanePartitionModule_twistLine_of_tight [Finite J'] (hσ : σ.IsContravariant m)
    (ht : IsTight ![flowDiagram g, l, m.transpose] (hookBox p n)) {ψ : K}
    {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (hookCoset p ⟨0, hn⟩ Ψ).carrier}
    (hφ : ∀ i, (φ (W1Inf.lowSpin 1 (-Ψ) ψ i)).1 = hookField p ⟨0, hn⟩ Ψ i) :
    letI := twistLineAct ⟨0, hn⟩ rfl Ψ g ρ φ σ
    IsPlanePartitionModule 1 (-Ψ) ψ ![flowDiagram g, l, m.transpose] (hookBox p n) (twistLine ⟨0, hn⟩ rfl Ψ g ρ σ) :=
  isPlanePartitionModule_twistLine_of_nonzero hΨ hn hg hρ hσ ht (twistStepsNonzero hΨ m n g hg l) hφ

/-- **The line spaces with the twist for `m_α ≤ l_{n-1}` are modules of plane partitions**, for tight boxes and for
boxes that are not tight. Here `α = g_0`, and `ρ` and `σ` are of contravariant types `l` and `m`. -/
theorem isPlanePartitionModule_twistLine_of_rowLen [Finite J'] (hσ : σ.IsContravariant m)
    (hNM : m.rowLen (g ⟨0, hn⟩) ≤ l.rowLen (n - 1)) {ψ : K}
    {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (hookCoset p ⟨0, hn⟩ Ψ).carrier}
    (hφ : ∀ i, (φ (W1Inf.lowSpin 1 (-Ψ) ψ i)).1 = hookField p ⟨0, hn⟩ Ψ i) :
    letI := twistLineAct ⟨0, hn⟩ rfl Ψ g ρ φ σ
    IsPlanePartitionModule 1 (-Ψ) ψ ![flowDiagram g, l, m.transpose] (hookBox p n) (twistLine ⟨0, hn⟩ rfl Ψ g ρ σ) :=
  isPlanePartitionModule_twistLine_of_lowest hΨ hn hg hρ hσ hNM (twistStepsLowest hΨ m n g l) hφ

end Lines

end Hook

/-! ### The corner algebra -/

section Corner

variable {K : Type u} [Field K] [Algebra ℚ K] {Ψ : K} (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ)
include hΨ

/-- **The hypothesis of the main theorem for tight boxes holds** for all labels `(ν, l, m)` of `Y_{L,M,N}[Ψ]`. -/
theorem cornerTwistStepsNonzero (L M N : ℕ) (ν l m : YoungDiagram) : CornerTwistStepsNonzero Ψ L M N ν l m :=
  twistStepsNonzero hΨ m _ _ (monotone_columnFlow _ ν) l

/-- **The hypothesis of the main theorem for `m_α ≤ l_{n-1}` holds** for all labels `(ν, l, m)` of `Y_{L,M,N}[Ψ]`. -/
theorem cornerTwistStepsLowest (L M N : ℕ) (ν l m : YoungDiagram) : CornerTwistStepsLowest Ψ L M N ν l m :=
  twistStepsLowest hΨ m _ _ l

variable {L M N : ℕ} {ν l m : YoungDiagram}

/-- **The main theorem for tight boxes.** Let `Ψ` be irrational, `M < N`, let `ν` have at most `N - M` columns,
`(N, L) ∉ l`, `(M, L) ∉ m`, and let the box `(L, M, N)` be tight for the legs `(ν, l, mᵗ)`. Then the module with the
twist is the module of plane partitions of `Y_{L,M,N}[Ψ]` with the legs `(ν, l, mᵗ)` that do not contain the box
`(L, M, N)`. The conditions `(N, L) ∉ l` and `(M, L) ∉ m` follow from the tightness, since a tight box lies outside of
the legs. -/
theorem isCornerPlanePartitionModule_twistFlowLine_of_tight (h : M < N) (hν : (0, N - M) ∉ ν) (hl : (N, L) ∉ l)
    (hm : (M, L) ∉ m) (ht : IsTight ![ν, l, m.transpose] ![L, M, N]) :
    IsCornerPlanePartitionModule hΨ L M N ![ν, l, m.transpose] (twistFlowLine hΨ L M N ν l m 0).carrier :=
  isCornerPlanePartitionModule_twistFlowLine_of_nonzero hΨ h hν hl hm ht (cornerTwistStepsNonzero hΨ L M N ν l m)

/-- **The main theorem for all boxes with `m_α ≤ l_{n-1}`.** Let `Ψ` be irrational, `M < N`, let `ν` have at most
`N - M` columns, `(N, L) ∉ l`, `(M, L) ∉ m`, and let `m_α ≤ l_{n-1}`, where `n = N - M` and `α` is the length of the
column `n - 1` of `ν` (the last column if `ν` has `n` columns, and `α = 0` otherwise). Then the module with the twist
is the module of plane partitions of `Y_{L,M,N}[Ψ]` with the legs `(ν, l, mᵗ)` that do not contain the box
`(L, M, N)`, for tight boxes and for boxes that are not tight. -/
theorem isCornerPlanePartitionModule_twistFlowLine_of_rowLen (h : M < N) (hν : (0, N - M) ∉ ν) (hl : (N, L) ∉ l)
    (hm : (M, L) ∉ m) (hNM : m.rowLen (ν.colLen (N - M - 1)) ≤ l.rowLen (N - M - 1)) :
    IsCornerPlanePartitionModule hΨ L M N ![ν, l, m.transpose] (twistFlowLine hΨ L M N ν l m 0).carrier :=
  isCornerPlanePartitionModule_twistFlowLine_of_lowest hΨ h hν hl hm hNM (cornerTwistStepsLowest hΨ L M N ν l m)

end Corner

end W1Infinity.BRST
