module

public import W1Infinity.BRST.SpectralFlow.Twist.TwistInjective
public import W1Infinity.BRST.SpectralFlow.Twist.TwistInjectiveRow
public import W1Infinity.BRST.SpectralFlow.Twist.TwistBounds
public import W1Infinity.Boxes.IrreducibleCuts
public import W1Infinity.Boxes.LineAssembly

import W1Infinity.Boxes.FlowCuts
import W1Infinity.BRST.LineOperators.Columns.MiuraFields
import W1Infinity.BRST.LineOperators.Columns.RemoveColumn
import W1Infinity.BRST.LineOperators.LineFamily
import W1Infinity.BRST.LineOperators.LineRepresentations
import W1Infinity.BRST.LineOperators.LineTheorem
import W1Infinity.BRST.LineOperators.Relabel.HookRelabel
import W1Infinity.BRST.LineOperators.Relabel.MatterRelabel
import W1Infinity.BRST.LineOperators.Weights.LineLevels
import W1Infinity.BRST.Representations.BlockTypes
import W1Infinity.BRST.Representations.GlRow
import W1Infinity.BRST.SpectralFlow.Columns.FlowBoson

/-!
# The modules with the twist for tight boxes

Let `Ψ` be irrational, `0 < n`, `q = 0`, `g` a monotone flow of `n` columns, `ρ` of contravariant type `l`, `σ` of
contravariant type `m`. The induction on `n` removes the last column (for `n ≥ 2`) or uses the free fields (for
`n = 1`), as in `FlowTight`. The column maps are injective (`TwistInjective`, `TwistInjectiveRow`), so they are not zero
as soon as the line space is not zero. That the line spaces are not zero is the hypothesis at every step of the
induction (`TwistStepsNonzero`); it holds for all labels (`twistStepsNonzero` in `TwistHypotheses`).

* `TwistLineNonzero`: **the line spaces with the twist are not zero** for the flow `g` and the labels `l`, `m`: for
  every representation `ρ` of contravariant type `l` and every `σ` of contravariant type `m`.
* `TwistStepsNonzero`: **this holds at every step of the induction**: at each step the flow loses its last value (`ν`
  its first column) and `l` its first row; `m` does not change.
* `exists_twistLine_embedsInTensor_last`: **removing the last column**, for `n + 1 ≥ 2` columns: the line space with the
  twist embeds into `A ⊗ U'`, where `A` is the irreducible module of one free boson for the column of the length `g_n`
  and the first row of `l`, and `U'` is the line space with the twist for the first `n` columns and the labels `l`
  without its first row and `m`.
* `exists_twistLine_embedsInTensor_row`: **one column**: the line space with the twist embeds into `A ⊗ U'`, where `A`
  is the same module of one free boson and `U'` is the line space for `N = M` with the labels `l` without its first row
  and `m`.
* `isTightModule_twistLine_of_nonzero`: **for a tight box `(L, M, M + n)`, if the line spaces are not zero at every step
  of the induction, then the line space with the twist is the irreducible module of the plane partitions with the legs
  `(ν, l, mᵗ)` that do not contain the box.**

*Proof of the embeddings.* The representations of the two factors are the representations of the contravariant types
of the first row of `l` and of `l` without its first row (`contraRep`); for `n + 1 ≥ 2` columns the projection of the
letters exists after a change of the parities of the second one (`exists_isLetterSplit`), for one column the two
representations are the blocks of `ρ` (`IsContravariant.isBlockPair`). The homomorphisms from `W_{1+∞}` to the cosets
exist (`exists_hookHom`, `exists_cosetHom_ker`), and the level of `W_{1+∞}` is the sum of the two levels. The maps are
the column maps of `TwistLastColumnMap` and `TwistColumns`; they are homomorphisms (`isHom_twistColumnMapLast`,
`isHom_twistColumnMapRow`) and injective (`twistColumnMapLast_injective`, `twistColumnMapRow_injective`). The first
factor is irreducible (`isTightModule_flowLine_boson`).

*Proof of the theorem.* Induction on `n`, for all representations at the same time. The line space is bounded
(`isBounded_twistLine`), and it is not zero by the hypothesis. For a tight box a nonzero bounded module that embeds into
the tensor product of the irreducible modules of a cut is irreducible (`IsBounded.isTightModule_of_embedsInTensor`). The
cut is at the box `(0, 0, 1)` (`outerLegs_flow_e₃`, `innerLegs_flow_e₃`). The inner box is tight (`IsTight.innerLegs`),
so the inner module is irreducible by induction (`n ≥ 2`) or by `isPlanePartitionModule_matterLine` (`n = 1`).
-/

@[expose] public section

noncomputable section

universe u

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE W1Inf W1Infinity.Fock

/-! ### The hypothesis on the line spaces -/

section Nonzero

variable {K : Type u} [Field K] [Algebra ℚ K] {I : Type} [Fintype I] [DecidableEq I] (p : I → Parity) (Ψ : K)

/-- **The line spaces with the twist are not zero**, for the flow `g` of `n` columns and the labels `l`, `m`: for every
representation `ρ` of `𝔤𝔩(M+n|L)` of contravariant type `l` and every representation `σ` of `𝔤𝔩(M|L)` of
contravariant type `m` (on any index types, `σ` finite) the line space with the twist is not zero. -/
def TwistLineNonzero (n : ℕ) (g : Fin n → ℕ) (l m : YoungDiagram) : Prop :=
  ∀ (hn : 0 < n) ⦃J J' : Type⦄ [Finite J'] (ρ : GlRep K (rowParity (n := n) p) J) (σ : GlRep K p J'),
    ρ.IsContravariant l → σ.IsContravariant m → twistLine ⟨0, hn⟩ rfl Ψ g ρ σ ≠ ⊥

/-- **The line spaces are not zero at every step of the induction** for the flow `g` of `n` columns and the labels `l`,
`m`: at each step the last value of the flow (the first column of `ν`) and the first row of `l` are removed. -/
def TwistStepsNonzero (m : YoungDiagram) : (n : ℕ) → (Fin n → ℕ) → YoungDiagram → Prop
  | 0, _, _ => True
  | n + 1, g, l => TwistLineNonzero p Ψ (n + 1) g l m ∧ TwistStepsNonzero m n (g ∘ Fin.castSucc) (innerPart l 1 0)

end Nonzero

/-! ### The embeddings into tensor products -/

section Embeddings

variable {K : Type u} [Field K] [Algebra ℚ K] {I J J' : Type} [Fintype I] [DecidableEq I] {p : I → Parity} {Ψ : K}
  (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) {l : YoungDiagram}
include hΨ

/-- **Removing the last column.** Let `Ψ` be irrational, `n ≥ 1`, `g` a monotone flow of `n + 1` columns, `ρ` a
representation of `𝔤𝔩(M+n+1|L)` of contravariant type `l`, and `σ` a representation of `𝔤𝔩(M|L)` with a finite basis.
Then the line space with the twist embeds into a tensor product `A ⊗ U'` of modules of `W_{1+∞}`. Here `A` is the
irreducible module for the box `(0, 0, 1)` and for the legs that consist of the column of the length `g_n` and of the
first row of `l`. The module `U'` is the line space with the twist of `ρ₂`, `σ` for the flow `g_0, …, g_{n-1}`, for a
representation `ρ₂` of `𝔤𝔩(M+n|L)` of contravariant type `l` without the first row. -/
theorem exists_twistLine_embedsInTensor_last {n : ℕ} (hn : 0 < n) {g : Fin (n + 1) → ℕ} (hg : Monotone g)
    {ρ : GlRep K (rowParity (n := n + 1) p) J} (hρ : ρ.IsContravariant l) (σ : GlRep K p J') [Finite J'] {ψ : K}
    {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (hookCoset p ⟨0, Nat.succ_pos n⟩ Ψ).carrier}
    (hφ : ∀ i, (φ (W1Inf.lowSpin 1 (-Ψ) ψ i)).1 = hookField p ⟨0, Nat.succ_pos n⟩ Ψ i) :
    ∃ (A : Type u) (_ : AddCommGroup A) (_ : Module K A)
      (_ : VertexModule K (W1Inf K 1 (-Ψ) (hookLevel (blockParity 0 0) 1 Ψ)) A),
      IsTightModule 1 (-Ψ) (hookLevel (blockParity 0 0) 1 Ψ)
        ![flowDiagram ![g (Fin.last n)], outerPart l 1 0, (⊥ : YoungDiagram).transpose] ![0, 0, 1] A ∧
      ∃ (d : ℕ) (ρ₂ : GlRep K (rowParity (n := n) p) (Fin d))
        (φ₂ : VertexAlgHom K (W1Inf K 1 (-Ψ) (hookLevel p n Ψ)) (hookCoset p ⟨0, hn⟩ Ψ).carrier),
        ρ₂.IsContravariant (innerPart l 1 0) ∧ (∀ i, (φ₂ (W1Inf.lowSpin 1 (-Ψ) _ i)).1 = hookField p ⟨0, hn⟩ Ψ i) ∧
          letI := twistLineAct ⟨0, Nat.succ_pos n⟩ rfl Ψ g ρ φ σ
          letI := twistLineAct ⟨0, hn⟩ rfl Ψ (g ∘ Fin.castSucc) ρ₂ φ₂ σ
          EmbedsInTensor 1 (-Ψ) ψ (hookLevel (blockParity 0 0) 1 Ψ) (hookLevel p n Ψ)
            (twistLine ⟨0, Nat.succ_pos n⟩ rfl Ψ g ρ σ) A (twistLine ⟨0, hn⟩ rfl Ψ (g ∘ Fin.castSucc) ρ₂ σ) := by
  have : CharZero K := algebraRat.charZero K
  have : IsEmpty (Fin (0 + 0)) := inferInstanceAs (IsEmpty (Fin 0))
  have hε := linearIndependent_of_irrational hΨ
  have := hρ.finite
  let q : Fin n := ⟨0, hn⟩
  have hq : (q : ℕ) = 0 := rfl
  have hg' : IsFlowShape q.castSucc g := ⟨hg, fun _ hi => congrArg g (Fin.ext (Nat.le_zero.mp hi))⟩
  -- the representations of the two factors, and the projection of the letters
  have c₁ : evenCount (blockParity 0 0) + 1 = 1 := by
    rw [evenCount, Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty]
  have c₂ : oddCount (blockParity 0 0) = 0 := by
    rw [oddCount, Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty]
  have hρ₁ := isContravariant_contraRep K (p := rowParity (n := 1) (blockParity 0 0)) (l := outerPart l 1 0)
    (inHook_rowParity.mpr fun h => (mem_outerPart.mp h).2 ⟨le_rfl, le_rfl⟩)
  have hρ₂ := isContravariant_contraRep K (p := rowParity (n := n) p) (l := innerPart l 1 0)
    (inHook_iff.mpr fun h => hρ.notMem (by
      rw [(count_rowParity p _).1, (count_rowParity p _).2] at h ⊢
      exact mem_innerPart.mp h))
  obtain ⟨r, pr, hpr, h⟩ := (ColumnSplit.last p (blockParity 0 0) q).exists_isLetterSplit hρ (ρ₁ := _) (ρ₂ := _)
    (by rw [c₁, c₂]; exact hρ₁) (by rw [c₁, c₂]; exact hρ₂)
  have hσ₀ := (GlRep.isCovariant_trivialRep K (blockParity 0 0)).dual
  -- the homomorphisms from `W_{1+∞}` to the cosets; the level is the sum of the two levels
  obtain ⟨φ₁, hφ₁, -⟩ := exists_hookHom (blockParity 0 0) (0 : Fin 1) hΨ hε rfl
  obtain ⟨φ₂, hφ₂, -⟩ := exists_hookHom p q hΨ hε rfl
  obtain rfl : ψ = hookLevel (blockParity 0 0) 1 Ψ + hookLevel p n Ψ := by
    rw [← (ColumnSplit.last p (blockParity 0 0) q).hookLevel_add Ψ]
    exact level_eq_hookLevel hΨ hφ
  let := twistLineAct ⟨0, Nat.succ_pos n⟩ rfl Ψ g ρ φ σ
  let := flowLineAct (0 : Fin 1) ![g (Fin.last n)]
    (contraRep K (rowParity (n := 1) (blockParity 0 0)) (outerPart l 1 0)) φ₁
    (GlRep.trivialRep K (blockParity 0 0)).dual
  let := twistLineAct q hq Ψ (g ∘ Fin.castSucc) ((contraRep K (rowParity (n := n) p) (innerPart l 1 0)).shift r) φ₂ σ
  -- the first factor is one free boson; the map is the twist of the projection to the two groups of columns
  have hM := isTightModule_flowLine_boson hΨ hφ₁ hρ₁ hσ₀ (h := g (Fin.last n))
  rw [hookBox_blockParity] at hM
  exact ⟨_, _, _, _, hM, _, _, φ₂, GlRep.isContravariant_shift.mpr hρ₂, hφ₂,
    .of_isHom (isHom_twistColumnMapLast hq h σ _ hΨ hg' rfl rfl hφ hφ₁ hφ₂)
      (twistColumnMapLast_injective hq h σ _ hΨ hg' hρ hpr)⟩

/-- **One column.** Let `Ψ` be irrational, `α ≥ 0`, `ρ` a representation of `𝔤𝔩(1+M|L)` of contravariant type `l`, and
`σ` a representation of `𝔤𝔩(M|L)` with a finite basis. Then the line space with the twist for the flow `α` embeds into a
tensor product `A ⊗ U'` of modules of `W_{1+∞}`. Here `A` is the irreducible module for the box `(0, 0, 1)` and for
the legs that consist of the column of the length `α` and of the first row of `l`. The module `U'` is the line space of
`ρ₂`, `σ` for `N = M`, for a representation `ρ₂` of `𝔤𝔩(M|L)` of contravariant type `l` without the first row. -/
theorem exists_twistLine_embedsInTensor_row (α : ℕ) {ρ : GlRep K (rowParity (n := 1) p) J}
    (hρ : ρ.IsContravariant l) (σ : GlRep K p J') [Finite J'] {ψ : K}
    {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (hookCoset p (0 : Fin 1) Ψ).carrier}
    (hφ : ∀ i, (φ (W1Inf.lowSpin 1 (-Ψ) ψ i)).1 = hookField p (0 : Fin 1) Ψ i) :
    ∃ (A : Type u) (_ : AddCommGroup A) (_ : Module K A)
      (_ : VertexModule K (W1Inf K 1 (-Ψ) (hookLevel (blockParity 0 0) 1 Ψ)) A),
      IsTightModule 1 (-Ψ) (hookLevel (blockParity 0 0) 1 Ψ)
        ![flowDiagram ![α], outerPart l 1 0, (⊥ : YoungDiagram).transpose] ![0, 0, 1] A ∧
      ∃ (d : ℕ) (ρ₂ : GlRep K p (Fin d))
        (φ₂ : VertexAlgHom K (W1Inf K 1 (-Ψ) (-(sdim K p) / (Ψ * (Ψ - 1)))) (cornerCoset p Ψ).carrier),
        ρ₂.IsContravariant (innerPart l 1 0) ∧ IsCosetHom φ₂ ∧
          letI := twistLineAct (0 : Fin 1) rfl Ψ ![α] ρ φ σ
          letI := matterLineAct ρ₂ σ φ₂
          EmbedsInTensor 1 (-Ψ) ψ (hookLevel (blockParity 0 0) 1 Ψ) (-(sdim K p) / (Ψ * (Ψ - 1)))
            (twistLine (0 : Fin 1) rfl Ψ ![α] ρ σ) A (matterLine Ψ ρ₂ σ) := by
  have : CharZero K := algebraRat.charZero K
  have : IsEmpty (Fin (0 + 0)) := inferInstanceAs (IsEmpty (Fin 0))
  have hε := linearIndependent_of_irrational hΨ
  have := hρ.finite
  -- the representations of the two factors are the two blocks of `ρ`
  have c₁ : evenCount (rowParity (n := 1) (blockParity 0 0)) = 1 := by
    rw [evenCount, Finset.card_filter, Fintype.sum_sum_type, Fin.sum_univ_one, Finset.sum_of_isEmpty]
    rfl
  have c₂ : oddCount (rowParity (n := 1) (blockParity 0 0)) = 0 := by
    rw [oddCount, Finset.card_filter, Fintype.sum_sum_type, Fin.sum_univ_one, Finset.sum_of_isEmpty]
    rfl
  have hρ₁ := isContravariant_contraRep K (p := rowParity (n := 1) (blockParity 0 0)) (l := outerPart l 1 0)
    (inHook_rowParity.mpr fun h => (mem_outerPart.mp h).2 ⟨le_rfl, le_rfl⟩)
  have hρ₂ := isContravariant_contraRep K (p := p) (l := innerPart l 1 0) (inHook_iff.mpr fun h => hρ.notMem (by
    rw [(count_rowParity p _).1, (count_rowParity p _).2]
    exact mem_innerPart.mp h))
  have hb : ρ.IsBlockPair (rowSplit I (Fin (0 + 0))) _ _ :=
    hρ.isBlockPair rowSplit_par (by rwa [c₁, c₂]) (by rwa [c₁, c₂])
  have hσ₀ := (GlRep.isCovariant_trivialRep K (blockParity 0 0)).dual
  -- the homomorphisms from `W_{1+∞}` to the cosets; the level is the sum of the two levels
  obtain ⟨φ₁, hφ₁, -⟩ := exists_hookHom (blockParity 0 0) (0 : Fin 1) hΨ hε rfl
  obtain ⟨φ₂, hφ₂, -⟩ := exists_cosetHom_ker p hΨ hε rfl
  obtain rfl : ψ = hookLevel (blockParity 0 0) 1 Ψ + -(sdim K p) / (Ψ * (Ψ - 1)) := by
    rw [level_eq_hookLevel hΨ hφ, hookLevel, hookLevel, show sdim K (blockParity 0 0) = 0 from
      Finset.sum_of_isEmpty _]
    ring
  let := twistLineAct (0 : Fin 1) rfl Ψ ![α] ρ φ σ
  let := flowLineAct (0 : Fin 1) ![α] (contraRep K (rowParity (n := 1) (blockParity 0 0)) (outerPart l 1 0)) φ₁
    (GlRep.trivialRep K (blockParity 0 0)).dual
  let := matterLineAct (contraRep K p (innerPart l 1 0)) σ φ₂
  -- the first factor is one free boson; the map is the twist of the free field realization
  have hM := isTightModule_flowLine_boson hΨ hφ₁ hρ₁ hσ₀ (h := α)
  rw [hookBox_blockParity] at hM
  exact ⟨_, _, _, _, hM, _, _, φ₂, hρ₂, hφ₂, .of_isHom (isHom_twistColumnMapRow hb σ _ hΨ rfl rfl hφ hφ₁ hφ₂)
    (twistColumnMapRow_injective hb σ _ hΨ hρ)⟩

end Embeddings

/-! ### Tight boxes -/

section Tight

variable {K : Type u} [Field K] [Algebra ℚ K] {I J J' : Type} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  {Ψ : K} (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) (hn : 0 < n) {g : Fin n → ℕ} (hg : Monotone g) {l m : YoungDiagram}
  {ρ : GlRep K (rowParity (n := n) p) J} (hρ : ρ.IsContravariant l) {σ : GlRep K p J'} (hσ : σ.IsContravariant m)
include hΨ hg hρ hσ

/-- **The line spaces with the twist for tight boxes.** Let `Ψ` be irrational, let the box `(L, M, M + n)` be tight for
the legs `(ν, l, mᵗ)`, `ν = flowDiagram g`, and suppose that the line spaces with the twist are not zero at every step
of the induction (`TwistStepsNonzero`). Then the line space with the twist is the irreducible module of the plane
partitions with these legs that do not contain the box. -/
theorem isTightModule_twistLine_of_nonzero [Finite J']
    (ht : IsTight ![flowDiagram g, l, m.transpose] (hookBox p n)) (hU : TwistStepsNonzero p Ψ m n g l) {ψ : K}
    {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (hookCoset p ⟨0, hn⟩ Ψ).carrier}
    (hφ : ∀ i, (φ (W1Inf.lowSpin 1 (-Ψ) ψ i)).1 = hookField p ⟨0, hn⟩ Ψ i) :
    letI := twistLineAct ⟨0, hn⟩ rfl Ψ g ρ φ σ
    IsTightModule 1 (-Ψ) ψ ![flowDiagram g, l, m.transpose] (hookBox p n) (twistLine ⟨0, hn⟩ rfl Ψ g ρ σ) := by
  have hε := linearIndependent_of_irrational hΨ
  induction n generalizing J l ψ with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ n ih =>
    have : CharZero K := algebraRat.charZero K
    have := hρ.finite
    obtain ⟨hU₁, hU₂⟩ := hU
    have hB := isBounded_twistLine rfl hΨ ⟨hg, fun _ hi => congrArg g (Fin.ext (Nat.le_zero.mp hi))⟩ hρ hσ hφ
    have h0 := Submodule.nontrivial_iff_ne_bot.mpr (hU₁ hn ρ σ hρ hσ)
    -- the cut at the box `(0, 0, 1)`; its inner box is tight
    have hN : (![0, 0, 1] + hookBox p n : Box) = hookBox p (n + 1) :=
      box_add (Nat.zero_add _) (Nat.zero_add _) (by omega)
    have hi := innerLegs_flow_e₃ l m hg
    have ht₂ := hi ▸ (hN ▸ ht : IsTight _ (![0, 0, 1] + hookBox p n)).innerLegs
    let := twistLineAct ⟨0, hn⟩ rfl Ψ g ρ φ σ
    cases n with
    | zero =>
      -- one column: the inner factor is the line space for `N = M`
      obtain ⟨α, rfl⟩ : ∃ α, g = ![α] := ⟨g 0, funext fun i => by fin_cases i; rfl⟩
      obtain ⟨A, _, _, _, hA, d, ρ₂, φ₂, hρ₂, hφ₂, hG⟩ := exists_twistLine_embedsInTensor_row hΨ α hρ σ hφ
      let := matterLineAct ρ₂ σ φ₂
      have hi' : innerLegs ![flowDiagram ![α], l, m.transpose] ![0, 0, 1] = ![⊥, innerPart l 1 0, m.transpose] := by
        rw [hi, Subsingleton.elim (![α] ∘ Fin.castSucc : Fin 0 → ℕ) 0, flowDiagram_zero]
      rw [Subsingleton.elim (![α] ∘ Fin.castSucc : Fin 0 → ℕ) 0, flowDiagram_zero] at ht₂
      exact hB.isTightModule_of_embedsInTensor hε hN (outerLegs_flow_e₃ ![α] l m) hi' ht h0 hG hA
        ((isPlanePartitionModule_matterLine hΨ hρ₂ hσ hφ₂).isTightModule hε ht₂)
    | succ n =>
      -- `n + 2` columns: the inner factor is irreducible by induction
      obtain ⟨A, _, _, _, hA, d, ρ₂, φ₂, hρ₂, hφ₂, hG⟩ :=
        exists_twistLine_embedsInTensor_last hΨ (Nat.succ_pos n) hg hρ σ hφ
      let := twistLineAct ⟨0, Nat.succ_pos n⟩ rfl Ψ (g ∘ Fin.castSucc) ρ₂ φ₂ σ
      exact hB.isTightModule_of_embedsInTensor hε hN (outerLegs_flow_e₃ g l m) hi ht h0 hG hA
        (ih (Nat.succ_pos n) (hg.comp Fin.strictMono_castSucc.monotone) hρ₂ ht₂ hU₂ hφ₂)

end Tight

end W1Infinity.BRST.Hook
