module

public import W1Infinity.BRST.LineOperators.Relabel.MatterRelabel
public import W1Infinity.BRST.Representations.GlPairing
public import W1Infinity.BRST.SpectralFlow.Reduction.FlowSpaces
public import W1Infinity.Boxes.FlowChains
public import W1Infinity.Boxes.ModuleIsomorphisms

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.Ring
import W1Infinity.BRST.CornerQuotient
import W1Infinity.BRST.LineOperators.LineFamily
import W1Infinity.BRST.LineOperators.LineRepresentations
import W1Infinity.BRST.LineOperators.Relabel.HookRelabel
import W1Infinity.BRST.LineOperators.Weights.LineLevels
import W1Infinity.BRST.Representations.GlRow
import W1Infinity.BRST.SpectralFlow.Columns.FlowBoson
import W1Infinity.BRST.SpectralFlow.Columns.FlowColumnMaps
import W1Infinity.BRST.SpectralFlow.Columns.FlowFirstColumn
import W1Infinity.BRST.SpectralFlow.Columns.FlowRow

/-!
# Embeddings of the line spaces with a flow into tensor products

Let `Ψ` be irrational. Let `p` be the parities of the indices of `𝔤𝔩(M|L)`, and let `q` be the column of these indices
in the Drinfeld–Sokolov reduction from `𝔤𝔩(M+n|L)`, which has the columns `0, …, n - 1`. Let `ρ` be a representation of
`𝔤𝔩(M+n|L)` of the contravariant type `l`, let `σ` be a representation of `𝔤𝔩(M|L)` with a finite basis, and let
`g_0 ≤ ⋯ ≤ g_{n-1}` be a flow (`IsFlow`). The algebra `W_{1+∞}` acts on the line space `flowLine q g Ψ ρ σ` through a
homomorphism to the coset. This file contains three embeddings of this module into a tensor product, in which one factor
is a Fock module of one free boson. They are the steps in the induction on `n` in `FlowTight` and `FlowTheorem`.

**One free boson.** Let `ν` and `r` be Young diagrams, where `ν` has at most one column and `r` has at most one row. In
the following statements `F(ν, r)` is an irreducible module of `W_{1+∞}` for the asymptotic Young diagrams `(ν, r, ∅)`
and for the box `(0, 0, 1)`, in the sense of `IsTightModule`. It is the line space for `n = 1` and `M = L = 0`, where
the flow is the length of the column `ν`.

* `exists_embedsInTensor_last`: **removing the last column**, if `q ≠ n - 1`:

      flowLine q (g_0, …, g_{n-1}) Ψ ρ σ → F(ν, r) ⊗ flowLine q (g_0, …, g_{n-2}) Ψ ρ₂ σ.

  Here `ν` is the column of the length `g_{n-1}`, `r` is the first row of `l`, and the type of `ρ₂` is `l` without the
  first row.
* `exists_embedsInTensor_first`: **removing the first column**, if `q ≠ 0`:

      flowLine q (g_0, …, g_{n-1}) Ψ ρ σ → flowLine (q - 1) (g_1, …, g_{n-1}) Ψ ρ₁ σ ⊗ F(ν, r).

  Here `ν` is the column of the length `g_0`, and `r` consists of the cells of `l` in the row `M + n - 1` and in the
  columns `≥ L`, where rows and columns are counted from zero. The type of `ρ₁` consists of the other cells of `l`.
* `exists_embedsInTensor_row`: **one column**, if `n = 1`, `q = 0` and `M = 0`:

      flowLine 0 (h) Ψ ρ (σ ⊗ (-h str)) → F(ν, r) ⊗ matterLine Ψ ρ₂ σ.

  Here `ν` is the column of the length `h`, `r` is the first row of `l`, and the type of `ρ₂` is `l` without the first
  row. The second factor is a line space for `N = M = 0`.

**Flows.** `IsFlow.castSucc`, `IsFlow.succ`: the restrictions of a flow to the other columns are flows.
`IsFlow.cons_zero`: one can put a column with the flow zero in front of a flow that is zero on the column `q`.
`isomorphicModules_flowLine_zero`: for the flow zero the line space is the line space `hookLine q Ψ ρ σ` of the usual
reduction, as a module of `W_{1+∞}`.

*Proofs.* The homomorphisms are those of `FlowColumnMaps` and `FlowFirstColumn` for the decompositions of the columns
into the last or the first column and the others, and the one of `FlowRow` for the realization of the affine algebra of
`𝔤𝔩(1|L)` by free fields. This file chooses the representations and the homomorphisms from `W_{1+∞}` to the cosets for
the factors, and it identifies the line space of one free boson (`isTightModule_flowLine_boson`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Fock VertexSuperAlgebra LinearOPE W1Inf
open W1Infinity.Algebra hiding invFact

/-! ### Flows -/

namespace IsFlow

variable {I : Type*} {n : ℕ} {p : I → Parity} {q : Fin n}

/-- **The restriction of a flow** to the columns `0, …, n - 1` is a flow, if the indices of `𝔤𝔩(M|L)` do not belong to
the last column `n`. -/
theorem castSucc {g : Fin (n + 1) → ℕ} (hg : IsFlow p q.castSucc g) : IsFlow p q (g ∘ Fin.castSucc) where
  mono := hg.mono.comp Fin.strictMono_castSucc.monotone
  const _ hi := hg.const _ (Fin.castSucc_le_castSucc_iff.mpr hi)
  inner := hg.inner

/-- **The restriction of a flow** to the columns `1, …, n` is a flow, if the indices of `𝔤𝔩(M|L)` do not belong to the
first column. -/
theorem succ {g : Fin (n + 1) → ℕ} (hg : IsFlow p q.succ g) : IsFlow p q (g ∘ Fin.succ) where
  mono := hg.mono.comp Fin.strictMono_succ.monotone
  const _ hi := hg.const _ (Fin.succ_le_succ_iff.mpr hi)
  inner := hg.inner

/-- **A zero in front of a flow.** If the flow `g_0, …, g_{n-1}` is zero on the column `q` of the indices of `𝔤𝔩(M|L)`,
then the numbers `0, g_0, …, g_{n-1}` are a flow for the column `q + 1`. -/
theorem cons_zero {g : Fin n → ℕ} (hg : IsFlow p q g) (h0 : g q = 0) :
    IsFlow p q.succ (Fin.cons 0 g : Fin (n + 1) → ℕ) where
  mono i j hij := by
    induction i using Fin.cases with
    | zero => exact Nat.zero_le _
    | succ i =>
      induction j using Fin.cases with
      | zero => exact absurd hij (Fin.succ_pos i).not_ge
      | succ j => exact hg.mono (Fin.succ_le_succ_iff.mp hij)
  const i hi := by
    induction i using Fin.cases with
    | zero => exact h0.symm
    | succ i => exact hg.const i (Fin.succ_le_succ_iff.mp hi)
  inner := .inl h0

/-- If the flow is not zero on the column of the indices of `𝔤𝔩(M|L)`, then all these indices are odd, so `M = 0`. -/
theorem evenCount_eq_zero [Fintype I] {g : Fin n → ℕ} (hg : IsFlow p q g) (h0 : g q ≠ 0) : evenCount p = 0 :=
  evenCount_eq_zero_iff.mpr (hg.inner.resolve_left h0)

/-- For every flow `M = 0`, or the flow of the first column is zero. -/
theorem evenCount_eq_zero_or [Fintype I] {q : Fin (n + 1)} {g : Fin (n + 1) → ℕ} (hg : IsFlow p q g) :
    evenCount p = 0 ∨ g 0 = 0 :=
  or_iff_not_imp_right.mpr fun h => hg.evenCount_eq_zero (hg.const 0 (Fin.zero_le q) ▸ h)

end IsFlow

section Zero

variable {K : Type*} [Field K] [Algebra ℚ K] {I J J' : Type*} [Fintype I] [DecidableEq I] [Finite J'] {n : ℕ}
  {p : I → Parity} {q : Fin n} {Ψ ψ : K}

/-- **The line space for the flow zero** is the line space of the usual reduction, as a module of `W_{1+∞}`. -/
theorem isomorphicModules_flowLine_zero (ρ : GlRep K (rowParity (n := n) p) J) (σ : GlRep K p J')
    (φ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (hookCoset p q Ψ).carrier) :
    letI := hookLineAct ρ φ σ
    letI := flowLineAct q (fun _ => 0) ρ φ σ
    IsomorphicModules 1 (-Ψ) ψ ψ (hookLine q Ψ ρ σ) (flowLine q (fun _ => 0) Ψ ρ σ) := by
  let := hookLineAct ρ φ σ
  let := flowLineAct q (fun _ => 0) ρ φ σ
  exact (IsomorphicModules.of_isHom (isHom_flowLineZeroEquiv q ρ σ φ)).symm

end Zero

universe u

variable {K : Type u} [Field K] [Algebra ℚ K] {I J J' : Type*} [Fintype I] [DecidableEq I] [Finite J'] {n : ℕ}
  {p : I → Parity} {Ψ ψ : K} (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) {l m : YoungDiagram}

/-! ### One free boson -/

section Boson

/-- The dual of the trivial representation is of contravariant type `∅`. It is used for the zero Lie superalgebra. -/
private theorem isContravariant_dual_trivialRep (K : Type*) [Field K] [CharZero K] {I : Type*} [Fintype I]
    [DecidableEq I] (p : I → Parity) : (GlRep.trivialRep K p).dual.IsContravariant ⊥ :=
  (GlRep.isCovariant_trivialRep K p).dual

include hΨ

/-- The level of one free boson, the case `n = 1`, `M = L = 0`, belongs to the box `(0, 0, 1)`. -/
private theorem boxLevel_eq_hookLevel : boxLevel 1 (-Ψ) ![0, 0, 1] = hookLevel (blockParity 0 0) 1 Ψ :=
  (eq_boxLevel (linearIndependent_of_irrational hΨ)
    (sigma₃_mul_hookLevel (blockParity 0 0) 1 (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ))).symm

/-- The homomorphism from `W_{1+∞}` to the coset for one free boson. -/
private theorem exists_bosonHom : ∃ φ : VertexAlgHom K (W1Inf K 1 (-Ψ) (boxLevel 1 (-Ψ) ![0, 0, 1]))
    (hookCoset (blockParity 0 0) (0 : Fin 1) Ψ).carrier,
      ∀ i, (φ (W1Inf.lowSpin 1 (-Ψ) _ i)).1 = hookField (blockParity 0 0) (0 : Fin 1) Ψ i :=
  (exists_hookHom (blockParity 0 0) (0 : Fin 1) hΨ (linearIndependent_of_irrational hΨ)
    (boxLevel_eq_hookLevel hΨ)).imp fun _ h => h.1

/-- **One free boson with a flow.** Let `ρ` be a representation of `𝔤𝔩(1)` of the contravariant type `l`, a Young
diagram with at most one row. The line space of `ρ` with the flow `h` is the irreducible module for the box `(0, 0, 1)`
and for the legs that consist of the column of the length `h` and of the row `l`. -/
private theorem isTightModule_boson (h : ℕ) {ρ : GlRep K (rowParity (n := 1) (blockParity 0 0)) J}
    (hρ : ρ.IsContravariant l) {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) (boxLevel 1 (-Ψ) ![0, 0, 1]))
      (hookCoset (blockParity 0 0) (0 : Fin 1) Ψ).carrier}
    (hφ : ∀ i, (φ (W1Inf.lowSpin 1 (-Ψ) _ i)).1 = hookField (blockParity 0 0) (0 : Fin 1) Ψ i) :
    letI := flowLineAct (0 : Fin 1) ![h] ρ φ (GlRep.trivialRep K (blockParity 0 0)).dual
    IsTightModule 1 (-Ψ) (boxLevel 1 (-Ψ) ![0, 0, 1]) ![flowDiagram ![h], l, (⊥ : YoungDiagram).transpose] ![0, 0, 1]
      (flowLine (0 : Fin 1) ![h] Ψ ρ (GlRep.trivialRep K (blockParity 0 0)).dual) :=
  have : CharZero K := algebraRat.charZero K
  have : IsEmpty (Fin (0 + 0)) := inferInstanceAs (IsEmpty (Fin 0))
  isTightModule_flowLine_boson hΨ hφ hρ (isContravariant_dual_trivialRep K _)

end Boson

/-! ### Removing a column -/

section Columns

include hΨ

/-- **Removing the last column.** Let the indices of `𝔤𝔩(M|L)` belong to a column `q < n`, let `g_0 ≤ ⋯ ≤ g_n` be a flow
of `n + 1` columns, and let `ρ` be a representation of `𝔤𝔩(M+n+1|L)` of the contravariant type `l`. Then the line space
of `ρ`, `σ` with the flow `g` embeds into a tensor product `A ⊗ U'` of modules of `W_{1+∞}`. Here `A` is the irreducible
module for the box `(0, 0, 1)` and for the legs that consist of the column of the length `g_n` and of the first row of
`l`. The module `U'` is the line space of `ρ₂`, `σ` with the flow `g_0, …, g_{n-1}` of the first `n` columns, for a
representation `ρ₂` of `𝔤𝔩(M+n|L)` whose contravariant type is `l` without the first row. -/
theorem exists_embedsInTensor_last {q : Fin n} {g : Fin (n + 1) → ℕ} (hg : IsFlow p q.castSucc g) (σ : GlRep K p J')
    {ρ : GlRep K (rowParity (n := n + 1) p) J} (hρ : ρ.IsContravariant l)
    {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (hookCoset p q.castSucc Ψ).carrier}
    (hφ : ∀ i, (φ (W1Inf.lowSpin 1 (-Ψ) ψ i)).1 = hookField p q.castSucc Ψ i) :
    ∃ (A : Type u) (_ : AddCommGroup A) (_ : Module K A)
      (_ : VertexModule K (W1Inf K 1 (-Ψ) (boxLevel 1 (-Ψ) ![0, 0, 1])) A),
      IsTightModule 1 (-Ψ) (boxLevel 1 (-Ψ) ![0, 0, 1])
        ![flowDiagram ![g (Fin.last n)], outerPart l 1 0, (⊥ : YoungDiagram).transpose] ![0, 0, 1] A ∧
      ∃ (d : ℕ) (ρ₂ : GlRep K (rowParity (n := n) p) (Fin d))
        (φ₂ : VertexAlgHom K (W1Inf K 1 (-Ψ) (hookLevel p n Ψ)) (hookCoset p q Ψ).carrier),
        ρ₂.IsContravariant (innerPart l 1 0) ∧ (∀ i, (φ₂ (W1Inf.lowSpin 1 (-Ψ) _ i)).1 = hookField p q Ψ i) ∧
          letI := flowLineAct q.castSucc g ρ φ σ
          letI := flowLineAct q (g ∘ Fin.castSucc) ρ₂ φ₂ σ
          EmbedsInTensor 1 (-Ψ) ψ (boxLevel 1 (-Ψ) ![0, 0, 1]) (hookLevel p n Ψ) (flowLine q.castSucc g Ψ ρ σ) A
            (flowLine q (g ∘ Fin.castSucc) Ψ ρ₂ σ) := by
  have : CharZero K := algebraRat.charZero K
  have : IsEmpty (Fin (0 + 0)) := inferInstanceAs (IsEmpty (Fin 0))
  have := hρ.finite
  -- the representations and the homomorphisms for the two factors
  have hρ₁ := isContravariant_contraRep K (p := rowParity (n := 1) (blockParity 0 0)) (l := outerPart l 1 0)
    (inHook_rowParity.mpr fun h => (mem_outerPart.mp h).2 ⟨le_rfl, le_rfl⟩)
  have hρ₂ := isContravariant_contraRep K (p := rowParity (n := n) p) (l := innerPart l 1 0)
    (inHook_iff.mpr fun h => hρ.notMem (by
      rw [(count_rowParity p _).1, (count_rowParity p _).2] at h ⊢
      exact mem_innerPart.mp h))
  obtain ⟨φ₁, hφ₁⟩ := exists_bosonHom hΨ
  obtain ⟨φ₂, hφ₂, -⟩ := exists_hookHom p q hΨ (linearIndependent_of_irrational hΨ) rfl
  -- the level is the sum of the two levels
  have h0 := boxLevel_eq_hookLevel hΨ
  obtain rfl : ψ = boxLevel 1 (-Ψ) ![0, 0, 1] + hookLevel p n Ψ := by
    rw [h0, ← (ColumnSplit.last p (blockParity 0 0) q).hookLevel_add Ψ]
    exact level_eq_hookLevel hΨ hφ
  obtain ⟨r, G, hi, hG⟩ := exists_flowLineMap_last hΨ hg σ (GlRep.trivialRep K (blockParity 0 0)).dual hρ hρ₁ hρ₂
    h0 rfl hφ hφ₁ hφ₂
  let := flowLineAct q.castSucc g ρ φ σ
  let := flowLineAct (0 : Fin 1) ![g (Fin.last n)] (contraRep K (rowParity (n := 1) (blockParity 0 0))
    (outerPart l 1 0)) φ₁ (GlRep.trivialRep K (blockParity 0 0)).dual
  let := flowLineAct q (g ∘ Fin.castSucc) ((contraRep K (rowParity (n := n) p) (innerPart l 1 0)).shift r) φ₂ σ
  exact ⟨_, _, _, _, isTightModule_boson hΨ (g (Fin.last n)) hρ₁ hφ₁, _, _, φ₂, GlRep.isContravariant_shift.mpr hρ₂,
    hφ₂, .of_isHom hG hi⟩

/-- **Removing the first column.** Let the indices of `𝔤𝔩(M|L)` belong to a column `q + 1 ≥ 1`, let `g_0 ≤ ⋯ ≤ g_n` be a
flow of `n + 1` columns, and let `ρ` be a representation of `𝔤𝔩(M+n+1|L)` of the contravariant type `l`. Let `ρ₁` be a
representation of `𝔤𝔩(M+n|L)` whose contravariant type consists of the cells of `l` that belong to the first `M + n`
rows or to the first `L` columns. Then the line space of `ρ`, `σ` with the flow `g` embeds into a tensor product
`U' ⊗ P` of modules of `W_{1+∞}`. Here `U'` is the line space of `ρ₁`, `σ` with the flow `g_1, …, g_n` of the last `n`
columns. The module `P` is the irreducible module for the box `(0, 0, 1)` and for the legs that consist of the column of
the length `g_0` and of the remaining cells of `l`, a diagram with at most one row. -/
theorem exists_embedsInTensor_first {J₁ : Type*} {q : Fin n} {g : Fin (n + 1) → ℕ} (hg : IsFlow p q.succ g)
    (σ : GlRep K p J') {ρ : GlRep K (rowParity (n := n + 1) p) J} (hρ : ρ.IsContravariant l)
    {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (hookCoset p q.succ Ψ).carrier}
    (hφ : ∀ i, (φ (W1Inf.lowSpin 1 (-Ψ) ψ i)).1 = hookField p q.succ Ψ i)
    {ρ₁ : GlRep K (rowParity (n := n) p) J₁} (hρ₁ : ρ₁.IsContravariant (outerPart l (evenCount p + n) (oddCount p)))
    {ψ₁ : K} {φ₁ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ₁) (hookCoset p q Ψ).carrier}
    (hφ₁ : ∀ i, (φ₁ (W1Inf.lowSpin 1 (-Ψ) ψ₁ i)).1 = hookField p q Ψ i) :
    ∃ (P : Type u) (_ : AddCommGroup P) (_ : Module K P)
      (_ : VertexModule K (W1Inf K 1 (-Ψ) (boxLevel 1 (-Ψ) ![0, 0, 1])) P),
      IsTightModule 1 (-Ψ) (boxLevel 1 (-Ψ) ![0, 0, 1])
        ![flowDiagram ![g 0], innerPart l (evenCount p + n) (oddCount p), (⊥ : YoungDiagram).transpose] ![0, 0, 1] P ∧
        letI := flowLineAct q.succ g ρ φ σ
        letI := flowLineAct q (g ∘ Fin.succ) ρ₁ φ₁ σ
        EmbedsInTensor 1 (-Ψ) ψ ψ₁ (boxLevel 1 (-Ψ) ![0, 0, 1]) (flowLine q.succ g Ψ ρ σ)
          (flowLine q (g ∘ Fin.succ) Ψ ρ₁ σ) P := by
  have : CharZero K := algebraRat.charZero K
  have : IsEmpty (Fin (0 + 0)) := inferInstanceAs (IsEmpty (Fin 0))
  have := hρ.finite
  have := hρ₁.finite
  -- the representation and the homomorphism for the second factor
  have hρ₂ := isContravariant_contraRep K (p := rowParity (n := 1) (blockParity 0 0))
    (l := innerPart l (evenCount p + n) (oddCount p)) (inHook_rowParity.mpr fun h => hρ.notMem (by
      rw [(count_rowParity p _).1, (count_rowParity p _).2]
      have h' := mem_innerPart.mp h
      rwa [Nat.zero_add, Nat.zero_add, Nat.add_comm 1, Nat.add_assoc] at h'))
  obtain ⟨φ₂, hφ₂⟩ := exists_bosonHom hΨ
  -- the level is the sum of the two levels
  have h0 := boxLevel_eq_hookLevel hΨ
  have h1 := level_eq_hookLevel hΨ hφ₁
  obtain rfl : ψ = ψ₁ + boxLevel 1 (-Ψ) ![0, 0, 1] := by
    rw [h1, h0, ← (ColumnSplit.first p (blockParity 0 0) q).hookLevel_add Ψ]
    exact level_eq_hookLevel hΨ hφ
  obtain ⟨r, G, hi, hG⟩ := exists_flowLineMap_first hΨ hg σ (GlRep.trivialRep K (blockParity 0 0)).dual hρ hρ₁ hρ₂
    h1 h0 hφ hφ₁ hφ₂
  let := flowLineAct q.succ g ρ φ σ
  let := flowLineAct q (g ∘ Fin.succ) ρ₁ φ₁ σ
  let := flowLineAct (0 : Fin 1) ![g 0] ((contraRep K (rowParity (n := 1) (blockParity 0 0))
    (innerPart l (evenCount p + n) (oddCount p))).shift r) φ₂ (GlRep.trivialRep K (blockParity 0 0)).dual
  exact ⟨_, _, _, _, isTightModule_boson hΨ (g 0) (GlRep.isContravariant_shift.mpr hρ₂) hφ₂, .of_isHom hG hi⟩

/-- **One column and only odd indices.** Let `n = 1` and `M = 0`, let `h ≥ 0`, and let `ρ` be a representation of
`𝔤𝔩(1|L)` of the contravariant type `l`. Then the line space of `ρ` and `σ ⊗ (-h str)` with the flow `h` embeds into a
tensor product `A ⊗ U'` of modules of `W_{1+∞}`. Here `A` is the irreducible module for the box `(0, 0, 1)` and for the
legs that consist of the column of the length `h` and of the first row of `l`. The module `U'` is the line space of
`ρ₂`, `σ` for `N = M = 0`, for a representation `ρ₂` of `𝔤𝔩(0|L)` whose contravariant type is `l` without the first row.
-/
theorem exists_embedsInTensor_row (hp : ∀ a, p a = Parity.odd) (h : ℕ) (σ : GlRep K p J')
    {ρ : GlRep K (rowParity (n := 1) p) J} (hρ : ρ.IsContravariant l)
    {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (hookCoset p (0 : Fin 1) Ψ).carrier}
    (hφ : ∀ i, (φ (W1Inf.lowSpin 1 (-Ψ) ψ i)).1 = hookField p (0 : Fin 1) Ψ i) :
    ∃ (A : Type u) (_ : AddCommGroup A) (_ : Module K A)
      (_ : VertexModule K (W1Inf K 1 (-Ψ) (boxLevel 1 (-Ψ) ![0, 0, 1])) A),
      IsTightModule 1 (-Ψ) (boxLevel 1 (-Ψ) ![0, 0, 1])
        ![flowDiagram ![h], outerPart l 1 0, (⊥ : YoungDiagram).transpose] ![0, 0, 1] A ∧
      ∃ (d : ℕ) (ρ₂ : GlRep K p (Fin d))
        (φ₂ : VertexAlgHom K (W1Inf K 1 (-Ψ) (-(sdim K p) / (Ψ * (Ψ - 1)))) (cornerCoset p Ψ).carrier),
        ρ₂.IsContravariant (innerPart l 1 0) ∧ IsCosetHom φ₂ ∧
          letI := flowLineAct (0 : Fin 1) ![h] ρ φ (σ.addStr (-(h : ℤ)))
          letI := matterLineAct ρ₂ σ φ₂
          EmbedsInTensor 1 (-Ψ) ψ (boxLevel 1 (-Ψ) ![0, 0, 1]) (-(sdim K p) / (Ψ * (Ψ - 1)))
            (flowLine (0 : Fin 1) ![h] Ψ ρ (σ.addStr (-(h : ℤ)))) A (matterLine Ψ ρ₂ σ) := by
  have : CharZero K := algebraRat.charZero K
  have : IsEmpty (Fin (0 + 0)) := inferInstanceAs (IsEmpty (Fin 0))
  have := hρ.finite
  -- the representations and the homomorphisms for the two factors
  have hρ₁ := isContravariant_contraRep K (p := rowParity (n := 1) (blockParity 0 0)) (l := outerPart l 1 0)
    (inHook_rowParity.mpr fun h => (mem_outerPart.mp h).2 ⟨le_rfl, le_rfl⟩)
  have hρ₂ := isContravariant_contraRep K (p := p) (l := innerPart l 1 0) (inHook_iff.mpr fun h => hρ.notMem (by
    rw [(count_rowParity p _).1, (count_rowParity p _).2]
    exact mem_innerPart.mp h))
  obtain ⟨φ₁, hφ₁⟩ := exists_bosonHom hΨ
  obtain ⟨φ₂, hφ₂, -⟩ := exists_cosetHom_ker p hΨ (linearIndependent_of_irrational hΨ) rfl
  -- the level is the sum of the two levels
  have h1 := boxLevel_eq_hookLevel hΨ
  obtain rfl : ψ = boxLevel 1 (-Ψ) ![0, 0, 1] + -(sdim K p) / (Ψ * (Ψ - 1)) := by
    rw [level_eq_hookLevel hΨ hφ, h1, hookLevel, hookLevel, show sdim K (blockParity 0 0) = 0 from
      Finset.sum_of_isEmpty _]
    ring
  obtain ⟨G, hi, hG⟩ := exists_flowLineMap_row hΨ hp h σ (GlRep.trivialRep K (blockParity 0 0)).dual hρ hρ₁ hρ₂
    h1 rfl hφ hφ₁ hφ₂
  let := flowLineAct (0 : Fin 1) ![h] ρ φ (σ.addStr (-(h : ℤ)))
  let := flowLineAct (0 : Fin 1) ![h] (contraRep K (rowParity (n := 1) (blockParity 0 0)) (outerPart l 1 0)) φ₁
    (GlRep.trivialRep K (blockParity 0 0)).dual
  let := matterLineAct (contraRep K p (innerPart l 1 0)) σ φ₂
  exact ⟨_, _, _, _, isTightModule_boson hΨ h hρ₁ hφ₁, _, _, φ₂, hρ₂, hφ₂, .of_isHom hG hi⟩

end Columns

end W1Infinity.BRST.Hook
