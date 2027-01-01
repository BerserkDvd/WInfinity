module

public import W1Infinity.BRST.SpectralFlow.CornerFlowLines
public import W1Infinity.BRST.SpectralFlow.CornerShift

import Mathlib.Tactic.Ring
import W1Infinity.BRST.SpectralFlow.ConstantFlowLines
import W1Infinity.BRST.SpectralFlow.FlowLineTheorem
import W1Infinity.BRST.SpectralFlow.FlowLineTriality
import W1Infinity.Boxes.Legs.ShiftedLegs

/-!
# Flows that do not give modules of plane partitions

Let `Ψ` be irrational, `(N, L) ∉ l` and `(M, L) ∉ m`. The module `brstFlowLine hΨ L M N ν l m 0` of the algebra
`Y_{L,M,N}[Ψ]` with the three labels `ν`, `l`, `m` is defined by Drinfeld–Sokolov and BRST reduction, as the cohomology
in the ghost number zero (`CornerFlowLines`). The definition makes sense for every Young diagram `ν`. If `ν` is allowed
as the third label (`IsFlowLabel M N ν`), then the result is the module of the plane partitions with the asymptotic
Young diagrams `(ν, l, mᵗ)` that do not contain the box `(L, M, N)`. For `N > M > 0` the allowed diagrams are those with
at most `N - M - 1` columns. This file shows that this condition is necessary. **For `N > M > 0` and a diagram `ν` with
more columns the module is not a module of plane partitions, for any triple of asymptotic Young diagrams.** For `L > 0`
this is proved under an assumption on `m`.

**The theorem for `N > M > 0`.** The definition uses the first `N - M` columns of `ν`. Their lengths, from the last
column to the first one, are the numbers `g_0 ≤ g_1 ≤ ⋯` of the flow. Let `k = g_0` be the length of the column
`N - M - 1`. So `ν` is allowed if and only if `k = 0`. Let `k > 0`, `(N, L) ∉ l` and `(M, L) ∉ m`. For `L > 0` there is
one more assumption: the cells `(M + k - 1, s)` with `s < L` belong to `m`. It says that the representation
`μ ⊗ (k · str)` of `𝔤𝔩(M|L)` is of covariant type, where `μ` is the representation with the label `m`. The proof uses
the theorem of `ConstantFlowLines`, which needs this assumption. This file does not treat the case in which it is not
satisfied. The smallest example is `(L, M, N) = (1, 1, 2)` with one cell in `ν` and `l = m = ∅`. Then `k = 1`, and the
cell `(1, 0)` would have to belong to `m`. The isomorphism `Hook.flowLineCohomologyAddEquiv` with the cohomology for `ν`
without its first `k` rows and for `μ ⊗ (k · str)` does not need the assumption. But without it `μ ⊗ (k · str)` is not
of covariant type, and the theorem of `CornerFlowLines` does not apply.

* `not_isCornerPlanePartitionModule_brstFlowLine_of_lt`: under these assumptions the module with the labels `(ν, l, m)`
  is not a module of plane partitions of `Y_{L,M,N}[Ψ]`.
* `not_isCornerPlanePartitionModule_brstFlowLine_of_gt`: the same statement for `M > N > 0`. Here `k` is the length of
  the row `M - N - 1` of `ν`, and for `L > 0` the cells `(N + k - 1, s)` with `s < L` have to belong to `l`.
* `exists_isCornerPlanePartitionModule_brstFlowLine_iff`: so for `M, N ≠ 0` and `M ≠ N` the module is a module of plane
  partitions if and only if `ν` is allowed. For `L > 0` this holds under the same assumptions on `m` and `l`.
* `exists_brstFlowLine_zero_equiv_iff_isFlowLabel`: **the case `L = 0`**, where the additional assumption is empty. Let
  `U` be a module of plane partitions of `Y_{0,M,N}[Ψ]` with the asymptotic Young diagrams `(Λ₁, Λ₂, Λ₃)`. There are
  labels `ν`, `l`, `m` with `(N, 0) ∉ l` and `(M, 0) ∉ m`, but without a condition on `ν`, such that `U` is isomorphic
  to the module with these labels, if and only if `Λ₁` is allowed.
* `Hook.not_isPlanePartitionModule_flowLineCohomology`: the statement for the reduction with an arbitrary column `q` of
  the good grading, arbitrary sets of indices and arbitrary representations with the given labels. The numbers
  `g_0 ≤ g_1 ≤ ⋯` have to be equal for the columns `0, …, q`, and `k = g_q > 0`. The theorem shows that the last
  condition in the definition of a flow (`Hook.IsFlow`), that is `g_q = 0` for `M > 0`, cannot be omitted in the theorem
  on plane partitions.

The other cases are different. For `M = 0` and for `N = 0` every diagram `ν` without the cell `(M, N)` is allowed
(`isFlowLabel_iff_of_eq_zero`). For `N = M` the definition does not use `ν`, and the module is a module of plane
partitions for every `ν`, namely the one for `ν = ∅`.

*Proof.* Let `N > M > 0`. By `ConstantFlowLines` the module with the labels `(ν, l, m)` is isomorphic to the module with
the labels `(ν', l, m')`, shifted by the current `-kΨJ`. Here `ν'` is `ν` without its first `k` rows, and `m'` is the
label of `μ ⊗ (k · str)`. The diagram `ν'` is allowed. So the second module is a module of plane partitions, and its
asymptotic Young diagrams are `Λ' = (ν', l, m'ᵗ)`. Suppose that the first module is a module of plane partitions, too,
with the asymptotic Young diagrams `Λ`. So there are two actions on the same space, which differ by the shift. They have
the same highest weight vectors, and the lowest vectors of both actions generate the space. Therefore they are
proportional (`IsHighestWeight.unique_of_generated`). The shift by `-kΨJ` replaces `ψ(u)` by `ψ(u + kΨ) = ψ(u - kε₂)`,
where `(ε₁, ε₂, ε₃) = (1, -Ψ, Ψ - 1)`. So the functions of the legs satisfy `ψ_Λ(u) = ψ_Λ'(u - kε₂)`
(`IsCornerPlanePartitionModule.legsSeq_eq_shiftSeq`). By assumption the first row of `m` has at least `L` cells, and the
first row of `m'` has `k` cells more. Moreover `ν'` has at most `N - M` columns. By `legsSeq_ne_shiftSeq_snd` such a
triple `Λ` does not exist. The proof of this combinatorial statement is explained in
`W1Infinity.Boxes.Legs.ShiftedLegs`. For `M > N` the directions 2 and 3 are exchanged, and the shift is
`ψ(u) ↦ ψ(u - kε₃)`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open VertexAlgebraTools VertexSuperAlgebra GeneratingFunctions W1Infinity.W1Inf Hook

universe u

/-- Let `M > 0`, and let the cells `(M + k - 1, s)` with `s < L` belong to `m`. Then the first row of the label of
`μ ⊗ (k · str)` has at least `L + k` cells. For the first row of `m` has at least `L` cells, and it gets `k` additional
cells. -/
private theorem le_rowLen_addStrLabel {L M k : ℕ} (hM : M ≠ 0) {m : YoungDiagram} (hm : ∀ s < L, (M + k - 1, s) ∈ m) :
    L + k ≤ (addStrLabel M k m).rowLen 0 := by
  rw [rowLen_addStrLabel (Nat.pos_of_ne_zero hM)]
  refine Nat.add_le_add_right (not_lt.mp fun h => lt_irrefl (m.rowLen 0) ?_) k
  exact YoungDiagram.mem_iff_lt_rowLen.mp (m.up_left_mem (Nat.zero_le _) le_rfl (hm _ h))

/-! ### The reduction for arbitrary indices -/

namespace Hook

variable {K : Type*} [Field K] [Algebra ℚ K] {Ψ ψ : K} (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) {l m : YoungDiagram}
  {I J J' : Type*} [Fintype I] [DecidableEq I] {p : I → Parity} {n : ℕ} {q : Fin n} {g : Fin n → ℕ}
  {ρ : GlRep K (rowParity (n := n) p) J} {μ : GlRep K p J'}

include hΨ in
/-- **The last condition on the flows cannot be omitted.** Let `Ψ` be irrational. Let `M > 0` and `L` be the numbers of
the even and of the odd indices of `I`. Let `g` satisfy all conditions of `IsFlow p q g` except the last one: the
numbers `g 0 ≤ g 1 ≤ ⋯` are weakly increasing and equal for the columns `0, …, q`, but `k = g q > 0`. Let `ρ` be of the
contravariant type `l`, and let `μ` be of the covariant type `m`. For `L > 0` let the cells `(M + k - 1, s)` with
`s < L` belong to `m`. The algebra `W_{1+∞}` with the parameters `(1, -Ψ, Ψ - 1)` acts on the line cohomology in the
ghost number zero, for the flow `g` and the representations `ρ` and `μ`, through a homomorphism `φ` to the corner
algebra that is fixed by its values on `J`, `T`, `V`. **This module is not a module of plane partitions**, for any legs
`Λ` and any excluded box `B`. -/
theorem not_isPlanePartitionModule_flowLineCohomology (hg : Monotone g) (hq : ∀ i ≤ q, g i = g q) (h0 : g q ≠ 0)
    (hM : evenCount p ≠ 0) (hρ : ρ.IsContravariant l) (hμ : μ.IsCovariant m)
    (hm : ∀ s < oddCount p, (evenCount p + g q - 1, s) ∈ m)
    {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (hookBRSTH0 p q Ψ)}
    (hφ : ∀ i, φ (W1Inf.lowSpin 1 (-Ψ) ψ i) =
      hookBRSTField p q (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) i)
    (Λ : Fin 3 → YoungDiagram) (B : Box) :
    letI := flowLineCohomologyAct g ρ μ φ 0
    ¬IsPlanePartitionModule 1 (-Ψ) ψ Λ B (flowLineCohomology q g Ψ ρ μ 0) := by
  have _ : CharZero K := algebraRat.charZero K
  have hε := linearIndependent_of_irrational hΨ
  -- subtract the constant `k = g q` from the flow
  obtain ⟨k, hk⟩ : ∃ k, g q = k := ⟨_, rfl⟩
  rw [hk] at h0 hm
  obtain ⟨g, rfl⟩ : ∃ g' : Fin n → ℕ, g = fun i => g' i + k := ⟨fun i => g i - k, funext fun i => by
    refine (Nat.sub_add_cancel (hk ▸ ?_)).symm
    exact (le_total i q).elim (fun h => (hq i h).ge) fun h => hg h⟩
  have hg' : IsFlow p q g := ⟨fun i j h => Nat.le_of_add_le_add_right (hg h), fun i h => Nat.add_right_cancel (hq i h),
    .inl (Nat.add_eq_right.mp hk)⟩
  have h1 := isPlanePartitionModule_flowLineCohomology hΨ hg' hρ (hμ.addStr (.inr hm)) hφ
  intro hU
  -- the module is the shift of a module of plane partitions
  let _ := flowLineCohomologyAct (fun i => g i + k) ρ μ φ 0
  let _ := flowLineCohomologyAct g ρ (μ.addStr k) φ 0
  have h2 := h1.legsSeq_eq_shiftSeq hε (c := -(k * Ψ)) (Λ' := Λ) (B' := B) (by
    have h3 := isHom_flowLineCohomologyAddEquiv_corner q g ρ hΨ (hφ 0) μ k 0
    let _ := shiftModule 1 (-Ψ) ψ (flowLineCohomology q g Ψ ρ (μ.addStr k) 0) (-(k * Ψ))
    exact hU.of_linearEquiv h3)
  rw [← mul_neg] at h2
  refine legsSeq_ne_shiftSeq_snd hε h1.level h0 hM (Nat.le_add_right _ _) (fun h3 => ?_)
    (notMem_legs_transpose_iff.mp h1.notMem).2.1 (le_rowLen_addStrLabel hM hm) Λ h2
  have h4 := YoungDiagram.mem_iff_lt_colLen.mp h3
  rw [colLen_flowDiagram_of_le g (Nat.add_sub_cancel_left _ _).ge] at h4
  exact Nat.not_lt_zero _ h4

end Hook

/-! ### The modules of `Y_{L,M,N}[Ψ]` -/

section Corner

variable {K : Type u} [Field K] [Algebra ℚ K] {Ψ : K} {hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ} {L M N : ℕ}

/-- **The functions of a module of `Y_{L,M,N}[Ψ]` and of the shifted module.** Let `U` be a module of plane partitions
with the legs `Λ`, and let the module `U`, shifted by the current `cJ`, be a module of plane partitions with the legs
`Λ'`. Then `ψ_Λ'(u) = ψ_Λ(u - c)` for the functions of the legs at the level of `Y_{L,M,N}[Ψ]`. In the statement
`letI := brstShift …` replaces the action of `Y_{L,M,N}[Ψ]` on `U` by the shifted action. -/
theorem IsCornerPlanePartitionModule.legsSeq_eq_shiftSeq {Λ Λ' : Fin 3 → YoungDiagram} {c : K} {U : Type*}
    [AddCommGroup U] [Module K U] [VertexModule K (brstCorner L M N Ψ).carrier U]
    (hU : IsCornerPlanePartitionModule hΨ L M N Λ U)
    (hU' : letI := brstShift hΨ L M N c U; IsCornerPlanePartitionModule hΨ L M N Λ' U) :
    legsSeq 1 (-Ψ) (brstLevel L M N Ψ) Λ' = GeneratingFunctions.shiftSeq c (legsSeq 1 (-Ψ) (brstLevel L M N Ψ) Λ) := by
  let _ := VertexModule.comap (M := U) (brstHom hΨ L M N)
  refine IsPlanePartitionModule.legsSeq_eq_shiftSeq (linearIndependent_of_irrational hΨ) hU (B' := ![L, M, N]) ?_
  rw [IsCornerPlanePartitionModule, comap_brstShift] at hU'
  exact hU'

variable (hΨ) {ν l m : YoungDiagram}

/-- **Flows that do not give modules of plane partitions, for `N > M`.** Let `Ψ` be irrational, `N > M > 0`,
`(N, L) ∉ l` and `(M, L) ∉ m`. Let `k` be the length of the column `N - M - 1` of `ν`, and let `k > 0`. So `ν` has more
columns than an allowed diagram. For `L > 0` let the cells `(M + k - 1, s)` with `s < L` belong to `m`; for `L = 0` this
condition is empty. **Then the module with the labels `(ν, l, m)` is not a module of plane partitions of
`Y_{L,M,N}[Ψ]`**, for any triple `Λ` of asymptotic Young diagrams. In particular it is not the module of the plane
partitions with the asymptotic Young diagrams `(ν, l, mᵗ)`. -/
theorem not_isCornerPlanePartitionModule_brstFlowLine_of_lt (h : M < N) (hM : M ≠ 0) (hl : (N, L) ∉ l)
    (hm : (M, L) ∉ m) {k : ℕ} (hk : ν.colLen (N - M - 1) = k) (h0 : k ≠ 0) (hk' : ∀ s < L, (M + k - 1, s) ∈ m)
    (Λ : Fin 3 → YoungDiagram) :
    ¬IsCornerPlanePartitionModule hΨ L M N Λ (brstFlowLine hΨ L M N ν l m 0).carrier := fun hU => by
  -- the diagram `ν'` has at most `N - M - 1` columns
  have hν := notMem_innerPart hk
  -- the module is a shift of the module of plane partitions with the legs `(ν', l, m'ᵗ)`
  obtain ⟨e, he⟩ := exists_brstFlowLine_equiv_shift_of_lt hΨ h hl hm hk (.inr hk') 0
  have h1 := isCornerPlanePartitionModule_brstFlowLine hΨ (.inl ⟨h, .inl hν⟩) hl (notMem_addStrLabel (k := k) hm)
  have h2 := h1.legsSeq_eq_shiftSeq (c := -(k * Ψ)) (Λ' := Λ) (by
    let _ := brstShift hΨ L M N (-(k * Ψ)) (brstFlowLine hΨ L M N (innerPart ν k 0) l (addStrLabel M k m) 0).carrier
    exact hU.of_linearEquiv he)
  rw [← mul_neg] at h2
  exact legsSeq_ne_shiftSeq_snd (linearIndependent_of_irrational hΨ)
    (brstLevel_spec (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) L M N) h0 hM h.le
    (fun h3 => hν ((innerPart ν k 0).up_left_mem le_rfl (Nat.sub_le _ _) h3)) hl (le_rowLen_addStrLabel hM hk') Λ h2

/-- **Flows that do not give modules of plane partitions, for `N < M`.** Let `Ψ` be irrational, `M > N > 0`,
`(N, L) ∉ l` and `(M, L) ∉ m`. Let `k` be the length of the row `M - N - 1` of `ν`, and let `k > 0`. So `ν` has more
rows than an allowed diagram. For `L > 0` let the cells `(N + k - 1, s)` with `s < L` belong to `l`; for `L = 0` this
condition is empty. **Then the module with the labels `(ν, l, m)` is not a module of plane partitions of
`Y_{L,M,N}[Ψ]`**, for any triple `Λ` of asymptotic Young diagrams. -/
theorem not_isCornerPlanePartitionModule_brstFlowLine_of_gt (h : N < M) (hN : N ≠ 0) (hl : (N, L) ∉ l)
    (hm : (M, L) ∉ m) {k : ℕ} (hk : ν.rowLen (M - N - 1) = k) (h0 : k ≠ 0) (hk' : ∀ s < L, (N + k - 1, s) ∈ l)
    (Λ : Fin 3 → YoungDiagram) :
    ¬IsCornerPlanePartitionModule hΨ L M N Λ (brstFlowLine hΨ L M N ν l m 0).carrier := fun hU => by
  -- the diagram `ν'` has at most `M - N - 1` rows
  have hν := notMem_innerPart_row hk
  -- the module is a shift of the module of plane partitions with the legs `(ν', l', mᵗ)`
  obtain ⟨e, he⟩ := exists_brstFlowLine_equiv_shift_of_gt hΨ h hl hm hk (.inr hk') 0
  have h1 := isCornerPlanePartitionModule_brstFlowLine hΨ (.inr (.inl ⟨h, .inl hν⟩)) (notMem_addStrLabel (k := k) hl) hm
  have h2 := h1.legsSeq_eq_shiftSeq (c := -(k * (1 - Ψ))) (Λ' := Λ) (by
    let _ := brstShift hΨ L M N (-(k * (1 - Ψ)))
      (brstFlowLine hΨ L M N (innerPart ν 0 k) (addStrLabel N k l) m 0).carrier
    exact hU.of_linearEquiv he)
  rw [show -(k * (1 - Ψ)) = k * eps₃ 1 (-Ψ) by unfold eps₃; ring] at h2
  exact legsSeq_ne_shiftSeq_thd (linearIndependent_of_irrational hΨ)
    (brstLevel_spec (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) L M N) h0 hN h.le
    (fun h3 => hν ((innerPart ν 0 k).up_left_mem (Nat.sub_le _ _) le_rfl h3)) (le_rowLen_addStrLabel hN hk') hm Λ h2

/-- **Which diagrams `ν` give modules of plane partitions?** Let `Ψ` be irrational, let `M` and `N` be different from
zero and from each other, and let `(N, L) ∉ l` and `(M, L) ∉ m`. Let `k` be the length of the column `N - M - 1` of `ν`
if `N > M`, and the length of the row `M - N - 1` of `ν` if `N < M`. Suppose that `k = 0`, or that the cells
`(M + k - 1, s)` with `s < L` belong to `m` if `N > M`, and the cells `(N + k - 1, s)` with `s < L` belong to `l` if
`N < M`. For `L = 0` this is no condition. Then the module with the labels `(ν, l, m)` is a module of plane partitions
of `Y_{L,M,N}[Ψ]`, for some asymptotic Young diagrams, if and only if `ν` is allowed as the third label. In this case
the asymptotic Young diagrams are `(ν, l, mᵗ)` (`isCornerPlanePartitionModule_brstFlowLine`). -/
theorem exists_isCornerPlanePartitionModule_brstFlowLine_iff (hM : M ≠ 0) (hN : N ≠ 0) (hMN : M ≠ N) (hl : (N, L) ∉ l)
    (hm : (M, L) ∉ m)
    (h₁ : M < N → ν.colLen (N - M - 1) = 0 ∨ ∀ s < L, (M + ν.colLen (N - M - 1) - 1, s) ∈ m)
    (h₂ : N < M → ν.rowLen (M - N - 1) = 0 ∨ ∀ s < L, (N + ν.rowLen (M - N - 1) - 1, s) ∈ l) :
    (∃ Λ, IsCornerPlanePartitionModule hΨ L M N Λ (brstFlowLine hΨ L M N ν l m 0).carrier) ↔ IsFlowLabel M N ν := by
  refine ⟨fun ⟨Λ, hU⟩ => ?_, fun hν => ⟨_, isCornerPlanePartitionModule_brstFlowLine hΨ hν hl hm⟩⟩
  rcases lt_or_gt_of_ne hMN with h | h
  · refine .inl ⟨h, .inl fun h3 => ?_⟩
    have h0 := (YoungDiagram.mem_iff_lt_colLen.mp h3).ne'
    exact not_isCornerPlanePartitionModule_brstFlowLine_of_lt hΨ h hM hl hm rfl h0 ((h₁ h).resolve_left h0) Λ hU
  · refine .inr (.inl ⟨h, .inl fun h3 => ?_⟩)
    have h0 := (YoungDiagram.mem_iff_lt_rowLen.mp h3).ne'
    exact not_isCornerPlanePartitionModule_brstFlowLine_of_gt hΨ h hN hl hm rfl h0 ((h₂ h).resolve_left h0) Λ hU

end Corner

/-- **The modules of plane partitions that are given by flows, for `L = 0`.** Let `Ψ` be irrational, and let `U` be a
module of plane partitions of `Y_{0,M,N}[Ψ]` with the asymptotic Young diagrams `Λ = (Λ₁, Λ₂, Λ₃)`. There are Young
diagrams `ν`, `l`, `m` with `(N, 0) ∉ l` and `(M, 0) ∉ m` such that `U` is isomorphic to the module with the labels
`(ν, l, m)` if and only if `Λ₁` is allowed as the third label. Here `ν` need not be allowed. So the diagrams
`ν` that are not allowed do not give additional modules of plane partitions. In
`exists_brstFlowLine_equiv_iff_isFlowLabel`, which holds for all `L`, only the allowed diagrams `ν` are considered. -/
theorem exists_brstFlowLine_zero_equiv_iff_isFlowLabel {K : Type u} [Field K] [Algebra ℚ K] {Ψ : K}
    {hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ} {M N : ℕ} {Λ : Fin 3 → YoungDiagram} {U : Type*} [AddCommGroup U] [Module K U]
    [VertexModule K (brstCorner 0 M N Ψ).carrier U] (hU : IsCornerPlanePartitionModule hΨ 0 M N Λ U) :
    (∃ ν l m : YoungDiagram, (N, 0) ∉ l ∧ (M, 0) ∉ m ∧
      ∃ e : U ≃ₗ[K] (brstFlowLine hΨ 0 M N ν l m 0).carrier,
        VertexModule.IsHom K (brstCorner 0 M N Ψ).carrier e.toLinearMap) ↔ IsFlowLabel M N (Λ 0) := by
  refine ⟨fun ⟨ν, l, m, hl, hm, e, he⟩ => ?_, fun hΛ => ?_⟩
  · have hW := hU.of_linearEquiv he
    by_cases h0 : M = 0 ∨ N = 0
    · exact (isFlowLabel_iff_of_eq_zero h0).mpr hU.notMem_diagrams.1
    obtain ⟨hM, hN⟩ := not_or.mp h0
    by_cases hMN : M = N
    · rw [brstFlowLine_of_eq hΨ 0 ν l m 0 hMN, ← brstFlowLine_of_eq hΨ 0 ⊥ l m 0 hMN] at hW
      rw [hW.legs_unique (isCornerPlanePartitionModule_brstFlowLine hΨ (isFlowLabel_bot M N) hl hm)]
      exact isFlowLabel_bot M N
    · have hν := (exists_isCornerPlanePartitionModule_brstFlowLine_iff hΨ hM hN hMN hl hm
        (fun _ => .inr fun s hs => (Nat.not_lt_zero s hs).elim)
        fun _ => .inr fun s hs => (Nat.not_lt_zero s hs).elim).mp ⟨Λ, hW⟩
      rw [hW.legs_unique (isCornerPlanePartitionModule_brstFlowLine hΨ hν hl hm)]
      exact hν
  · obtain ⟨ν, l, m, -, h⟩ := (exists_brstFlowLine_equiv_iff_isFlowLabel hU).mpr hΛ
    exact ⟨ν, l, m, h⟩

end W1Infinity.BRST
