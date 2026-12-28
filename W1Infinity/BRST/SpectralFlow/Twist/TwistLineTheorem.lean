module

public import W1Infinity.BRST.SpectralFlow.Twist.TwistNontight
public import W1Infinity.BRST.SpectralFlow.Twist.TwistTriality

import W1Infinity.BRST.LineOperators.LineFamily
import W1Infinity.BRST.LineOperators.LineRepresentations
import W1Infinity.BRST.LineOperators.LineTheorem

/-!
# The modules of plane partitions with the third label of `N - M` columns

Let `Ψ` be irrational and `M < N`, `n = N - M`. For a Young diagram `ν` with at most `n` columns, `l` with
`(N, L) ∉ l` and `m` with `(M, L) ∉ m`, the module `twistFlowLine hΨ L M N ν l m 0` of `Y_{L,M,N}[Ψ]` is the BRST
cohomology of `T(A^ν_l) ⊗ V^{1-Ψ}_m ⊗ ghosts` relative to `𝔤𝔩(M|L)`, where `T` inverts the modes `Ê_{u,r₀}(-k)`,
`u` even, `1 ≤ k ≤ α`, `α` the length of the column `n - 1` of `ν`. If `ν` has fewer than `n` columns, then `α = 0`,
nothing is inverted, and it is the module `brstFlowLine` (`twistFlowLine_eq_brstFlowLine`).

* `isPlanePartitionModule_twistFlowLineCohomology_of_twistLine`: **if the line space with the twist of `μ*` is a module
  of plane partitions, then so is the cohomology in the ghost number zero.**
* `isPlanePartitionModule_twistFlowLineCohomology_of_nonzero`,
  `isPlanePartitionModule_twistFlowLineCohomology_of_lowest`, `isPlanePartitionModule_twistFlowLineCohomology_diag`:
  the theorems of `TwistNontight` and `TwistDiagonal` for this cohomology (`twistFlowLineCohomologyEquiv`).
* `CornerTwistStepsNonzero`, `CornerTwistStepsLowest`: the hypotheses on the line spaces (not zero, resp. the line
  weight `w_Λ + c₀'` not zero, at every step of the induction) for the labels of `Y_{L,M,N}[Ψ]`.
* `isCornerPlanePartitionModule_twistFlowLine_of_cohomology`: **from the cohomology to the corner algebra**: if the
  cohomology with the twist is a module of plane partitions for every homomorphism from `W_{1+∞}` to the reduction that
  maps `J`, `T`, `V` to the explicit fields, then so is the module with the twist of `Y_{L,M,N}[Ψ]`.
* `isCornerPlanePartitionModule_twistFlowLine_diag`: **the main theorem for the diagonal labels** `m = l` without its
  first `n` rows (`IsTwistDiagonal`): the module is the module of the plane partitions of `Y_{L,M,N}[Ψ]` with the legs
  `(ν, l, mᵗ)` that do not contain the box `(L, M, N)`, for tight boxes and for boxes that are not tight.
* `isCornerPlanePartitionModule_twistFlowLine_of_nonzero`: **the main theorem for tight boxes**, if the line spaces
  with the twist are not zero at every step of the induction.
* `isCornerPlanePartitionModule_twistFlowLine_of_lowest`: **the main theorem for all boxes with the condition
  `m_α ≤ l_{n-1}`**, tight or not, if the line weight `w_Λ + c₀'` of the line spaces with the twist is not zero at every
  step of the induction.

The hypotheses on the line spaces hold for all labels (`cornerTwistStepsNonzero`, `cornerTwistStepsLowest` in
`TwistHypotheses`), which gives the theorems without them (`isCornerPlanePartitionModule_twistFlowLine_of_tight`,
`isCornerPlanePartitionModule_twistFlowLine_of_rowLen`).

*Proof.* The homomorphism from `W_{1+∞}` to the BRST reduction is the composition of a homomorphism to the coset with
the isomorphism of the coset and the reduction (`exists_hookHom_comp`). The BRST step (`twistFlowLineCohomologyEquiv`,
`isHom_twistFlowLineCohomologyEquiv`) identifies the cohomology in the ghost number zero with the line space with the
twist of `μ*` as a module of `W_{1+∞}`, for irreducible `μ`, whose Casimir operator is an integer; `μ*` has the
contravariant type `m` if `μ` has the covariant type `m`. Then the theorems for the line space apply. For the corner
algebra the module `twistFlowLine` is this cohomology for the flow `columnFlow (N - M) ν` of the first column, pulled
back along the isomorphism `hookBRSTEquivOfLt` (`isCornerPlanePartitionModule_of_comap`); the Young diagram of this flow
is `ν` (`flowDiagram_columnFlow`), and the box `(L, M, M + n)` is `(L, M, N)`. No case distinction is needed for the
diagrams `ν` with fewer than `n` columns or for `M = 0`, where the list of the twist data is empty
(`twistData_eq_nil`, `twistFlowModule_of_odd`): the theorems for the line space hold for every monotone flow.
-/

@[expose] public section

noncomputable section

universe u v

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE W1Inf Hook

/-! ### The cohomology -/

namespace Hook

section Line

variable {K : Type u} [Field K] [Algebra ℚ K] {I J J' : Type} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  {Ψ : K} (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) (hn : 0 < n) {g : Fin n → ℕ} (hg : Monotone g)
  {ρ : GlRep K (rowParity (n := n) p) J} [Finite J] {μ : GlRep K p J'} [Fintype J']
include hΨ hg

/-- **The cohomology and the line space with the twist.** Let `Ψ` be irrational, `ρ` a representation of `𝔤𝔩(M+n|L)` and
`μ` an irreducible representation of `𝔤𝔩(M|L)`, both with finite bases. If, for every homomorphism from `W_{1+∞}` to the
coset that maps `J`, `T`, `V` to the explicit fields, the line space with the twist of `μ*` is a module of plane
partitions for the legs `Λ` and the box `N`, then so is the cohomology with the twist in the ghost number zero. -/
theorem isPlanePartitionModule_twistFlowLineCohomology_of_twistLine (hμ : μ.IsIrreducible) {ψ : K}
    {Λ : Fin 3 → YoungDiagram} {N : Box}
    (h : ∀ φ₀ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (hookCoset p ⟨0, hn⟩ Ψ).carrier,
      (∀ i, (φ₀ (W1Inf.lowSpin 1 (-Ψ) ψ i)).1 = hookField p ⟨0, hn⟩ Ψ i) →
        letI := twistLineAct ⟨0, hn⟩ rfl Ψ g ρ φ₀ μ.dual
        IsPlanePartitionModule 1 (-Ψ) ψ Λ N (twistLine ⟨0, hn⟩ rfl Ψ g ρ μ.dual))
    {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (hookBRSTH0 p ⟨0, hn⟩ Ψ)}
    (hφ : ∀ i, φ (W1Inf.lowSpin 1 (-Ψ) ψ i) =
      hookBRSTField p ⟨0, hn⟩ (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) i) :
    letI := twistFlowLineCohomologyAct ⟨0, hn⟩ rfl Ψ g ρ μ φ 0
    IsPlanePartitionModule 1 (-Ψ) ψ Λ N (twistFlowLineCohomology ⟨0, hn⟩ rfl Ψ g ρ μ 0) := by
  -- `φ` factors through the coset, and the Casimir operator of `μ` is an integer
  obtain ⟨φ₀, hφ₀, rfl⟩ := exists_hookHom_comp hΨ hφ
  obtain ⟨c, hc⟩ := hμ.exists_casimir
  let := twistLineAct ⟨0, hn⟩ rfl Ψ g ρ φ₀ μ.dual
  let := twistFlowLineCohomologyAct ⟨0, hn⟩ rfl Ψ g ρ μ ((hookCosetHom p ⟨0, hn⟩ Ψ Set.univ).comp φ₀) 0
  -- the BRST step is an isomorphism of modules of `W_{1+∞}`
  exact (h φ₀ hφ₀).congr (.of_isHom (isHom_twistFlowLineCohomologyEquiv rfl hΨ ρ
    ⟨hg, fun _ hi => congrArg g (Fin.ext (Nat.le_zero.mp hi))⟩ hc φ₀))

end Line

variable {K : Type u} [Field K] [Algebra ℚ K] {I J J' : Type} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  {Ψ : K} (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) (hn : 0 < n) {g : Fin n → ℕ} (hg : Monotone g) {l m : YoungDiagram}
  {ρ : GlRep K (rowParity (n := n) p) J} (hρ : ρ.IsContravariant l) {μ : GlRep K p J'}
include hΨ hg hρ

/-- **The cohomology with the twist for tight boxes is a module of plane partitions**, for `ρ` of contravariant type `l`
and `μ` of covariant type `m`, if the line spaces with the twist are not zero at every step of the induction. -/
theorem isPlanePartitionModule_twistFlowLineCohomology_of_nonzero (hμ : μ.IsCovariant m)
    (ht : IsTight ![flowDiagram g, l, m.transpose] (hookBox p n)) (hU : TwistStepsNonzero p Ψ m n g l) {ψ : K}
    {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (hookBRSTH0 p ⟨0, hn⟩ Ψ)}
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
    isPlanePartitionModule_twistLine_of_nonzero hΨ hn hg hρ hμ.dual ht hU hφ₀) hφ

/-- **The cohomology with the twist is a module of plane partitions**, for tight boxes and for boxes that are not tight,
under the condition `m_α ≤ l_{n-1}`, if the line weight `w_Λ + c₀'` of the line spaces with the twist is not zero at
every step of the induction. Here `ρ` is of contravariant type `l` and `μ` of covariant type `m`. -/
theorem isPlanePartitionModule_twistFlowLineCohomology_of_lowest (hμ : μ.IsCovariant m)
    (hNM : m.rowLen (g ⟨0, hn⟩) ≤ l.rowLen (n - 1)) (hL : TwistStepsLowest p Ψ m n g l) {ψ : K}
    {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (hookBRSTH0 p ⟨0, hn⟩ Ψ)}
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
    isPlanePartitionModule_twistLine_of_lowest hΨ hn hg hρ hμ.dual hNM hL hφ₀) hφ

/-- **The cohomology with the twist for the diagonal labels is a module of plane partitions**, for `ρ` of contravariant
type `l` and `μ` of covariant type `innerPart l n 0`, without further hypotheses. -/
theorem isPlanePartitionModule_twistFlowLineCohomology_diag (hμ : μ.IsCovariant (innerPart l n 0)) {ψ : K}
    {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (hookBRSTH0 p ⟨0, hn⟩ Ψ)}
    (hφ : ∀ i, φ (W1Inf.lowSpin 1 (-Ψ) ψ i) =
      hookBRSTField p ⟨0, hn⟩ (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) i) :
    letI := twistFlowLineCohomologyAct ⟨0, hn⟩ rfl Ψ g ρ μ φ 0
    IsPlanePartitionModule 1 (-Ψ) ψ ![flowDiagram g, l, (innerPart l n 0).transpose] (hookBox p n)
      (twistFlowLineCohomology ⟨0, hn⟩ rfl Ψ g ρ μ 0) := by
  have : CharZero K := algebraRat.charZero K
  have := hρ.finite
  have := hμ.finite
  have := Fintype.ofFinite J'
  exact isPlanePartitionModule_twistFlowLineCohomology_of_twistLine hΨ hn hg hμ.1 (fun φ₀ hφ₀ =>
    isPlanePartitionModule_twistLine_diag hΨ hn hg hρ hμ.dual hφ₀) hφ

end Hook

/-! ### The corner algebra -/

section Corner

variable {K : Type u} [Field K] [Algebra ℚ K] {Ψ : K} (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ)

/-- **The line spaces are not zero at every step of the induction**, for the labels `(ν, l, m)` of `Y_{L,M,N}[Ψ]`:
`TwistStepsNonzero` for the flow of `ν` with `N - M` columns and the parities of `𝔤𝔩(M|L)`. -/
def CornerTwistStepsNonzero (Ψ : K) (L M N : ℕ) (ν l m : YoungDiagram) : Prop :=
  TwistStepsNonzero (blockParity M L) Ψ m (N - M) (columnFlow (N - M) ν) l

/-- **The line weight `w_Λ + c₀'` is not zero at every step of the induction**, for the labels `(ν, l, m)` of
`Y_{L,M,N}[Ψ]`: `TwistStepsLowest` for the flow of `ν` with `N - M` columns and the parities of `𝔤𝔩(M|L)`. -/
def CornerTwistStepsLowest (Ψ : K) (L M N : ℕ) (ν l m : YoungDiagram) : Prop :=
  TwistStepsLowest (blockParity M L) Ψ m (N - M) (columnFlow (N - M) ν) l

variable {L M N : ℕ} {ν l m : YoungDiagram}

include hΨ

/-- **The corner form of the theorems for the cohomology.** Let `Ψ` be irrational, `M < N`, and let `ν` have at most
`N - M` columns. If the cohomology with the twist for the flow of `ν`, the first column and the representations of the
types `l` and `m` is a module of plane partitions for the legs `(ν, l, mᵗ)` and the box `(L, M, N)`, for every
homomorphism from `W_{1+∞}` to the BRST reduction that maps `J`, `T`, `V` to the explicit fields, then so is the module
with the twist of `Y_{L,M,N}[Ψ]`. -/
theorem isCornerPlanePartitionModule_twistFlowLine_of_cohomology (h : M < N) (hν : (0, N - M) ∉ ν)
    (H : ∀ φ : VertexAlgHom K (W1Inf K 1 (-Ψ) (brstLevel L M N Ψ))
        (hookBRSTH0 (blockParity M L) (firstColumn (Nat.sub_pos_of_lt h)) Ψ),
      (∀ i, φ (W1Inf.lowSpin 1 (-Ψ) _ i) = hookBRSTField (blockParity M L) (firstColumn (Nat.sub_pos_of_lt h))
        (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) i) →
      letI := twistFlowLineCohomologyAct (firstColumn (Nat.sub_pos_of_lt h)) rfl Ψ (columnFlow (N - M) ν)
        (contraRep K (rowParity (blockParity M L)) l) (coRep K (blockParity M L) m) φ 0
      IsPlanePartitionModule 1 (-Ψ) (brstLevel L M N Ψ) ![flowDiagram (columnFlow (N - M) ν), l, m.transpose]
        (hookBox (blockParity M L) (N - M))
        (twistFlowLineCohomology (firstColumn (Nat.sub_pos_of_lt h)) rfl Ψ (columnFlow (N - M) ν)
          (contraRep K (rowParity (blockParity M L)) l) (coRep K (blockParity M L) m) 0)) :
    IsCornerPlanePartitionModule hΨ L M N ![ν, l, m.transpose] (twistFlowLine hΨ L M N ν l m 0).carrier := by
  -- the module is the cohomology, pulled back along the isomorphism of the corner algebras
  refine isCornerPlanePartitionModule_of_comap hΨ (twistFlowLine_of_lt hΨ L ν l m 0 h)
    (hookBRSTEquivOfLt_field hΨ L h _) (N' := hookBox (blockParity M L) (N - M)) ?_ fun φ hφ => ?_
  · rw [hookBox_blockParity, Nat.add_sub_cancel' h.le]
  · have h1 := H φ hφ
    rwa [flowDiagram_columnFlow hν] at h1

/-- **The main theorem for the diagonal labels.** Let `Ψ` be irrational, `M < N`, let `ν` have at most `N - M` columns,
`(N, L) ∉ l`, and let `m` be `l` without its first `N - M` rows. Then the module with the twist is the module of plane
partitions of `Y_{L,M,N}[Ψ]` with the legs `(ν, l, mᵗ)` that do not contain the box `(L, M, N)`, for tight boxes and for
boxes that are not tight. The diagonal labels satisfy `m_α ≤ l_{n-1}` (`rowLen_le_of_diag`), so this is also a case of
`isCornerPlanePartitionModule_twistFlowLine_of_rowLen`; the proof here does not use the injectivity of the map that
removes the last column. -/
theorem isCornerPlanePartitionModule_twistFlowLine_diag (h : M < N) (hν : (0, N - M) ∉ ν) (hl : (N, L) ∉ l)
    (hd : IsTwistDiagonal M N l m) :
    IsCornerPlanePartitionModule hΨ L M N ![ν, l, m.transpose] (twistFlowLine hΨ L M N ν l m 0).carrier := by
  have : CharZero K := algebraRat.charZero K
  subst hd
  -- `(M, L)` is a cell of `l` without its first `N - M` rows if and only if `(N, L)` is a cell of `l`
  have hm : (M, L) ∉ innerPart l (N - M) 0 := by
    rwa [mem_innerPart, add_zero, Nat.add_sub_cancel' h.le]
  exact isCornerPlanePartitionModule_twistFlowLine_of_cohomology hΨ h hν fun φ hφ =>
    isPlanePartitionModule_twistFlowLineCohomology_diag hΨ (Nat.sub_pos_of_lt h) (monotone_columnFlow _ ν)
      (isContravariant_contraRep K (by rwa [inHook_rowParity, Nat.add_sub_cancel' h.le]))
      (isCovariant_coRep K (inHook_blockParity.mpr hm)) hφ

/-- **The main theorem for tight boxes.** Let `Ψ` be irrational, `M < N`, let `ν` have at most `N - M` columns,
`(N, L) ∉ l`, `(M, L) ∉ m`, and let the box `(L, M, N)` be tight for the legs `(ν, l, mᵗ)`. If the line spaces with the
twist are not zero at every step of the induction (`CornerTwistStepsNonzero`), then the module with the twist is the
module of plane partitions of `Y_{L,M,N}[Ψ]` with the legs `(ν, l, mᵗ)` that do not contain the box `(L, M, N)`. The
hypothesis holds for all labels (`cornerTwistStepsNonzero`). The conditions `(N, L) ∉ l` and `(M, L) ∉ m` follow from
the tightness, since a tight box lies outside of the legs. -/
theorem isCornerPlanePartitionModule_twistFlowLine_of_nonzero (h : M < N) (hν : (0, N - M) ∉ ν) (hl : (N, L) ∉ l)
    (hm : (M, L) ∉ m) (ht : IsTight ![ν, l, m.transpose] ![L, M, N]) (hU : CornerTwistStepsNonzero Ψ L M N ν l m) :
    IsCornerPlanePartitionModule hΨ L M N ![ν, l, m.transpose] (twistFlowLine hΨ L M N ν l m 0).carrier := by
  have : CharZero K := algebraRat.charZero K
  -- the box `(L, M, M + (N - M))` is `(L, M, N)`, and the Young diagram of the flow of `ν` is `ν`
  have ht' : IsTight ![flowDiagram (columnFlow (N - M) ν), l, m.transpose] (hookBox (blockParity M L) (N - M)) := by
    rwa [flowDiagram_columnFlow hν, hookBox_blockParity, Nat.add_sub_cancel' h.le]
  exact isCornerPlanePartitionModule_twistFlowLine_of_cohomology hΨ h hν fun φ hφ =>
    isPlanePartitionModule_twistFlowLineCohomology_of_nonzero hΨ (Nat.sub_pos_of_lt h) (monotone_columnFlow _ ν)
      (isContravariant_contraRep K (by rwa [inHook_rowParity, Nat.add_sub_cancel' h.le]))
      (isCovariant_coRep K (inHook_blockParity.mpr hm)) ht' hU hφ

/-- **The main theorem for all boxes with the condition `m_α ≤ l_{n-1}`.** Let `Ψ` be irrational, `M < N`, let `ν` have
at most `N - M` columns, `(N, L) ∉ l`, `(M, L) ∉ m`, and let `m_α ≤ l_{n-1}`, where `n = N - M` and `α` is the length of
the column `n - 1` of `ν` (the last column if `ν` has `n` columns, and `α = 0` otherwise). If the line weight
`w_Λ + c₀'` of the line spaces with the twist is not zero at every step of the induction (`CornerTwistStepsLowest`),
then the module with the twist is the module of plane partitions of `Y_{L,M,N}[Ψ]` with the legs `(ν, l, mᵗ)` that do
not contain the box `(L, M, N)`, for tight boxes and for boxes that are not tight. The hypothesis holds for all labels
(`cornerTwistStepsLowest`). -/
theorem isCornerPlanePartitionModule_twistFlowLine_of_lowest (h : M < N) (hν : (0, N - M) ∉ ν) (hl : (N, L) ∉ l)
    (hm : (M, L) ∉ m) (hNM : m.rowLen (ν.colLen (N - M - 1)) ≤ l.rowLen (N - M - 1))
    (hL : CornerTwistStepsLowest Ψ L M N ν l m) :
    IsCornerPlanePartitionModule hΨ L M N ![ν, l, m.transpose] (twistFlowLine hΨ L M N ν l m 0).carrier := by
  have : CharZero K := algebraRat.charZero K
  -- the value of the flow of `ν` on the first column is the length of the column `N - M - 1` of `ν`
  exact isCornerPlanePartitionModule_twistFlowLine_of_cohomology hΨ h hν fun φ hφ =>
    isPlanePartitionModule_twistFlowLineCohomology_of_lowest hΨ (Nat.sub_pos_of_lt h) (monotone_columnFlow _ ν)
      (isContravariant_contraRep K (by rwa [inHook_rowParity, Nat.add_sub_cancel' h.le]))
      (isCovariant_coRep K (inHook_blockParity.mpr hm)) hNM hL hφ

end Corner

end W1Infinity.BRST
