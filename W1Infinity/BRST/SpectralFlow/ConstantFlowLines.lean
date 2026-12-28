module

public import W1Infinity.BRST.Representations.GlAddStrTypes
public import W1Infinity.BRST.SpectralFlow.CornerFlowLines
public import W1Infinity.BRST.SpectralFlow.CornerShift
public import W1Infinity.BRST.SpectralFlow.Reduction.ConstantFlowCohomology

import W1Infinity.Boxes.ModuleIsomorphisms
import W1Infinity.BRST.SpectralFlow.FlowLineTheorem
import Mathlib.Algebra.CharP.Algebra

/-!
# The modules with three labels for all diagrams `ν`

Let `Ψ` be irrational. The module `brstFlowLine hΨ L M N ν l m i` of the algebra `Y_{L,M,N}[Ψ]` belongs to three Young
diagrams `ν`, `l`, `m`, one for every interface of the corner. It is defined in `CornerFlowLines`. For `N > M` the
diagram `ν` modifies the constraints of the Drinfeld–Sokolov reduction to

    E_{i,i+1}(z) = z^{g_{i+1} - g_i},

where `g_i`, `i = 0, …, N - M - 1`, is the length of the column `N - M - 1 - i` of `ν`. (In the Lean files the right
side has the opposite sign. This is a convention, see `CornerFlowLines`.) If `ν` has at most `N - M - 1` columns, then
`g_0 = 0`, and the module is the module of the plane partitions with the asymptotic Young diagrams `(ν, l, mᵗ)` that do
not contain the box `(L, M, N)`. This is the theorem of `CornerFlowLines`. The definition makes sense also for a diagram
`ν` with `N - M` columns, but for `M > 0` the result is in general not a module of plane partitions. This is proved in
`ConstantFlowLabels`, for `L > 0` under the assumption on `m` below. The present file shows what the module is.

**The theorem for `N > M`.** Let `(N, L) ∉ l` and `(M, L) ∉ m`, so that `l` and `m` are labels of representations of
`𝔤𝔩(N|L)` and `𝔤𝔩(M|L)`. Let `k = g_0` be the length of the column `N - M - 1` of `ν`. This is the last column if `ν`
has `N - M` columns. (The definition uses only the first `N - M` columns of `ν`.) Let

* `ν'` be the diagram `ν` without its first `k` rows (`innerPart ν k 0`). It has at most `N - M - 1` columns.
* `m'` be the label of the representation `μ ⊗ (k · str)` of `𝔤𝔩(M|L)`, where `μ` is the representation with the label
  `m` (`addStrLabel M k m`). For `L = 0` this is the tensor product of `μ` with the `k`-th power of the determinant, and
  `m'` is the diagram `m` with `k` additional columns of the length `M`.

**Then the module with the labels `(ν, l, m)` is the module with the labels `(ν', l, m')`, shifted by the current
`-kΨJ`.** The shift replaces the action of `Y_{L,M,N}[Ψ]` by another action on the same space (`brstShift`). For the
affine Yangian of `gl₁` it is the shift `ψ(u) ↦ ψ(u + kΨ) = ψ(u - kε₂)` of the spectral parameter, where
`(ε₁, ε₂, ε₃) = (1, -Ψ, Ψ - 1)`. The operator `J₀` acts on the module as a number, so the eigenvalues of `L₀` are
shifted by a constant, and the numbers of the states are the numbers of the plane partitions for `(ν', l, m'ᵗ)`.

For `L > 0` the representation `μ ⊗ (k · str)` is of covariant type if and only if `k = 0` or the cells
`(M + k - 1, s)` with `s < L` belong to `m` (`GlRep.IsCovariant.exists_isCovariant_addStr_iff`). The theorem contains
this assumption. Then `m'` arises from `m` if one adds `k` cells to each of the first `M` rows and removes the `k` rows
below them, which have the length `L`. Without the assumption one still has the isomorphism
`Hook.flowLineCohomologyAddEquiv` with the cohomology for `ν'` and for the representation `μ ⊗ (k · str)`.

**Example.** Let `(L, M, N) = (0, 1, 2)`, let `ν` be a single cell, and let `l = m = ∅`. The algebra `Y_{0,1,2}[Ψ]` is
the coset of `𝔤𝔩(1)` in `𝔤𝔩(2)`. There are no constraints, and the reduction is the affine algebra of `𝔤𝔩(2)`, on which
the currents act by the modes for the spectral flow by `E_00`, where `0` is the index that does not belong to `𝔤𝔩(1)`.
Then `k = 1`, `ν' = ∅`, and `m'` is a single cell. The lowest eigenvalue of `L₀` is `(3 + Ψ)/2`, and the dimensions of
the eigenspaces are `1, 2, 5, 10, 21, …`. These are the numbers of the plane partitions with the asymptotic Young
diagrams `(∅, ∅, □)` that do not contain the box `(0, 1, 2)`, where `□` is a single cell. For the plane partitions with
`(□, ∅, ∅)` the lowest eigenvalue is `(Ψ - 1)/2`, and the numbers are `1, 2, 5, 11, 24, …`.

These numbers come from a calculation, they are not proved in Lean. But it is proved in `ConstantFlowLabels` that for
`M > 0` and `k > 0`, under the assumption on `m` above, the module with the labels `(ν, l, m)` is not a module of plane
partitions, for any triple of asymptotic Young diagrams. In particular it is not the module of the plane partitions for
`(ν, l, mᵗ)`.

**Statements for `Y_{L,M,N}[Ψ]`.**

* `subsingleton_brstFlowLine_of_ne`: for every diagram `ν` the cohomology vanishes in all ghost numbers except zero.
* `isCornerPlanePartitionModule_shift_brstFlowLine_of_lt`: for `N > M` the module with the labels `(ν, l, m)`, shifted
  by the current `kΨJ`, is the module of the plane partitions with the asymptotic Young diagrams `(ν', l, m'ᵗ)` that do
  not contain the box `(L, M, N)`.
* `exists_brstFlowLine_equiv_shift_of_lt`: for `N > M` the module with the labels `(ν, l, m)` is isomorphic to the
  module with the labels `(ν', l, m')`, shifted by the current `-kΨJ`, in every ghost number.
* `isCornerPlanePartitionModule_shift_brstFlowLine_of_gt`, `exists_brstFlowLine_equiv_shift_of_gt`: the same statements
  for `N < M`. Here `Ψ` is replaced by `1 - Ψ`, the diagrams `l` and `m` are exchanged, and the rows and the columns of
  `ν` are exchanged. So `k` is the length of the row `M - N - 1` of `ν`, one removes the first `k` columns of `ν`, one
  replaces `l` by `l' = addStrLabel N k l`, and the shift is `ψ(u) ↦ ψ(u - kε₃)`.

`Hook.isPlanePartitionModule_flowLineCohomology_add` is the corresponding statement for the reduction with arbitrary
sets of indices, a column `q` of the good grading and arbitrary representations with the given labels. The flow without
the constant has to satisfy the conditions `IsFlow p q g`: the numbers `g_i` are weakly increasing, they are equal for
`i ≤ q`, and `g_q = 0` or `M = 0`.

**Proof.** The constraints contain only the differences of the numbers `g_i`. So the flows `g` and `g - k` have the same
Drinfeld–Sokolov reduction. The two flows differ by the spectral flow by the current `k ∑_i Ê_ii`, where the sum runs
over the rows of the Jordan block. This has two effects.

1. The zero modes of the currents of `𝔤𝔩(M|L)` differ by the constants `k str(E_ab)`. In the reduction by `𝔤𝔩(M|L)` only
   the sum of the currents of the two factors matters. So one can compensate these constants if one replaces `μ` by
   `μ ⊗ (k · str)`.
2. The current `k ∑_i Ê_ii` is the sum of `-kΨJ` and of a multiple of the current `∑_a Ê_aa` of `𝔤𝔩(M|L)`. The elements
   of the algebra `Y_{L,M,N}[Ψ]` commute with the second term. So they act by their modes for the spectral flow by
   `-kΨJ`, and this is the shifted module.

This is the content of `ConstantFlowCohomology`. It holds for every `Ψ ≠ 0, 1`, for all representations and for
arbitrary numbers `g_i`. The flow `g - k` satisfies the assumptions of the theorem of `CornerFlowLines`, and this gives
the plane partitions.

**The case `M = 0`.** Here the module with the labels `(ν, l, m)` is the module of plane partitions for `ν` also if `ν`
has `N` columns, and the relation can be seen in the plane partitions. Under the assumptions above the first `k` rows of
`ν` have the length `N`, and the first `k` rows of `m` have the length `L`. A plane partition does not contain the box
`(L, 0, N)` if and only if all its boxes satisfy `b₁ < L` or `b₃ < N`. The boxes with this property and with `b₂ < k`
all belong to the legs. If one removes these `k` layers, then one gets the plane partitions for `(ν', l, m'ᵗ)`, and the
translation by `k` boxes in the second direction shifts `u` by `kε₂`.

The relation also shows that for `M = 0` one gets, up to shifts, no other modules if one admits negative integers `g_i`
and all finite dimensional irreducible representations `μ` of the group `GL(L)`. For `M = 0` the supertrace is `-tr`. If
`j` is large, then the numbers `g_i + j` are not negative and `μ ⊗ (-j · str)`, the tensor product with the `j`-th power
of the determinant, is of covariant type. The module for `g` and `μ` is a shift of the module for `g + j` and
`μ ⊗ (-j · str)`, and this is a module of plane partitions. (In Lean the numbers `g_i` are natural numbers, so this
remark is not formalized for negative numbers.)
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra W1Inf Hook

universe u

/-! ### The reduction for arbitrary indices -/

namespace Hook

variable {K : Type*} [Field K] [Algebra ℚ K] {Ψ ψ : K} (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) {l m : YoungDiagram}
  {I J J' : Type*} [Fintype I] [DecidableEq I] {p : I → Parity} {n : ℕ} {q : Fin n} {g : Fin n → ℕ}
  {ρ : GlRep K (rowParity (n := n) p) J} {μ : GlRep K p J'} (hg : IsFlow p q g) (k : ℕ)

include hΨ hg

variable (ρ) in
/-- **Vanishing for flows with a constant added.** Let `Ψ` be irrational, let the flow `g` satisfy the conditions
`IsFlow p q g`, let the basis of `ρ` be finite, and let `μ` be irreducible and finite dimensional. Then the line
cohomology for the flow `g + k` vanishes in all ghost numbers except zero. -/
theorem flowLineCohomology_add_eq_zero [Finite J] [Finite J'] (hμ : μ.IsIrreducible) {i : ℤ} (hi : i ≠ 0) :
    Subsingleton (flowLineCohomology q (fun j => g j + k) Ψ ρ μ i) :=
  have := flowLineCohomology_eq_zero hΨ ρ hg (GlRep.isIrreducible_addStr.mpr hμ : (μ.addStr k).IsIrreducible) hi
  (flowLineCohomologyAddEquiv q g Ψ ρ μ k i).injective.subsingleton

/-- **Flows with a constant added, for `N = M + n`.** Let `Ψ` be irrational, let the flow `g` satisfy the conditions
`IsFlow p q g`, and let `ν` be the Young diagram of `g`. Let `ρ` be of the contravariant type `l`, and let `μ` be a
representation for which `μ ⊗ (k · str)` is of the covariant type `m`. The algebra `W_{1+∞}` with the parameters
`(1, -Ψ, Ψ - 1)` acts on the line cohomology in the ghost number zero, for the flow `g + k` and the representation `μ`,
through a homomorphism `φ` to the corner algebra that is fixed by its values on `J`, `T`, `V`. **This module, shifted by
the current `kΨJ`, is the module of the plane partitions with the asymptotic Young diagrams `(ν, l, mᵗ)` that do not
contain the box `(L, M, M + n)`.** -/
theorem isPlanePartitionModule_flowLineCohomology_add (hρ : ρ.IsContravariant l) (hμ : (μ.addStr k).IsCovariant m)
    {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (hookBRSTH0 p q Ψ)}
    (hφ : ∀ i, φ (W1Inf.lowSpin 1 (-Ψ) ψ i) =
      hookBRSTField p q (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) i) :
    letI := (letI := flowLineCohomologyAct (fun i => g i + k) ρ μ φ 0
      shiftModule 1 (-Ψ) ψ (flowLineCohomology q (fun i => g i + k) Ψ ρ μ 0) (k * Ψ))
    IsPlanePartitionModule 1 (-Ψ) ψ ![flowDiagram g, l, m.transpose] ![oddCount p, evenCount p, evenCount p + n]
      (flowLineCohomology q (fun i => g i + k) Ψ ρ μ 0) := by
  let _ := flowLineCohomologyAct (fun i => g i + k) ρ μ φ 0
  let _ := flowLineCohomologyAct g ρ (μ.addStr k) φ 0
  have h1 := isPlanePartitionModule_flowLineCohomology hΨ hg hρ hμ hφ
  have h2 := isHom_shiftModule_neg (isHom_flowLineCohomologyAddEquiv_corner q g ρ hΨ (hφ 0) μ k 0)
  rw [neg_neg] at h2
  let _ := shiftModule 1 (-Ψ) ψ (flowLineCohomology q (fun i => g i + k) Ψ ρ μ 0) (k * Ψ)
  exact h1.congr (IsomorphicModules.of_isHom h2).symm

/-- **Flows with a constant added, for `M = N + n`.** This is the statement of
`isPlanePartitionModule_flowLineCohomology_add` for the reduction with the parameter `1 - Ψ`. Here `N` is the number of
the even indices, `ρ` is of the contravariant type `m`, and `μ ⊗ (k · str)` is of the covariant type `l`. The line
cohomology for the flow `g + k` and the representation `μ`, shifted by the current `k(1 - Ψ)J`, is the module of the
plane partitions with the asymptotic Young diagrams `(νᵗ, l, mᵗ)` that do not contain the box `(L, N + n, N)`, where `ν`
is the Young diagram of the flow `g`. -/
theorem isPlanePartitionModule_flowLineCohomology_add_one_sub (hρ : ρ.IsContravariant m)
    (hμ : (μ.addStr k).IsCovariant l) {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (hookBRSTH0 p q (1 - Ψ))}
    (hφ : ∀ i, φ (W1Inf.lowSpin 1 (-Ψ) ψ i) = hookBRSTField p q (ne_zero_of_irrational (one_sub_irrational hΨ))
      (ne_one_of_irrational (one_sub_irrational hΨ)) i) :
    letI := (letI := flowLineCohomologyAct (fun i => g i + k) ρ μ φ 0
      shiftModule 1 (-Ψ) ψ (flowLineCohomology q (fun i => g i + k) (1 - Ψ) ρ μ 0) (k * (1 - Ψ)))
    IsPlanePartitionModule 1 (-Ψ) ψ ![(flowDiagram g).transpose, l, m.transpose]
      ![oddCount p, evenCount p + n, evenCount p] (flowLineCohomology q (fun i => g i + k) (1 - Ψ) ρ μ 0) := by
  let _ := flowLineCohomologyAct (fun i => g i + k) ρ μ φ 0
  let _ := flowLineCohomologyAct g ρ (μ.addStr k) φ 0
  have h1 := isPlanePartitionModule_flowLineCohomology_one_sub hΨ hg hρ hμ hφ
  have h2 := isHom_shiftModule_neg (isHom_flowLineCohomologyAddEquiv_corner q g ρ (one_sub_irrational hΨ) (hφ 0) μ k 0)
  rw [neg_neg] at h2
  let _ := shiftModule 1 (-Ψ) ψ (flowLineCohomology q (fun i => g i + k) (1 - Ψ) ρ μ 0) (k * (1 - Ψ))
  exact h1.congr (IsomorphicModules.of_isHom h2).symm

end Hook

/-! ### The flow of a diagram -/

section Diagrams

/-- **The flow of a Young diagram `ν`**, where `g_i` is the length of the column `n - 1 - i` of `ν`: let `k = g_0` be
the length of the column `n - 1`. Then `g_i = g'_i + k`, where `g'` is the flow of the diagram `ν` without its first `k`
rows. -/
theorem columnFlow_eq_add (n : ℕ) (ν : YoungDiagram) {k : ℕ} (hk : ν.colLen (n - 1) = k) :
    columnFlow n ν = fun i => columnFlow n (innerPart ν k 0) i + k := by
  funext i
  have h := ν.colLen_anti (n - 1 - i) (n - 1) (Nat.sub_le _ _)
  rw [columnFlow, columnFlow, colLen_innerPart, add_zero]
  omega

/-- The diagram without the first `k` rows, where `k` is the length of the column `n`, has at most `n` columns. -/
theorem notMem_innerPart {n k : ℕ} {ν : YoungDiagram} (hk : ν.colLen n = k) : (0, n) ∉ innerPart ν k 0 := fun h => by
  have h1 := YoungDiagram.mem_iff_lt_colLen.mp (mem_innerPart.mp h)
  simp only [add_zero, zero_add] at h1
  omega

/-- The diagram without the first `k` columns, where `k` is the length of the row `n`, has at most `n` rows. -/
theorem notMem_innerPart_row {n k : ℕ} {ν : YoungDiagram} (hk : ν.rowLen n = k) : (n, 0) ∉ innerPart ν 0 k :=
  fun h => by
  have h1 := YoungDiagram.mem_iff_lt_rowLen.mp (mem_innerPart.mp h)
  simp only [add_zero, zero_add] at h1
  omega

end Diagrams

/-! ### The modules of `Y_{L,M,N}[Ψ]` -/

section Corner

variable {K : Type u} [Field K] [Algebra ℚ K] {Ψ : K} (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) {L M N : ℕ}
  {ν l m : YoungDiagram}

/-- **The cohomology that defines the modules with three labels vanishes in all ghost numbers except zero, for every
diagram `ν`** and for irrational `Ψ`. For the diagrams with `IsFlowLabel M N ν` this is `subsingleton_brstFlowLine`.
(For `N = M` the definition does not depend on `ν`.) -/
theorem subsingleton_brstFlowLine_of_ne (ν l m : YoungDiagram) {i : ℤ} (hi : i ≠ 0) :
    Subsingleton (brstFlowLine hΨ L M N ν l m i).carrier := by
  rcases lt_trichotomy M N with h | h | h
  · have hn := Nat.sub_pos_of_lt h
    rw [brstFlowLine_of_lt hΨ L ν l m i h, columnFlow_eq_add (N - M) ν rfl]
    exact flowLineCohomology_add_eq_zero hΨ _ (isFlow_columnFlow hn (.inl (notMem_innerPart rfl))) _
      (isIrreducible_coRep K _ _) hi
  · rw [brstFlowLine_of_eq hΨ L ν l m i h]
    exact subsingleton_brstLine hΨ L M N l m hi
  · have hn := Nat.sub_pos_of_lt h
    rw [brstFlowLine_of_gt hΨ L ν l m i h, columnFlow_eq_add (M - N) ν.transpose rfl]
    exact flowLineCohomology_add_eq_zero (one_sub_irrational hΨ) _
      (isFlow_columnFlow hn (.inl (notMem_innerPart rfl))) _ (isIrreducible_coRep K _ _) hi

/-- Let `V` be the module of `Y_{L,M,N}[Ψ]` that arises from a module `U` of an algebra `B` through an isomorphism `g`
from `B` to `Y_{L,M,N}[Ψ]`, and let `f` be the elements of `B` that `g` maps to the fields `J`, `T`, `V`. If `U`,
shifted by the current `cJ`, is a module of plane partitions for the homomorphisms from `W_{1+∞}` to `B` that map `J`,
`T`, `V` to `f`, then `V`, shifted by the current `cJ`, is a module of plane partitions of `Y_{L,M,N}[Ψ]` with the same
legs. In the assumption the action of `W_{1+∞}` on `U` is a variable `S`, because this makes the application faster. -/
private theorem isCornerPlanePartitionModule_shift_of_comap {B : BundledVertexAlgebra K} {U : BundledVertexModule B}
    {V : BundledVertexModule (brstCorner L M N Ψ)} {g : VertexAlgEquiv K B.carrier (brstCorner L M N Ψ).carrier}
    (hV : V = U.comap g.symm.hom) {f : Fin 3 → B.carrier}
    (hg : ∀ i, g (f i) = brstField L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) i)
    {Λ : Fin 3 → YoungDiagram} {N' : Box} (hN : N' = ![L, M, N]) {c : K}
    (h : ∀ φ : VertexAlgHom K (W1Inf K 1 (-Ψ) (brstLevel L M N Ψ)) B.carrier,
      (∀ i, φ (W1Inf.lowSpin 1 (-Ψ) _ i) = f i) →
        ∃ S : VertexModule K (W1Inf K 1 (-Ψ) (brstLevel L M N Ψ)) U.carrier, S = VertexModule.comap (M := U.carrier) φ ∧
          letI := (letI := S; shiftModule 1 (-Ψ) (brstLevel L M N Ψ) U.carrier c)
          IsPlanePartitionModule 1 (-Ψ) (brstLevel L M N Ψ) Λ N' U.carrier) :
    letI := brstShift hΨ L M N c V.carrier; IsCornerPlanePartitionModule hΨ L M N Λ V.carrier := by
  subst hV hN
  obtain ⟨S, rfl, hS⟩ := h (g.symm.hom.comp (brstHom hΨ L M N)) fun i =>
    (congrArg g.symm ((brstHom_lowSpin hΨ L M N i).trans (hg i).symm)).trans (g.symm_apply_apply _)
  rw [IsCornerPlanePartitionModule, comap_brstShift]
  exact hS

/-- **The modules with three labels for `N > M` and all diagrams `ν`.** Let `Ψ` be irrational, `(N, L) ∉ l` and
`(M, L) ∉ m`. Let `k` be the length of the column `N - M - 1` of `ν`, which is the last column if `ν` has `N - M`
columns. Let `ν'` be the diagram `ν` without its first `k` rows, and let `m'` be the label of `μ ⊗ (k · str)`, where `μ`
is the representation of `𝔤𝔩(M|L)` with the label `m` (`addStrLabel M k m`). For `L = 0` it is the diagram `m` with `k`
additional columns of the length `M`. For `L > 0` we assume that `k = 0` or that the cells `(M + k - 1, s)`, `s < L`,
belong to `m`; otherwise `μ ⊗ (k · str)` is not of covariant type. **Then the module with the labels `(ν, l, m)` in the
ghost number zero, shifted by the current `kΨJ`, is the module of the plane partitions with the asymptotic Young
diagrams `(ν', l, m'ᵗ)` that do not contain the box `(L, M, N)`.** In the statement `letI := brstShift …` replaces the
action of `Y_{L,M,N}[Ψ]` by the shifted action. -/
theorem isCornerPlanePartitionModule_shift_brstFlowLine_of_lt (h : M < N) (hl : (N, L) ∉ l) (hm : (M, L) ∉ m) {k : ℕ}
    (hk : ν.colLen (N - M - 1) = k) (hk' : k = 0 ∨ ∀ s < L, (M + k - 1, s) ∈ m) :
    letI := brstShift hΨ L M N (k * Ψ) (brstFlowLine hΨ L M N ν l m 0).carrier
    IsCornerPlanePartitionModule hΨ L M N ![innerPart ν k 0, l, (addStrLabel M k m).transpose]
      (brstFlowLine hΨ L M N ν l m 0).carrier := by
  have hn := Nat.sub_pos_of_lt h
  have hν := notMem_innerPart hk
  have hμ := have := algebraRat.charZero K; (isCovariant_coRep K (inHook_blockParity.mpr hm)).addStr (k := k) (by
    rwa [evenCount_blockParity, oddCount_blockParity])
  rw [evenCount_blockParity] at hμ
  refine isCornerPlanePartitionModule_shift_of_comap hΨ (brstFlowLine_of_lt hΨ L ν l m 0 h)
    (hookBRSTEquivOfLt_field hΨ L h _) (N' := ![oddCount (blockParity M L), evenCount (blockParity M L),
      evenCount (blockParity M L) + (N - M)]) ?_ fun φ hφ => ?_
  · rw [evenCount_blockParity, oddCount_blockParity, Nat.add_sub_cancel' h.le]
  · have h1 := isPlanePartitionModule_flowLineCohomology_add hΨ (isFlow_columnFlow hn (.inl hν)) k
      (isContravariant_contraRep K (l := l) (by rwa [inHook_rowParity, Nat.add_sub_cancel' h.le])) hμ hφ
    rw [← columnFlow_eq_add (N - M) ν hk, flowDiagram_columnFlow fun h2 =>
      hν (YoungDiagram.up_left_mem _ le_rfl (Nat.sub_le _ _) h2)] at h1
    exact ⟨flowLineCohomologyAct (columnFlow (N - M) ν) _ _ φ 0, rfl, h1⟩

/-- **The modules with three labels for `N < M` and all diagrams `ν`.** Let `Ψ` be irrational, `(N, L) ∉ l` and
`(M, L) ∉ m`. Let `k` be the length of the row `M - N - 1` of `ν`, which is the last row if `ν` has `M - N` rows. Let
`ν'` be the diagram `ν` without its first `k` columns, and let `l'` be the label of `μ ⊗ (k · str)`, where `μ` is the
representation of `𝔤𝔩(N|L)` with the label `l` (`addStrLabel N k l`). For `L = 0` it is the diagram `l` with `k`
additional columns of the length `N`. For `L > 0` we assume that `k = 0` or that the cells `(N + k - 1, s)`, `s < L`,
belong to `l`. **Then the module with the labels `(ν, l, m)` in the ghost number zero, shifted by the current
`k(1 - Ψ)J`, is the module of the plane partitions with the asymptotic Young diagrams `(ν', l', mᵗ)` that do not contain
the box `(L, M, N)`.** -/
theorem isCornerPlanePartitionModule_shift_brstFlowLine_of_gt (h : N < M) (hl : (N, L) ∉ l) (hm : (M, L) ∉ m) {k : ℕ}
    (hk : ν.rowLen (M - N - 1) = k) (hk' : k = 0 ∨ ∀ s < L, (N + k - 1, s) ∈ l) :
    letI := brstShift hΨ L M N (k * (1 - Ψ)) (brstFlowLine hΨ L M N ν l m 0).carrier
    IsCornerPlanePartitionModule hΨ L M N ![innerPart ν 0 k, addStrLabel N k l, m.transpose]
      (brstFlowLine hΨ L M N ν l m 0).carrier := by
  have hn := Nat.sub_pos_of_lt h
  rw [← YoungDiagram.colLen_transpose] at hk
  have hν := notMem_innerPart hk
  have hμ := have := algebraRat.charZero K; (isCovariant_coRep K (inHook_blockParity.mpr hl)).addStr (k := k) (by
    rwa [evenCount_blockParity, oddCount_blockParity])
  rw [evenCount_blockParity] at hμ
  refine isCornerPlanePartitionModule_shift_of_comap hΨ (brstFlowLine_of_gt hΨ L ν l m 0 h)
    (hookBRSTEquivOfGt_field hΨ L h _) (N' := ![oddCount (blockParity N L), evenCount (blockParity N L) + (M - N),
      evenCount (blockParity N L)]) ?_ fun φ hφ => ?_
  · rw [evenCount_blockParity, oddCount_blockParity, Nat.add_sub_cancel' h.le]
  · have h1 := isPlanePartitionModule_flowLineCohomology_add_one_sub hΨ (isFlow_columnFlow hn (.inl hν)) k
      (isContravariant_contraRep K (l := m) (by rwa [inHook_rowParity, Nat.add_sub_cancel' h.le])) hμ hφ
    rw [← columnFlow_eq_add (M - N) ν.transpose hk, flowDiagram_columnFlow fun h2 =>
      hν (YoungDiagram.up_left_mem _ le_rfl (Nat.sub_le _ _) h2), innerPart_transpose,
      YoungDiagram.transpose_transpose] at h1
    exact ⟨flowLineCohomologyAct (columnFlow (M - N) ν.transpose) _ _ φ 0, rfl, h1⟩

/-- **The module with the labels `(ν, l, m)` is a shift of the module with the labels `(ν', l, m')`, for `N > M`.** The
assumptions and the diagrams `ν'` and `m'` are those of `isCornerPlanePartitionModule_shift_brstFlowLine_of_lt`: `k` is
the length of the column `N - M - 1` of `ν`, `ν'` is the diagram `ν` without its first `k` rows, and `m'` is the label
of `μ ⊗ (k · str)`. In every ghost number `i` there is an isomorphism of modules of `Y_{L,M,N}[Ψ]` from the module with
the labels `(ν, l, m)` to the module with the labels `(ν', l, m')`, shifted by the current `-kΨJ`. For the generating
function of the Cartan elements of the affine Yangian this means that `ψ(u)` for `(ν, l, m)` is `ψ(u + kΨ)` for
`(ν', l, m')`. In the statement `letI := brstShift …` replaces the action on the second module by the shifted action. -/
theorem exists_brstFlowLine_equiv_shift_of_lt (h : M < N) (hl : (N, L) ∉ l) (hm : (M, L) ∉ m) {k : ℕ}
    (hk : ν.colLen (N - M - 1) = k) (hk' : k = 0 ∨ ∀ s < L, (M + k - 1, s) ∈ m) (i : ℤ) :
    letI := brstShift hΨ L M N (-(k * Ψ)) (brstFlowLine hΨ L M N (innerPart ν k 0) l (addStrLabel M k m) i).carrier
    ∃ e : (brstFlowLine hΨ L M N ν l m i).carrier ≃ₗ[K]
        (brstFlowLine hΨ L M N (innerPart ν k 0) l (addStrLabel M k m) i).carrier,
      VertexModule.IsHom K (brstCorner L M N Ψ).carrier e.toLinearMap := by
  by_cases hi : i = 0
  · subst hi
    exact exists_equiv_brstShift_neg hΨ (isCornerPlanePartitionModule_shift_brstFlowLine_of_lt hΨ h hl hm hk hk')
      (isCornerPlanePartitionModule_brstFlowLine hΨ (.inl ⟨h, .inl (notMem_innerPart hk)⟩) hl (notMem_addStrLabel hm))
  · have := subsingleton_brstFlowLine_of_ne hΨ (L := L) (M := M) (N := N) ν l m hi
    have := subsingleton_brstFlowLine_of_ne hΨ (L := L) (M := M) (N := N) (innerPart ν k 0) l (addStrLabel M k m) hi
    exact ⟨LinearEquiv.ofSubsingleton _ _, fun _ _ _ => Subsingleton.elim _ _⟩

/-- **The module with the labels `(ν, l, m)` is a shift of the module with the labels `(ν', l', m)`, for `N < M`.** The
assumptions and the diagrams `ν'` and `l'` are those of `isCornerPlanePartitionModule_shift_brstFlowLine_of_gt`: `k` is
the length of the row `M - N - 1` of `ν`, `ν'` is the diagram `ν` without its first `k` columns, and `l'` is the label
of `μ ⊗ (k · str)`. In every ghost number `i` there is an isomorphism of modules of `Y_{L,M,N}[Ψ]` from the module with
the labels `(ν, l, m)` to the module with the labels `(ν', l', m)`, shifted by the current `-k(1 - Ψ)J`. -/
theorem exists_brstFlowLine_equiv_shift_of_gt (h : N < M) (hl : (N, L) ∉ l) (hm : (M, L) ∉ m) {k : ℕ}
    (hk : ν.rowLen (M - N - 1) = k) (hk' : k = 0 ∨ ∀ s < L, (N + k - 1, s) ∈ l) (i : ℤ) :
    letI := brstShift hΨ L M N (-(k * (1 - Ψ)))
      (brstFlowLine hΨ L M N (innerPart ν 0 k) (addStrLabel N k l) m i).carrier
    ∃ e : (brstFlowLine hΨ L M N ν l m i).carrier ≃ₗ[K]
        (brstFlowLine hΨ L M N (innerPart ν 0 k) (addStrLabel N k l) m i).carrier,
      VertexModule.IsHom K (brstCorner L M N Ψ).carrier e.toLinearMap := by
  by_cases hi : i = 0
  · subst hi
    exact exists_equiv_brstShift_neg hΨ (isCornerPlanePartitionModule_shift_brstFlowLine_of_gt hΨ h hl hm hk hk')
      (isCornerPlanePartitionModule_brstFlowLine hΨ (.inr (.inl ⟨h, .inl (notMem_innerPart_row hk)⟩))
        (notMem_addStrLabel hl) hm)
  · have := subsingleton_brstFlowLine_of_ne hΨ (L := L) (M := M) (N := N) ν l m hi
    have := subsingleton_brstFlowLine_of_ne hΨ (L := L) (M := M) (N := N) (innerPart ν 0 k) (addStrLabel N k l) m hi
    exact ⟨LinearEquiv.ofSubsingleton _ _, fun _ _ _ => Subsingleton.elim _ _⟩

end Corner

end W1Infinity.BRST
