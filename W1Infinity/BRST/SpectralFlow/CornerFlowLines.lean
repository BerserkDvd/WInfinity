module

public import W1Infinity.Boxes.FlowChains
public import W1Infinity.BRST.LineOperators.CornerLines
public import W1Infinity.BRST.LineOperators.CornerPlanePartitions
public import W1Infinity.BRST.SpectralFlow.ColumnChange
public import W1Infinity.BRST.SpectralFlow.Reduction.FlowLineCohomology

import Mathlib.Tactic.Tauto
import W1Infinity.Boxes.CornerModules
import W1Infinity.BRST.LineOperators.CornerLineModules
import W1Infinity.BRST.SpectralFlow.FlowLineTheorem

/-!
# The modules of `Y_{L,M,N}[Ψ]` with three labels

Let `K` be a field that contains `ℚ`, and let `Ψ ∈ K` be irrational, that is, not a rational number. The algebra
`Y_{L,M,N}[Ψ]` (`brstCorner L M N Ψ`) of Gaiotto and Rapčák (arXiv:1703.00982) belongs to a corner in four-dimensional
gauge theory, at which three regions with the gauge groups `U(L)`, `U(M)`, `U(N)` meet. The line operators on the three
interfaces between the regions define modules of this algebra. This file contains a definition of these modules by
Drinfeld–Sokolov and BRST reduction, with one label for every interface, and the theorem that they are the modules of
the plane partitions with three asymptotic Young diagrams.

**The three labels** are Young diagrams `ν`, `l`, `m`. Their cells are the pairs (row, column), counted from zero.

* `l` belongs to the interface between `U(N)` and `U(L)` (the NS5 interface). It is the label of an irreducible
  representation of `𝔤𝔩(N|L)`, so the cell `(N, L)` does not belong to `l`. In the paper the modules for these lines are
  called `W`.
* `m` belongs to the interface between `U(M)` and `U(L)` (the (1,1) interface). It is the label of an irreducible
  representation of `𝔤𝔩(M|L)`, so the cell `(M, L)` does not belong to `m`. In the paper the modules for these lines are
  called `D`. Their labels belong to `U(L|M)`, so they are the transposed diagrams `mᵗ`.
* `ν` belongs to the interface between `U(M)` and `U(N)` (the D5 interface). In the paper the modules for these lines
  are called `H`. For `M = L = 0` the lines are 't Hooft lines on the boundary with the Nahm pole. Then `ν` has at most
  `N` columns, and the transposed diagram `νᵗ` is the usual label of a representation of `U(N)`.

The definition of `Y_{L,M,N}[Ψ]` for `N > M` has three ingredients: the affine algebra `V^Ψ(𝔤𝔩(N|L))`, its
Drinfeld–Sokolov reduction, and the BRST reduction together with the second affine algebra `V^{1-Ψ}(𝔤𝔩(M|L))`. The
labels `l` and `m` replace the two affine algebras by Weyl modules. The label `ν` is not visible in the representations
of these algebras. It is a modification of the Drinfeld–Sokolov reduction by a spectral flow.

**The definition** for `N > M`, with `n = N - M`.

1. *The flow.* Let `g_i` be the length of the column `n - 1 - i` of `ν`, for `i = 0, …, n - 1` (`columnFlow`). So
   `g_0 ≤ g_1 ≤ ⋯ ≤ g_{n-1}`.
2. *The Drinfeld–Sokolov reduction with modified constraints.* Let `V^Ψ_l` be the Weyl module of `V^Ψ(𝔤𝔩(N|L))` for the
   label `l`. The usual reduction imposes the constraints `E_{i,i+1}(z) = 1` for the Jordan block of the size `n`. Here
   they are replaced by

       E_{i,i+1}(z) = z^{g_{i+1} - g_i},      i = 0, …, n - 2.

   So in the BRST operator the modes `c^{i,i+1}₍₀₎` of the ghosts are replaced by the modes `c^{i,i+1}₍ₖ₎` with
   `k = g_{i+1} - g_i`. Let `A^ν_l` be the cohomology of this BRST operator on `V^Ψ_l ⊗ ghosts` in the ghost number
   zero. (In the Lean files the constants in the constraints have the opposite sign. One can change this sign by a
   rescaling of the basis.) The constraints contain only the differences of the numbers `g_i`. The number `g_0` enters
   in the next steps. For the diagrams `ν` that are allowed (see below) it can be different from zero only for `M = 0`.
3. *The action of the algebra.* Equivalently, one keeps the usual BRST operator and replaces the complex
   `V^Ψ_l ⊗ ghosts` by its spectral flow with the coweight `f = ∑_i g_i E_ii`. This is the same space, on which the
   currents act by

       E_rs(z) ↦ z^{f_r - f_s} E_rs(z) + δ_rs κ_r/z

   Here `f_i = g_i` for the rows of the block, `f_a = 0` for the indices of `𝔤𝔩(M|L)`, and `κ_r = ∑_s f_s (E_rr, E_ss)`
   for the invariant form of the affine algebra. The modes of the ghosts are shifted in the same way. The
   Drinfeld–Sokolov reduction `W` of the affine algebra is not changed. Its elements act on `A^ν_l` by their modes for
   the spectral flow, because these operators commute with the modified BRST operator. So `A^ν_l` is a module over `W`.
   For `M = L = 0` this is the reduction of Arakawa and Frenkel (arXiv:1807.01536, section 2.1) with the dominant
   coweight `-f`. In the gauge theory it is a Hecke modification of the oper boundary condition (arXiv:1703.00982,
   section 8.1).
4. *The reduction by* `𝔤𝔩(M|L)`. As in the definition of the algebra one takes the BRST cohomology of
   `A^ν_l ⊗ V^{1-Ψ}_m ⊗ ghosts` relative to `𝔤𝔩(M|L)`, where `V^{1-Ψ}_m` is the Weyl module of `V^{1-Ψ}(𝔤𝔩(M|L))` for
   the label `m`. The currents of `𝔤𝔩(M|L)` are elements of `W`, so they act on `A^ν_l` by their modes for the spectral
   flow. Their zero modes contain the constants `g_0 str(E_ab)`. **In the ghost number `i ∈ ℤ` this cohomology is the
   module `brstFlowLine hΨ L M N ν l m i` with three labels.** Here `hΨ` stands for the assumption that `Ψ` is
   irrational.

For `N < M` the two affine algebras are exchanged, as in the definition of the algebra. One reduces the Weyl module
`V^{1-Ψ}_m` of `V^{1-Ψ}(𝔤𝔩(M|L))` with a Jordan block of the size `M - N`, and `ν` is replaced by `νᵗ`, so `g_i` is the
length of the row `M - N - 1 - i` of `ν`. For `N = M` there is no Drinfeld–Sokolov reduction. Then `ν = ∅`, and the
module is the module `brstLine L M N Ψ l m i` with two labels. In Lean the steps 2 and 3 are `flowCohomology` and
`flowModule` in `FlowCohomology`, and the step 4 is `flowLineCohomology` in `FlowLineCohomology`. These definitions make
sense for every `Ψ`.

**Which diagrams `ν` are allowed** (`IsFlowLabel M N ν`).

* For `N > M` the diagram `ν` has at most `N - M - 1` columns, or, if `M = 0`, at most `N` columns.
* For `N < M` it has at most `M - N - 1` rows, or, if `N = 0`, at most `M` rows.
* For `N = M` it is empty.

*Why.* Let `N > M`. The flow consists of `N - M` numbers, so `ν` has at most `N - M` columns. If it has exactly `N - M`
columns, then `g_0 > 0`. The definition makes sense also in this case, but for `M > 0` the result is in general not a
module of plane partitions. This is proved in `ConstantFlowLabels`
(`exists_isCornerPlanePartitionModule_brstFlowLine_iff`), for `L > 0` under a condition on `m`. The constraints contain
only the differences of the numbers `g_i`. If one subtracts `k = g_0` from all of them, then the space of the
Drinfeld–Sokolov reduction does not change. The zero modes of the currents of `𝔤𝔩(M|L)` change by the constants
`-k str(E_ab)`. This can be compensated if one tensors the representation for `m` with the character `k · str`. The
elements of the algebra act by their modes for another spectral flow. Therefore the module with the labels `(ν, l, m)`
is the module with the labels `(ν', l, m')`, shifted by the current `-kΨJ`. Here `ν'` is the diagram `ν` without its
first `k` rows, and `m'` is, for `L = 0`, the diagram `m` with `k` additional columns of the length `M`. This is proved
in `ConstantFlowLines` (`exists_brstFlowLine_equiv_shift_of_lt`), also for `L > 0` under the same condition on `m`, and
for `N < M`. For example, for `(L, M, N) = (0, 1, 2)`, `l = m = ∅` and one cell in `ν` the numbers of the states are
`1, 2, 5, 10, 21, …`, but the numbers of the plane partitions for `ν` are `1, 2, 5, 11, 24, …`. (These numbers were
computed. They are not proved in Lean.) For `M = 0` the definition gives the modules of plane partitions also for the
diagrams `ν` with `N` columns.

**The theorem.** Let `Ψ` be irrational, let `ν` be allowed, and let `(N, L) ∉ l` and `(M, L) ∉ m`.

* `subsingleton_brstFlowLine`: **the cohomology vanishes in all ghost numbers except zero.**
* `isPlanePartitionModule_brstFlowLine`: **in the ghost number zero it is the module of the plane partitions with the
  asymptotic Young diagrams `(ν, l, mᵗ)` that do not contain the box `(L, M, N)`.** Boxes are counted from `(0, 0, 0)`.
  The legs, the smallest set of boxes with these asymptotic diagrams, consist of the boxes `(b₁, b₂, b₃)` with
  `(b₂, b₃) ∈ ν` or `(b₃, b₁) ∈ l` or `(b₂, b₁) ∈ m`. The algebra `W_{1+∞}` with the parameters
  `(ε₁, ε₂, ε₃) = (1, -Ψ, Ψ - 1)` acts through the homomorphism `brstHom` onto `Y_{L,M,N}[Ψ]`. The module is generated
  by a highest weight vector, and it has a basis of joint eigenvectors of the Cartan elements `ψ_n` of the affine
  Yangian that is labelled by these plane partitions (`IsPlanePartitionModule`).
  `isCornerPlanePartitionModule_brstFlowLine` is the same statement, written with the predicate for modules of
  `Y_{L,M,N}[Ψ]`.
* `annihilator_brstFlowLine`: the algebra `Y_{L,M,N}[Ψ]` acts faithfully on the module.
* `exists_brstFlowLine_bot_equiv`: for `ν = ∅` one gets the modules `brstLine L M N Ψ l m i` with two labels.

In particular the numbers of the states are the numbers of the plane partitions. The conjecture in section 9.4 of the
paper says this for the fusion products `M_{λ,μ,ν} = W_μ × H_λ × D_ν`, where `λ`, `μ`, `ν` are our `ν`, `l`, `mᵗ`.

`CornerFlowModules` contains the character, the lowest conformal weight, the charge, the condition for irreducibility
and the classification, and `FlowLineTriality` contains the symmetry under the permutations of `L`, `M`, `N`.
`FlowLineChoices` shows that the module does not depend on the choices in the definition: the set of the indices, the
representations with the given labels, and the column of the good grading, as long as the flow is allowed for this
column. The representations for `l` and `m` have opposite variances, as explained in `CornerLines`.

**What is not covered.**

* If `M, N ≠ 0`, then plane partitions exist for more diagrams `ν` than the allowed ones. The only condition for them is
  `(M, N) ∉ ν`. If moreover `|M - N| ≤ 1`, only `ν = ∅` is allowed. If `ν` is not allowed, the definition above does not
  give these modules. For `L = 0` this is `exists_brstFlowLine_zero_equiv_iff_isFlowLabel`, and for `L > 0` it is proved
  under a condition on `l` or `m` (`exists_isCornerPlanePartitionModule_brstFlowLine_iff`). If `l` or `m` is small
  enough, one can exchange the roles of the three diagrams by triality (`FlowLineTriality`). **If `LMN = 0`, all modules
  of plane partitions with three legs are covered** (`exists_brstFlowLine_of_mul_eq_zero`). For `0 < M < N` and `ν` with
  exactly `N - M` columns a localization of the reduction (`TwistModules`) gives them under conditions on the labels
  (`TwistHypotheses`, `TwistMissing`), also with triality (`TwistTriality`). For the other triples it is not proved that
  a reduction gives them. For `Y_{0,1,1}` the paper also uses Ramond modules of the symplectic bosons (section 7.2).
* In the paper the module with three labels is the fusion product of the modules for the three families. Here the
  reduction with three labels is the definition. That it is the fusion product is not proved.
* The theorem is proved only for irrational `Ψ`. For rational `Ψ` we do not know the structure of the modules. (The
  cohomology in step 2 vanishes in all ghost numbers except zero for every `Ψ`, see `flowCohomology_subsingleton`.)

**Irrational `Ψ` in the definition.** The algebra `Y_{L,M,N}[Ψ]` is defined with the column in the middle of the good
grading. In the theorem the flow has to be constant on the columns up to the one of the indices of `𝔤𝔩(M|L)` (`IsFlow`).
Therefore the definition of the modules uses the first column for these indices. For irrational `Ψ` there is exactly one
isomorphism between the two algebras that maps the fields `J`, `T`, `V` to `J`, `T`, `V` (`hookBRSTEquivOfLt`,
`hookBRSTEquivOfLt_unique`), and through this isomorphism the module is a module of `Y_{L,M,N}[Ψ]`. Only this step of
the definition uses the condition on `Ψ`. Before this step the module is `flowLineCohomology`, a module over the algebra
`hookBRSTH0 p q Ψ` for the first column `q`, for every `Ψ` (`exists_flowLineCohomology_equiv_of_lt`,
`exists_flowLineCohomology_equiv_of_gt`).

*Proof of the theorem.* For `N > M` the statements are the theorems of `FlowLineTheorem`. For `N < M` these theorems,
for `1 - Ψ` in place of `Ψ`, give a module of plane partitions for the parameters `(1, Ψ - 1, -Ψ)`, the legs
`(νᵗ, m, lᵗ)` and the box `(L, N, M)`. The exchange of `ε₂` and `ε₃` exchanges the last two coordinates of the boxes,
and this turns it into the statement of the theorem. For `N = M` it is the theorem for two labels.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra W1Inf Hook

universe u

/-! ### The third label -/

section Labels

/-- **The flow of a Young diagram** `ν` with at most `n` columns: the numbers `g_0 ≤ g_1 ≤ ⋯ ≤ g_{n-1}`, where `g_i` is
the length of the column `n - 1 - i` of `ν`. -/
def columnFlow (n : ℕ) (ν : YoungDiagram) : Fin n → ℕ := fun i => ν.colLen (n - 1 - i)

/-- **The Young diagrams that are allowed as the third label** `ν` of a module of `Y_{L,M,N}[Ψ]`.

* For `M < N` the diagram has at most `N - M - 1` columns, or `M = 0` and it has at most `N` columns.
* For `N < M` it has at most `M - N - 1` rows, or `N = 0` and it has at most `M` rows.
* For `M = N` it is empty. -/
def IsFlowLabel (M N : ℕ) (ν : YoungDiagram) : Prop :=
  (M < N ∧ ((0, N - M - 1) ∉ ν ∨ (M = 0 ∧ (0, N) ∉ ν))) ∨
    (N < M ∧ ((M - N - 1, 0) ∉ ν ∨ (N = 0 ∧ (M, 0) ∉ ν))) ∨ (M = N ∧ ν = ⊥)

/-- The first one of `n ≥ 1` columns. -/
def firstColumn {n : ℕ} (h : 0 < n) : Fin n := ⟨0, h⟩

variable {M N n : ℕ} {ν : YoungDiagram}

/-- The numbers `g_0 ≤ ⋯ ≤ g_{n-1}` of a Young diagram are weakly increasing. -/
theorem monotone_columnFlow (n : ℕ) (ν : YoungDiagram) : Monotone (columnFlow n ν) := fun _ _ h =>
  ν.colLen_anti _ _ (Nat.sub_le_sub_left (Fin.le_def.mp h) _)

/-- **A Young diagram with at most `n` columns is the Young diagram of its flow** `g_0 ≤ ⋯ ≤ g_{n-1}`. -/
theorem flowDiagram_columnFlow (h : (0, n) ∉ ν) : flowDiagram (columnFlow n ν) = ν := by
  refine SetLike.ext fun x => YoungDiagram.mem_iff_lt_colLen.trans (Iff.trans ?_ YoungDiagram.mem_iff_lt_colLen.symm)
  obtain h1 | h1 := lt_or_ge x.2 n
  · have h2 := colLen_flowDiagram (monotone_columnFlow n ν) ⟨n - 1 - x.2, by omega⟩
    rw [columnFlow, show n - 1 - (n - 1 - x.2) = x.2 by omega] at h2
    rw [h2]
  · rw [colLen_flowDiagram_of_le _ h1]
    exact iff_of_false (Nat.not_lt_zero _) fun h2 =>
      h (ν.up_left_mem (Nat.zero_le _) h1 (YoungDiagram.mem_iff_lt_colLen.mpr h2))

/-- **The flow of a Young diagram is a flow of the Drinfeld–Sokolov reduction** for the first column, if the column
`n - 1` of the diagram is empty or if there are no even indices (`M = 0`). -/
theorem isFlow_columnFlow {I : Type*} [Fintype I] {p : I → Parity} (hn : 0 < n)
    (h : (0, n - 1) ∉ ν ∨ evenCount p = 0) : IsFlow p (firstColumn hn) (columnFlow n ν) where
  mono := monotone_columnFlow n ν
  const _ hi := congrArg _ (Fin.ext (Nat.le_zero.mp (Fin.le_def.mp hi)))
  inner := h.imp (fun h => Nat.eq_zero_of_not_pos fun h1 => h (YoungDiagram.mem_iff_lt_colLen.mpr h1))
    evenCount_eq_zero_iff.mp

/-- The empty Young diagram is always allowed. -/
theorem isFlowLabel_bot (M N : ℕ) : IsFlowLabel M N ⊥ := by
  rcases lt_trichotomy M N with h | h | h
  exacts [.inl ⟨h, .inl (YoungDiagram.notMem_bot _)⟩, .inr (.inr ⟨h, rfl⟩),
    .inr (.inl ⟨h, .inl (YoungDiagram.notMem_bot _)⟩)]

/-- **The exchange of `M` and `N`**: the diagram `νᵗ` is allowed for `(N, M)` if and only if `ν` is allowed for
`(M, N)`. -/
theorem isFlowLabel_transpose_iff : IsFlowLabel N M ν.transpose ↔ IsFlowLabel M N ν := by
  have h1 : ν.transpose = ⊥ ↔ ν = ⊥ := by rw [YoungDiagram.transpose_eq_iff_eq_transpose, transpose_bot]
  simp only [IsFlowLabel, YoungDiagram.mem_transpose, Prod.swap_prod_mk, h1, eq_comm (a := N)]
  tauto

/-- For `M < N` an allowed diagram has at most `N - M` columns, and the last one of them is empty, unless `M = 0`. -/
theorem IsFlowLabel.notMem_of_lt (hν : IsFlowLabel M N ν) (h : M < N) :
    (0, N - M) ∉ ν ∧ ((0, N - M - 1) ∉ ν ∨ M = 0) := by
  rcases hν with ⟨-, hν | ⟨rfl, hν⟩⟩ | ⟨h', -⟩ | ⟨h', -⟩
  · exact ⟨fun h1 => hν (ν.up_left_mem le_rfl (Nat.sub_le _ _) h1), .inl hν⟩
  · exact ⟨hν, .inr rfl⟩
  all_goals omega

/-- For `M = N` only the empty diagram is allowed. -/
theorem IsFlowLabel.eq_bot (hν : IsFlowLabel M N ν) (h : M = N) : ν = ⊥ := by
  rcases hν with ⟨h', -⟩ | ⟨h', -⟩ | ⟨-, h'⟩
  exacts [absurd h h'.ne, absurd h h'.ne', h']

/-- An allowed diagram does not contain the cell `(M, N)`. -/
theorem IsFlowLabel.notMem (hν : IsFlowLabel M N ν) : (M, N) ∉ ν := by
  rcases lt_trichotomy M N with h | h | h
  · exact fun h1 => (hν.notMem_of_lt h).1 (ν.up_left_mem (Nat.zero_le _) (Nat.sub_le _ _) h1)
  · exact hν.eq_bot h ▸ YoungDiagram.notMem_bot _
  · exact fun h1 => ((isFlowLabel_transpose_iff.mpr hν).notMem_of_lt h).1
      (YoungDiagram.mem_transpose.mpr (ν.up_left_mem (Nat.sub_le _ _) (Nat.zero_le _) h1))

/-- **The box `(L, M, N)` lies outside of the legs `(ν, l, mᵗ)`** if and only if `(M, N) ∉ ν`, `(N, L) ∉ l` and
`(M, L) ∉ m`. -/
theorem notMem_legs_transpose_iff {L : ℕ} {l m : YoungDiagram} :
    ![L, M, N] ∉ (legs ![ν, l, m.transpose]).boxes ↔ (M, N) ∉ ν ∧ (N, L) ∉ l ∧ (M, L) ∉ m :=
  notMem_legs_iff.trans (and_congr_right fun _ => and_congr_right fun _ => YoungDiagram.mem_transpose.not)

end Labels

/-! ### The definition -/

section Definition

variable {K : Type u} [Field K] [Algebra ℚ K]

/-- **The module with three labels of the reduction**, in a general form and for every `Ψ`: the cohomology
`flowLineCohomology q g Ψ ρ μ i` in the ghost number `i`, as a module over the BRST reduction `hookBRSTH0 p q Ψ`. The
labels are the representations `ρ` of `𝔤𝔩(M+n|L)` and `μ` of `𝔤𝔩(M|L)`, and the flow `g` of the Drinfeld–Sokolov
reduction. Here `p` are the parities of the indices of `𝔤𝔩(M|L)`, and `q` is their column. -/
def Hook.flowLineModule {I J J' : Type} [Fintype I] [DecidableEq I] {p : I → Parity} {n : ℕ} (q : Fin n)
    (g : Fin n → ℕ) (Ψ : K) (ρ : GlRep K (rowParity (n := n) p) J) (μ : GlRep K p J') (i : ℤ) :
    BundledVertexModule (⟨hookBRSTH0 p q Ψ⟩ : BundledVertexAlgebra K) :=
  letI := flowLineCohomologyModule q g Ψ ρ μ i
  ⟨flowLineCohomology q g Ψ ρ μ i⟩

variable {Ψ : K} (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ)

/-- **The module of `Y_{L,M,N}[Ψ]` with the three labels `ν`, `l`, `m`**, in the ghost number `i`, for irrational `Ψ`.
The Young diagram `l` is the label of a representation of `𝔤𝔩(N|L)`, `m` is the label of a representation of `𝔤𝔩(M|L)`,
and `ν` describes a modification of the Drinfeld–Sokolov reduction by a spectral flow.

* For `N > M` let `A^ν_l` be the Drinfeld–Sokolov reduction of the Weyl module `V^Ψ_l` of `V^Ψ(𝔤𝔩(N|L))` for a Jordan
  block of the size `n = N - M`, with the constraints `E_{i,i+1}(z) = z^{g_{i+1} - g_i}`, up to a sign, where `g_i` is
  the length of the column `n - 1 - i` of `ν`. The reduction of the algebra acts on `A^ν_l` by the modes for the
  spectral flow with the coweight `∑_i g_i E_ii`. The module is the BRST cohomology of `A^ν_l ⊗ V^{1-Ψ}_m ⊗ ghosts`
  relative to `𝔤𝔩(M|L)`. This is `flowLineCohomology` for the first column of the good grading.
* For `N < M` it is the BRST cohomology of `A^ν_m ⊗ V^Ψ_l ⊗ ghosts` relative to `𝔤𝔩(N|L)`. Here `A^ν_m` is the reduction
  of the Weyl module `V^{1-Ψ}_m` of `V^{1-Ψ}(𝔤𝔩(M|L))` for a Jordan block of the size `n = M - N`, with the same
  constraints, where `g_i` is the length of the row `n - 1 - i` of `ν`.
* For `N = M` it is the module `brstLine L M N Ψ l m i` with the labels `l` and `m`.

The labels have to satisfy `IsFlowLabel M N ν`, `(N, L) ∉ l` and `(M, L) ∉ m`. For other Young diagrams the definition
gives some module that does not correspond to the diagrams.

**Irrational `Ψ`.** The reduction with three labels is defined for every `Ψ`, and it is a module over the algebra
`hookBRSTH0` for the first column of the good grading. The algebra `Y_{L,M,N}[Ψ]` is defined with the column in the
middle. The assumption `hΨ` is used only for the isomorphism of these two algebras (`hookBRSTEquivOfLt`,
`hookBRSTEquivOfGt`), which maps `J`, `T`, `V` to `J`, `T`, `V`. See `exists_flowLineCohomology_equiv_of_lt` and
`exists_flowLineCohomology_equiv_of_gt`. -/
def brstFlowLine (L M N : ℕ) (ν l m : YoungDiagram) (i : ℤ) : BundledVertexModule (brstCorner L M N Ψ) :=
  if h : M < N then
    (flowLineModule (firstColumn (Nat.sub_pos_of_lt h)) (columnFlow (N - M) ν) Ψ
      (contraRep K (rowParity (blockParity M L)) l) (coRep K (blockParity M L) m) i).comap
        (hookBRSTEquivOfLt hΨ L h _).symm.hom
  else if h' : N < M then
    (flowLineModule (firstColumn (Nat.sub_pos_of_lt h')) (columnFlow (M - N) ν.transpose) (1 - Ψ)
      (contraRep K (rowParity (blockParity N L)) m) (coRep K (blockParity N L) l) i).comap
        (hookBRSTEquivOfGt hΨ L h' _).symm.hom
  else brstLine L M N Ψ l m i

variable (L : ℕ) {M N : ℕ} (ν l m : YoungDiagram) (i : ℤ)

/-- The definition of the module with three labels for `N > M`. -/
theorem brstFlowLine_of_lt (h : M < N) : brstFlowLine hΨ L M N ν l m i =
    (flowLineModule (firstColumn (Nat.sub_pos_of_lt h)) (columnFlow (N - M) ν) Ψ
      (contraRep K (rowParity (blockParity M L)) l) (coRep K (blockParity M L) m) i).comap
        (hookBRSTEquivOfLt hΨ L h _).symm.hom := dite_eq_left h

/-- The definition of the module with three labels for `N < M`. -/
theorem brstFlowLine_of_gt (h : N < M) : brstFlowLine hΨ L M N ν l m i =
    (flowLineModule (firstColumn (Nat.sub_pos_of_lt h)) (columnFlow (M - N) ν.transpose) (1 - Ψ)
      (contraRep K (rowParity (blockParity N L)) m) (coRep K (blockParity N L) l) i).comap
        (hookBRSTEquivOfGt hΨ L h _).symm.hom := (dite_eq_right h.not_gt).trans (dite_eq_left h)

/-- The definition of the module with three labels for `N = M`. -/
theorem brstFlowLine_of_eq (h : M = N) : brstFlowLine hΨ L M N ν l m i = brstLine L M N Ψ l m i :=
  (dite_eq_right h.not_lt).trans (dite_eq_right h.not_gt)

/-- **The module with three labels and the reduction, for `N > M`.** For irrational `Ψ` there is an isomorphism `g` from
the BRST reduction for the first column of the good grading to `Y_{L,M,N}[Ψ]` that maps `J`, `T`, `V` to `J`, `T`, `V`
and has the following property. For all Young diagrams `ν`, `l`, `m` and all ghost numbers `i` there is a linear
bijection `e` from the cohomology `flowLineCohomology` with the flow of `ν` and the representations for `l` and `m` to
the module `brstFlowLine hΨ L M N ν l m i` with `e(a₍ₖ₎u) = g(a)₍ₖ₎e(u)`. -/
theorem exists_flowLineCohomology_equiv_of_lt (h : M < N) :
    ∃ g : VertexAlgEquiv K (hookBRSTH0 (blockParity M L) (firstColumn (Nat.sub_pos_of_lt h)) Ψ)
        (brstCorner L M N Ψ).carrier,
      (∀ i, g (hookBRSTField (blockParity M L) _ (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) i) =
        brstField L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) i) ∧
      ∀ (ν l m : YoungDiagram) (i : ℤ),
        letI ρ := contraRep K (rowParity (n := N - M) (blockParity M L)) l
        letI μ := coRep K (blockParity M L) m
        letI := flowLineCohomologyModule (firstColumn (Nat.sub_pos_of_lt h)) (columnFlow (N - M) ν) Ψ ρ μ i
        ∃ e : flowLineCohomology (firstColumn (Nat.sub_pos_of_lt h)) (columnFlow (N - M) ν) Ψ ρ μ i ≃ₗ[K]
            (brstFlowLine hΨ L M N ν l m i).carrier,
          ∀ (k : ℤ) (a : hookBRSTH0 (blockParity M L) (firstColumn (Nat.sub_pos_of_lt h)) Ψ)
            (u : flowLineCohomology (firstColumn (Nat.sub_pos_of_lt h)) (columnFlow (N - M) ν) Ψ ρ μ i),
            e (VertexModule.act (R := K) k a u) = VertexModule.act (R := K) k (g a) (e u) :=
  ⟨hookBRSTEquivOfLt hΨ L h _, hookBRSTEquivOfLt_field hΨ L h _, fun ν l m i =>
    BundledVertexModule.exists_equiv_comap_symm _ _ (brstFlowLine_of_lt hΨ L ν l m i h)⟩

/-- **The module with three labels and the reduction, for `N < M`.** This is the statement of
`exists_flowLineCohomology_equiv_of_lt` for `1 - Ψ`, the transposed diagram `νᵗ`, the representation of `𝔤𝔩(M|L)` for
`m` in the numerator, and the representation of `𝔤𝔩(N|L)` for `l` in the denominator. -/
theorem exists_flowLineCohomology_equiv_of_gt (h : N < M) :
    ∃ g : VertexAlgEquiv K (hookBRSTH0 (blockParity N L) (firstColumn (Nat.sub_pos_of_lt h)) (1 - Ψ))
        (brstCorner L M N Ψ).carrier,
      (∀ i, g (hookBRSTField (blockParity N L) _ (ne_zero_of_irrational (one_sub_irrational hΨ))
        (ne_one_of_irrational (one_sub_irrational hΨ)) i) =
          brstField L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) i) ∧
      ∀ (ν l m : YoungDiagram) (i : ℤ),
        letI ρ := contraRep K (rowParity (n := M - N) (blockParity N L)) m
        letI μ := coRep K (blockParity N L) l
        letI g₁ := columnFlow (M - N) ν.transpose
        letI := flowLineCohomologyModule (firstColumn (Nat.sub_pos_of_lt h)) g₁ (1 - Ψ) ρ μ i
        ∃ e : flowLineCohomology (firstColumn (Nat.sub_pos_of_lt h)) g₁ (1 - Ψ) ρ μ i ≃ₗ[K]
            (brstFlowLine hΨ L M N ν l m i).carrier,
          ∀ (k : ℤ) (a : hookBRSTH0 (blockParity N L) (firstColumn (Nat.sub_pos_of_lt h)) (1 - Ψ))
            (u : flowLineCohomology (firstColumn (Nat.sub_pos_of_lt h)) g₁ (1 - Ψ) ρ μ i),
            e (VertexModule.act (R := K) k a u) = VertexModule.act (R := K) k (g a) (e u) :=
  ⟨hookBRSTEquivOfGt hΨ L h _, hookBRSTEquivOfGt_field hΨ L h _, fun ν l m i =>
    BundledVertexModule.exists_equiv_comap_symm _ _ (brstFlowLine_of_gt hΨ L ν l m i h)⟩

end Definition

/-! ### The theorem for irrational `Ψ` -/

section Main

variable {K : Type u} [Field K] [Algebra ℚ K] {Ψ : K} (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) {L M N : ℕ}
  {ν l m : YoungDiagram}

/-- **The cohomology that defines the modules with three labels vanishes in all ghost numbers except zero**, for
irrational `Ψ` and for all allowed diagrams `ν`. -/
theorem subsingleton_brstFlowLine (hν : IsFlowLabel M N ν) (l m : YoungDiagram) {i : ℤ} (hi : i ≠ 0) :
    Subsingleton (brstFlowLine hΨ L M N ν l m i).carrier := by
  rcases lt_trichotomy M N with h | h | h
  · rw [brstFlowLine_of_lt hΨ L ν l m i h]
    refine flowLineCohomology_eq_zero hΨ _ (isFlow_columnFlow _ ?_) (isIrreducible_coRep K _ _) hi
    rw [evenCount_blockParity]
    exact (hν.notMem_of_lt h).2
  · rw [brstFlowLine_of_eq hΨ L ν l m i h]
    exact subsingleton_brstLine hΨ L M N l m hi
  · rw [brstFlowLine_of_gt hΨ L ν l m i h]
    refine flowLineCohomology_eq_zero (one_sub_irrational hΨ) _ (isFlow_columnFlow _ ?_) (isIrreducible_coRep K _ _) hi
    rw [evenCount_blockParity]
    exact ((isFlowLabel_transpose_iff.mpr hν).notMem_of_lt h).2

/-- **The modules with three labels are modules of plane partitions**, written with the predicate for modules of
`Y_{L,M,N}[Ψ]` (`IsCornerPlanePartitionModule`). By definition this is the statement of
`isPlanePartitionModule_brstFlowLine`. -/
theorem isCornerPlanePartitionModule_brstFlowLine (hν : IsFlowLabel M N ν) (hl : (N, L) ∉ l) (hm : (M, L) ∉ m) :
    IsCornerPlanePartitionModule hΨ L M N ![ν, l, m.transpose] (brstFlowLine hΨ L M N ν l m 0).carrier := by
  rcases lt_trichotomy M N with h | h | h
  · refine isCornerPlanePartitionModule_of_comap hΨ (brstFlowLine_of_lt hΨ L ν l m 0 h)
      (hookBRSTEquivOfLt_field hΨ L h _) (N' := ![oddCount (blockParity M L), evenCount (blockParity M L),
        evenCount (blockParity M L) + (N - M)]) ?_ fun φ hφ => ?_
    · rw [evenCount_blockParity, oddCount_blockParity, Nat.add_sub_cancel' h.le]
    · have h1 := isPlanePartitionModule_flowLineCohomology (l := l) hΨ
        (isFlow_columnFlow (Nat.sub_pos_of_lt h) (by rw [evenCount_blockParity]; exact (hν.notMem_of_lt h).2))
        (isContravariant_contraRep K (by rwa [inHook_rowParity, Nat.add_sub_cancel' h.le]))
        (isCovariant_coRep K (inHook_blockParity.mpr hm)) hφ
      rwa [flowDiagram_columnFlow (hν.notMem_of_lt h).1] at h1
  · rw [brstFlowLine_of_eq hΨ L ν l m 0 h, hν.eq_bot h]
    exact isPlanePartitionModule_brstLine hΨ hl hm
  · have hν' := (isFlowLabel_transpose_iff.mpr hν).notMem_of_lt h
    refine isCornerPlanePartitionModule_of_comap hΨ (brstFlowLine_of_gt hΨ L ν l m 0 h)
      (hookBRSTEquivOfGt_field hΨ L h _) (N' := ![oddCount (blockParity N L),
        evenCount (blockParity N L) + (M - N), evenCount (blockParity N L)]) ?_ fun φ hφ => ?_
    · rw [evenCount_blockParity, oddCount_blockParity, Nat.add_sub_cancel' h.le]
    · have h1 := isPlanePartitionModule_flowLineCohomology_one_sub (m := m) hΨ
        (isFlow_columnFlow (Nat.sub_pos_of_lt h) (by rw [evenCount_blockParity]; exact hν'.2))
        (isContravariant_contraRep K (by rwa [inHook_rowParity, Nat.add_sub_cancel' h.le]))
        (isCovariant_coRep K (inHook_blockParity.mpr hl)) hφ
      rwa [flowDiagram_columnFlow hν'.1, YoungDiagram.transpose_transpose] at h1

/-- **The modules of `Y_{L,M,N}[Ψ]` with three labels are modules of plane partitions.** Let `Ψ` be irrational, let `L`,
`M`, `N` be arbitrary natural numbers, and let `ν`, `l`, `m` be Young diagrams such that `ν` is allowed
(`IsFlowLabel M N ν`), `(N, L) ∉ l` and `(M, L) ∉ m`. The algebra `W_{1+∞}` with the parameters `(1, -Ψ, Ψ - 1)` acts on
the module `brstFlowLine hΨ L M N ν l m 0` through the homomorphism `brstHom` onto `Y_{L,M,N}[Ψ]`. The module is
generated by a highest weight vector, and it has a basis of joint eigenvectors of the `ψ_n` that is labelled by the
plane partitions with the asymptotic Young diagrams `(ν, l, mᵗ)` that do not contain the box `(L, M, N)`. The
eigenvalues are those of the plane partitions (`IsPlanePartitionModule`). -/
theorem isPlanePartitionModule_brstFlowLine (hν : IsFlowLabel M N ν) (hl : (N, L) ∉ l) (hm : (M, L) ∉ m) :
    letI := VertexModule.comap (M := (brstFlowLine hΨ L M N ν l m 0).carrier) (brstHom hΨ L M N)
    IsPlanePartitionModule 1 (-Ψ) (brstLevel L M N Ψ) ![ν, l, m.transpose] ![L, M, N]
      (brstFlowLine hΨ L M N ν l m 0).carrier :=
  isCornerPlanePartitionModule_brstFlowLine hΨ hν hl hm

/-- **The algebra `Y_{L,M,N}[Ψ]` acts faithfully on the modules with three labels**, for irrational `Ψ` and all allowed
labels: only the element zero of the algebra acts by zero. -/
theorem annihilator_brstFlowLine (hν : IsFlowLabel M N ν) (hl : (N, L) ∉ l) (hm : (M, L) ∉ m) :
    VertexModule.annihilator K (brstCorner L M N Ψ).carrier (brstFlowLine hΨ L M N ν l m 0).carrier = ⊥ :=
  (isCornerPlanePartitionModule_brstFlowLine hΨ hν hl hm).annihilator_eq_bot

/-- **Without a modification of the Drinfeld–Sokolov reduction**, that is, for `ν = ∅`, the module with three labels is
the module `brstLine L M N Ψ l m i` with the labels `l` and `m`, for irrational `Ψ`, for all `l` and `m` with
`(N, L) ∉ l` and `(M, L) ∉ m`, and in every ghost number `i`. -/
theorem exists_brstFlowLine_bot_equiv (hl : (N, L) ∉ l) (hm : (M, L) ∉ m) (i : ℤ) :
    ∃ e : (brstFlowLine hΨ L M N ⊥ l m i).carrier ≃ₗ[K] (brstLine L M N Ψ l m i).carrier,
      VertexModule.IsHom K (brstCorner L M N Ψ).carrier e.toLinearMap := by
  by_cases hi : i = 0
  · subst hi
    exact (isCornerPlanePartitionModule_brstFlowLine hΨ (isFlowLabel_bot M N) hl hm).exists_linearEquiv
      (isCornerPlanePartitionModule_brstLine hΨ hl hm)
  · have := subsingleton_brstFlowLine hΨ (L := L) (isFlowLabel_bot M N) l m hi
    have := subsingleton_brstLine hΨ L M N l m hi
    exact ⟨LinearEquiv.ofSubsingleton _ _, fun _ _ _ => Subsingleton.elim _ _⟩

end Main

end W1Infinity.BRST
