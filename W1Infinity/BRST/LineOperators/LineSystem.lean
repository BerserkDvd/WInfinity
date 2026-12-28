module

public import W1Infinity.BRST.LineOperators.LineFamily

import W1Infinity.BRST.CornerQuotient
import W1Infinity.BRST.LineOperators.Blocks.BlockRestriction
import W1Infinity.BRST.LineOperators.OneIndex.BosonModules
import W1Infinity.BRST.Representations.GlPairing
import W1Infinity.BRST.Representations.GlRow
import W1Infinity.BRST.LineOperators.Weights.LineBoundsCount
import W1Infinity.BRST.LineOperators.LeadingTerms.LineNonvanishing
import W1Infinity.BRST.LineOperators.OddElement.OddNonvanishing
import W1Infinity.BRST.LineOperators.OneIndex.OneIndexModules
import W1Infinity.BRST.LineOperators.Columns.RemoveColumn
import W1Infinity.BRST.LineOperators.Blocks.RowEmbedding

/-!
# The line spaces are related by restriction maps

Let `Ψ` be irrational. The file `W1Infinity.Boxes.LineAssembly` contains an induction that identifies the members of a
family of modules of `W_{1+∞}` with modules of plane partitions. This file proves that the family of the line spaces
`lineSpace₀ hΨ M L l m` (`N = M`) and `lineSpace hΨ n q M L l m` (`N = M + n + 1`, column `q ≤ n`) satisfies its
assumptions (`isLineSystem_lineSpace`). The labels `l` and `m` are Young diagrams in the hooks: `(M, L)` is not a cell
of `m`, and `(M, L)` or `(M + n + 1, L)`, respectively, is not a cell of `l`.

* **The levels** belong to the boxes `(L, M, M)` and `(L, M, M + n + 1)` (`sigma₃_mul_lineLevel₀`,
  `sigma₃_mul_lineLevel`).
* **Upper bounds** (`isBounded_lineSpace₀`, `isBounded_lineSpace`): the eigenspaces of `L₀` on the line spaces are not
  larger than those for the module of the plane partitions with the legs `(∅, l, mᵗ)` that do not contain the box.
* **The line spaces are not zero** (`nontrivial_lineSpace₀`, `nontrivial_lineSpace`).
* **One index** (`isTightModule_lineSpace_boson`, `isTightModule_lineSpace₀_even`, `isTightModule_lineSpace₀_odd`): for
  `N = 1`, `M = L = 0`, and for `N = M`, `M + L = 1`, the line spaces are the irreducible modules for the legs
  `(∅, l, mᵗ)`. `isTightModule_matterLine_unique` and `Hook.isTightModule_hookLine_boson` are the statements for
  arbitrary representations of the contravariant types `l` and `m` with finite bases.
* **Two blocks** (`embedsInTensor_lineSpace₀_blocks`): for `M = M₁ + M₂`, `L = L₁ + L₂` the line space for `N = M`
  embeds into the tensor product of the line spaces for `(M₁|L₁)` and `(M₂|L₂)`.
* **The first row** (`embedsInTensor_lineSpace_firstRow₀`, `embedsInTensor_lineSpace_firstRow`): suppose that `q` is not
  the last column, or that there is only one column. Then the last column can be removed. The line space embeds into the
  tensor product of the line space for one free boson and of the line space with one column less. The label of the free
  boson is the first row of `l`, and the remaining rows are the first label of the other factor.
* **The last row** (`embedsInTensor_lineSpace_lastRow`): suppose that `q` is not the first column. Then the first column
  can be removed. The line space embeds into the tensor product of the line space with one column less and of the line
  space for one free boson. The label of the free boson consists of the cells of `l` in the row `N - 1` and in the
  columns `≥ L`, where rows and columns are counted from zero. The other cells of `l` are the first label of the other
  factor.
* **An odd nilpotent element** (`hasNonzeroHom_lineSpace_reduction`): for `N > M` there is a homomorphism different from
  zero from the line space for `(M+k|L+k)` to the line space for `(M|L)` with the same labels, the same number of
  columns and the same column `q`.

*Proofs.* The theorems on the restriction maps and on the dimensions are proved in the other files of this directory for
arbitrary sets of indices and for arbitrary representations of the given types. Here they are applied to the chosen
representations. An embedding of line spaces for other representations is an embedding of the members of the family,
because the line spaces depend only on the numbers of the indices and on the Young diagrams
(`isomorphicModules_lineSpace₀`, `isomorphicModules_lineSpace`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Fock VertexSuperAlgebra LinearOPE W1Inf
open W1Infinity.Algebra hiding invFact
open Hook (hookLine hookLineAct hookCoset hookField hookLevel hookBox rowParity)

/-! ### One index -/

section OneIndex

variable {K : Type*} [Field K] [Algebra ℚ K] {Ψ ψ : K} (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) {l m : YoungDiagram}
  {I J J' : Type*} [Fintype I] [DecidableEq I] [Finite J'] {p : I → Parity} {σ : GlRep K p J'}
include hΨ

/-- **The line spaces for `N = M` and one index.** Let `Ψ` be irrational, and let `ρ`, `σ` be representations of
`𝔤𝔩(1|0)` or `𝔤𝔩(0|1)` of the contravariant types `l` and `m`. Then the line space is an irreducible module of
`W_{1+∞}`, and it contains a highest weight vector with the function of the legs `(∅, l, mᵗ)`. -/
theorem isTightModule_matterLine_unique [Unique I] {ρ : GlRep K p J}
    {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (cornerCoset p Ψ).carrier} (hφ : IsCosetHom φ) (hρ : ρ.IsContravariant l)
    (hσ : σ.IsContravariant m) :
    letI := matterLineAct ρ σ φ
    IsTightModule 1 (-Ψ) ψ ![⊥, l, m.transpose] (cosetBox p) (matterLine Ψ ρ σ) := by
  let := matterLineAct ρ σ φ
  have hψ := hφ.level_eq hΨ
  obtain ⟨Φ, ω, h1, h2, h3, -, h4⟩ := isIrreducible_matterLine_unique φ hΨ hψ hφ.1 hφ.2.1 hφ.2.2 hρ hσ
    (isBounded_matterLine_of_contravariant φ hΨ hψ hφ.2.1 hρ hσ)
  refine ⟨sigma₃_mul_level (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) hψ,
    isTight_of_eq_zero (cosetBox_notMem_legs hρ hσ) ?_, h4, Φ, h1, ω, h2, h3⟩
  -- one of the numbers `M` and `L` is zero
  cases hp : p default
  · exact ⟨0, by simp [cosetBox, oddCount, hp]⟩
  · exact ⟨1, by simp [cosetBox, evenCount, hp]⟩

/-- **The line spaces for one free boson.** Let `Ψ` be irrational, `N = 1` and `M = L = 0`. Let `ρ` be a representation
of `𝔤𝔩(1|0)` of the contravariant type `l`, a Young diagram with at most one row, and let `σ` be a representation of
`𝔤𝔩(0|0)` of the contravariant type `m`, which implies `m = ∅`. Then the line space is an irreducible module of
`W_{1+∞}`, and it contains a highest weight vector with the function of the legs `(∅, l, ∅)`. -/
theorem Hook.isTightModule_hookLine_boson [IsEmpty I] {q : Fin 1} {ρ : GlRep K (rowParity (n := 1) p) J}
    {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (hookCoset p q Ψ).carrier}
    (hφ : ∀ i, (φ (W1Inf.lowSpin 1 (-Ψ) ψ i)).1 = hookField p q Ψ i) (hρ : ρ.IsContravariant l)
    (hσ : σ.IsContravariant m) :
    letI := hookLineAct ρ φ σ
    IsTightModule 1 (-Ψ) ψ ![⊥, l, m.transpose] (hookBox p 1) (hookLine q Ψ ρ σ) := by
  obtain rfl := Hook.level_eq_hookLevel hΨ hφ
  let := hookLineAct ρ φ σ
  obtain ⟨Φ, ω, h1, h2, h3, -, h4⟩ := Hook.isIrreducible_hookLine_boson φ hΨ (hφ 0) (hφ 1) hρ hσ
    (Hook.isBounded_hookLine_of_contravariant φ hΨ (hφ 1) hρ hσ)
  exact ⟨Hook.sigma₃_mul_hookLevel p 1 (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ),
    isTight_of_eq_zero (hookBox_notMem_legs hρ hσ) ⟨0, by simp [hookBox, oddCount]⟩, h4, Φ, h1, ω, h2, h3⟩

end OneIndex

variable {K : Type*} [Field K] [Algebra ℚ K] {Ψ : K} (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) {M L : ℕ}
  {l m : YoungDiagram}

/-! ### Levels, bounds and base modules of the family -/

section Family

include hΨ in
/-- The level `lineLevel₀ Ψ M L` belongs to the box `N = (L, M, M)`: `σ₃ψ + h_N = 0`. -/
theorem sigma₃_mul_lineLevel₀ (M L : ℕ) : sigma₃ 1 (-Ψ) * lineLevel₀ Ψ M L + boxWeight 1 (-Ψ) ![L, M, M] = 0 :=
  boxLevel_spec (linearIndependent_of_irrational hΨ) _

include hΨ in
/-- The level `lineLevel Ψ n M L` belongs to the box `N = (L, M, M + n + 1)`: `σ₃ψ + h_N = 0`. -/
theorem sigma₃_mul_lineLevel (n M L : ℕ) :
    sigma₃ 1 (-Ψ) * lineLevel Ψ n M L + boxWeight 1 (-Ψ) ![L, M, M + (n + 1)] = 0 :=
  boxLevel_spec (linearIndependent_of_irrational hΨ) _

/-- **The line spaces for `N = M` are bounded** by the plane partitions with the legs `(∅, l, mᵗ)` that do not contain
the box `(L, M, M)`. -/
theorem isBounded_lineSpace₀ (hl : (M, L) ∉ l) (hm : (M, L) ∉ m) :
    IsBounded 1 (-Ψ) (lineLevel₀ Ψ M L) ![⊥, l, m.transpose] ![L, M, M] (lineSpace₀ hΨ M L l m) := by
  have h := isCosetHom_lineHom₀ hΨ M L
  rw [← cosetBox_blockParity M L]
  exact isBounded_matterLine_of_contravariant (lineHom₀ hΨ M L) hΨ (h.level_eq hΨ) h.2.1
    (isContravariant_contraRep K (inHook_blockParity.mpr hl)) (isContravariant_contraRep K (inHook_blockParity.mpr hm))

include hΨ in
/-- The bound for `N = M + n` and `ρ`, `σ` of contravariant types `l`, `m`, if the level is an arbitrary expression. -/
private theorem isBounded_hookLine {I J J' : Type*} [Fintype I] [DecidableEq I] [Finite J'] {n : ℕ} {p : I → Parity}
    {q : Fin n} {ρ : GlRep K (rowParity (n := n) p) J} {σ : GlRep K p J'} {ψ : K}
    {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (hookCoset p q Ψ).carrier}
    (hφ : ∀ i, (φ (W1Inf.lowSpin 1 (-Ψ) ψ i)).1 = hookField p q Ψ i) (hρ : ρ.IsContravariant l)
    (hσ : σ.IsContravariant m) : letI := hookLineAct ρ φ σ
      IsBounded 1 (-Ψ) ψ ![⊥, l, m.transpose] (hookBox p n) (hookLine q Ψ ρ σ) := by
  obtain rfl := Hook.level_eq_hookLevel hΨ hφ
  exact Hook.isBounded_hookLine_of_contravariant φ hΨ (hφ 1) hρ hσ

/-- **The line spaces for `N = M + n + 1` are bounded** by the plane partitions with the legs `(∅, l, mᵗ)` that do not
contain the box `(L, M, M + n + 1)`. -/
theorem isBounded_lineSpace {n : ℕ} (q : Fin (n + 1)) (hl : (M + (n + 1), L) ∉ l) (hm : (M, L) ∉ m) :
    IsBounded 1 (-Ψ) (lineLevel Ψ n M L) ![⊥, l, m.transpose] ![L, M, M + (n + 1)] (lineSpace hΨ n q M L l m) := by
  rw [← hookBox_blockParity M L]
  exact isBounded_hookLine hΨ (lineHom_lowSpin hΨ n q M L) (isContravariant_contraRep K (inHook_rowParity.mpr hl))
    (isContravariant_contraRep K (inHook_blockParity.mpr hm))

/-- **The line spaces for `N = M` are not zero.** -/
theorem nontrivial_lineSpace₀ (hl : (M, L) ∉ l) (hm : (M, L) ∉ m) : Nontrivial (lineSpace₀ hΨ M L l m) :=
  Submodule.nontrivial_iff_ne_bot.mpr (matterLine_ne_bot hΨ
    (isContravariant_contraRep K (inHook_blockParity.mpr hl)) (isContravariant_contraRep K (inHook_blockParity.mpr hm)))

/-- **The line spaces for `N = M + n + 1` are not zero.** -/
theorem nontrivial_lineSpace {n : ℕ} (q : Fin (n + 1)) (hl : (M + (n + 1), L) ∉ l) (hm : (M, L) ∉ m) :
    Nontrivial (lineSpace hΨ n q M L l m) :=
  Submodule.nontrivial_iff_ne_bot.mpr (hookLine_ne_bot q hΨ
    (isContravariant_contraRep K (inHook_rowParity.mpr hl)) (isContravariant_contraRep K (inHook_blockParity.mpr hm)))

/-- **The base module for `N = 1`, `M = L = 0`.** Let `l` be a Young diagram with at most one row. The line space is
irreducible, and it contains a highest weight vector with the function of the legs `(∅, l, ∅)`. -/
theorem isTightModule_lineSpace_boson (hl : (1, 0) ∉ l) :
    IsTightModule 1 (-Ψ) (lineLevel Ψ 0 0 0) ![⊥, l, (⊥ : YoungDiagram).transpose] ![0, 0, 1]
      (lineSpace hΨ 0 0 0 0 l ⊥) := by
  have : IsEmpty (Fin (0 + 0)) := inferInstanceAs (IsEmpty (Fin 0))
  have hl' : (0 + 1, 0) ∉ l := hl
  have h := Hook.isTightModule_hookLine_boson hΨ (lineHom_lowSpin hΨ 0 0 0 0)
    (isContravariant_contraRep K (inHook_rowParity.mpr hl'))
    (isContravariant_contraRep K (inHook_blockParity.mpr (YoungDiagram.notMem_bot _)))
  rwa [hookBox_blockParity] at h

/-- **The base module for `N = M = 1`, `L = 0`.** Let `l` and `m` be Young diagrams with at most one row. The line space
is irreducible, and it contains a highest weight vector with the function of the legs `(∅, l, mᵗ)`. -/
theorem isTightModule_lineSpace₀_even (hl : (1, 0) ∉ l) (hm : (1, 0) ∉ m) :
    IsTightModule 1 (-Ψ) (lineLevel₀ Ψ 1 0) ![⊥, l, m.transpose] ![0, 1, 1] (lineSpace₀ hΨ 1 0 l m) := by
  have : Unique (Fin (1 + 0)) := inferInstanceAs (Unique (Fin 1))
  have h := isTightModule_matterLine_unique hΨ (isCosetHom_lineHom₀ hΨ 1 0)
    (isContravariant_contraRep K (inHook_blockParity.mpr hl)) (isContravariant_contraRep K (inHook_blockParity.mpr hm))
  rwa [cosetBox_blockParity] at h

/-- **The base module for `N = M = 0`, `L = 1`.** Let `l` and `m` be Young diagrams with at most one column. The line
space is irreducible, and it contains a highest weight vector with the function of the legs `(∅, l, mᵗ)`. -/
theorem isTightModule_lineSpace₀_odd (hl : (0, 1) ∉ l) (hm : (0, 1) ∉ m) :
    IsTightModule 1 (-Ψ) (lineLevel₀ Ψ 0 1) ![⊥, l, m.transpose] ![1, 0, 0] (lineSpace₀ hΨ 0 1 l m) := by
  have : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
  have h := isTightModule_matterLine_unique hΨ (isCosetHom_lineHom₀ hΨ 0 1)
    (isContravariant_contraRep K (inHook_blockParity.mpr hl)) (isContravariant_contraRep K (inHook_blockParity.mpr hm))
  rwa [cosetBox_blockParity] at h

end Family

/-! ### The restriction maps -/

section Maps

/-- The trivial representation is of contravariant type `∅`. -/
private theorem exists_isContravariant_bot (K : Type*) [Field K] [CharZero K] {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → Parity) : ∃ σ : GlRep K p Unit, σ.IsContravariant ⊥ := ⟨_, (GlRep.isCovariant_trivialRep K p).dual⟩

/-- The hook condition for the first row of a Young diagram. -/
private theorem inHook_firstRow (l : YoungDiagram) :
    InHook (rowParity (n := 0 + 1) (blockParity 0 0)) (outerPart l 1 0) :=
  inHook_rowParity.mpr fun h => (mem_outerPart.mp h).2 ⟨le_rfl, le_rfl⟩

/-- **The restriction to two blocks.** Let `M = M₁ + M₂` and `L = L₁ + L₂`. The line space for `N = M` with the labels
`l`, `m` embeds into the tensor product of the line spaces for `(M₁|L₁)` and `(M₂|L₂)`. The labels of the second factor
consist of the cells of `l` and `m` with row `≥ M₁` and column `≥ L₁`, moved by `-(M₁, L₁)`. The labels of the first
factor consist of the remaining cells. -/
theorem embedsInTensor_lineSpace₀_blocks {M₁ L₁ M₂ L₂ : ℕ} (hM : M₁ + M₂ = M) (hL : L₁ + L₂ = L) (hl : (M, L) ∉ l)
    (hm : (M, L) ∉ m) :
    EmbedsInTensor 1 (-Ψ) (lineLevel₀ Ψ M L) (lineLevel₀ Ψ M₁ L₁) (lineLevel₀ Ψ M₂ L₂) (lineSpace₀ hΨ M L l m)
      (lineSpace₀ hΨ M₁ L₁ (outerPart l M₁ L₁) (outerPart m M₁ L₁))
      (lineSpace₀ hΨ M₂ L₂ (innerPart l M₁ L₁) (innerPart m M₁ L₁)) := by
  have hε := linearIndependent_of_irrational hΨ
  subst hM hL
  -- the indices of the two blocks
  let p₁ := blockParity M₁ L₁
  let p₂ := blockParity M₂ L₂
  have h1 : evenCount p₁ = M₁ := evenCount_blockParity M₁ L₁
  have h2 : oddCount p₁ = L₁ := oddCount_blockParity M₁ L₁
  have h3 : evenCount (Sum.elim p₁ p₂) = M₁ + M₂ :=
    (evenCount_sum p₁ p₂).trans (congrArg₂ _ h1 (evenCount_blockParity M₂ L₂))
  have h4 : oddCount (Sum.elim p₁ p₂) = L₁ + L₂ :=
    (oddCount_sum p₁ p₂).trans (congrArg₂ _ h2 (oddCount_blockParity M₂ L₂))
  -- the representations
  have hp : ∀ {l : YoungDiagram}, (M₁ + M₂, L₁ + L₂) ∉ l → InHook (Sum.elim p₁ p₂) l := fun h => by
    rwa [inHook_iff, h3, h4]
  have ho : ∀ l : YoungDiagram, InHook p₁ (outerPart l M₁ L₁) := fun l =>
    inHook_blockParity.mpr fun h => (mem_outerPart.mp h).2 ⟨le_rfl, le_rfl⟩
  have hi : ∀ {l : YoungDiagram}, (M₁ + M₂, L₁ + L₂) ∉ l → InHook p₂ (innerPart l M₁ L₁) := fun h =>
    inHook_blockParity.mpr fun h' => h (by have := mem_innerPart.mp h'; rwa [Nat.add_comm M₂, Nat.add_comm L₂] at this)
  have hρ := isContravariant_contraRep K (hp hl)
  have hσ := isContravariant_contraRep K (hp hm)
  have hρ₁ := isContravariant_contraRep K (ho l)
  have hσ₁ := isContravariant_contraRep K (ho m)
  have hρ₂ := isContravariant_contraRep K (hi hl)
  have hσ₂ := isContravariant_contraRep K (hi hm)
  -- the homomorphisms from `W_{1+∞}`
  obtain ⟨φ₁, hφ₁, -⟩ := exists_cosetHom_ker p₁ hΨ hε rfl
  obtain ⟨φ₂, hφ₂, -⟩ := exists_cosetHom_ker p₂ hΨ hε rfl
  obtain ⟨φ, hφ, -⟩ := exists_cosetHom_ker (Sum.elim p₁ p₂) hΨ hε
    (ψ := -(sdim K p₁) / (Ψ * (Ψ - 1)) + -(sdim K p₂) / (Ψ * (Ψ - 1))) (by
      rw [← add_div, ← neg_add]
      exact congrArg (fun x => -x / _) (Fintype.sum_sum_type fun a => sgn K (Sum.elim p₁ p₂ a)).symm)
  obtain ⟨g, hi, hg⟩ := exists_matterLine_blocks_of_isContravariant (p := Sum.elim p₁ p₂) (e := Equiv.refl _) hΨ
    (fun _ => rfl) hρ (by rwa [h1, h2]) (by rwa [h1, h2]) hσ (by rwa [h1, h2]) (by rwa [h1, h2]) hφ hφ₁ hφ₂ rfl rfl
  let := matterLineAct (contraRep K (Sum.elim p₁ p₂) l) (contraRep K (Sum.elim p₁ p₂) m) φ
  let := matterLineAct (contraRep K p₁ (outerPart l M₁ L₁)) (contraRep K p₁ (outerPart m M₁ L₁)) φ₁
  let := matterLineAct (contraRep K p₂ (innerPart l M₁ L₁)) (contraRep K p₂ (innerPart m M₁ L₁)) φ₂
  exact (EmbedsInTensor.of_isHom hg hi).congr (isomorphicModules_lineSpace₀ hΨ h3 h4 hρ hσ hφ)
    (isomorphicModules_lineSpace₀ hΨ h1 h2 hρ₁ hσ₁ hφ₁) (isomorphicModules_lineSpace₀ hΨ (evenCount_blockParity M₂ L₂)
      (oddCount_blockParity M₂ L₂) hρ₂ hσ₂ hφ₂)

/-- **The first row, for `N = M + 1`.** The line space for `N = M + 1` with the labels `l`, `m` embeds into the tensor
product of two line spaces. The first one is the line space for one free boson (`N = 1`, `M = L = 0`), with the first
row of `l` as label. The second one is the line space for `N = M`, with the remaining rows of `l` and `m` as labels. -/
theorem embedsInTensor_lineSpace_firstRow₀ (hl : (M + 1, L) ∉ l) (hm : (M, L) ∉ m) :
    EmbedsInTensor 1 (-Ψ) (lineLevel Ψ 0 M L) (lineLevel Ψ 0 0 0) (lineLevel₀ Ψ M L) (lineSpace hΨ 0 0 M L l m)
      (lineSpace hΨ 0 0 0 0 (outerPart l 1 0) ⊥) (lineSpace₀ hΨ M L (innerPart l 1 0) m) := by
  have : CharZero K := algebraRat.charZero K
  have : IsEmpty (Fin (0 + 0)) := inferInstanceAs (IsEmpty (Fin 0))
  have hε := linearIndependent_of_irrational hΨ
  let p := blockParity M L
  let p₀ := blockParity 0 0
  -- the representations
  have hρ := isContravariant_contraRep K (p := rowParity (n := 0 + 1) p) (inHook_rowParity.mpr hl)
  have hσ := isContravariant_contraRep K (p := p) (inHook_blockParity.mpr hm)
  have hρ₁ := isContravariant_contraRep K (inHook_firstRow l)
  have hρ₂ := isContravariant_contraRep K (p := p) (l := innerPart l 1 0)
    (inHook_blockParity.mpr fun h => hl (mem_innerPart.mp h))
  obtain ⟨σ₀, hσ₀⟩ := exists_isContravariant_bot K p₀
  -- the homomorphisms from `W_{1+∞}`
  obtain ⟨φ₁, hφ₁, -⟩ := Hook.exists_hookHom p₀ (0 : Fin 1) hΨ hε rfl
  obtain ⟨φ₂, hφ₂, -⟩ := exists_cosetHom_ker p hΨ hε rfl
  obtain ⟨φ, hφ, -⟩ := Hook.exists_hookHom p (0 : Fin 1) hΨ hε
    (ψ := hookLevel p₀ 1 Ψ + -(sdim K p) / (Ψ * (Ψ - 1))) (by
      rw [hookLevel, hookLevel, show sdim K p₀ = 0 from Finset.sum_of_isEmpty _]
      ring)
  obtain ⟨g, hi, hg⟩ := Hook.exists_hookLine_row_of_isContravariant (contraRep K p m) σ₀ hΨ hρ hρ₁ hρ₂ hφ hφ₁ hφ₂
    rfl rfl
  let := hookLineAct (contraRep K (rowParity (n := 0 + 1) p) l) φ (contraRep K p m)
  let := hookLineAct (contraRep K (rowParity (n := 0 + 1) p₀) (outerPart l 1 0)) φ₁ σ₀
  let := matterLineAct (contraRep K p (innerPart l 1 0)) (contraRep K p m) φ₂
  have hM := evenCount_blockParity M L
  have hL := oddCount_blockParity M L
  exact (EmbedsInTensor.of_isHom hg hi).congr (isomorphicModules_lineSpace hΨ hM hL hρ hσ hφ)
    (isomorphicModules_lineSpace hΨ (evenCount_blockParity 0 0) (oddCount_blockParity 0 0) hρ₁ hσ₀ hφ₁)
    (isomorphicModules_lineSpace₀ hΨ hM hL hρ₂ hσ hφ₂)

/-- **The first row, for a column `q` that is not the last one.** The line space for `N = M + n + 2` and the column
`q ≤ n` with the labels `l`, `m` embeds into the tensor product of two line spaces. The first one is the line space for
one free boson, with the first row of `l` as label. The second one is the line space for `N = M + n + 1` and the column
`q`, with the remaining rows of `l` and `m` as labels. -/
theorem embedsInTensor_lineSpace_firstRow {n : ℕ} (q : Fin (n + 1)) (hl : (M + (n + 2), L) ∉ l) (hm : (M, L) ∉ m) :
    EmbedsInTensor 1 (-Ψ) (lineLevel Ψ (n + 1) M L) (lineLevel Ψ 0 0 0) (lineLevel Ψ n M L)
      (lineSpace hΨ (n + 1) q.castSucc M L l m) (lineSpace hΨ 0 0 0 0 (outerPart l 1 0) ⊥)
      (lineSpace hΨ n q M L (innerPart l 1 0) m) := by
  have : CharZero K := algebraRat.charZero K
  have : IsEmpty (Fin (0 + 0)) := inferInstanceAs (IsEmpty (Fin 0))
  have hε := linearIndependent_of_irrational hΨ
  let p := blockParity M L
  let p₀ := blockParity 0 0
  -- the representations
  have hρ := isContravariant_contraRep K (p := rowParity (n := n + 1 + 1) p) (inHook_rowParity.mpr hl)
  have hσ := isContravariant_contraRep K (p := p) (inHook_blockParity.mpr hm)
  have hρ₁ := isContravariant_contraRep K (inHook_firstRow l)
  have hρ₂ := isContravariant_contraRep K (p := rowParity (n := n + 1) p) (l := innerPart l 1 0)
    (inHook_rowParity.mpr fun h => hl (mem_innerPart.mp h))
  obtain ⟨σ₀, hσ₀⟩ := exists_isContravariant_bot K p₀
  -- the homomorphisms from `W_{1+∞}`
  obtain ⟨φ, hφ, -⟩ := Hook.exists_hookHom p q.castSucc hΨ hε ((Hook.ColumnSplit.last p p₀ q).hookLevel_add Ψ).symm
  obtain ⟨φ₁, hφ₁, -⟩ := Hook.exists_hookHom p₀ (0 : Fin 1) hΨ hε rfl
  obtain ⟨φ₂, hφ₂, -⟩ := Hook.exists_hookHom p q hΨ hε rfl
  -- the embedding, up to a change of the parities of the second representation
  obtain ⟨r, g, hi, hg⟩ := Hook.exists_lineMap_last hΨ (contraRep K p m) σ₀ hρ
    hρ₁ hρ₂ rfl rfl hφ hφ₁ hφ₂
  let := hookLineAct (contraRep K (rowParity (n := n + 1 + 1) p) l) φ (contraRep K p m)
  let := hookLineAct (contraRep K (rowParity (n := 0 + 1) p₀) (outerPart l 1 0)) φ₁ σ₀
  let := hookLineAct ((contraRep K (rowParity (n := n + 1) p) (innerPart l 1 0)).shift r) φ₂ (contraRep K p m)
  have hM := evenCount_blockParity M L
  have hL := oddCount_blockParity M L
  exact (EmbedsInTensor.of_isHom hg hi).congr (isomorphicModules_lineSpace hΨ hM hL hρ hσ hφ)
    (isomorphicModules_lineSpace hΨ (evenCount_blockParity 0 0) (oddCount_blockParity 0 0) hρ₁ hσ₀ hφ₁)
    (isomorphicModules_lineSpace hΨ hM hL (GlRep.isContravariant_shift.mpr hρ₂) hσ hφ₂)

/-- **The last row, for a column `q + 1` that is not the first one.** The line space for `N = M + n + 2` and the column
`q + 1` with the labels `l`, `m` embeds into the tensor product of two line spaces. The second one is the line space for
one free boson. Its label consists of the cells of `l` in the row `M + n + 1` and in the columns `≥ L`, where rows and
columns are counted from zero. The first one is the line space for `N = M + n + 1` and the column `q`, with the
remaining part of `l` and `m` as labels. -/
theorem embedsInTensor_lineSpace_lastRow {n : ℕ} (q : Fin (n + 1)) (hl : (M + (n + 2), L) ∉ l) (hm : (M, L) ∉ m) :
    EmbedsInTensor 1 (-Ψ) (lineLevel Ψ (n + 1) M L) (lineLevel Ψ n M L) (lineLevel Ψ 0 0 0)
      (lineSpace hΨ (n + 1) q.succ M L l m) (lineSpace hΨ n q M L (outerPart l (M + (n + 1)) L) m)
      (lineSpace hΨ 0 0 0 0 (innerPart l (M + (n + 1)) L) ⊥) := by
  have : CharZero K := algebraRat.charZero K
  have : IsEmpty (Fin (0 + 0)) := inferInstanceAs (IsEmpty (Fin 0))
  have hε := linearIndependent_of_irrational hΨ
  let p := blockParity M L
  let p₀ := blockParity 0 0
  have hM : evenCount p = M := evenCount_blockParity M L
  have hL : oddCount p = L := oddCount_blockParity M L
  -- the representations
  have hρ := isContravariant_contraRep K (p := rowParity (n := n + 1 + 1) p) (inHook_rowParity.mpr hl)
  have hσ := isContravariant_contraRep K (p := p) (inHook_blockParity.mpr hm)
  have hρ₁ := isContravariant_contraRep K (p := rowParity (n := n + 1) p) (l := outerPart l (M + (n + 1)) L)
    (inHook_rowParity.mpr fun h => (mem_outerPart.mp h).2 ⟨le_rfl, le_rfl⟩)
  have hρ₂ := isContravariant_contraRep K (p := rowParity (n := 0 + 1) p₀) (l := innerPart l (M + (n + 1)) L)
    (inHook_rowParity.mpr fun h => hl (by
      have h' : (0 + 1 + (M + (n + 1)), 0 + L) ∈ l := mem_innerPart.mp h
      rwa [Nat.zero_add L, show 0 + 1 + (M + (n + 1)) = M + (n + 2) by omega] at h'))
  obtain ⟨σ₀, hσ₀⟩ := exists_isContravariant_bot K p₀
  -- the homomorphisms from `W_{1+∞}`
  obtain ⟨φ, hφ, -⟩ := Hook.exists_hookHom p q.succ hΨ hε ((Hook.ColumnSplit.first p p₀ q).hookLevel_add Ψ).symm
  obtain ⟨φ₁, hφ₁, -⟩ := Hook.exists_hookHom p q hΨ hε rfl
  obtain ⟨φ₂, hφ₂, -⟩ := Hook.exists_hookHom p₀ (0 : Fin 1) hΨ hε rfl
  -- the embedding, up to a change of the parities of the second representation
  obtain ⟨r, g, hi, hg⟩ := Hook.exists_lineMap_first hΨ (contraRep K p m) σ₀ hρ
    (by rwa [hM, hL]) (by rwa [hM, hL]) rfl rfl hφ hφ₁ hφ₂
  let := hookLineAct (contraRep K (rowParity (n := n + 1 + 1) p) l) φ (contraRep K p m)
  let := hookLineAct (contraRep K (rowParity (n := n + 1) p) (outerPart l (M + (n + 1)) L)) φ₁ (contraRep K p m)
  let := hookLineAct ((contraRep K (rowParity (n := 0 + 1) p₀) (innerPart l (M + (n + 1)) L)).shift r) φ₂ σ₀
  exact (EmbedsInTensor.of_isHom hg hi).congr (isomorphicModules_lineSpace hΨ hM hL hρ hσ hφ)
    (isomorphicModules_lineSpace hΨ hM hL hρ₁ hσ hφ₁) (isomorphicModules_lineSpace hΨ (evenCount_blockParity 0 0)
      (oddCount_blockParity 0 0) (GlRep.isContravariant_shift.mpr hρ₂) hσ₀ hφ₂)

/-- **The reduction by an odd nilpotent element.** For `k ≥ 0` there is a homomorphism different from zero from the line
space for `M + k` even and `L + k` odd indices to the line space for `M` even and `L` odd indices, with the same labels
`l`, `m`, the same number `n + 1` of columns, and the same column `q`. -/
theorem hasNonzeroHom_lineSpace_reduction {n : ℕ} (q : Fin (n + 1)) (k : ℕ) (hl : (M + (n + 1), L) ∉ l)
    (hm : (M, L) ∉ m) :
    HasNonzeroHom 1 (-Ψ) (lineLevel Ψ n (M + k) (L + k)) (lineLevel Ψ n M L) (lineSpace hΨ n q (M + k) (L + k) l m)
      (lineSpace hΨ n q M L l m) := by
  have hε := linearIndependent_of_irrational hΨ
  let p := blockParity M L
  let p' := blockParity (M + k) (L + k)
  have h1 : evenCount p' = evenCount p + k := by rw [evenCount_blockParity, evenCount_blockParity]
  have h2 : oddCount p' = oddCount p + k := by rw [oddCount_blockParity, oddCount_blockParity]
  -- the representations
  have hρ := isContravariant_contraRep K (p := rowParity (n := n + 1) p) (inHook_rowParity.mpr hl)
  have hσ := isContravariant_contraRep K (p := p) (inHook_blockParity.mpr hm)
  have hρ' := isContravariant_contraRep K (p := rowParity (n := n + 1) p') (l := l)
    (inHook_rowParity.mpr fun h => hl (l.up_left_mem (by omega) (Nat.le_add_right _ _) h))
  have hσ' := isContravariant_contraRep K (p := p') (l := m)
    (inHook_blockParity.mpr fun h => hm (m.up_left_mem (Nat.le_add_right _ _) (Nat.le_add_right _ _) h))
  -- the homomorphisms from `W_{1+∞}`; the levels are equal, because `M - L` does not change
  obtain ⟨φ, hφ, -⟩ := Hook.exists_hookHom p q hΨ hε rfl
  obtain ⟨φ', hφ', -⟩ := Hook.exists_hookHom p' q hΨ hε (ψ := hookLevel p (n + 1) Ψ)
    (Hook.hookLevel_eq_of_count h1 h2 Ψ).symm
  obtain ⟨F, hF, h0⟩ := Hook.exists_hookLine_hom_ne_zero hΨ h1 h2 hρ' hρ hσ' hσ hφ' hφ
  let := hookLineAct (contraRep K (rowParity (n := n + 1) p) l) φ (contraRep K p m)
  let := hookLineAct (contraRep K (rowParity (n := n + 1) p') l) φ' (contraRep K p' m)
  exact (HasNonzeroHom.of_isHom hF h0).congr
    (isomorphicModules_lineSpace hΨ (evenCount_blockParity _ _) (oddCount_blockParity _ _) hρ' hσ' hφ')
    (isomorphicModules_lineSpace hΨ (evenCount_blockParity _ _) (oddCount_blockParity _ _) hρ hσ hφ)

end Maps

/-! ### The conclusion -/

/-- **The line spaces satisfy the assumptions of the induction** in `W1Infinity.Boxes.LineAssembly`. -/
theorem isLineSystem_lineSpace :
    IsLineSystem 1 (-Ψ) (lineLevel₀ Ψ) (lineLevel Ψ) (lineSpace₀ hΨ) (lineSpace hΨ) where
  level₀ := sigma₃_mul_lineLevel₀ hΨ
  level := sigma₃_mul_lineLevel hΨ
  isBounded₀ := isBounded_lineSpace₀ hΨ
  nontrivial₀ := nontrivial_lineSpace₀ hΨ
  isBounded q _ _ _ _ := isBounded_lineSpace hΨ q
  nontrivial q _ _ _ _ := nontrivial_lineSpace hΨ q
  oneRow := isTightModule_lineSpace_boson hΨ
  oneEven := isTightModule_lineSpace₀_even hΨ
  oneOdd := isTightModule_lineSpace₀_odd hΨ
  blocks := embedsInTensor_lineSpace₀_blocks hΨ
  firstRow₀ := embedsInTensor_lineSpace_firstRow₀ hΨ
  firstRow q _ _ _ _ := embedsInTensor_lineSpace_firstRow hΨ q
  lastRow q _ _ _ _ := embedsInTensor_lineSpace_lastRow hΨ q
  reduction q k _ _ _ _ := hasNonzeroHom_lineSpace_reduction hΨ q k

end W1Infinity.BRST
