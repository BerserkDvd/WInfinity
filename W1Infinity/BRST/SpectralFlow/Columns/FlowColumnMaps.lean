module

public import W1Infinity.BRST.LineOperators.Columns.RemoveColumn
public import W1Infinity.BRST.SpectralFlow.Columns.FlowColumnSplit

import W1Infinity.BRST.CornerQuotient
import W1Infinity.BRST.SpectralFlow.Columns.FlowColumnAction
import W1Infinity.BRST.SpectralFlow.Modules.FlowHomTensor
import W1Infinity.BRST.SpectralFlow.Columns.FlowMiura
import Mathlib.Algebra.CharP.Algebra

/-!
# Removing the last column, for the reduction with a flow

Let `Ψ` be irrational, `ρ` an irreducible representation of `𝔤𝔩(M+n|L)` with a finite weight basis, and `σ` a
representation of `𝔤𝔩(M|L)` with a finite weight basis. Let `g` be a flow of the `n` columns (`IsFlow`). The line space
with a flow `flowLine q g Ψ ρ σ` is the space of the homomorphisms from `σ` to the vectors of the Weyl module of `𝔭`
that are closed for the BRST operator with the flow `g`. The algebra `W_{1+∞}` acts on it by the modes with the flow
(`flowLineAct`).

* `exists_flowLineMap_last`: **removing the last column**, if the rows of `I` do not belong to it: for `n + 1` columns
  with the flows `g(0), …, g(n)` there is an injective homomorphism of modules over `W_{1+∞}`

      flowLine q g Ψ ρ σ → flowLine 0 (g(n)) Ψ ρ₁ σ₀ ⊗ flowLine q (g(0), …, g(n-1)) Ψ ρ₂ σ.

  The type of `ρ₁` is the first row of the type `l` of `ρ`, and the type of `ρ₂` is `l` without the first row. In the
  statement all parities of `ρ₂` are changed by a constant. The representation `σ₀` is the representation of the zero
  Lie superalgebra on a one-dimensional space. On the tensor product `W_{1+∞}` acts through its coproduct.
* `ColumnSplit.exists_flowLineMap_right`: the same statement for a division of the columns into two groups, where the
  first group contains no rows of `I`. The flows of the two groups are the restrictions of `g`.
* `ColumnSplit.exists_flowLineMap_left`: the same statement, if the second group contains no rows of `I`. Then `σ`
  belongs to the first factor. For the first column as second group this is used in `FlowFirstColumn`.

*Proof.* The homomorphism is the projection `f` to the two groups of columns, applied to the components of the
homomorphisms from `σ`. It maps closed vectors to the tensor product of the spaces of the closed vectors of the two
groups (`splitNeg_mem_closedFlow`), and the currents of `𝔤𝔩(M|L)` to the currents of the factor that contains the rows
of `I`. So the values are homomorphisms from `σ` to this tensor product, and the space of these homomorphisms is the
tensor product of the two line spaces (`homTensorEquivRight`, `homTensorEquivLeft`). The projection is injective on the
closed vectors (`eq_zero_of_map_closedFlow`), and it is compatible with the actions of `W_{1+∞}`
(`splitNeg_flowCosetAct`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE W1Inf W1Infinity.Fock
open W1Infinity.VOA.CosetInvariants
open Cohomology (Currents Form tmulSpan)
open Cohomology.GlSuper (gl)
open scoped TensorProduct

variable {K : Type*} [Field K] [Algebra ℚ K]

/-! ### Two groups of columns -/

namespace ColumnSplit

variable {I I₁ I₂ J J₁ J₂ J' : Type*} [Fintype I] [DecidableEq I] [Fintype I₁] [DecidableEq I₁] [Fintype I₂]
  [DecidableEq I₂] {n n₁ n₂ : ℕ} {p : I → Parity} {q : Fin n} {p₁ : I₁ → Parity} {q₁ : Fin n₁} {p₂ : I₂ → Parity}
  {q₂ : Fin n₂} {g : Fin n → ℕ} {g₁ : Fin n₁ → ℕ} {g₂ : Fin n₂ → ℕ} {ρ : GlRep K (rowParity (n := n) p) J}
  {pr : (J →₀ K) →ₗ[K] (J₁ × J₂ →₀ K)} {Ψ : K} [Finite J] [Finite J₁] [Finite J₂]

section Common

variable {S : ColumnSplit p q p₁ q₁ p₂ q₂} {ρ₁ : GlRep K (rowParity (n := n₁) p₁) J₁}
  {ρ₂ : GlRep K (rowParity (n := n₂) p₂) J₂} (h : S.IsLetterSplit ρ ρ₁ ρ₂ pr) (hg : S.IsFlowSplit g g₁ g₂)
  (σ : GlRep K p J') {κ : Form (gl K p)} {Y : Currents κ (NegExt q₁ Ψ ρ₁ ⊗[K] NegExt q₂ Ψ ρ₂)}
  (hY : ∀ x, splitNeg Ψ h ((hookExtCurrents q Ψ ρ).X x) = Y.X x)

/-- **The map of the line spaces with flows for the projection to two groups of columns**: `Φ ↦ (j ↦ f(Φ_j))`, where `f`
is the projection. The values are homomorphisms to the tensor product of the closed vectors, with respect to the images
`Y` of the currents of `𝔤𝔩(M|L)`. -/
private def flowSplit : flowLine q g Ψ ρ σ →ₗ[K]
    homSpace Y (tmulSpan (closedFlow q₁ g₁ Ψ ρ₁) (closedFlow q₂ g₂ Ψ ρ₂)) σ :=
  (LinearMap.pi fun j => (splitNeg Ψ h).toLinearMap ∘ₗ LinearMap.proj j ∘ₗ (flowLine q g Ψ ρ σ).subtype).codRestrict _
    fun Φ => comp_mem_homSpace Φ.2 (splitNeg Ψ h).toLinearMap (fun x n v => by
      rw [← hY]; exact ((splitNeg Ψ h).map_prod _ _ _).symm) fun _ hv => splitNeg_mem_closedFlow Ψ h hg hv

/-- The map of the line spaces is injective, if `Ψ` is irrational, `ρ` is irreducible, and the projection `pr` of `ρ` is
not zero. -/
private theorem flowSplit_injective (hf : IsFlow p q g) (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) (hρ : ρ.IsIrreducible)
    (hpr : pr ≠ 0) : Function.Injective (flowSplit h hg σ hY) := by
  obtain ⟨u, hu⟩ : ∃ u, pr u ≠ 0 := by
    by_contra! h1
    exact hpr (LinearMap.ext h1)
  -- the projection does not annihilate all letters, so it is injective on the closed vectors
  have h0 : ∀ v ∈ closedFlow q g Ψ ρ, splitNeg Ψ h v = 0 → v = 0 := fun v hv =>
    eq_zero_of_map_closedFlow ρ hf hΨ hρ (splitNeg Ψ h) (u := u) (fun h1 => hu <| by
      rw [splitNeg_letterMap] at h1
      exact tmulMap_injective (letterMap_injective _ (negOPE_isLie p₁ q₁ Ψ))
        (letterMap_injective _ (negOPE_isLie p₂ q₂ Ψ)) (h1.trans (map_zero _).symm)) hv
  intro Φ Φ' e
  refine Subtype.ext (funext fun j => sub_eq_zero.mp (h0 _ (sub_mem (Φ.2.1 j) (Φ'.2.1 j)) ?_))
  rw [map_sub, sub_eq_zero]
  exact congrFun (congrArg Subtype.val e) j

end Common

/-! ### The first group has no rows of `I` -/

section Right

variable [IsEmpty I₁] {S : ColumnSplit p q p₁ q₁ p q₂} (hS : ∀ a, S.inner (.inr a) = a)
  {ρ₁ : GlRep K (rowParity (n := n₁) p₁) J₁} {ρ₂ : GlRep K (rowParity (n := n₂) p) J₂}
  (h : S.IsLetterSplit ρ ρ₁ ρ₂ pr) (hg : S.IsFlowSplit g g₁ g₂) {J₁' : Type*} (σ : GlRep K p J') (σ₁ : GlRep K p₁ J₁')

variable [Unique J₁'] [Finite J'] (hf : IsFlow p q g) (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ)
  (hρ : ρ.IsIrreducible) (hρ₁ : ρ₁.IsBalanced) (hpr : pr ≠ 0) {ψ₁ ψ₂ : K} (hψ₁ : ψ₁ = hookLevel p₁ n₁ Ψ)
  (hψ₂ : ψ₂ = hookLevel p n₂ Ψ)
  {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) (ψ₁ + ψ₂)) (hookCoset p q Ψ).carrier}
  {φ₁ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ₁) (hookCoset p₁ q₁ Ψ).carrier}
  {φ₂ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ₂) (hookCoset p q₂ Ψ).carrier}
  (hφ : ∀ i, (φ (W1Inf.lowSpin 1 (-Ψ) _ i)).1 = hookField p q Ψ i)
  (hφ₁ : ∀ i, (φ₁ (W1Inf.lowSpin 1 (-Ψ) _ i)).1 = hookField p₁ q₁ Ψ i)
  (hφ₂ : ∀ i, (φ₂ (W1Inf.lowSpin 1 (-Ψ) _ i)).1 = hookField p q₂ Ψ i)
include hS h hg hf hΨ hρ hρ₁ hpr hψ₁ hψ₂ hφ hφ₁ hφ₂

/-- **The homomorphism of line modules with flows**, if the first group of columns contains no rows of `I`. Then all
rows of `I` belong to the second group. The hypothesis `hS` says that they have the same names there. Let `Ψ` be
irrational, let `ρ` be an irreducible representation of `𝔤𝔩(M+n|L)`, and let `pr ≠ 0` be a projection from `ρ` to
`ρ₁ ⊗ ρ₂` as in `IsLetterSplit`. Let `g` be a flow of all columns, and let `g₁` and `g₂` be its restrictions to the two
groups. Let `ρ₁` be balanced. This means here that all basis vectors of `ρ₁` have the same parity, because all rows of
the first group are even. Let `σ` be a representation of `𝔤𝔩(M|L)`, and `σ₁` the representation of the zero Lie
superalgebra on a one-dimensional space. All bases are finite. Let `W_{1+∞}` act on the three line spaces by
homomorphisms `φ`, `φ₁`, `φ₂` to the cosets that map `J`, `T`, `V` to the fields `hookField`, by the modes with the
flows. The levels for `φ₁` and `φ₂` are those of the two groups. Then there is an injective homomorphism of modules over
`W_{1+∞}` from the line space of `ρ`, `σ` with the flow `g` to the tensor product of the line space of `ρ₁`, `σ₁` with
the flow `g₁` and of the line space of `ρ₂`, `σ` with the flow `g₂`. -/
theorem exists_flowLineMap_right : letI := flowLineAct q g ρ φ σ
    letI := flowLineAct q₁ g₁ ρ₁ φ₁ σ₁
    letI := flowLineAct q₂ g₂ ρ₂ φ₂ σ
    letI := W1Inf.tensorModule 1 (-Ψ) ψ₁ ψ₂ (flowLine q₁ g₁ Ψ ρ₁ σ₁) (flowLine q₂ g₂ Ψ ρ₂ σ)
    ∃ G : flowLine q g Ψ ρ σ →ₗ[K] flowLine q₁ g₁ Ψ ρ₁ σ₁ ⊗[K] flowLine q₂ g₂ Ψ ρ₂ σ, Function.Injective G ∧
      VertexModule.IsHom K (W1Inf K 1 (-Ψ) (ψ₁ + ψ₂))
        (M' := flowLine q₁ g₁ Ψ ρ₁ σ₁ ⊗[K] flowLine q₂ g₂ Ψ ρ₂ σ) G := by
  obtain ⟨r, hr⟩ := hρ₁
  have hr' : ∀ v ∈ closedFlow q₁ g₁ Ψ ρ₁, proj (𝕜 := K) r v = v := fun v hv =>
    weyl_homog_of_isEmpty q₁ Ψ ρ₁ (fun j => by rw [hr, weightParity_of_isEmpty, Parity.add_even]) hv.1
  let := flowLineAct q g ρ φ σ
  exact ⟨(homTensorEquivRight hr').symm.toLinearMap ∘ₗ flowSplit h hg σ (splitNeg_currents_right hS Ψ h),
    (homTensorEquivRight hr').symm.injective.comp (flowSplit_injective h hg σ _ hf hΨ hρ hpr),
    isHom_homTensorEquivRight_symm_comp_of_act (flowCosetAct q₁ g₁ ρ₁ φ₁) (flowCosetAct q₂ g₂ ρ₂ φ₂) _ _ _ _ hr'
      (W1Inf.coprod 1 (-Ψ) ψ₁ ψ₂) _ fun m c _ _ => splitNeg_flowCosetAct h hg (ne_zero_of_irrational hΨ)
        (ne_one_of_irrational hΨ) hψ₁ hψ₂ hφ hφ₁ hφ₂ m c _⟩

end Right

/-! ### The second group has no rows of `I` -/

section Left

variable [IsEmpty I₂] {S : ColumnSplit p q p q₁ p₂ q₂} (hS : ∀ a, S.inner (.inl a) = a)
  {ρ₁ : GlRep K (rowParity (n := n₁) p) J₁} {ρ₂ : GlRep K (rowParity (n := n₂) p₂) J₂}
  (h : S.IsLetterSplit ρ ρ₁ ρ₂ pr) (hg : S.IsFlowSplit g g₁ g₂) {J₂' : Type*} (σ : GlRep K p J') (σ₂ : GlRep K p₂ J₂')

variable [Unique J₂'] [Finite J'] (hf : IsFlow p q g) (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ)
  (hρ : ρ.IsIrreducible) (hpr : pr ≠ 0) {ψ₁ ψ₂ : K} (hψ₁ : ψ₁ = hookLevel p n₁ Ψ) (hψ₂ : ψ₂ = hookLevel p₂ n₂ Ψ)
  {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) (ψ₁ + ψ₂)) (hookCoset p q Ψ).carrier}
  {φ₁ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ₁) (hookCoset p q₁ Ψ).carrier}
  {φ₂ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ₂) (hookCoset p₂ q₂ Ψ).carrier}
  (hφ : ∀ i, (φ (W1Inf.lowSpin 1 (-Ψ) _ i)).1 = hookField p q Ψ i)
  (hφ₁ : ∀ i, (φ₁ (W1Inf.lowSpin 1 (-Ψ) _ i)).1 = hookField p q₁ Ψ i)
  (hφ₂ : ∀ i, (φ₂ (W1Inf.lowSpin 1 (-Ψ) _ i)).1 = hookField p₂ q₂ Ψ i)
include hS h hg hf hΨ hρ hpr hψ₁ hψ₂ hφ hφ₁ hφ₂

/-- **The homomorphism of line modules with flows**, if the second group of columns contains no rows of `I`. The
assumptions are those of `exists_flowLineMap_right`, with the roles of the two groups exchanged, except that there is no
condition on the parities of the basis vectors of `ρ₁` and `ρ₂`. There is an injective homomorphism of modules over
`W_{1+∞}` from the line space of `ρ`, `σ` with the flow `g` to the tensor product of the line space of `ρ₁`, `σ` with
the flow `g₁` and of the line space of `ρ₂`, `σ₂` with the flow `g₂`. -/
theorem exists_flowLineMap_left : letI := flowLineAct q g ρ φ σ
    letI := flowLineAct q₁ g₁ ρ₁ φ₁ σ
    letI := flowLineAct q₂ g₂ ρ₂ φ₂ σ₂
    letI := W1Inf.tensorModule 1 (-Ψ) ψ₁ ψ₂ (flowLine q₁ g₁ Ψ ρ₁ σ) (flowLine q₂ g₂ Ψ ρ₂ σ₂)
    ∃ G : flowLine q g Ψ ρ σ →ₗ[K] flowLine q₁ g₁ Ψ ρ₁ σ ⊗[K] flowLine q₂ g₂ Ψ ρ₂ σ₂, Function.Injective G ∧
      VertexModule.IsHom K (W1Inf K 1 (-Ψ) (ψ₁ + ψ₂))
        (M' := flowLine q₁ g₁ Ψ ρ₁ σ ⊗[K] flowLine q₂ g₂ Ψ ρ₂ σ₂) G := by
  let := flowLineAct q g ρ φ σ
  exact ⟨(homTensorEquivLeft _ _ _ _ σ σ₂).symm.toLinearMap ∘ₗ flowSplit h hg σ (splitNeg_currents_left hS Ψ h),
    (homTensorEquivLeft _ _ _ _ σ σ₂).symm.injective.comp (flowSplit_injective h hg σ _ hf hΨ hρ hpr),
    isHom_homTensorEquivLeft_symm_comp_of_act (flowCosetAct q₁ g₁ ρ₁ φ₁) (flowCosetAct q₂ g₂ ρ₂ φ₂) _ _ _ _
      (W1Inf.coprod 1 (-Ψ) ψ₁ ψ₂) _ fun m c _ _ => splitNeg_flowCosetAct h hg (ne_zero_of_irrational hΨ)
        (ne_one_of_irrational hΨ) hψ₁ hψ₂ hφ hφ₁ hφ₂ m c _⟩

end Left

end ColumnSplit

/-! ### The last column -/

section Last

variable {I I₀ J J₀ J₁ J₂ J' : Type*} [Fintype I] [DecidableEq I] [Fintype I₀] [DecidableEq I₀] [IsEmpty I₀] {n : ℕ}
  {p : I → Parity} {p₀ : I₀ → Parity} {Ψ : K} (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) {l : YoungDiagram}

omit [Fintype I] [DecidableEq I] [Fintype I₀] [DecidableEq I₀] in
/-- The restrictions of a flow `g` of `n + 1` columns to the last column and to the other columns are the number `g(n)`
and the numbers `g(0), …, g(n-1)`. -/
theorem isFlowSplit_last (q : Fin n) (g : Fin (n + 1) → ℕ) :
    (ColumnSplit.last p p₀ q).IsFlowSplit g ![g (Fin.last n)] (g ∘ Fin.castSucc) := by
  refine ⟨fun r => ?_, fun r => ?_⟩
  · rcases r with i | a
    · rw [Subsingleton.elim i 0]
      rfl
    · exact isEmptyElim a
  · rcases r with i | a <;> rfl

include hΨ

/-- **Removing the last column**, for the reduction with a flow. Let `Ψ` be irrational. Let `ρ` be a representation of
`𝔤𝔩(M+n+1|L)` of contravariant type `l`, and `σ` a representation of `𝔤𝔩(M|L)`, both with finite bases. The rows of `I`
belong to a column `q < n`, so they do not belong to the last one. Let `g` be a flow of the `n + 1` columns. Let `ρ₁` be
a representation of `𝔤𝔩(1)` whose contravariant type is the first row of `l`, and `ρ₂` a representation of `𝔤𝔩(M+n|L)`
whose contravariant type is `l` without the first row, both with finite bases. Let `σ₀` be the representation of the
zero Lie superalgebra on a one-dimensional space. Then there is an injective homomorphism of modules over `W_{1+∞}` from
the line space of `ρ`, `σ` for the `n + 1` columns with the flow `g` to the tensor product of the line space of `ρ₁`,
`σ₀` for one column with the flow `g(n)` and of the line space of `ρ₂`, `σ` for `n` columns with the flow
`g(0), …, g(n-1)`, after a change of all parities of `ρ₂` by a constant `r`. The algebra `W_{1+∞}` acts by homomorphisms
`φ`, `φ₁`, `φ₂` to the cosets that map `J`, `T`, `V` to the fields `hookField`, by the modes with the flows. -/
theorem exists_flowLineMap_last {q : Fin n} {g : Fin (n + 1) → ℕ} (hg : IsFlow p q.castSucc g) (σ : GlRep K p J')
    (σ₀ : GlRep K p₀ J₀) [Finite J] [Finite J₁] [Finite J₂] [Finite J'] [Unique J₀] {ψ₁ ψ₂ : K}
    {ρ : GlRep K (rowParity (n := n + 1) p) J} (hρ : ρ.IsContravariant l)
    {ρ₁ : GlRep K (rowParity (n := 1) p₀) J₁} (h₁ : ρ₁.IsContravariant (outerPart l 1 0))
    {ρ₂ : GlRep K (rowParity (n := n) p) J₂} (h₂ : ρ₂.IsContravariant (innerPart l 1 0))
    (hψ₁ : ψ₁ = hookLevel p₀ 1 Ψ) (hψ₂ : ψ₂ = hookLevel p n Ψ)
    {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) (ψ₁ + ψ₂)) (hookCoset p q.castSucc Ψ).carrier}
    {φ₁ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ₁) (hookCoset p₀ (0 : Fin 1) Ψ).carrier}
    {φ₂ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ₂) (hookCoset p q Ψ).carrier}
    (hφ : ∀ i, (φ (W1Inf.lowSpin 1 (-Ψ) _ i)).1 = hookField p q.castSucc Ψ i)
    (hφ₁ : ∀ i, (φ₁ (W1Inf.lowSpin 1 (-Ψ) _ i)).1 = hookField p₀ (0 : Fin 1) Ψ i)
    (hφ₂ : ∀ i, (φ₂ (W1Inf.lowSpin 1 (-Ψ) _ i)).1 = hookField p q Ψ i) :
    ∃ r : Parity, letI := flowLineAct q.castSucc g ρ φ σ
      letI := flowLineAct (0 : Fin 1) ![g (Fin.last n)] ρ₁ φ₁ σ₀
      letI := flowLineAct q (g ∘ Fin.castSucc) (ρ₂.shift r) φ₂ σ
      letI := W1Inf.tensorModule 1 (-Ψ) ψ₁ ψ₂ (flowLine (0 : Fin 1) ![g (Fin.last n)] Ψ ρ₁ σ₀)
        (flowLine q (g ∘ Fin.castSucc) Ψ (ρ₂.shift r) σ)
      ∃ G : flowLine q.castSucc g Ψ ρ σ →ₗ[K]
          flowLine (0 : Fin 1) ![g (Fin.last n)] Ψ ρ₁ σ₀ ⊗[K] flowLine q (g ∘ Fin.castSucc) Ψ (ρ₂.shift r) σ,
        Function.Injective G ∧ VertexModule.IsHom K (W1Inf K 1 (-Ψ) (ψ₁ + ψ₂))
          (M' := flowLine (0 : Fin 1) ![g (Fin.last n)] Ψ ρ₁ σ₀ ⊗[K]
            flowLine q (g ∘ Fin.castSucc) Ψ (ρ₂.shift r) σ) G := by
  have : CharZero K := algebraRat.charZero K
  have c₁ : evenCount p₀ + 1 = 1 := by rw [evenCount, Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty]
  have c₂ : oddCount p₀ = 0 := by rw [oddCount, Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty]
  obtain ⟨r, pr, hpr, h⟩ := (ColumnSplit.last p p₀ q).exists_isLetterSplit hρ (ρ₁ := ρ₁) (ρ₂ := ρ₂)
    (by rw [c₁, c₂]; exact h₁) (by rw [c₁, c₂]; exact h₂)
  exact ⟨r, ColumnSplit.exists_flowLineMap_right (fun _ => rfl) h (isFlowSplit_last q g) σ σ₀ hg hΨ hρ.1
    h₁.1.isBalanced hpr hψ₁ hψ₂ hφ hφ₁ hφ₂⟩

end Last

end W1Infinity.BRST.Hook
