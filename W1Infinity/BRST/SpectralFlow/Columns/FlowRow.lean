module

public import W1Infinity.BRST.LineOperators.Relabel.MatterRelabel
public import W1Infinity.BRST.SpectralFlow.Columns.RowFlow
public import W1Infinity.Yangian.TensorAction

import W1Infinity.BRST.LineOperators.Blocks.RowEmbedding
import W1Infinity.BRST.LineOperators.Columns.ColumnMaps
import W1Infinity.BRST.SpectralFlow.Modules.FlowHomTensor
import W1Infinity.BRST.SpectralFlow.Columns.OneColumnFlow

/-!
# The embedding of the line spaces with a flow for one column and odd rows

Let `Ψ` be irrational, let `n = 1` and `M = 0`. So all rows of `𝔤𝔩(M|L) = 𝔤𝔩(0|L)` are odd, and there is no reduction.
Let `ρ` be a representation of `𝔤𝔩(1|L)` of contravariant type `l`, let `σ` be a representation of `𝔤𝔩(0|L)`, and let
`h ≥ 0`. The line space with the flow `h` consists of the homomorphisms from `σ ⊗ (-h str)` (`σ.addStr (-h)`) to the
Weyl module of `ρ`, and `W_{1+∞}` acts on it by the modes with the flow.

* `exists_flowLineMap_row`: **there is an injective homomorphism of modules over `W_{1+∞}`**

      flowLine 0 ![h] Ψ ρ (σ ⊗ (-h str)) → flowLine 0 ![h] Ψ ρ₁ σ₀ ⊗ matterLine Ψ ρ₂ σ.

  The type of `ρ₁`, a representation of `𝔤𝔩(1)`, is the first row of `l`, and the type of `ρ₂`, a representation of
  `𝔤𝔩(0|L)`, is `l` without the first row. The first factor is the line space of one free boson with the flow `h`. The
  second factor is the line space for `N = M = 0` without a flow and with the representation `σ` itself. On the right
  side `W_{1+∞}` acts through the coproduct. For `h = 0` this is `exists_hookLine_row_of_isContravariant`.
* `exists_rowFlowLift`: **the free field realization of the Weyl module with a flow.** There is a linear map `f` with
  `f(a₍ₙ₎v) = r(a)₍ₙ₎f(v)`, where `r` is the free field realization `rowHom` of the affine algebra. On the left side `a`
  acts with the flow `h`. On the right side only the first factor, the affine algebra of `𝔤𝔩(1)`, has the flow `h`, and
  the matter algebra has no flow. For irrational `Ψ` the map `f` is injective on the Weyl module.

*Proof.* Let `f₀` be the free field realization of the Weyl module without a flow (`exists_rowLift`). It commutes also
with the modes with a flow, if the free fields act with the corresponding flow (`module_rowExtHom`). The flow of the
fermions is removed with the map `Θ` of `exists_rowFlowEquiv`, so `f = Θ⁻¹f₀`.

Let `Φ` be a homomorphism from `σ ⊗ (-h str)` to the Weyl module of `ρ`. The zero modes of the currents `E_ab` of
`𝔤𝔩(0|L)` act on the vectors `Φ_j` as `σ(E_ab) + h δ_ab`, because `str(E_aa) = -1`. With the flow the zero modes are
changed by `-h δ_ab` (`flowAct_innerCurr`), so they act as `σ(E_ab)`. The map `f` transforms the currents with the flow
into the total currents in the second factor without a flow. So `f ∘ Φ` is a homomorphism from `σ` to the tensor product
of the Weyl module of `ρ₁` and of the matter module of `ρ₂`. By `homTensorEquivRight` the space of these homomorphisms
is the tensor product of the two line spaces. The realization `r` corresponds to the coproduct of `W_{1+∞}`
(`rowHom_hookHom`), and this gives the compatibility with the actions.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.VOA.CosetInvariants W1Infinity.Algebra VertexSuperAlgebra LinearOPE W1Inf
open Cohomology (VertexSuperModule tmulSpan)
open scoped TensorProduct

variable {K : Type*} [Field K] [Algebra ℚ K] {I I₀ J J₁ J₂ : Type*} [Fintype I] [DecidableEq I] [Fintype I₀]
  [DecidableEq I₀] [IsEmpty I₀] {p : I → Parity} {p₀ : I₀ → Parity} {Ψ : K}
  {ρ₁ : GlRep K (rowParity (n := 1) p₀) J₁} {ρ₂ : GlRep K p J₂} {ρ : GlRep K (rowParity (n := 1) p) J}

/-! ### The free field realization of the Weyl module with a flow -/

variable (Ψ) in
/-- **The free field realization of the Weyl module with a flow.** Let all rows of `I` be odd. Let the representations
`ρ₁` of `𝔤𝔩(1)` and `ρ₂` of `𝔤𝔩(0|L)` with finite bases belong to the representation `ρ` of `𝔤𝔩(1|L)` in the sense of
`IsBlockPair`. Then there is a linear map `f` from the algebra with the letters of `ρ` to the algebra of the free fields
with the letters of `ρ₁` and `ρ₂` with the following properties.

* It commutes with the modes: `f(a₍ₙ₎v) = r(a)₍ₙ₎f(v)`, where `r` is the free field realization `rowHom` of the affine
  algebra. On the left side `a` acts with the flow `h`. On the right side the affine algebra of `𝔤𝔩(1)` acts with the
  flow `h`, and the matter algebra acts without a flow.
* It maps the Weyl module of `ρ` to the tensor product of the Weyl module of `ρ₁` and the matter module of `ρ₂`.
* If `Ψ` is irrational and `ρ` is finite-dimensional, then it is injective on the Weyl module. -/
theorem exists_rowFlowLift (hp : ∀ a, p a = Parity.odd) [Finite J₁] [Finite J₂]
    (hb : ρ.IsBlockPair (rowSplit I I₀) ρ₁ ρ₂) (h : ℕ) : ∃ f : NegExt (0 : Fin 1) Ψ ρ →ₗ[K] RowExt Ψ ρ₁ ρ₂,
      (∀ (a : NegAlgebra p (0 : Fin 1) Ψ) (n : ℤ) v, f ((flowAct (0 : Fin 1) ![h] Ψ ρ).act n a v) =
        (rowFlowAct Ψ ρ₁ ρ₂ h 0).act n (rowHom p p₀ Ψ a) (f v)) ∧
      (∀ v ∈ weyl (negRep (0 : Fin 1) Ψ ρ), f v ∈ rowModule Ψ ρ₁ ρ₂) ∧
      (Finite J → (∀ q : ℚ, algebraMap ℚ K q ≠ Ψ) → ∀ v ∈ weyl (negRep (0 : Fin 1) Ψ ρ), f v = 0 → v = 0) := by
  obtain ⟨f, hf, hfm, hf₀⟩ := exists_rowLift Ψ ρ₁ ρ₂ hb
  obtain ⟨Θ, hΘ, hΘm⟩ := exists_rowFlowEquiv Ψ ρ₁ ρ₂ hp h h
  refine ⟨Θ.symm.toLinearMap ∘ₗ f, fun a n v => ?_, fun v hv => hΘm _ (hfm v hv), fun hJ hΨ v hv hv' =>
    hf₀ hJ hΨ v hv (Θ.symm.map_eq_zero_iff.mp hv')⟩
  -- the realization without a flow commutes also with the modes with a flow
  have h1 : f ((flowAct (0 : Fin 1) ![h] Ψ ρ).act n a v) = (rowFlowAct Ψ ρ₁ ρ₂ h h).act n (rowHom p p₀ Ψ a) (f v) := by
    refine (Flow.map_module_act (F := negFlow p (0 : Fin 1) ![h] Ψ) (F' := negFlow p (0 : Fin 1) ![h] Ψ)
      (S' := VertexSuperModule.ofHom (rowExtHom Ψ ρ₁ ρ₂)) (f := VertexAlgHom.id _) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun x m v => hf _ m v) n a v).trans ?_
    rw [module_rowExtHom Ψ ρ₁ ρ₂ hp]
    rfl
  change Θ.symm (f _) = _
  refine Θ.injective ?_
  rw [hΘ, Θ.apply_symm_apply, h1]
  exact congrArg _ (Θ.apply_symm_apply _).symm

/-! ### The theorem for the line spaces -/

variable {J' J₀ : Type*}

/-- **The images of the homomorphisms.** Let `f` be a map as in `exists_rowFlowLift`, and let `Φ` be an element of the
line space with the flow `h` for the representation `σ ⊗ (-h str)`. Then `f ∘ Φ` is a homomorphism from `σ` to the
tensor product of the Weyl module of `ρ₁` and the matter module of `ρ₂`, where the currents of `𝔤𝔩(0|L)` act by the
total currents in the second factor. -/
private theorem rowFlowLift_mem (h : ℕ) (σ : GlRep K p J')
    {f : NegExt (0 : Fin 1) Ψ ρ →ₗ[K] RowExt Ψ ρ₁ ρ₂}
    (hf : ∀ (a : NegAlgebra p (0 : Fin 1) Ψ) (n : ℤ) v, f ((flowAct (0 : Fin 1) ![h] Ψ ρ).act n a v) =
      (rowFlowAct Ψ ρ₁ ρ₂ h 0).act n (rowHom p p₀ Ψ a) (f v))
    (hfm : ∀ v ∈ weyl (negRep (0 : Fin 1) Ψ ρ), f v ∈ rowModule Ψ ρ₁ ρ₂)
    {Φ : J' → NegExt (0 : Fin 1) Ψ ρ} (hΦ : Φ ∈ flowLine (0 : Fin 1) ![h] Ψ ρ (σ.addStr (-(h : ℤ)))) :
    (fun j => f (Φ j)) ∈ homSpace ((matterExtCurrents Ψ ρ₂).map (tensorInrHom (𝕜 := K)
      (V := NegExt (0 : Fin 1) Ψ ρ₁))) (tmulSpan (closedFlow (0 : Fin 1) ![h] Ψ ρ₁) (matterModule Ψ ρ₂)) σ := by
  refine ⟨fun j => ?_, fun x n j => ?_⟩
  · rw [closedFlow_one]
    exact hfm _ (closedFlow_one (0 : Fin 1) ![h] Ψ ρ ▸ hΦ.1 j)
  -- for the currents with the flow the family `Φ` is a homomorphism from `σ`
  have h1 := ((mem_flowLine_addStr (0 : Fin 1) ![h] ρ σ).mp hΦ).2 x n j
  have h2 := hf (innerCurr p (0 : Fin 1) Ψ x) n (Φ j)
  rw [h1, rowHom_innerCurr, rowFlowAct_inr] at h2
  refine h2.symm.trans ?_
  split_ifs
  · rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, map_finsuppSum]
    exact Finsupp.sum_congr fun i _ => map_smul f _ _
  · exact map_zero f

/-- **The embedding for one column, odd rows and a flow.** Let `Ψ` be irrational, let all rows of `I` be odd, and let
`h ≥ 0`. Let `ρ`, `ρ₁`, `ρ₂` be representations of `𝔤𝔩(1|L)`, `𝔤𝔩(1)` and `𝔤𝔩(0|L)` of the contravariant types `l`, the
first row of `l`, and `l` without the first row, and let `σ` be a representation of `𝔤𝔩(0|L)`, all with finite bases.
Then there is an injective homomorphism of modules over `W_{1+∞}`

    flowLine 0 ![h] Ψ ρ (σ ⊗ (-h str)) → flowLine 0 ![h] Ψ ρ₁ σ₀ ⊗ matterLine Ψ ρ₂ σ.

Here `σ₀` is the representation of the zero Lie superalgebra on a one-dimensional space, and `W_{1+∞}` acts on the right
side through the coproduct. The algebra `W_{1+∞}` acts on the three line spaces by homomorphisms `φ`, `φ₁`, `φ₂` to the
cosets that map `J`, `T`, `V` to the explicit fields, on the line spaces with a flow by the modes with the flow. The
levels for `φ₁` and `φ₂` are those of the boxes `(0, 0, 1)` and `(L, 0, 0)`. -/
theorem exists_flowLineMap_row (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) {l : YoungDiagram}
    (hp : ∀ a, p a = Parity.odd) (h : ℕ) (σ : GlRep K p J') (σ₀ : GlRep K p₀ J₀)
    [Finite J] [Finite J₁] [Finite J₂] [Finite J'] [Unique J₀] {ψ₁ ψ₂ : K}
    {ρ : GlRep K (rowParity (n := 1) p) J} (hρ : ρ.IsContravariant l)
    {ρ₁ : GlRep K (rowParity (n := 1) p₀) J₁} (hρ₁ : ρ₁.IsContravariant (outerPart l 1 0))
    {ρ₂ : GlRep K p J₂} (hρ₂ : ρ₂.IsContravariant (innerPart l 1 0))
    (hψ₁ : ψ₁ = hookLevel p₀ 1 Ψ) (hψ₂ : ψ₂ = -(sdim K p) / (Ψ * (Ψ - 1)))
    {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) (ψ₁ + ψ₂)) (hookCoset p (0 : Fin 1) Ψ).carrier}
    {φ₁ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ₁) (hookCoset p₀ (0 : Fin 1) Ψ).carrier}
    {φ₂ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ₂) (cornerCoset p Ψ).carrier}
    (hφ : ∀ i, (φ (W1Inf.lowSpin 1 (-Ψ) _ i)).1 = hookField p (0 : Fin 1) Ψ i)
    (hφ₁ : ∀ i, (φ₁ (W1Inf.lowSpin 1 (-Ψ) _ i)).1 = hookField p₀ (0 : Fin 1) Ψ i) (hφ₂ : IsCosetHom φ₂) :
    letI := flowLineAct (0 : Fin 1) ![h] ρ φ (σ.addStr (-(h : ℤ)))
    letI := flowLineAct (0 : Fin 1) ![h] ρ₁ φ₁ σ₀
    letI := matterLineAct ρ₂ σ φ₂
    letI := W1Inf.tensorModule 1 (-Ψ) ψ₁ ψ₂ (flowLine (0 : Fin 1) ![h] Ψ ρ₁ σ₀) (matterLine Ψ ρ₂ σ)
    ∃ G : flowLine (0 : Fin 1) ![h] Ψ ρ (σ.addStr (-(h : ℤ))) →ₗ[K]
        flowLine (0 : Fin 1) ![h] Ψ ρ₁ σ₀ ⊗[K] matterLine Ψ ρ₂ σ, Function.Injective G ∧
      VertexModule.IsHom K (W1Inf K 1 (-Ψ) (ψ₁ + ψ₂))
        (M' := flowLine (0 : Fin 1) ![h] Ψ ρ₁ σ₀ ⊗[K] matterLine Ψ ρ₂ σ) G := by
  have : CharZero K := algebraRat.charZero K
  have hb : ρ.IsBlockPair (rowSplit I I₀) ρ₁ ρ₂ := by
    have c₁ : evenCount (rowParity (n := 1) p₀) = 1 := by
      rw [evenCount, Finset.card_filter, Fintype.sum_sum_type, Fin.sum_univ_one, Finset.sum_of_isEmpty]
      rfl
    have c₂ : oddCount (rowParity (n := 1) p₀) = 0 := by
      rw [oddCount, Finset.card_filter, Fintype.sum_sum_type, Fin.sum_univ_one, Finset.sum_of_isEmpty]
      rfl
    exact hρ.isBlockPair rowSplit_par (by rwa [c₁, c₂]) (by rwa [c₁, c₂])
  let := flowLineAct (0 : Fin 1) ![h] ρ φ (σ.addStr (-(h : ℤ)))
  obtain ⟨f, hf, hfm, hf₀⟩ := exists_rowFlowLift Ψ hp hb h
  -- all vectors of the Weyl module of `ρ₁` have the same parity
  obtain ⟨r, hr⟩ := hb.irreducible₁.isBalanced
  have hr' : ∀ v ∈ closedFlow (0 : Fin 1) ![h] Ψ ρ₁, proj (𝕜 := K) r v = v := fun v hv =>
    ColumnSplit.weyl_homog_of_isEmpty (0 : Fin 1) Ψ ρ₁ (fun j => by
      rw [hr, ColumnSplit.weightParity_of_isEmpty, Parity.add_even]) hv.1
  -- the map of the homomorphisms from `σ`
  let R : flowLine (0 : Fin 1) ![h] Ψ ρ (σ.addStr (-(h : ℤ))) →ₗ[K] homSpace ((matterExtCurrents Ψ ρ₂).map
      (tensorInrHom (𝕜 := K) (V := NegExt (0 : Fin 1) Ψ ρ₁)))
        (tmulSpan (closedFlow (0 : Fin 1) ![h] Ψ ρ₁) (matterModule Ψ ρ₂)) σ :=
    (LinearMap.pi fun j => f ∘ₗ LinearMap.proj j ∘ₗ Submodule.subtype _).codRestrict _ fun Φ =>
      rowFlowLift_mem h σ hf hfm Φ.2
  have hR : Function.Injective R := (injective_iff_map_eq_zero _).mpr fun Φ hΦ => Subtype.ext (funext fun j =>
    hf₀ inferInstance hΨ _ (Φ.2.1 j).1 (congrFun (congrArg Subtype.val hΦ) j))
  -- the actions of `W_{1+∞}` on the two factors
  let g₁ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ₁) (NegAlgebra p₀ (0 : Fin 1) Ψ) :=
    (hookCoset p₀ (0 : Fin 1) Ψ).valHom.comp φ₁
  let g₂ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ₂) (Matter p Ψ) := (cornerCoset p Ψ).valHom.comp φ₂
  refine ⟨(homTensorEquivRight hr').symm.toLinearMap ∘ₗ R, (homTensorEquivRight hr').symm.injective.comp hR,
    isHom_homTensorEquivRight_symm_comp_of_act (flowCosetAct (0 : Fin 1) ![h] ρ₁ φ₁)
      (algebraModule ((matterIncl Ψ ρ₂).comp g₂))
      (fun c x m n v =>
        flowAct_commute (0 : Fin 1) ![h] Ψ ρ₁ (φ₁ c) (congrArg Subtype.val (proj_even_hom φ₁ c)) x m n v)
      (fun c m _ hv => flowAct_mem_closedFlow (0 : Fin 1) ![h] Ψ ρ₁ (φ₁ c).2.1 m hv) (fun c x m n v => ?_)
      (fun _ => matterIncl_mem_stab Ψ ρ₂ _) hr' (W1Inf.coprod 1 (-Ψ) ψ₁ ψ₂) R fun n a Φ j => ?_⟩
  · -- the elements of the coset commute with the total currents
    change prod (𝕜 := K) (n : ℤ) _ (prod (𝕜 := K) m ((matterIncl Ψ ρ₂).comp g₂ c) v) = prod (𝕜 := K) m _ _
    rw [modes_comm ((matterExtCurrents Ψ ρ₂).par x) (proj_even_hom ((matterIncl Ψ ρ₂).comp g₂) c)
      (matterIncl_commute ρ₂ φ₂ c x) n m v, Parity.koszulSign_even_right, one_smul]
    rfl
  · refine (hf (φ a).1 n (Φ.1 j)).trans ?_
    rw [rowHom_hookHom (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) hφ hφ₁ hφ₂ hψ₁ hψ₂]
    exact rowFlowAct_superTensorHom Ψ ρ₁ ρ₂ g₁ g₂ h n _ _

end W1Infinity.BRST.Hook
