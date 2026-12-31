module

public import W1Infinity.BRST.LineOperators.Blocks.RowEmbedding
public import W1Infinity.BRST.OneUpperBound
public import W1Infinity.BRST.SpectralFlow.Columns.FlowColumnAction
public import W1Infinity.BRST.SpectralFlow.Columns.FlowColumnMaps
public import W1Infinity.BRST.SpectralFlow.Columns.OneColumnFlow
public import W1Infinity.BRST.SpectralFlow.Columns.RowFlow
public import VertexAlgebraTools.MultiplicitySpaces.HomTensorActions
public import W1Infinity.BRST.SpectralFlow.Reduction.FlowShape
public import W1Infinity.BRST.SpectralFlow.Twist.TwistModules
public import VertexAlgebraTools.FreePairs.LocalizedFlow
public import VertexAlgebraTools.ModeLocalization.TowerMaps
public import VertexAlgebraTools.Modules.TensorHomomorphisms

/-!
# The map of the modules with the twist that removes the last column

The induction on the number `n` of the columns removes one column at a time, by the twists of the maps in
`FlowEmbeddings`. This file contains the map that removes the last column; the map for one column is in `TwistColumns`.
For irrational `Ψ` and a one-dimensional `σ₀` it is a homomorphism of modules of `W_{1+∞}`. It is injective if also `ρ`
is of contravariant type and `pr ≠ 0` (`twistColumnMapLast_injective` of `TwistInjective`).

* `twistColumnMapLast`: **removing the last column**, for `n + 1 ≥ 2` columns and the indices of `𝔤𝔩(M|L)` in the first
  column:

      twistLine (g_0, …, g_n) ρ σ → flowLine 0 (g_n) ρ₁ σ₀ ⊗ twistLine (g_0, …, g_{n-1}) ρ₂ σ.

  It is the twist of the projection `splitNeg` of the affine algebra of `𝔭` to the two groups of columns, which needs
  only `IsFlowSplit` and maps `Ê_{u,r₀}` to `1 ⊗ Ê_{u,r₀}`, followed by `twistTensorEquiv`, applied to the components of
  the homomorphisms. The data are those of `IsLetterSplit` for the last column, and `σ₀` represents `𝔤𝔩(0|0) = 0`.
* `isHom_twistColumnMapLast`: **the map is a homomorphism of modules of `W_{1+∞}`**, which acts on the tensor product
  through the coproduct.

The map is `lastLine` if the flow has `IsFlowShape` and all bases are finite, and zero otherwise
(`twistColumnMapLast_eq`). All statements about the map are for this case.

The column maps use the maps of towers of twists in `VertexAlgebraTools.ModeLocalization.TowerMaps` and the following
lemma.

* `Twisting.evalFst_pow_mem_moduleHoms`: let `(t_j)` be a homomorphism from `σ` to `M ⊗ N` for the currents `1 ⊗ X`, and
  `τ` the sign operator of `M`; the partial evaluations of `(τ^{|j|} ⊗ 1) t_j` in `M` are homomorphisms from `σ` to `N`.

*Proof for the last column.* The projection `f = splitNeg` maps the closed vectors to the tensor product of the closed
vectors of the two groups (`splitNeg_mem_closedFlow`), and it intertwines the modes of a closed vector `c` with the
modes of its projection, which lies in the tensor product of the closed vectors of the two groups
(`splitNeg_flowAct`). On the classes this gives the map `lastBase : A → A₁ ⊗ A'` of the reductions, which intertwines
`[c]₍ₘ₎` with `([·] ⊗ [·])(π c)₍ₘ₎` (`lastBase_act`). The roots `Ê_{u,r₀}` and the currents of `𝔤𝔩(M|L)` are mapped
to `1 ⊗ Ê_{u,r₀}` and `1 ⊗ Ê_ab`, so the twist data correspond (`forall₂_lastRel_twistData`), and the tower map
followed by `twistTensorEquiv` is a map `T(A) → A₁ ⊗ T(A')` (`lastTwist`). Applied to the components of a homomorphism
`Φ` from `σ`, it gives a family `Φ(i, j)` of tensors (`lastFamily`), with a sign `τ^{|j|}` on the first factor; its
partial evaluations are homomorphisms from `σ₀` and from `σ` (`evalFst_pow_mem_moduleHoms`), so it is the family of a
unique element of `flowLine₁ ⊗ twistLine'` (`exists_familyTmul_eq`). The image of an element of `W_{1+∞}` in the coset
is mapped to its coproduct (`splitAlg_last_coset`), and the sign `τ^{|j|} ⊗ 1` commutes with the even modes, so the
map is a homomorphism.
-/

@[expose] public section

noncomputable section

universe u

/-! ### Homomorphisms to a tensor product with a factor without currents -/

namespace W1Infinity.BRST.Twisting

open VertexAlgebraTools ModeLocalization VertexSuperAlgebra
open scoped TensorProduct

variable {K : Type*} [Field K] [Algebra ℚ K]

variable {I J V W M N : Type*} [DecidableEq I] {p : I → Parity} {σ : GlRep K p J} [AddCommGroup V] [Module K V]
  [VertexSuperAlgebra K V] [AddCommGroup W] [Module K W] [VertexSuperAlgebra K W] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] {S : VertexSuperModule K V M} (τ : ModuleSign S) (S' : VertexSuperModule K W N)
  {X : I × I → W}

/-- **Homomorphisms to a tensor product with a factor without currents.** Let `t` be a family of tensors that is a
homomorphism from `σ` for the currents `1 ⊗ X`, and let `τ` be the sign operator of the first factor. Then for every
linear form `ξ` on this factor the partial evaluations of `(τ^{|j|} ⊗ 1) t_j` are a homomorphism from `σ` for `X`. -/
theorem evalFst_pow_mem_moduleHoms (hX : ∀ x : I × I, proj (𝕜 := K) (p x.1 + p x.2) (X x) = X x)
    {t : J → M ⊗[K] N}
    (ht : t ∈ moduleHoms (VertexSuperModule.tensor τ S') (fun x => vac (𝕜 := K) ⊗ₜ[K] X x) σ) (ξ : M →ₗ[K] K) :
    (fun j => evalFst ξ ((τ.pow (σ.par j)).rTensor N (t j))) ∈ moduleHoms S' X σ := by
  intro x n j
  set q := p x.1 + p x.2
  -- the modes of `X x` on the second factor are those of `1 ⊗ X x` after the sign `τ^{|x|}`
  have h1 : (S'.act (n : ℤ) (X x)).lTensor M (t j) =
      (τ.pow q).rTensor N ((VertexSuperModule.tensor τ S').act n (vac (𝕜 := K) ⊗ₜ X x) (t j)) := by
    have e : (S'.act (n : ℤ) (X x)).lTensor M = (τ.pow q).rTensor N ∘ₗ
        (VertexSuperModule.tensor τ S').act n (vac (𝕜 := K) ⊗ₜ X x) := TensorProduct.ext' fun a b => by
      rw [LinearMap.comp_apply, VertexSuperModule.tensor_act_inr τ S' n (hX x), LinearMap.rTensor_tmul,
        LinearMap.lTensor_tmul, τ.pow_pow, Parity.add_self]
      rfl
    exact LinearMap.congr_fun e (t j)
  rw [← evalFst_lTensor, lTensor_rTensor_comm, h1, ht x n j]
  change (evalFst ξ) ((τ.pow (σ.par j)).rTensor N ((τ.pow q).rTensor N _)) = _
  rw [rTensor_pow_pow]
  split_ifs
  · rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, map_finsuppSum, map_finsuppSum]
    -- the vectors `t_i` in the image have the parity `|i| = |x| + |j|`
    refine Finsupp.sum_congr fun i hi => ?_
    rw [map_smul, map_smul, σ.act_par x j i hi, Parity.add_comm (σ.par j)]
  · rw [map_zero, map_zero]

end W1Infinity.BRST.Twisting

/-! ### Removing the last column -/

namespace W1Infinity.BRST.Hook

open VertexAlgebraTools VertexSuperAlgebra LinearOPE GeneratingFunctions W1Infinity.W1Inf W1Infinity.Fock
open scoped TensorProduct

section Signs

variable {K : Type*} [Field K] [Algebra ℚ K] {I J : Type*} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}

/-- **The sign operator of the module with a flow** on the affine algebra of `𝔭` with letters: `v ↦ (-1)^{|v|} v`. -/
def negSign (q : Fin n) (g : Fin n → ℕ) (Ψ : K) (ρ : GlRep K (rowParity (n := n) p) J) :
    ModuleSign (flowAct q g Ψ ρ) :=
  (ModuleSign.ofHom (negIncl q Ψ ρ)).flow (negFlow p q g Ψ)

/-- **The sign operator of the closed vectors**: the restriction of `v ↦ (-1)^{|v|} v`. -/
def closedFlowSign (q : Fin n) (g : Fin n → ℕ) (Ψ : K) (ρ : GlRep K (rowParity (n := n) p) J) :
    ModuleSign (closedFlowModule q g Ψ ρ) :=
  ((negSign q g Ψ ρ).comap (hookClosed p q Ψ).valHom).restrict _ fun _ hv => signTwist_mem_closedFlow q g Ψ ρ hv

/-- **The isomorphism `v ↦ [v]`** from the closed vectors to the reduction, for a flow with `IsFlowShape`. -/
def closedFlowEquiv {q : Fin n} {g : Fin n → ℕ} (Ψ : K) (ρ : GlRep K (rowParity (n := n) p) J) [Finite J]
    (hg : IsFlowShape q g) : closedFlow q g Ψ ρ ≃ₗ[K] flowCohomology q g Ψ ρ 0 :=
  LinearEquiv.ofBijective (closedFlowClass q g Ψ ρ) (hg.closedFlowClass_bijective q Ψ ρ)

/-- The isomorphism `closedFlowEquiv` is the map `v ↦ [v]`. -/
theorem closedFlowEquiv_apply {q : Fin n} {g : Fin n → ℕ} (Ψ : K) (ρ : GlRep K (rowParity (n := n) p) J) [Finite J]
    (hg : IsFlowShape q g) (v : closedFlow q g Ψ ρ) : closedFlowEquiv Ψ ρ hg v = closedFlowClass q g Ψ ρ v := rfl

/-- The inclusion of the coset in the algebra of the closed vectors. -/
def cosetToClosed (p : I → Parity) (q : Fin n) (Ψ : K) :
    VertexAlgHom K (hookCoset p q Ψ).carrier (hookClosed p q Ψ).carrier :=
  VertexAlgebraTools.subalgebraHom (VertexAlgHom.id _) fun _ hv => hv.1

/-- The tensor product of two compositions of homomorphisms is the composition of the tensor products. -/
theorem superTensorHom_superTensorHom {V W V' W' V'' W'' : Type*} [AddCommGroup V] [Module K V]
    [VertexSuperAlgebra K V] [AddCommGroup W] [Module K W] [VertexSuperAlgebra K W] [AddCommGroup V'] [Module K V']
    [VertexSuperAlgebra K V'] [AddCommGroup W'] [Module K W'] [VertexSuperAlgebra K W'] [AddCommGroup V'']
    [Module K V''] [VertexSuperAlgebra K V''] [AddCommGroup W''] [Module K W''] [VertexSuperAlgebra K W'']
    (f : VertexAlgHom K V' V'') (g : VertexAlgHom K W' W'') (f' : VertexAlgHom K V V') (g' : VertexAlgHom K W W')
    (t : V ⊗[K] W) : superTensorHom f g (superTensorHom f' g' t) = superTensorHom (f.comp f') (g.comp g') t := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  | tmul x y => rfl

/-- The tensor product of two identities is the identity. -/
theorem superTensorHom_id_id {V W : Type*} [AddCommGroup V] [Module K V] [VertexSuperAlgebra K V] [AddCommGroup W]
    [Module K W] [VertexSuperAlgebra K W] (t : V ⊗[K] W) :
    superTensorHom (VertexAlgHom.id V) (VertexAlgHom.id W) t = t := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, hx, hy]
  | tmul x y => rfl

/-- **A flow of one column has the conditions `IsFlowShape`.** -/
theorem isFlowShape_one (α : ℕ) : IsFlowShape (0 : Fin 1) ![α] where
  mono a b _ := le_of_eq (congrArg _ (Subsingleton.elim a b))
  const i _ := congrArg _ (Subsingleton.elim i 0)

end Signs

variable {K : Type u} [Field K] [Algebra ℚ K] {I I₀ J J₀ J₁ J₂ J' : Type} [Fintype I] [DecidableEq I] [Fintype I₀]
  [DecidableEq I₀] [IsEmpty I₀] {p : I → Parity} {p₀ : I₀ → Parity}

/-- The first column of `n + 1` columns, for the first column of `n` columns. -/
theorem castSucc_eq_zero {n : ℕ} {q : Fin n} (hq : (q : ℕ) = 0) : ((q.castSucc : Fin (n + 1)) : ℕ) = 0 := by
  rw [Fin.val_castSucc, hq]

section LastSplit

variable {n : ℕ} {q : Fin n} (Ψ : K) {g : Fin (n + 1) → ℕ} {ρ : GlRep K (rowParity (n := n + 1) p) J}
  {ρ₁ : GlRep K (rowParity (n := 1) p₀) J₁} {ρ₂ : GlRep K (rowParity (n := n) p) J₂}
  {pr : (J →₀ K) →ₗ[K] (J₁ × J₂ →₀ K)} (h : (ColumnSplit.last p p₀ q).IsLetterSplit ρ ρ₁ ρ₂ pr)

omit [Fintype I] [DecidableEq I] [Fintype I₀] [DecidableEq I₀] [IsEmpty I₀] in
/-- The restriction of a flow with `IsFlowShape` to the first `n` columns has `IsFlowShape`. -/
theorem IsFlowShape.castSucc (hg : IsFlowShape q.castSucc g) : IsFlowShape q (g ∘ Fin.castSucc) where
  mono := hg.mono.comp Fin.strictMono_castSucc.monotone
  const i hi := hg.const i.castSucc (Fin.castSucc_le_castSucc_iff.mpr hi)

include h in
/-- **The projection without letters on the hatted currents of the first `n` columns**: `Ê_rs ↦ 1 ⊗ Ê_rs`. -/
theorem splitAlg_last_inr (a b : Row n I) : (ColumnSplit.last p p₀ q).splitAlg Ψ
    (neg p q.castSucc Ψ ((ColumnSplit.last p p₀ q).rows (.inr a)) ((ColumnSplit.last p p₀ q).rows (.inr b))) =
      vac (𝕜 := K) ⊗ₜ neg p q Ψ a b := by
  -- compare the images in the algebras with letters
  refine TensorProduct.map_injective_of_flat_flat _ _ (extendHom_injective (negRep (0 : Fin 1) Ψ ρ₁))
    (extendHom_injective (negRep q Ψ ρ₂)) ?_
  change superTensorHom (negIncl (0 : Fin 1) Ψ ρ₁) (negIncl q Ψ ρ₂) _ =
    superTensorHom (negIncl (0 : Fin 1) Ψ ρ₁) (negIncl q Ψ ρ₂) _
  rw [← ColumnSplit.splitNeg_negIncl Ψ h, ColumnSplit.splitNeg_neg_inr Ψ h, superTensorHom_tmul, VertexAlgHom.map_vac]
  rfl

variable {Ψ} in
/-- **The pairs of modes that the projection to the last column and the other columns intertwines**: the class `[c]`
of a closed vector `c` of the affine algebra of `𝔭`, and the class `([·] ⊗ [·])(d)` of a preimage `d` of its projection
in the tensor product of the closed vectors of the two groups. -/
def LastRel (a : HookReduction p q.castSucc Ψ) (b : HookReduction p₀ (0 : Fin 1) Ψ ⊗[K] HookReduction p q Ψ) :
    Prop :=
  ∃ (c : (hookClosed p q.castSucc Ψ).carrier)
    (d : (hookClosed p₀ (0 : Fin 1) Ψ).carrier ⊗[K] (hookClosed p q Ψ).carrier),
    superTensorHom (hookClosed p₀ (0 : Fin 1) Ψ).valHom (hookClosed p q Ψ).valHom d =
      (ColumnSplit.last p p₀ q).splitAlg Ψ c.1 ∧ hookClass p q.castSucc Ψ c = a ∧
        superTensorHom (hookClass p₀ (0 : Fin 1) Ψ) (hookClass p q Ψ) d = b

include h in
/-- **The roots are a pair**: `Ê_{u,r₀} ↦ 1 ⊗ Ê_{u,r₀}`. -/
theorem lastRel_root (hq : (q : ℕ) = 0) (u : I) :
    LastRel (p₀ := p₀) (reductionRoot p q.castSucc Ψ (castSucc_eq_zero hq) u)
      (vac (𝕜 := K) ⊗ₜ reductionRoot p q Ψ hq u) :=
  ⟨⟨rootCurr p q.castSucc Ψ u, rootCurr_mem p q.castSucc Ψ (castSucc_eq_zero hq) u⟩,
    vac (𝕜 := K) ⊗ₜ ⟨rootCurr p q Ψ u, rootCurr_mem p q Ψ hq u⟩,
    by rw [superTensorHom_tmul, VertexAlgHom.map_vac]; exact (splitAlg_last_inr Ψ h (.inr u) (.inl q)).symm, rfl,
    by rw [superTensorHom_tmul, VertexAlgHom.map_vac]; rfl⟩

include h in
/-- **The currents of `𝔤𝔩(M|L)` are a pair**: `Ê_ab ↦ 1 ⊗ Ê_ab`. -/
theorem lastRel_curr (x : I × I) :
    LastRel (p₀ := p₀) (reductionCurr p q.castSucc Ψ x) (vac (𝕜 := K) ⊗ₜ reductionCurr p q Ψ x) :=
  ⟨⟨innerCurr p q.castSucc Ψ x, innerCurr_mem p q.castSucc Ψ x⟩,
    vac (𝕜 := K) ⊗ₜ ⟨innerCurr p q Ψ x, innerCurr_mem p q Ψ x⟩,
    by rw [superTensorHom_tmul, VertexAlgHom.map_vac]; exact (splitAlg_last_inr Ψ h (.inr x.1) (.inr x.2)).symm,
    rfl, by rw [superTensorHom_tmul, VertexAlgHom.map_vac]; rfl⟩

include h in
/-- **The twist data of the `n + 1` columns and of the first `n` columns correspond**:
`(Ê_{u,r₀}, g_0 - m) ↦ (1 ⊗ Ê_{u,r₀}, g_0 - m)`. -/
theorem forall₂_lastRel_twistData (hq : (q : ℕ) = 0) :
    List.Forall₂ (ModeLocalization.DatumRel (LastRel (p₀ := p₀) (Ψ := Ψ)))
      (twistData p q.castSucc Ψ (castSucc_eq_zero hq) g)
      ((twistData p q Ψ hq (g ∘ Fin.castSucc)).map
        (ModeLocalization.TwistDatum.inr (HookReduction p₀ (0 : Fin 1) Ψ))) := by
  rw [List.forall₂_map_right_iff, twistData, twistData]
  refine ModeLocalization.forall₂_flatMap _ fun u _ => ?_
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact List.forall₂_same.mpr fun i _ => ⟨lastRel_root Ψ h hq u.1, rfl⟩

section Coset

variable {ψ₁ ψ₂ : K} (h0 : Ψ ≠ 0) (h1 : Ψ ≠ 1) (hψ₁ : ψ₁ = hookLevel p₀ 1 Ψ) (hψ₂ : ψ₂ = hookLevel p n Ψ)
  {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) (ψ₁ + ψ₂)) (hookCoset p q.castSucc Ψ).carrier}
  {φ₁ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ₁) (hookCoset p₀ (0 : Fin 1) Ψ).carrier}
  {φ₂ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ₂) (hookCoset p q Ψ).carrier}
  (hφ : ∀ i, (φ (W1Inf.lowSpin 1 (-Ψ) _ i)).1 = hookField p q.castSucc Ψ i)
  (hφ₁ : ∀ i, (φ₁ (W1Inf.lowSpin 1 (-Ψ) _ i)).1 = hookField p₀ (0 : Fin 1) Ψ i)
  (hφ₂ : ∀ i, (φ₂ (W1Inf.lowSpin 1 (-Ψ) _ i)).1 = hookField p q Ψ i)
include h h0 h1 hψ₁ hψ₂ hφ hφ₁ hφ₂

/-- **The projection without letters maps the image of an element of `W_{1+∞}` in the coset to the image of its
coproduct.** -/
theorem splitAlg_last_coset (c : W1Inf K 1 (-Ψ) (ψ₁ + ψ₂)) : (ColumnSplit.last p p₀ q).splitAlg Ψ (φ c).1 =
    superTensorHom ((hookCoset p₀ (0 : Fin 1) Ψ).valHom.comp φ₁) ((hookCoset p q Ψ).valHom.comp φ₂)
      (coprod 1 (-Ψ) ψ₁ ψ₂ c) := by
  -- compare the images in the algebras with letters
  refine TensorProduct.map_injective_of_flat_flat _ _ (extendHom_injective (negRep (0 : Fin 1) Ψ ρ₁))
    (extendHom_injective (negRep q Ψ ρ₂)) ?_
  change superTensorHom (negIncl (0 : Fin 1) Ψ ρ₁) (negIncl q Ψ ρ₂) _ =
    superTensorHom (negIncl (0 : Fin 1) Ψ ρ₁) (negIncl q Ψ ρ₂) _
  rw [← ColumnSplit.splitNeg_negIncl Ψ h, ColumnSplit.splitNeg_coset h0 h1 h hψ₁ hψ₂ hφ hφ₁ hφ₂,
    superTensorHom_superTensorHom]

/-- **The elements of the coset are pairs**, with their coproducts. -/
theorem lastRel_coset (c : W1Inf K 1 (-Ψ) (ψ₁ + ψ₂)) :
    LastRel (p₀ := p₀) (cosetClass p q.castSucc Ψ (φ c)).1
      (superTensorHom ((reductionCoset p₀ (0 : Fin 1) Ψ).valHom.comp ((cosetClass p₀ (0 : Fin 1) Ψ).comp φ₁))
        ((reductionCoset p q Ψ).valHom.comp ((cosetClass p q Ψ).comp φ₂)) (coprod 1 (-Ψ) ψ₁ ψ₂ c)) :=
  ⟨⟨(φ c).1, (φ c).2.1⟩, superTensorHom ((cosetToClosed p₀ (0 : Fin 1) Ψ).comp φ₁)
    ((cosetToClosed p q Ψ).comp φ₂) (coprod 1 (-Ψ) ψ₁ ψ₂ c),
    (superTensorHom_superTensorHom _ _ _ _ _).trans (splitAlg_last_coset Ψ h h0 h1 hψ₁ hψ₂ hφ hφ₁ hφ₂ c).symm, rfl,
    superTensorHom_superTensorHom _ _ _ _ _⟩

end Coset

variable [Finite J] [Finite J₁] [Finite J₂]

/-- **The projection of the closed vectors** to the tensor product of the closed vectors of the last column and of the
other columns. -/
def lastSplit : closedFlow q.castSucc g Ψ ρ →ₗ[K]
    closedFlow (0 : Fin 1) ![g (Fin.last n)] Ψ ρ₁ ⊗[K] closedFlow q (g ∘ Fin.castSucc) Ψ ρ₂ :=
  (LinearEquiv.ofInjective (TensorProduct.mapIncl _ _)
      (Module.Flat.tensorProduct_mapIncl_injective_of_right _ _)).symm.toLinearMap ∘ₗ
    ((ColumnSplit.splitNeg Ψ h).toLinearMap ∘ₗ (closedFlow q.castSucc g Ψ ρ).subtype).codRestrict _ fun v => by
      rw [← tmulSpan_eq_range]
      exact ColumnSplit.splitNeg_mem_closedFlow Ψ h (isFlowSplit_last q g) v.2

/-- The projection of the closed vectors is the projection `splitNeg`. -/
theorem mapIncl_lastSplit (v : closedFlow q.castSucc g Ψ ρ) :
    TensorProduct.mapIncl _ _ (lastSplit Ψ h v) = ColumnSplit.splitNeg Ψ h v.1 :=
  congrArg Subtype.val ((LinearEquiv.ofInjective (TensorProduct.mapIncl _ _)
    (Module.Flat.tensorProduct_mapIncl_injective_of_right _ _)).apply_symm_apply ⟨_, _⟩)

/-- **The projection of the closed vectors intertwines the modes** of a closed vector `c` and of a preimage `d` of its
projection. -/
theorem lastSplit_act (c : (hookClosed p q.castSucc Ψ).carrier)
    (d : (hookClosed p₀ (0 : Fin 1) Ψ).carrier ⊗[K] (hookClosed p q Ψ).carrier)
    (hd : superTensorHom (hookClosed p₀ (0 : Fin 1) Ψ).valHom (hookClosed p q Ψ).valHom d =
      (ColumnSplit.last p p₀ q).splitAlg Ψ c.1) (m : ℤ) (v : closedFlow q.castSucc g Ψ ρ) :
    lastSplit Ψ h ((closedFlowModule q.castSucc g Ψ ρ).act m c v) =
      (VertexSuperModule.tensor (closedFlowSign (0 : Fin 1) ![g (Fin.last n)] Ψ ρ₁)
        (closedFlowModule q (g ∘ Fin.castSucc) Ψ ρ₂)).act m d (lastSplit Ψ h v) := by
  apply Module.Flat.tensorProduct_mapIncl_injective_of_right
  rw [mapIncl_lastSplit, coe_closedFlowModule_act, ColumnSplit.splitNeg_flowAct Ψ h (isFlowSplit_last q g), ← hd]
  -- the projection on the tensor product of the closed vectors
  refine Eq.trans ?_ (VertexSuperModule.tensor_act_map (σ := closedFlowSign (0 : Fin 1) ![g (Fin.last n)] Ψ ρ₁)
    (S' := closedFlowModule q (g ∘ Fin.castSucc) Ψ ρ₂) (σ₁ := negSign (0 : Fin 1) ![g (Fin.last n)] Ψ ρ₁)
    (S₁' := flowAct q (g ∘ Fin.castSucc) Ψ ρ₂) (fun _ _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) m d
    (lastSplit Ψ h v)).symm
  rw [show TensorProduct.map (closedFlow _ _ Ψ ρ₁).subtype (closedFlow _ _ Ψ ρ₂).subtype (lastSplit Ψ h v) =
    ColumnSplit.splitNeg Ψ h v.1 from mapIncl_lastSplit Ψ h v]
  rfl

/-- **The projection on the reductions**: `[v] ↦ ([·] ⊗ [·])(f(v))`, for the projection `f` of the closed vectors to
the tensor product of the closed vectors of the last column and of the other columns. -/
def lastBase (hg : IsFlowShape q.castSucc g) : flowCohomology q.castSucc g Ψ ρ 0 →ₗ[K]
    flowCohomology (0 : Fin 1) ![g (Fin.last n)] Ψ ρ₁ 0 ⊗[K] flowCohomology q (g ∘ Fin.castSucc) Ψ ρ₂ 0 :=
  TensorProduct.map (closedFlowClass (0 : Fin 1) ![g (Fin.last n)] Ψ ρ₁)
      (closedFlowClass q (g ∘ Fin.castSucc) Ψ ρ₂) ∘ₗ
    lastSplit Ψ h ∘ₗ (closedFlowEquiv Ψ ρ hg).symm.toLinearMap

/-- The projection on the reductions on the class of a closed vector. -/
theorem lastBase_closedFlowClass (hg : IsFlowShape q.castSucc g) (x : closedFlow q.castSucc g Ψ ρ) :
    lastBase Ψ h hg (closedFlowClass q.castSucc g Ψ ρ x) =
      TensorProduct.map (closedFlowClass (0 : Fin 1) ![g (Fin.last n)] Ψ ρ₁)
        (closedFlowClass q (g ∘ Fin.castSucc) Ψ ρ₂) (lastSplit Ψ h x) := by
  rw [← closedFlowEquiv_apply Ψ ρ hg, lastBase, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]

/-- **The projection on the reductions intertwines the modes** of the pairs of `LastRel`. -/
theorem lastBase_act (hg : IsFlowShape q.castSucc g) {a : HookReduction p q.castSucc Ψ}
    {b : HookReduction p₀ (0 : Fin 1) Ψ ⊗[K] HookReduction p q Ψ} (hab : LastRel a b) (m : ℤ)
    (v : flowCohomology q.castSucc g Ψ ρ 0) :
    lastBase Ψ h hg ((flowModule q.castSucc g Ψ ρ 0).act m a v) =
      (VertexSuperModule.tensor (flowSign (0 : Fin 1) ![g (Fin.last n)] Ψ ρ₁ 0)
        (flowModule q (g ∘ Fin.castSucc) Ψ ρ₂ 0)).act m b (lastBase Ψ h hg v) := by
  obtain ⟨c, d, hd, rfl, rfl⟩ := hab
  obtain ⟨x, rfl⟩ := (closedFlowEquiv Ψ ρ hg).surjective v
  rw [closedFlowEquiv_apply, ← closedFlowClass_act, lastBase_closedFlowClass, lastBase_closedFlowClass,
    lastSplit_act Ψ h c d hd]
  -- the classes of the two groups intertwine the modes and the sign operators
  exact VertexSuperModule.tensor_act_map (σ := closedFlowSign (0 : Fin 1) ![g (Fin.last n)] Ψ ρ₁)
    (S' := closedFlowModule q (g ∘ Fin.castSucc) Ψ ρ₂) (σ₁ := flowSign (0 : Fin 1) ![g (Fin.last n)] Ψ ρ₁ 0)
    (S₁' := flowModule q (g ∘ Fin.castSucc) Ψ ρ₂ 0) (fun n a x => closedFlowClass_act _ _ Ψ ρ₁ n a x)
    (fun x => (flowSign_closedFlowClass _ _ Ψ ρ₁ x).symm) (fun n a x => closedFlowClass_act _ _ Ψ ρ₂ n a x) m d _

variable (hq : (q : ℕ) = 0)

/-- **The twist of the projection**: the map `T(A) → A₁ ⊗ T(A')` of the module with the twist for `n + 1` columns to the
tensor product of the reduction of the last column and of the module with the twist for the first `n` columns. It is the
map of the towers (`towerMap`) followed by `twistTensorEquiv`. -/
def lastTwist (hg : IsFlowShape q.castSucc g) :
    (twistFlowModule q.castSucc (castSucc_eq_zero hq) Ψ g ρ).carrier →ₗ[K]
      flowCohomology (0 : Fin 1) ![g (Fin.last n)] Ψ ρ₁ 0 ⊗[K]
        (twistFlowModule q hq Ψ (g ∘ Fin.castSucc) ρ₂).carrier :=
  (ModeLocalization.twistTensorEquiv (twistData p q Ψ hq (g ∘ Fin.castSucc))
      (flowBundled (0 : Fin 1) ![g (Fin.last n)] Ψ ρ₁)
      (flowBundled q (g ∘ Fin.castSucc) Ψ ρ₂)).toLinearMap ∘ₗ
    ModeLocalization.towerMap (LastRel (p₀ := p₀) (Ψ := Ψ)) (twistData p q.castSucc Ψ (castSucc_eq_zero hq) g)
      ((twistData p q Ψ hq (g ∘ Fin.castSucc)).map (ModeLocalization.TwistDatum.inr (HookReduction p₀ (0 : Fin 1) Ψ)))
      (flowBundled q.castSucc g Ψ ρ)
      ((flowBundled (0 : Fin 1) ![g (Fin.last n)] Ψ ρ₁).tensor (flowBundled q (g ∘ Fin.castSucc) Ψ ρ₂))
      (lastBase Ψ h hg) (fun _ _ hab m v => lastBase_act Ψ h hg hab m v) (forall₂_lastRel_twistData Ψ h hq)

/-- **The twist of the projection intertwines the modes** of the pairs of `LastRel`. -/
theorem lastTwist_act (hg : IsFlowShape q.castSucc g) {a : HookReduction p q.castSucc Ψ}
    {b : HookReduction p₀ (0 : Fin 1) Ψ ⊗[K] HookReduction p q Ψ} (hab : LastRel a b) (m : ℤ)
    (w : (twistFlowModule q.castSucc (castSucc_eq_zero hq) Ψ g ρ).carrier) :
    lastTwist Ψ h hq hg ((twistFlowModule q.castSucc (castSucc_eq_zero hq) Ψ g ρ).mod.act m a w) =
      (VertexSuperModule.tensor (flowSign (0 : Fin 1) ![g (Fin.last n)] Ψ ρ₁ 0)
        (twistFlowModule q hq Ψ (g ∘ Fin.castSucc) ρ₂).mod).act m b (lastTwist Ψ h hq hg w) := by
  exact (congrArg (ModeLocalization.twistTensorEquiv (twistData p q Ψ hq (g ∘ Fin.castSucc))
    (flowBundled (0 : Fin 1) ![g (Fin.last n)] Ψ ρ₁) (flowBundled q (g ∘ Fin.castSucc) Ψ ρ₂))
      (ModeLocalization.towerMap_act _ _ _ _ _ _ _ _ a b hab m w)).trans
        (ModeLocalization.twistTensorEquiv_act _ _ _ m b _)

end LastSplit

/-! ### The map of the line spaces -/

section Last

variable {n : ℕ} {q : Fin n} (hq : (q : ℕ) = 0) (Ψ : K) {g : Fin (n + 1) → ℕ}
  {ρ : GlRep K (rowParity (n := n + 1) p) J} {ρ₁ : GlRep K (rowParity (n := 1) p₀) J₁}
  {ρ₂ : GlRep K (rowParity (n := n) p) J₂} {pr : (J →₀ K) →ₗ[K] (J₁ × J₂ →₀ K)}
  (h : (ColumnSplit.last p p₀ q).IsLetterSplit ρ ρ₁ ρ₂ pr) (σ : GlRep K p J') (σ₀ : GlRep K p₀ J₀)

section Family

variable [Finite J] [Finite J₁] [Finite J₂] (hg : IsFlowShape q.castSucc g)

/-- The representative in the closed vectors of a class of the reduction of the last column. -/
abbrev lastRep (ρ₁ : GlRep K (rowParity (n := 1) p₀) J₁) (α : ℕ) :
    flowCohomology (0 : Fin 1) ![α] Ψ ρ₁ 0 →ₗ[K] NegExt (0 : Fin 1) Ψ ρ₁ :=
  (isFlowShape_one α).flowRepresentative (0 : Fin 1) Ψ ρ₁

/-- **The family of tensors of the image of a homomorphism** `Φ` from `σ`: `Φ(i, j) = (R ∘ τ^{|j|} ⊗ 1)(θ(Φ_j))`, where
`θ = lastTwist` is the twist of the projection, `τ` the sign operator of the reduction of the last column and `R` the
representative of a class in the closed vectors. It does not depend on `i`. -/
def lastFamily : twistLine q.castSucc (castSucc_eq_zero hq) Ψ g ρ σ →ₗ[K]
    (J₀ × J' → NegExt (0 : Fin 1) Ψ ρ₁ ⊗[K] (twistFlowModule q hq Ψ (g ∘ Fin.castSucc) ρ₂).carrier) :=
  LinearMap.pi fun ij => (lastRep Ψ ρ₁ (g (Fin.last n)) ∘ₗ
      (flowSign (0 : Fin 1) ![g (Fin.last n)] Ψ ρ₁ 0).pow (σ.par ij.2)).rTensor _ ∘ₗ
    lastTwist Ψ h hq hg ∘ₗ LinearMap.proj ij.2 ∘ₗ (twistLine q.castSucc (castSucc_eq_zero hq) Ψ g ρ σ).subtype

/-- The tensors of the family of a homomorphism. -/
theorem lastFamily_apply (Φ : twistLine q.castSucc (castSucc_eq_zero hq) Ψ g ρ σ) (ij : J₀ × J') :
    lastFamily (J₀ := J₀) hq Ψ h σ hg Φ ij = (lastRep Ψ ρ₁ (g (Fin.last n)) ∘ₗ
      (flowSign (0 : Fin 1) ![g (Fin.last n)] Ψ ρ₁ 0).pow (σ.par ij.2)).rTensor _ (lastTwist Ψ h hq hg (Φ.1 ij.2)) :=
  rfl

variable [Finite J₀] [Finite J']

/-- **The family of a homomorphism is the family of an element of `flowLine₁ ⊗ twistLine'`.** Its partial evaluations in
the second factor are closed vectors of the last column, and its partial evaluations in the first factor are
homomorphisms from `σ`, because the twist of the projection maps the currents `Ê_ab` to `1 ⊗ Ê_ab`. -/
theorem lastFamily_mem (Φ : twistLine q.castSucc (castSucc_eq_zero hq) Ψ g ρ σ) :
    lastFamily (J₀ := J₀) hq Ψ h σ hg Φ ∈ LinearMap.range (familyTmul ∘ₗ
      TensorProduct.mapIncl (flowLine (0 : Fin 1) ![g (Fin.last n)] Ψ ρ₁ σ₀)
        (twistLine q hq Ψ (g ∘ Fin.castSucc) ρ₂ σ)) := by
  -- the values in the last column are closed vectors
  have h₁ : ∀ (j : J') (η : (twistFlowModule q hq Ψ (g ∘ Fin.castSucc) ρ₂).carrier →ₗ[K] K),
      (fun i => evalSnd η (lastFamily hq Ψ h σ hg Φ (i, j))) ∈ flowLine (0 : Fin 1) ![g (Fin.last n)] Ψ ρ₁ σ₀ :=
    fun j η => mem_homSpace_of_isEmpty fun i => by
      rw [lastFamily_apply, evalSnd_rTensor, LinearMap.comp_apply]
      exact Submodule.coe_mem _
  -- the twist of the projection maps the currents `Ê_ab` to `1 ⊗ Ê_ab`
  have ht : (fun j => lastTwist Ψ h hq hg (Φ.1 j)) ∈ moduleHoms (VertexSuperModule.tensor
      (flowSign (0 : Fin 1) ![g (Fin.last n)] Ψ ρ₁ 0) (twistFlowModule q hq Ψ (g ∘ Fin.castSucc) ρ₂).mod)
        (fun x => vac (𝕜 := K) ⊗ₜ[K] (reductionCurrents p q Ψ).X x) σ :=
    comp_mem_moduleHoms (lastTwist Ψ h hq hg) (fun x m y => lastTwist_act Ψ h hq hg (lastRel_curr Ψ h x) m y) Φ.2
  have h₂ : ∀ (i : J₀) (ξ : NegExt (0 : Fin 1) Ψ ρ₁ →ₗ[K] K),
      (fun j => evalFst ξ (lastFamily hq Ψ h σ hg Φ (i, j))) ∈ twistLine q hq Ψ (g ∘ Fin.castSucc) ρ₂ σ := fun i ξ => by
    have h1 := Twisting.evalFst_pow_mem_moduleHoms (flowSign (0 : Fin 1) ![g (Fin.last n)] Ψ ρ₁ 0)
      (twistFlowModule q hq Ψ (g ∘ Fin.castSucc) ρ₂).mod (reductionCurrents p q Ψ).par ht
        (ξ ∘ₗ lastRep Ψ ρ₁ (g (Fin.last n)))
    refine (congrArg (· ∈ twistLine q hq Ψ (g ∘ Fin.castSucc) ρ₂ σ) (funext fun j => ?_)).mp h1
    rw [lastFamily_apply, LinearMap.rTensor_comp, LinearMap.comp_apply, evalFst_rTensor,
      evalFst_rTensor, evalFst_rTensor]
  obtain ⟨u, hu⟩ := exists_familyTmul_eq h₁ h₂
  exact ⟨u, hu⟩

/-- **The map of the line spaces for the last column**: a homomorphism `Φ` goes to the unique element of
`flowLine₁ ⊗ twistLine'` whose family of tensors is the family of `Φ` (`lastFamily`). -/
def lastLine : twistLine q.castSucc (castSucc_eq_zero hq) Ψ g ρ σ →ₗ[K]
    flowLine (0 : Fin 1) ![g (Fin.last n)] Ψ ρ₁ σ₀ ⊗[K] twistLine q hq Ψ (g ∘ Fin.castSucc) ρ₂ σ :=
  (LinearEquiv.ofInjective (familyTmul ∘ₗ TensorProduct.mapIncl (flowLine (0 : Fin 1) ![g (Fin.last n)] Ψ ρ₁ σ₀)
      (twistLine q hq Ψ (g ∘ Fin.castSucc) ρ₂ σ)) (familyTmul_mapIncl_injective _ _)).symm.toLinearMap ∘ₗ
    (lastFamily hq Ψ h σ hg).codRestrict _ (lastFamily_mem hq Ψ h σ σ₀ hg)

/-- The family of the image of a homomorphism under `lastLine` is the family of the homomorphism. -/
theorem lastLine_family (Φ : twistLine q.castSucc (castSucc_eq_zero hq) Ψ g ρ σ) :
    familyTmul (TensorProduct.mapIncl _ _ (lastLine hq Ψ h σ σ₀ hg Φ)) = lastFamily hq Ψ h σ hg Φ :=
  congrArg Subtype.val ((LinearEquiv.ofInjective (familyTmul ∘ₗ TensorProduct.mapIncl
    (flowLine (0 : Fin 1) ![g (Fin.last n)] Ψ ρ₁ σ₀) (twistLine q hq Ψ (g ∘ Fin.castSucc) ρ₂ σ))
      (familyTmul_mapIncl_injective _ _)).apply_symm_apply ⟨_, lastFamily_mem hq Ψ h σ σ₀ hg Φ⟩)

end Family

open scoped Classical in
/-- **Removing the last column of the module with the twist**: the twist of the projection to the last column and the
other columns, applied to the components of the homomorphisms. It is defined for flows with `IsFlowShape` and finite
bases; otherwise it is zero. -/
def twistColumnMapLast (h : (ColumnSplit.last p p₀ q).IsLetterSplit ρ ρ₁ ρ₂ pr) (σ : GlRep K p J')
    (σ₀ : GlRep K p₀ J₀) : twistLine q.castSucc (castSucc_eq_zero hq) Ψ g ρ σ →ₗ[K]
    flowLine (0 : Fin 1) ![g (Fin.last n)] Ψ ρ₁ σ₀ ⊗[K] twistLine q hq Ψ (g ∘ Fin.castSucc) ρ₂ σ :=
  if hc : IsFlowShape q.castSucc g ∧ Finite J ∧ Finite J₁ ∧ Finite J₂ ∧ Finite J₀ ∧ Finite J' then
    haveI := hc.2.1
    haveI := hc.2.2.1
    haveI := hc.2.2.2.1
    haveI := hc.2.2.2.2.1
    haveI := hc.2.2.2.2.2
    lastLine hq Ψ h σ σ₀ hc.1
  else 0

/-- For flows with `IsFlowShape` and finite bases the map is `lastLine`. -/
theorem twistColumnMapLast_eq [Finite J] [Finite J₁] [Finite J₂] [Finite J₀] [Finite J']
    (hg : IsFlowShape q.castSucc g) : twistColumnMapLast hq Ψ h σ σ₀ = lastLine hq Ψ h σ σ₀ hg := by
  rw [twistColumnMapLast, dite_eq_left ⟨hg, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩]

/-- **The family of the image** of a homomorphism under the map that removes the last column is the family of the
homomorphism. -/
theorem twistColumnMapLast_family [Finite J] [Finite J₁] [Finite J₂] [Finite J₀] [Finite J']
    (hg : IsFlowShape q.castSucc g) (Φ : twistLine q.castSucc (castSucc_eq_zero hq) Ψ g ρ σ) :
    familyTmul (TensorProduct.mapIncl _ _ (twistColumnMapLast hq Ψ h σ σ₀ Φ)) = lastFamily hq Ψ h σ hg Φ := by
  rw [twistColumnMapLast_eq hq Ψ h σ σ₀ hg, lastLine_family]

end Last

/-! ### The map of the last column is a homomorphism -/

omit [Algebra ℚ K] in
/-- The tensors of the family of an element of the tensor product of two spaces of families. -/
theorem familyTmul_mapIncl_apply {V W J₁' J₂' : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (S : Submodule K (J₁' → V)) (T : Submodule K (J₂' → W)) (u : S ⊗[K] T) (ij : J₁' × J₂') :
    familyTmul (TensorProduct.mapIncl S T u) ij =
      TensorProduct.map (LinearMap.proj ij.1 ∘ₗ S.subtype) (LinearMap.proj ij.2 ∘ₗ T.subtype) u := by
  induction u using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, Pi.add_apply, hx, hy, map_add]
  | tmul a b => rfl

/-- The modes of `W_{1+∞}` on a tensor product of two modules are the modes of the coproduct. -/
private theorem tensorModule_act {ε₁ ε₂ ψ χ : K} {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N]
    [Module K N] [VertexModule K (W1Inf K ε₁ ε₂ ψ) M] [VertexModule K (W1Inf K ε₁ ε₂ χ) N] (m : ℤ)
    (c : W1Inf K ε₁ ε₂ (ψ + χ)) (u : M ⊗[K] N) : (W1Inf.tensorModule ε₁ ε₂ ψ χ M N).act m c u =
      (VertexModule.tensor : VertexModule K (W1Inf K ε₁ ε₂ ψ ⊗[K] W1Inf K ε₁ ε₂ χ) (M ⊗[K] N)).act m
        (coprod ε₁ ε₂ ψ χ c) u := rfl

/-- **The families of the tensor product of two spaces of families are compatible with the modes of `W_{1+∞}`**,
if the modes act on the families componentwise. -/
theorem familyTmul_tensorModule_act {ε₁ ε₂ ψ χ : K} {V W J₁' J₂' : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [VertexModule K (W1Inf K ε₁ ε₂ ψ) V] [VertexModule K (W1Inf K ε₁ ε₂ χ) W]
    (S : Submodule K (J₁' → V)) (T : Submodule K (J₂' → W)) [VertexModule K (W1Inf K ε₁ ε₂ ψ) S]
    [VertexModule K (W1Inf K ε₁ ε₂ χ) T]
    (hS : ∀ (k : ℤ) (a : W1Inf K ε₁ ε₂ ψ) (Φ : S) (i : J₁'),
      (VertexModule.act (R := K) k a Φ : S).1 i = VertexModule.act (R := K) k a (Φ.1 i))
    (hT : ∀ (k : ℤ) (a : W1Inf K ε₁ ε₂ χ) (Φ : T) (j : J₂'),
      (VertexModule.act (R := K) k a Φ : T).1 j = VertexModule.act (R := K) k a (Φ.1 j))
    (m : ℤ) (c : W1Inf K ε₁ ε₂ (ψ + χ)) (u : S ⊗[K] T) (ij : J₁' × J₂') :
    familyTmul (TensorProduct.mapIncl S T ((W1Inf.tensorModule ε₁ ε₂ ψ χ S T).act m c u)) ij =
      (W1Inf.tensorModule ε₁ ε₂ ψ χ V W).act m c (familyTmul (TensorProduct.mapIncl S T u) ij) := by
  rw [familyTmul_mapIncl_apply, familyTmul_mapIncl_apply, tensorModule_act, tensorModule_act]
  exact VertexModule.isHom_tensorMap (f := LinearMap.proj ij.1 ∘ₗ S.subtype) (g := LinearMap.proj ij.2 ∘ₗ T.subtype)
    (fun k a Φ => hS k a Φ ij.1) (fun k a Φ => hT k a Φ ij.2) m (coprod ε₁ ε₂ ψ χ c) u

section LastHom

variable {n : ℕ} {q : Fin n} (hq : (q : ℕ) = 0) {Ψ : K} {g : Fin (n + 1) → ℕ}
  {ρ : GlRep K (rowParity (n := n + 1) p) J} {ρ₁ : GlRep K (rowParity (n := 1) p₀) J₁}
  {ρ₂ : GlRep K (rowParity (n := n) p) J₂} {pr : (J →₀ K) →ₗ[K] (J₁ × J₂ →₀ K)}
  (h : (ColumnSplit.last p p₀ q).IsLetterSplit ρ ρ₁ ρ₂ pr) (σ : GlRep K p J') (σ₀ : GlRep K p₀ J₀)

variable (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) (hg : IsFlowShape q.castSucc g) [Finite J] [Finite J₁] [Finite J₂]
  [Finite J'] [Unique J₀] {ψ₁ ψ₂ : K} (hψ₁ : ψ₁ = hookLevel p₀ 1 Ψ) (hψ₂ : ψ₂ = hookLevel p n Ψ)
  {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) (ψ₁ + ψ₂)) (hookCoset p q.castSucc Ψ).carrier}
  {φ₁ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ₁) (hookCoset p₀ (0 : Fin 1) Ψ).carrier}
  {φ₂ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ₂) (hookCoset p q Ψ).carrier}
  (hφ : ∀ i, (φ (W1Inf.lowSpin 1 (-Ψ) _ i)).1 = hookField p q.castSucc Ψ i)
  (hφ₁ : ∀ i, (φ₁ (W1Inf.lowSpin 1 (-Ψ) _ i)).1 = hookField p₀ (0 : Fin 1) Ψ i)
  (hφ₂ : ∀ i, (φ₂ (W1Inf.lowSpin 1 (-Ψ) _ i)).1 = hookField p q Ψ i)

omit [IsEmpty I₀] [Finite J'] [Unique J₀] in
/-- **The representative of the last column after a sign is a homomorphism of modules of `W_{1+∞}`**, from the
reduction of the last column to the algebra with letters. -/
theorem isHom_lastRep_pow (r : Parity) :
    letI := ((flowModule (0 : Fin 1) ![g (Fin.last n)] Ψ ρ₁ 0).comap
      ((reductionCoset p₀ (0 : Fin 1) Ψ).valHom.comp ((cosetClass p₀ (0 : Fin 1) Ψ).comp φ₁))).toVertexModule
    letI := flowCosetAct (0 : Fin 1) ![g (Fin.last n)] ρ₁ φ₁
    VertexModule.IsHom K (W1Inf K 1 (-Ψ) ψ₁) (M := flowCohomology (0 : Fin 1) ![g (Fin.last n)] Ψ ρ₁ 0)
      (M' := NegExt (0 : Fin 1) Ψ ρ₁) (lastRep Ψ ρ₁ (g (Fin.last n)) ∘ₗ
        (flowSign (0 : Fin 1) ![g (Fin.last n)] Ψ ρ₁ 0).pow r) := fun k a x => by
  change lastRep Ψ ρ₁ _ ((flowSign _ _ Ψ ρ₁ 0).pow _ ((flowModule _ _ Ψ ρ₁ 0).act k
      ((reductionCoset p₀ (0 : Fin 1) Ψ).valHom.comp ((cosetClass p₀ (0 : Fin 1) Ψ).comp φ₁) a) x)) =
    (flowAct (0 : Fin 1) ![g (Fin.last n)] Ψ ρ₁).act k (φ₁ a).1 (lastRep Ψ ρ₁ _ ((flowSign _ _ Ψ ρ₁ 0).pow _ x))
  rw [(flowSign _ _ Ψ ρ₁ 0).pow_act_even _ k (proj_even_hom _ a)]
  obtain ⟨z, hz⟩ := ((isFlowShape_one (g (Fin.last n))).closedFlowClass_bijective (0 : Fin 1) Ψ ρ₁).2
    ((flowSign _ _ Ψ ρ₁ 0).pow r x)
  rw [← hz]
  -- the class of `c` acts on the class of `z` as `c` acts on `z`
  have e := closedFlowClass_act (0 : Fin 1) ![g (Fin.last n)] Ψ ρ₁ k ⟨(φ₁ a).1, (φ₁ a).2.1⟩ z
  refine (congrArg (lastRep Ψ ρ₁ _) e.symm).trans ?_
  rw [IsFlowShape.flowRepresentative_closedFlowClass, IsFlowShape.flowRepresentative_closedFlowClass]
  rfl

omit [Unique J₀] in
include hΨ hψ₁ hψ₂ hφ hφ₁ hφ₂ in
/-- **The family of the image of `c₍ₘ₎Φ`** is `Δ(c)₍ₘ₎` applied to the family of `Φ`, where `W_{1+∞} ⊗ W_{1+∞}` acts on
the tensor product of the algebra with letters of the last column and of the module with the twist of the first `n`
columns. -/
theorem lastFamily_coset (m : ℤ) (c : W1Inf K 1 (-Ψ) (ψ₁ + ψ₂))
    (Φ : twistLine q.castSucc (castSucc_eq_zero hq) Ψ g ρ σ) (ij : J₀ × J') :
    letI := flowCosetAct (0 : Fin 1) ![g (Fin.last n)] ρ₁ φ₁
    letI := ((twistFlowModule q hq Ψ (g ∘ Fin.castSucc) ρ₂).mod.comap
      ((reductionCoset p q Ψ).valHom.comp ((cosetClass p q Ψ).comp φ₂))).toVertexModule
    lastFamily hq Ψ h σ hg ((twistLineAct q.castSucc (castSucc_eq_zero hq) Ψ g ρ φ σ).act m c Φ) ij =
      (W1Inf.tensorModule 1 (-Ψ) ψ₁ ψ₂ (NegExt (0 : Fin 1) Ψ ρ₁)
        (twistFlowModule q hq Ψ (g ∘ Fin.castSucc) ρ₂).carrier).act m c (lastFamily hq Ψ h σ hg Φ ij) := by
  let := flowCosetAct (0 : Fin 1) ![g (Fin.last n)] ρ₁ φ₁
  let := ((twistFlowModule q hq Ψ (g ∘ Fin.castSucc) ρ₂).mod.comap
    ((reductionCoset p q Ψ).valHom.comp ((cosetClass p q Ψ).comp φ₂))).toVertexModule
  let := ((flowModule (0 : Fin 1) ![g (Fin.last n)] Ψ ρ₁ 0).comap
    ((reductionCoset p₀ (0 : Fin 1) Ψ).valHom.comp ((cosetClass p₀ (0 : Fin 1) Ψ).comp φ₁))).toVertexModule
  -- the twist of the projection maps `[φ c]` to the image of the coproduct
  refine congrArg ((lastRep Ψ ρ₁ (g (Fin.last n)) ∘ₗ (flowSign (0 : Fin 1) ![g (Fin.last n)] Ψ ρ₁ 0).pow
    (σ.par ij.2)).rTensor _) ((congrArg (lastTwist Ψ h hq hg) (twistLineAct_act _ _ _ _ _ _ _ m c Φ ij.2)).trans
      ((lastTwist_act Ψ h hq hg (lastRel_coset Ψ h (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) hψ₁ hψ₂ hφ
        hφ₁ hφ₂ c) m _).trans (VertexSuperModule.tensor_act_superTensorHom _ _ _ _ m _ _))) |>.trans ?_
  exact VertexModule.isHom_tensorMap (isHom_lastRep_pow (Ψ := Ψ) (φ₁ := φ₁) (σ.par ij.2)) (fun _ _ _ => rfl) m _ _

include hΨ hg hψ₁ hψ₂ hφ hφ₁ hφ₂

/-- **Removing the last column is a homomorphism of modules of `W_{1+∞}`** for irrational `Ψ`, if `σ₀` is
one-dimensional. The algebra acts on the tensor product through the coproduct. -/
theorem isHom_twistColumnMapLast :
    letI := twistLineAct q.castSucc (castSucc_eq_zero hq) Ψ g ρ φ σ
    letI := flowLineAct (0 : Fin 1) ![g (Fin.last n)] ρ₁ φ₁ σ₀
    letI := twistLineAct q hq Ψ (g ∘ Fin.castSucc) ρ₂ φ₂ σ
    letI := W1Inf.tensorModule 1 (-Ψ) ψ₁ ψ₂ (flowLine (0 : Fin 1) ![g (Fin.last n)] Ψ ρ₁ σ₀)
      (twistLine q hq Ψ (g ∘ Fin.castSucc) ρ₂ σ)
    VertexModule.IsHom K (W1Inf K 1 (-Ψ) (ψ₁ + ψ₂)) (M' := flowLine (0 : Fin 1) ![g (Fin.last n)] Ψ ρ₁ σ₀ ⊗[K]
      twistLine q hq Ψ (g ∘ Fin.castSucc) ρ₂ σ) (twistColumnMapLast hq Ψ h σ σ₀) := by
  let := twistLineAct q.castSucc (castSucc_eq_zero hq) Ψ g ρ φ σ
  let := flowLineAct (0 : Fin 1) ![g (Fin.last n)] ρ₁ φ₁ σ₀
  let := twistLineAct q hq Ψ (g ∘ Fin.castSucc) ρ₂ φ₂ σ
  let := flowCosetAct (0 : Fin 1) ![g (Fin.last n)] ρ₁ φ₁
  let := ((twistFlowModule q hq Ψ (g ∘ Fin.castSucc) ρ₂).mod.comap
    ((reductionCoset p q Ψ).valHom.comp ((cosetClass p q Ψ).comp φ₂))).toVertexModule
  intro m c Φ
  -- compare the families of the two sides
  refine familyTmul_mapIncl_injective (flowLine (0 : Fin 1) ![g (Fin.last n)] Ψ ρ₁ σ₀)
    (twistLine q hq Ψ (g ∘ Fin.castSucc) ρ₂ σ) (funext fun ij => ?_)
  refine (congrFun (twistColumnMapLast_family hq Ψ h σ σ₀ hg _) ij).trans
    ((lastFamily_coset hq h σ hΨ hg hψ₁ hψ₂ hφ hφ₁ hφ₂ m c Φ ij).trans ?_)
  refine (congrArg _ (congrFun (twistColumnMapLast_family hq Ψ h σ σ₀ hg Φ) ij).symm).trans ?_
  -- the components of the elements of the tensor product are homomorphisms
  exact (familyTmul_tensorModule_act _ _ (fun _ _ _ _ => rfl)
    (fun k a Ψ' j => twistLineAct_act q hq Ψ (g ∘ Fin.castSucc) ρ₂ φ₂ σ k a Ψ' j) m c _ ij).symm

end LastHom

end W1Infinity.BRST.Hook
