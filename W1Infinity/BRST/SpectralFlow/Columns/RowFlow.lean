module

public import W1Infinity.BRST.LineOperators.Blocks.RowLetters
public import W1Infinity.BRST.SpectralFlow.Reduction.FlowSpaces
public import VertexAlgebraTools.Modules.SpectralFlowTensorProducts
public import VertexAlgebraTools.FreePairs.SpectralFlow
public import W1Infinity.BRST.SpectralFlow.Columns.FreeFlow

import VertexAlgebraTools.BRST.Functoriality
import W1Infinity.BRST.SpectralFlow.Columns.OneColumnFlow

/-!
# The spectral flow for one column, in free fields

Consider one column (`n = 1`). Then there is no reduction, and the algebra is the affine algebra `V^Ψ(𝔤𝔩(1+M|L))`. Let
`o` be the additional even index. The flow with the number `h` is the spectral flow by the current `h E_oo`. It shifts
the modes of `E_oa` by `h` and the modes of `E_ao` by `-h`. This file describes it in the free field realization

    E_oo = j - ∑_b y_b x_b,      E_ao = y_a,      E_ab = A_ab + y_a x_b,      E_oa = j x_a + ⋯      (`rowExtHom`)

with the current `j` of `𝔤𝔩(1)`, the currents `A_ab` of `𝔤𝔩(M|L)` and free pairs `x_a`, `y_a`. These free fields act on
`RowExt Ψ ρ₁ ρ₂`, where the letters of a representation `ρ₁` of `𝔤𝔩(1)` and of a representation `ρ₂` of `𝔤𝔩(M|L)` have
been added.

* `rowFlowAct Ψ ρ₁ ρ₂ h k`: **the action of the free fields with two flows**, the flow `h` of the current `j`, and the
  flow with the charge `k` for the fields `x_a` and `-k` for the fields `y_a`.
* `module_rowExtHom_mixed`: **the flow `h` of the currents of `𝔤𝔩(1+M|L)` corresponds to the flow of the free fields
  with `k = h`**, for indices of all parities.
* `exists_rowFlowEquiv`: **the flow of the fermions can be removed.** Let `M = 0`, that is, let all rows of `𝔤𝔩(M|L)` be
  odd. Then there is a bijective linear map `Θ` that intertwines the action for `k = 0` and the action for `k`.
* `rowFlowAct_inl`, `rowFlowAct_inr`, `rowFlowAct_superTensorHom`: for `k = 0` the action is the tensor product of the
  module with the flow `h` over the affine algebra of `𝔤𝔩(1)` and of the matter algebra without a flow.

So for `M = 0`, after the composition with `Θ⁻¹`, the currents of `𝔤𝔩(0|L)` with their flow, `E_ab₍ₙ₎ - h δ_ab δ_{n,0}`,
act by the modes of the total currents `A_ab + y_a x_b` in the second factor. This is the reason for the multiple `-h`
of the supertrace in the line spaces for `M = 0`.

*Proof.* The second statement is the calculation in `FreeFlow`. The constants of the flow of the currents were
calculated in `OneColumnFlow`. The map `Θ` acts only on the fermions: it is `1 ⊗ (1 ⊗ θ)` with the map `θ` of
`exists_pairFlowEquiv`. A mode of `1 ⊗ b` acts on `u ⊗ w` by the mode of `b` on `w` with the sign `(-1)^{|b||u|}`. This
sign does not depend on the number of the mode. Therefore `1 ⊗ θ` shifts the modes of `1 ⊗ x_a` and `1 ⊗ y_a` in the
same way as `θ` shifts the modes of `x_a` and `y_a`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open VertexAlgebraTools VertexSuperAlgebra LinearOPE
open scoped TensorProduct

/-! ### The module for the free fields -/

section Module

variable {K : Type*} [Field K] [Algebra ℚ K] {I I₀ J₁ J₂ : Type*} [Fintype I] [DecidableEq I] [Fintype I₀]
  [DecidableEq I₀] {p : I → Parity} {p₀ : I₀ → Parity} (Ψ : K) (ρ₁ : GlRep K (rowParity (n := 1) p₀) J₁)
  (ρ₂ : GlRep K p J₂)

variable (p) in
/-- **The flow of the matter algebra** `V^Ψ(𝔤𝔩(M|L)) ⊗ Sb` with the charge `k` for the fields `x_a` and the charge `-k`
for the fields `y_a`. The currents `A_ab` have the charge zero, and all constants are zero. -/
def matterFlow (k : ℤ) : ((glOPE p (Ψ - sdim K p) 1).sum (pairOPE K p)).SpectralFlow :=
  (LinearOPE.SpectralFlow.zero _).sum (pairFlow p fun _ => k)

/-- **The flows of the free fields.** The tensor product of the affine algebra of `𝔤𝔩(1)` and of the matter algebra of
`𝔤𝔩(M|L)` acts on the same algebra with letters with the flow `h` in the first factor and with the flow `k` of the
pairs in the second factor. -/
def rowFlowAct (h : ℕ) (k : ℤ) : VertexSuperModule K (NegAlgebra p₀ (0 : Fin 1) Ψ ⊗[K] Matter p Ψ) (RowExt Ψ ρ₁ ρ₂) :=
  ((negFlow p₀ (0 : Fin 1) ![h] Ψ).tensorModule (matterFlow p Ψ k) (negIncl (0 : Fin 1) Ψ ρ₁)
    ((matterIncl Ψ ρ₂).comp (toTensor _ _))).comap
      (superTensorHom (VertexAlgHom.id _) (inverseHom (toTensor _ _) (by exact (tensorEquiv _ _).bijective)))

variable (p) in
omit J₂ in
/-- The generators of the matter algebra are the images of the generators of the sum of the two lists of operator
products. -/
theorem toTensor_gen_matter (y : (I × I) ⊕ (I ⊕ I)) : Sum.elim (matterCurr p Ψ) (matterPair p Ψ) y =
    toTensor (glOPE p (Ψ - sdim K p) 1) (pairOPE K p) (Voa.gen _ y) := by
  rcases y with y | y
  · exact (toTensor_inl _ _ y).symm
  · exact (toTensor_inr _ _ y).symm

/-- The modes of the current of `𝔤𝔩(1)`. -/
theorem rowFlowAct_gen_inl (h : ℕ) (k : ℤ) (x : Neg I₀ (0 : Fin 1)) (n : ℤ) (t : RowExt Ψ ρ₁ ρ₂) :
    (rowFlowAct Ψ ρ₁ ρ₂ h k).act n (Voa.gen (negOPE p₀ (0 : Fin 1) Ψ) x ⊗ₜ vac (𝕜 := K)) t =
      prod (𝕜 := K) (n + (negFlow p₀ (0 : Fin 1) ![h] Ψ).charge x)
        (negIncl (0 : Fin 1) Ψ ρ₁ (Voa.gen (negOPE p₀ (0 : Fin 1) Ψ) x) ⊗ₜ vac (𝕜 := K)) t +
          if n = 0 then (negFlow p₀ (0 : Fin 1) ![h] Ψ).const x • t else 0 := by
  rw [rowFlowAct, VertexSuperModule.comap_act, superTensorHom_tmul, VertexAlgHom.map_vac]
  exact LinearOPE.SpectralFlow.tensorModule_gen_inl _ _ _ _ n x t

/-- The modes of the currents `A_ab` and of the pairs. -/
theorem rowFlowAct_gen_inr (h : ℕ) (k : ℤ) (y : (I × I) ⊕ (I ⊕ I)) (n : ℤ) (t : RowExt Ψ ρ₁ ρ₂) :
    (rowFlowAct Ψ ρ₁ ρ₂ h k).act n (vac (𝕜 := K) ⊗ₜ Sum.elim (matterCurr p Ψ) (matterPair p Ψ) y) t =
      prod (𝕜 := K) (n + (matterFlow p Ψ k).charge y)
        (vac (𝕜 := K) ⊗ₜ matterIncl Ψ ρ₂ (Sum.elim (matterCurr p Ψ) (matterPair p Ψ) y)) t := by
  rw [rowFlowAct, VertexSuperModule.comap_act, superTensorHom_tmul, VertexAlgHom.map_vac, toTensor_gen_matter,
    inverseHom_apply]
  refine (LinearOPE.SpectralFlow.tensorModule_gen_inr _ _ _ _ n y t).trans ?_
  rw [show (matterFlow p Ψ k).const y = 0 by rcases y with y | y <;> rfl, zero_smul, ite_self, add_zero]
  rfl

/-- **The first factor**: the elements `a ⊗ 1` act by the modes of the module over the affine algebra of `𝔤𝔩(1)` with
the flow `h`. -/
theorem rowFlowAct_inl (h : ℕ) (k n : ℤ) (a : NegAlgebra p₀ (0 : Fin 1) Ψ) (v : NegExt (0 : Fin 1) Ψ ρ₁)
    (w : MatterExt Ψ ρ₂) : (rowFlowAct Ψ ρ₁ ρ₂ h k).act n (a ⊗ₜ vac (𝕜 := K)) (v ⊗ₜ w) =
      (flowAct (0 : Fin 1) ![h] Ψ ρ₁).act n a v ⊗ₜ w := by
  rw [rowFlowAct, VertexSuperModule.comap_act, superTensorHom_tmul, VertexAlgHom.map_vac]
  exact LinearOPE.SpectralFlow.tensorModule_inl _ _ _ _ n a v w

/-- **The second factor**: without a flow of the pairs the elements `1 ⊗ b` act by their modes. -/
theorem rowFlowAct_inr (h : ℕ) (n : ℤ) (b : Matter p Ψ) (t : RowExt Ψ ρ₁ ρ₂) :
    (rowFlowAct Ψ ρ₁ ρ₂ h 0).act n (vac (𝕜 := K) ⊗ₜ b) t =
      prod (𝕜 := K) n (vac (𝕜 := K) ⊗ₜ matterIncl Ψ ρ₂ b) t := by
  let j : VertexAlgHom K ((glOPE p (Ψ - sdim K p) 1).sum (pairOPE K p)).Voa
      (NegAlgebra p₀ (0 : Fin 1) Ψ ⊗[K] Matter p Ψ) :=
    (VertexAlgebraTools.tensorInrHom (𝕜 := K) (V := NegAlgebra p₀ (0 : Fin 1) Ψ)).comp (toTensor _ _)
  have h1 : (rowFlowAct Ψ ρ₁ ρ₂ h 0).comap j = VertexSuperModule.ofHom ((VertexAlgebraTools.tensorInrHom (𝕜 := K)
      (V := NegExt (0 : Fin 1) Ψ ρ₁)).comp ((matterIncl Ψ ρ₂).comp (toTensor _ _))) := by
    refine VertexSuperModule.ext_of_gen fun y n v => ?_
    have h3 : (matterFlow p Ψ 0).charge y = 0 := by
      rcases y with y | y | y <;> simp [matterFlow, LinearOPE.SpectralFlow.sum, LinearOPE.SpectralFlow.zero, pairFlow]
    change (rowFlowAct Ψ ρ₁ ρ₂ h 0).act n (vac (𝕜 := K) ⊗ₜ toTensor _ _ (Voa.gen _ y)) v =
      prod (𝕜 := K) n (vac (𝕜 := K) ⊗ₜ matterIncl Ψ ρ₂ (toTensor _ _ (Voa.gen _ y))) v
    rw [← toTensor_gen_matter, rowFlowAct_gen_inr, h3, add_zero]
  obtain ⟨b, rfl⟩ := (tensorEquiv (glOPE p (Ψ - sdim K p) 1) (pairOPE K p)).surjective b
  exact congrArg (fun S : VertexSuperModule K _ (RowExt Ψ ρ₁ ρ₂) => S.act n b t) h1

/-- **The comparison with a tensor product of modules.** Let `C₁` and `C₂` be even vertex algebras with homomorphisms
`φ₁` to the affine algebra of `𝔤𝔩(1)` and `φ₂` to the matter algebra. Then `C₁` acts on the first factor with the flow
`h`, and `C₂` acts on the second factor without a flow. On the tensor product of these two modules an element `x` of
`C₁ ⊗ C₂` acts by the modes of `(φ₁ ⊗ φ₂)(x)` in the module `rowFlowAct Ψ ρ₁ ρ₂ h 0`. -/
theorem rowFlowAct_superTensorHom {C₁ C₂ : Type*} [AddCommGroup C₁] [Module K C₁] [VertexAlgebra K C₁]
    [AddCommGroup C₂] [Module K C₂] [VertexAlgebra K C₂] (φ₁ : VertexAlgHom K C₁ (NegAlgebra p₀ (0 : Fin 1) Ψ))
    (φ₂ : VertexAlgHom K C₂ (Matter p Ψ)) (h : ℕ) (n : ℤ) (x : C₁ ⊗[K] C₂) (t : RowExt Ψ ρ₁ ρ₂) :
    letI := ((flowAct (0 : Fin 1) ![h] Ψ ρ₁).comap φ₁).toVertexModule
    letI := algebraModule ((matterIncl Ψ ρ₂).comp φ₂)
    (rowFlowAct Ψ ρ₁ ρ₂ h 0).act n (superTensorHom φ₁ φ₂ x) t =
      (VertexModule.tensor : VertexModule K (C₁ ⊗[K] C₂) (RowExt Ψ ρ₁ ρ₂)).act n x t := by
  let i₁ := ((flowAct (0 : Fin 1) ![h] Ψ ρ₁).comap φ₁).toVertexModule
  let i₂ := algebraModule ((matterIncl Ψ ρ₂).comp φ₂)
  -- the identity is a homomorphism between two structures of a module over `C₁ ⊗ C₂`
  refine @VertexModule.isHom_of_tmul_vac K C₁ C₂ _ _ _ _ _ _ _ _ (RowExt Ψ ρ₁ ρ₂) (RowExt Ψ ρ₁ ρ₂) _ _
    ((rowFlowAct Ψ ρ₁ ρ₂ h 0).comap (superTensorHom φ₁ φ₂)).toVertexModule _ _ VertexModule.tensor LinearMap.id
    (fun n a u => ?_) (fun n b u => ?_) n x t
  · induction u using TensorProduct.inductionOn with
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul v w =>
      refine Eq.trans ?_ (VertexModule.tensor_act_left n a v w).symm
      change (rowFlowAct Ψ ρ₁ ρ₂ h 0).act n (φ₁ a ⊗ₜ[K] φ₂ (vac (𝕜 := K))) (v ⊗ₜ[K] w) = _
      rw [φ₂.map_vac]
      exact rowFlowAct_inl Ψ ρ₁ ρ₂ h 0 n (φ₁ a) v w
  · induction u using TensorProduct.inductionOn with
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul v w =>
      refine Eq.trans ?_ (VertexModule.tensor_act_right n b v w).symm
      change (rowFlowAct Ψ ρ₁ ρ₂ h 0).act n (φ₁ (vac (𝕜 := K)) ⊗ₜ[K] φ₂ b) (v ⊗ₜ[K] w) = _
      rw [φ₁.map_vac, rowFlowAct_inr]
      exact VertexAlgebraTools.tensor_prod_vac_left_even_tmul n (proj_even_hom ((matterIncl Ψ ρ₂).comp φ₂) b) v w

/-! ### The flow of the fermions -/

/-- A linear map of the second factor commutes with the modes of `a ⊗ 1`. -/
private theorem lTensor_prod_inl {A B : Type*} [AddCommGroup A] [Module K A] [VertexSuperAlgebra K A] [AddCommGroup B]
    [Module K B] [VertexSuperAlgebra K B] (θ : B →ₗ[K] B) (n : ℤ) (a : A) (t : A ⊗[K] B) :
    θ.lTensor A (prod (𝕜 := K) n (a ⊗ₜ vac (𝕜 := K)) t) = prod (𝕜 := K) n (a ⊗ₜ vac (𝕜 := K)) (θ.lTensor A t) := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul u w =>
    rw [VertexAlgebraTools.tensor_prod_vac_right_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
      VertexAlgebraTools.tensor_prod_vac_right_tmul]

/-- Let `θ` be a linear map of the second factor with `θ(b₍ₙ₎w) = b₍ₘ₎θ(w)` for a homogeneous element `b`. Then `1 ⊗ θ`
has the same property for `1 ⊗ b`. -/
private theorem lTensor_prod_inr {A B : Type*} [AddCommGroup A] [Module K A] [VertexSuperAlgebra K A] [AddCommGroup B]
    [Module K B] [VertexSuperAlgebra K B] {θ : B →ₗ[K] B} {q : Parity} {b : B} (hb : proj (𝕜 := K) q b = b) {m n : ℤ}
    (h : ∀ w, θ (prod (𝕜 := K) n b w) = prod (𝕜 := K) m b (θ w)) (t : A ⊗[K] B) :
    θ.lTensor A (prod (𝕜 := K) n (vac (𝕜 := K) ⊗ₜ b) t) = prod (𝕜 := K) m (vac (𝕜 := K) ⊗ₜ b) (θ.lTensor A t) := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul u w =>
    refine (congrArg (θ.lTensor A) (VertexAlgebraTools.prod_inr_tmul hb n u w)).trans ?_
    rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, h]
    exact (VertexAlgebraTools.prod_inr_tmul hb m u (θ w)).symm

omit [Algebra ℚ K] in
/-- If a linear map `f` of the second factor preserves the subspace `M`, then `1 ⊗ f` preserves `N ⊗ M`. -/
private theorem lTensor_mem_tmulSpan {A B : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    {N : Submodule K A} {M : Submodule K B} (f : B →ₗ[K] B) (hf : ∀ w ∈ M, f w ∈ M) {t : A ⊗[K] B}
    (ht : t ∈ tmulSpan N M) : f.lTensor A t ∈ tmulSpan N M :=
  VertexAlgebraTools.tmulSpan_map_mem (f := LinearMap.id) (fun _ hv => hv) hf ht

/-- **The flow of the fermions can be removed.** Let all rows of `I` be odd. There is a bijective linear map `Θ` of the
algebra with letters that intertwines the action without a flow of the pairs and the action with the flow `k` of the
pairs. In both actions the first factor has the flow `h`. The inverse of `Θ` maps the tensor product of the Weyl module
of `ρ₁` and the matter module of `ρ₂` into itself. -/
theorem exists_rowFlowEquiv (hp : ∀ a, p a = Parity.odd) (h : ℕ) (k : ℤ) :
    ∃ Θ : RowExt Ψ ρ₁ ρ₂ ≃ₗ[K] RowExt Ψ ρ₁ ρ₂,
      (∀ u n t, Θ ((rowFlowAct Ψ ρ₁ ρ₂ h 0).act n u t) = (rowFlowAct Ψ ρ₁ ρ₂ h k).act n u (Θ t)) ∧
      ∀ t, t ∈ rowModule Ψ ρ₁ ρ₂ → Θ.symm t ∈ rowModule Ψ ρ₁ ρ₂ := by
  obtain ⟨θ, hθ⟩ := exists_pairFlowEquiv (K := K) hp fun _ => k
  let Θ : RowExt Ψ ρ₁ ρ₂ ≃ₗ[K] RowExt Ψ ρ₁ ρ₂ := (θ.lTensor _).lTensor _
  have hO := (matter_hasOPE (p := p) Ψ).map (matterIncl Ψ ρ₂)
  refine ⟨Θ, fun u n t => ?_, fun t ht => ?_⟩
  · -- the union `j` of the two lists of generators
    let j : VertexAlgHom K ((negOPE p₀ (0 : Fin 1) Ψ).sum ((glOPE p (Ψ - sdim K p) 1).sum (pairOPE K p))).Voa
        (NegAlgebra p₀ (0 : Fin 1) Ψ ⊗[K] Matter p Ψ) :=
      (superTensorHom (VertexAlgHom.id _) (toTensor _ _)).comp (toTensor _ _)
    have hj : Function.Surjective j :=
      (TensorProduct.map_surjective Function.surjective_id (tensorEquiv _ _).surjective).comp
        (tensorEquiv _ _).surjective
    have h₁ : ∀ x, j (Voa.gen _ (.inl x)) = Voa.gen (negOPE p₀ (0 : Fin 1) Ψ) x ⊗ₜ vac (𝕜 := K) := fun x => by
      change superTensorHom _ _ (toTensor _ _ (Voa.gen _ (.inl x))) = _
      rw [toTensor_inl, superTensorHom_tmul, VertexAlgHom.map_vac]
      rfl
    have h₂ : ∀ y, j (Voa.gen _ (.inr y)) = vac (𝕜 := K) ⊗ₜ Sum.elim (matterCurr p Ψ) (matterPair p Ψ) y := fun y => by
      change superTensorHom _ _ (toTensor _ _ (Voa.gen _ (.inr y))) = _
      rw [toTensor_inr, superTensorHom_tmul, VertexAlgHom.map_vac, toTensor_gen_matter]
    -- it is enough to consider the generators
    obtain ⟨u, rfl⟩ := hj u
    refine VertexSuperModule.map_act_of_gen (S := (rowFlowAct Ψ ρ₁ ρ₂ h 0).comap j)
      (S' := (rowFlowAct Ψ ρ₁ ρ₂ h k).comap j) (N := ⊤) (θ := Θ.toLinearMap) (fun _ _ _ _ => Submodule.mem_top)
      (fun x n v _ => ?_) u n Submodule.mem_top
    change Θ ((rowFlowAct Ψ ρ₁ ρ₂ h 0).act n (j (Voa.gen _ x)) v) =
      (rowFlowAct Ψ ρ₁ ρ₂ h k).act n (j (Voa.gen _ x)) (Θ v)
    rcases x with x | y
    · rw [h₁, rowFlowAct_gen_inl, rowFlowAct_gen_inl, map_add]
      refine congrArg₂ (· + ·) (lTensor_prod_inl _ _ _ v) ?_
      split_ifs
      · exact map_smul Θ _ _
      · exact map_zero Θ
    · rw [h₂, rowFlowAct_gen_inr, rowFlowAct_gen_inr]
      refine lTensor_prod_inr (hO.homog y) (fun w => ?_) v
      rcases y with y | a
      · exact lTensor_prod_inl θ.toLinearMap _ _ w
      · change (θ.toLinearMap.lTensor _) (prod (𝕜 := K) _ (matterIncl Ψ ρ₂ (matterPair p Ψ a)) w) =
          prod (𝕜 := K) _ (matterIncl Ψ ρ₂ (matterPair p Ψ a)) ((θ.toLinearMap.lTensor _) w)
        rw [matterIncl_pair]
        refine lTensor_prod_inr (Voa.gen_homog (pairOPE K p) a) (fun w => ?_) w
        rw [Voa.prod_gen, Voa.prod_gen]
        refine (hθ a _ w).trans (congrArg (fun m => Voa.op (pairOPE K p) a m (θ w)) ?_)
        rcases a with a | a <;> simp [matterFlow, LinearOPE.SpectralFlow.sum, LinearOPE.SpectralFlow.zero, pairFlow]
  · exact lTensor_mem_tmulSpan (M := matterModule Ψ ρ₂) (θ.symm.toLinearMap.lTensor _)
      (fun w hw => lTensor_mem_tmulSpan θ.symm.toLinearMap (fun _ _ => Submodule.mem_top) hw) ht

/-! ### The flow of the currents -/

variable [IsEmpty I₀]

/-- The modules with and without a flow are related by the flow of the free fields in the sense of `IsFreeFlow`. -/
theorem isFreeFlow_rowFlowAct (h : ℕ) :
    IsFreeFlow Ψ (neg p₀ (0 : Fin 1) Ψ (.inl 0) (.inl 0) ⊗ₜ vac (𝕜 := K)) (fun x => vac (𝕜 := K) ⊗ₜ matterCurr p Ψ x)
      (fun a => vac (𝕜 := K) ⊗ₜ matterPair p Ψ a) h (VertexSuperModule.ofHom (rowIncl Ψ ρ₁ ρ₂))
        (rowFlowAct Ψ ρ₁ ρ₂ h h) := by
  have h₂ : ∀ (b : Matter p Ψ) m v, (VertexSuperModule.ofHom (rowIncl Ψ ρ₁ ρ₂)).act m (vac (𝕜 := K) ⊗ₜ b) v =
      prod (𝕜 := K) m (vac (𝕜 := K) ⊗ₜ matterIncl Ψ ρ₂ b) v := fun b m v => by
    change prod (𝕜 := K) m (negIncl (0 : Fin 1) Ψ ρ₁ (vac (𝕜 := K)) ⊗ₜ matterIncl Ψ ρ₂ b) v = _
    rw [VertexAlgHom.map_vac]
  refine ⟨fun n v => ?_, fun x n v => ?_, fun a n v => ?_, fun a n v => ?_⟩
  · have h1 := rowFlowAct_gen_inl Ψ ρ₁ ρ₂ h h ⟨(.inl 0, .inl 0), (deg_one_column _).le⟩ n v
    rw [negFlow_const_one_inl, show sdim K p₀ = 0 from Finset.sum_of_isEmpty _, sub_zero,
      show (negFlow p₀ (0 : Fin 1) ![h] Ψ).charge ⟨(.inl 0, .inl 0), (deg_one_column _).le⟩ = 0 from sub_self _,
      add_zero, ← neg_eq_gen p₀ (0 : Fin 1) Ψ (deg_one_column (.inl 0, .inl 0)).le] at h1
    refine h1.trans ?_
    change _ = prod (𝕜 := K) n (negIncl (0 : Fin 1) Ψ ρ₁ _ ⊗ₜ matterIncl Ψ ρ₂ (vac (𝕜 := K))) v + _
    rw [VertexAlgHom.map_vac, Int.cast_natCast]
  · refine (rowFlowAct_gen_inr Ψ ρ₁ ρ₂ h h (.inl x) n v).trans ?_
    rw [h₂, show (matterFlow p Ψ h).charge (.inl x) = 0 from rfl, add_zero, Sum.elim_inl]
  · rw [h₂]
    exact rowFlowAct_gen_inr Ψ ρ₁ ρ₂ h h (.inr (.inl a)) n v
  · rw [h₂]
    exact rowFlowAct_gen_inr Ψ ρ₁ ρ₂ h h (.inr (.inr a)) n v

/-- **The flow of the currents of `𝔤𝔩(1+M|L)` corresponds to the flow of the free fields**, for indices of all parities.
The affine algebra of `𝔤𝔩(1+M|L)` acts on the algebra with letters through the free field realization. The flow `h` of
this module is the module in which the free fields act with the flow `h` of the first factor and with the flow `h` of
the pairs. -/
theorem module_rowExtHom_mixed (h : ℕ) :
    (negFlow p (0 : Fin 1) ![h] Ψ).module (VertexSuperModule.ofHom (rowExtHom Ψ ρ₁ ρ₂)) =
      (rowFlowAct Ψ ρ₁ ρ₂ h h).comap (rowHom p p₀ Ψ) := by
  have hF := isFreeFlow_rowFlowAct (p := p) Ψ ρ₁ ρ₂ h
  have H := row_freeFields p p₀ Ψ
  refine VertexSuperModule.ext_of_gen fun x n v => ?_
  obtain ⟨⟨r, s⟩, hx⟩ := x
  have hg : Voa.gen (negOPE p (0 : Fin 1) Ψ) ⟨(r, s), hx⟩ = neg p (0 : Fin 1) Ψ r s :=
    (neg_eq_gen p (0 : Fin 1) Ψ hx).symm
  have hS : ∀ m, (VertexSuperModule.ofHom (rowExtHom Ψ ρ₁ ρ₂)).act m (neg p (0 : Fin 1) Ψ r s) v =
      (VertexSuperModule.ofHom (rowIncl Ψ ρ₁ ρ₂)).act m (rowCurr p p₀ Ψ (r, s)) v := fun m =>
    congrArg (fun u => prod (𝕜 := K) m u v) (rowExtHom_neg Ψ ρ₁ ρ₂ r s)
  have h0 : ∀ r s hx, r ≠ s → (negFlow p (0 : Fin 1) ![h] Ψ).const ⟨(r, s), hx⟩ = 0 := fun r s hx hrs =>
    (negFlow_const_one h _).trans (ite_eq_right hrs)
  have hc : (negFlow p (0 : Fin 1) ![h] Ψ).charge ⟨(r, s), hx⟩ = rowFlow I ![h] r - rowFlow I ![h] s := rfl
  rw [LinearOPE.SpectralFlow.module_gen, VertexSuperModule.comap_act, hg, rowHom_neg, hS, hc]
  rcases r with r | a <;> rcases s with s | b
  · obtain rfl := Subsingleton.elim r 0
    obtain rfl := Subsingleton.elim s 0
    refine Eq.trans ?_ (hF.current_diag_mixed H n v).symm
    rw [negFlow_const_one_inl, sub_self, add_zero, Int.cast_natCast]
    rfl
  · obtain rfl := Subsingleton.elim r 0
    refine Eq.trans ?_ (hF.current_upper_mixed H b n v).symm
    rw [h0 _ _ hx Sum.inl_ne_inr, zero_smul, ite_self, add_zero,
      show rowFlow I ![h] (.inl 0) - rowFlow I ![h] (.inr b) = h by change (h : ℤ) - 0 = h; exact sub_zero _]
    rfl
  · obtain rfl := Subsingleton.elim s 0
    refine Eq.trans ?_ (hF.current_lower a n v).symm
    rw [h0 _ _ hx Sum.inr_ne_inl, zero_smul, ite_self, add_zero,
      show rowFlow I ![h] (.inr a) - rowFlow I ![h] (.inl 0) = -h by change 0 - (h : ℤ) = -h; exact zero_sub _,
      ← sub_eq_add_neg]
    rfl
  · refine Eq.trans ?_ (hF.current_inner_mixed H a b n v).symm
    rw [negFlow_const_one_inr, Int.cast_natCast,
      show rowFlow I ![h] (.inr a) - rowFlow I ![h] (.inr b) = 0 from sub_self _, add_zero]
    refine congrArg₂ (· + ·) rfl ?_
    by_cases hn : n = 0 <;> by_cases hab : a = b <;> simp [hn, hab]

end Module

end W1Infinity.BRST.Hook
