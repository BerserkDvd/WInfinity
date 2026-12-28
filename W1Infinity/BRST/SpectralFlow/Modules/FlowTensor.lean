module

public import W1Infinity.BRST.Cohomology.ModuleTensor
public import W1Infinity.BRST.SpectralFlow.Modules.Flows
public import W1Infinity.VertexAlgebra.ModuleTensorHom

/-!
# Tensor products of modules with spectral flows

Let `D₁` and `D₂` be two lists of linear operator products. Let `F₁` and `F₂` be spectral flows of `D₁` and `D₂`, and
let `f₁ : Voa D₁ → A₁` and `f₂ : Voa D₂ → A₂` be homomorphisms of vertex superalgebras. They make `A₁` a module over
`Voa D₁` and `A₂` a module over `Voa D₂`, and one can apply the two flows to these modules. This file contains the
tensor product of the two modules with flows.

* `Flow.tensorModule F₁ F₂ f₁ f₂`: **the space `A₁ ⊗ A₂` as a module over `Voa D₁ ⊗ Voa D₂` with the two flows.** A
  generator `a` of `D₁` acts by the modes `(f₁(a) ⊗ 1)₍ₙ₊q_a₎ + κ_a δ_{n,0}`, and a generator `b` of `D₂` by the modes
  `(1 ⊗ f₂(b))₍ₙ₊q_b₎ + κ_b δ_{n,0}`, with the charges and the constants of the flows (`Flow.tensorModule_gen_inl`,
  `Flow.tensorModule_gen_inr`).
* `Flow.tensorModule_inl`, `Flow.tensorModule_inr`: an element `x ⊗ 1` acts on the first factor as in the first module,
  and an even element `1 ⊗ y` acts on the second factor as in the second module.
* `Flow.tensorModule_superTensorHom`: let `C₁` and `C₂` be even vertex algebras with homomorphisms to `Voa D₁` and
  `Voa D₂`. Then `C₁ ⊗ C₂` acts on `A₁ ⊗ A₂` as on **the tensor product of a module over `C₁` and a module over `C₂`**
  in the sense of `VertexModule.tensor`, that is by `(a ⊗ b)₍ₙ₎(v ⊗ w) = ∑ᵢ a₍ᵢ₎v ⊗ b₍ₙ₋ᵢ₋₁₎w`.
* `Flow.map_module_tensorModule`: **homomorphisms to a tensor product.** Let `π : Voa D → Voa D₁ ⊗ Voa D₂` be a
  homomorphism that maps every generator to `a ⊗ 1`, to `1 ⊗ b` or to zero, and let `F` be a flow of `D` with the
  charges and the constants that correspond to those of `F₁` and `F₂`. Then every homomorphism `A → A₁ ⊗ A₂` that is
  compatible with `π` is linear with respect to the modules with flows.

*Proofs.* The module is the tensor product of modules of `ModuleTensor`. The sign operator that is needed for this is
the operator `v ↦ (-1)^{|v|} v` of the vertex superalgebra `A₁` (`ModuleSign.flow`). The modes of `x ⊗ 1` and `1 ⊗ y`
are known for every tensor product of modules. For the comparison with `VertexModule.tensor` it is enough to consider
the elements `a ⊗ 1` and `1 ⊗ b`, because they generate `C₁ ⊗ C₂`. The last statement can be checked for the generators
(`VertexSuperModule.map_act_of_gen`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.LinearOPE

open W1Infinity.VOA VertexSuperAlgebra W1Infinity.VOA.CosetInvariants
open W1Infinity.Algebra hiding invFact
open Cohomology (ModuleSign VertexSuperModule prod_inr_tmul signTwist)
open scoped TensorProduct

variable {K G G₁ G₂ : Type*} [Field K] [Algebra ℚ K] {D : LinearOPE K G} {D₁ : LinearOPE K G₁} {D₂ : LinearOPE K G₂}
  {A A₁ A₂ : Type*} [AddCommGroup A] [Module K A] [VertexSuperAlgebra K A] [AddCommGroup A₁] [Module K A₁]
  [VertexSuperAlgebra K A₁] [AddCommGroup A₂] [Module K A₂] [VertexSuperAlgebra K A₂] (F₁ : D₁.Flow) (F₂ : D₂.Flow)
  (f₁ : VertexAlgHom K D₁.Voa A₁) (f₂ : VertexAlgHom K D₂.Voa A₂)

/-- **The tensor product of two modules with flows.** The homomorphisms `f₁ : Voa D₁ → A₁` and `f₂ : Voa D₂ → A₂` make
`A₁` a module over `Voa D₁` and `A₂` a module over `Voa D₂`. This is the tensor product of the first module with the
flow `F₁` and of the second module with the flow `F₂`, a module over `Voa D₁ ⊗ Voa D₂` on the space `A₁ ⊗ A₂`. -/
def Flow.tensorModule : VertexSuperModule K (D₁.Voa ⊗[K] D₂.Voa) (A₁ ⊗[K] A₂) :=
  .tensor ((ModuleSign.ofHom f₁).flow F₁) (F₂.module (.ofHom f₂))

/-! ### The two factors -/

/-- **The modes of `x ⊗ 1`** act on the first factor: `(x ⊗ 1)₍ₙ₎(v ⊗ w) = x₍ₙ₎v ⊗ w`, where `x` acts on `v` as in the
module `A₁` with the flow `F₁`. -/
theorem Flow.tensorModule_inl (n : ℤ) (x : D₁.Voa) (v : A₁) (w : A₂) :
    (F₁.tensorModule F₂ f₁ f₂).act n (tensorInlHom (𝕜 := K) x) (v ⊗ₜ w) =
      (F₁.module (VertexSuperModule.ofHom f₁)).act n x v ⊗ₜ w := VertexSuperModule.tensor_act_inl _ _ n x v w

/-- **The modes of `1 ⊗ y`** for an even element `y` act on the second factor: `(1 ⊗ y)₍ₙ₎(v ⊗ w) = v ⊗ y₍ₙ₎w`, where
`y` acts on `w` as in the module `A₂` with the flow `F₂`. -/
theorem Flow.tensorModule_inr (n : ℤ) {y : D₂.Voa} (hy : proj (𝕜 := K) .even y = y) (v : A₁) (w : A₂) :
    (F₁.tensorModule F₂ f₁ f₂).act n (tensorInrHom (𝕜 := K) y) (v ⊗ₜ w) =
      v ⊗ₜ (F₂.module (VertexSuperModule.ofHom f₂)).act n y w := VertexSuperModule.tensor_act_inr _ _ n hy v w

/-- **The modes of a generator `a` of the first list** in the tensor product of the two modules with flows:
`(f₁(a) ⊗ 1)₍ₙ₊q_a₎ + κ_a δ_{n,0}`. -/
theorem Flow.tensorModule_gen_inl (n : ℤ) (a : G₁) (t : A₁ ⊗[K] A₂) :
    (F₁.tensorModule F₂ f₁ f₂).act n (tensorInlHom (𝕜 := K) (Voa.gen D₁ a)) t =
      prod (𝕜 := K) (n + F₁.charge a) (tensorInlHom (𝕜 := K) (f₁ (Voa.gen D₁ a))) t +
        if n = 0 then F₁.const a • t else 0 := by
  induction t using TensorProduct.inductionOn with
  | add t u ht hu => rw [map_add, map_add, ht, hu]; split_ifs <;> [rw [smul_add]; skip] <;> abel
  | tmul v w =>
    rw [Flow.tensorModule_inl, Flow.module_gen, TensorProduct.add_tmul]
    refine congrArg₂ (· + ·) (tensor_prod_vac_right_tmul _ _ v w).symm ?_
    split_ifs
    · rfl
    · exact TensorProduct.zero_tmul _ w

/-- **The modes of a generator `b` of the second list** in the tensor product of the two modules with flows:
`(1 ⊗ f₂(b))₍ₙ₊q_b₎ + κ_b δ_{n,0}`. -/
theorem Flow.tensorModule_gen_inr (n : ℤ) (b : G₂) (t : A₁ ⊗[K] A₂) :
    (F₁.tensorModule F₂ f₁ f₂).act n (tensorInrHom (𝕜 := K) (Voa.gen D₂ b)) t =
      prod (𝕜 := K) (n + F₂.charge b) (tensorInrHom (𝕜 := K) (f₂ (Voa.gen D₂ b))) t +
        if n = 0 then F₂.const b • t else 0 := by
  have hb := Voa.gen_homog D₂ b
  induction t using TensorProduct.inductionOn with
  | add t u ht hu => rw [map_add, map_add, ht, hu]; split_ifs <;> [rw [smul_add]; skip] <;> abel
  | tmul v w =>
    -- the first factor contains the sign `(-1)^{|b||v|}`
    have h1 : ((ModuleSign.ofHom f₁).flow F₁).pow (D₂.par b) v = signTwist (𝕜 := K) (D₂.par b) v :=
      ModuleSign.adjoint_pow _ v
    have h2 : proj (𝕜 := K) (D₂.par b) (f₂ (Voa.gen D₂ b)) = f₂ (Voa.gen D₂ b) := by rw [← VertexAlgHom.map_proj, hb]
    refine (VertexSuperModule.tensor_act_inr _ _ n hb v w).trans ?_
    rw [h1, Flow.module_gen, TensorProduct.tmul_add]
    refine congrArg₂ (· + ·) (prod_inr_tmul h2 _ v w).symm ?_
    split_ifs
    · -- the constant of an odd generator is zero
      cases hp : D₂.par b with
      | even => rw [signTwist_even, TensorProduct.tmul_smul]
      | odd => rw [F₂.const_par b hp, zero_smul, zero_smul, TensorProduct.tmul_zero]
    · exact TensorProduct.tmul_zero _ _

/-! ### Even vertex algebras -/

/-- **The comparison with the tensor product of modules over even vertex algebras.** Let `φ₁ : C₁ → Voa D₁` and
`φ₂ : C₂ → Voa D₂` be homomorphisms from even vertex algebras. They make `A₁` with the flow `F₁` a module over `C₁`, and
`A₂` with the flow `F₂` a module over `C₂`. On the tensor product of these two modules an element `x` of `C₁ ⊗ C₂` acts
by the modes of its image `(φ₁ ⊗ φ₂)(x)` in the module `Flow.tensorModule`. -/
theorem Flow.tensorModule_superTensorHom {C₁ C₂ : Type*} [AddCommGroup C₁] [Module K C₁] [VertexAlgebra K C₁]
    [AddCommGroup C₂] [Module K C₂] [VertexAlgebra K C₂] (φ₁ : VertexAlgHom K C₁ D₁.Voa) (φ₂ : VertexAlgHom K C₂ D₂.Voa)
    (n : ℤ) (x : C₁ ⊗[K] C₂) (t : A₁ ⊗[K] A₂) :
    letI := ((F₁.module (VertexSuperModule.ofHom f₁)).comap φ₁).toVertexModule
    letI := ((F₂.module (VertexSuperModule.ofHom f₂)).comap φ₂).toVertexModule
    (F₁.tensorModule F₂ f₁ f₂).act n (superTensorHom φ₁ φ₂ x) t =
      (VertexModule.tensor : VertexModule K (C₁ ⊗[K] C₂) (A₁ ⊗[K] A₂)).act n x t := by
  let i₁ := ((F₁.module (VertexSuperModule.ofHom f₁)).comap φ₁).toVertexModule
  let i₂ := ((F₂.module (VertexSuperModule.ofHom f₂)).comap φ₂).toVertexModule
  -- the identity is a homomorphism between two structures of a module over `C₁ ⊗ C₂`
  refine @VertexModule.isHom_of_tmul_vac K C₁ C₂ _ _ _ _ _ _ _ _ (A₁ ⊗[K] A₂) (A₁ ⊗[K] A₂) _ _
    ((F₁.tensorModule F₂ f₁ f₂).comap (superTensorHom φ₁ φ₂)).toVertexModule _ _ VertexModule.tensor LinearMap.id
    (fun n a u => ?_) (fun n b u => ?_) n x t
  · induction u using TensorProduct.inductionOn with
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul v w =>
      refine Eq.trans ?_ (VertexModule.tensor_act_left n a v w).symm
      change (F₁.tensorModule F₂ f₁ f₂).act n (φ₁ a ⊗ₜ[K] φ₂ (vac (𝕜 := K))) (v ⊗ₜ[K] w) = _
      rw [φ₂.map_vac]
      exact F₁.tensorModule_inl F₂ f₁ f₂ n (φ₁ a) v w
  · induction u using TensorProduct.inductionOn with
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul v w =>
      refine Eq.trans ?_ (VertexModule.tensor_act_right n b v w).symm
      change (F₁.tensorModule F₂ f₁ f₂).act n (φ₁ (vac (𝕜 := K)) ⊗ₜ[K] φ₂ b) (v ⊗ₜ[K] w) = _
      rw [φ₁.map_vac]
      exact F₁.tensorModule_inr F₂ f₁ f₂ n (by rw [← VertexAlgHom.map_proj, VertexAlgebra.proj_even_eq]) v w

/-! ### Homomorphisms to a tensor product -/

/-- **Homomorphisms to a tensor product of two modules with flows.** Let `π : Voa D → Voa D₁ ⊗ Voa D₂` be a homomorphism
that maps every generator of `D` to `b ⊗ 1` for a generator `b` of `D₁`, to `1 ⊗ b` for a generator `b` of `D₂`, or to
zero. Let `F` be a flow of `D`. In the first two cases the generators have the same charges and constants for `F` and
for the flow `F₁` or `F₂`, and in the third case the constant for `F` is zero. Let `f : Voa D → A` and `θ : A → A₁ ⊗ A₂`
be homomorphisms with `θ ∘ f = (f₁ ⊗ f₂) ∘ π`. Then `θ(x₍ₙ₎v) = π(x)₍ₙ₎θ(v)` for the modes in the module `A` with the
flow `F` and in the tensor product of the two modules with flows. -/
theorem Flow.map_module_tensorModule (F : D.Flow) (f : VertexAlgHom K D.Voa A)
    (π : VertexAlgHom K D.Voa (D₁.Voa ⊗[K] D₂.Voa)) (θ : VertexAlgHom K A (A₁ ⊗[K] A₂))
    (hθ : ∀ a, θ (f (Voa.gen D a)) = superTensorHom f₁ f₂ (π (Voa.gen D a)))
    (hπ : ∀ a, (∃ b, π (Voa.gen D a) = tensorInlHom (𝕜 := K) (Voa.gen D₁ b) ∧ F.charge a = F₁.charge b ∧
        F.const a = F₁.const b) ∨
      (∃ b, π (Voa.gen D a) = tensorInrHom (𝕜 := K) (Voa.gen D₂ b) ∧ F.charge a = F₂.charge b ∧
        F.const a = F₂.const b) ∨ (π (Voa.gen D a) = 0 ∧ F.const a = 0)) (n : ℤ) (x : D.Voa) (v : A) :
    θ ((F.module (VertexSuperModule.ofHom f)).act n x v) = (F₁.tensorModule F₂ f₁ f₂).act n (π x) (θ v) := by
  refine VertexSuperModule.map_act_of_gen (S' := (F₁.tensorModule F₂ f₁ f₂).comap π) (N := ⊤) (θ := θ.toLinearMap)
    (fun _ _ _ _ => trivial) (fun a n v _ => ?_) x n trivial
  change θ _ = (F₁.tensorModule F₂ f₁ f₂).act n (π (Voa.gen D a)) (θ v)
  have h : θ (if n = 0 then F.const a • v else 0) = if n = 0 then F.const a • θ v else 0 := by
    split_ifs
    · exact map_smul _ _ _
    · exact map_zero _
  rw [Flow.module_gen, VertexSuperModule.ofHom_act, map_add, VertexAlgHom.map_prod, hθ, h]
  obtain ⟨b, h1, h2, h3⟩ | ⟨b, h1, h2, h3⟩ | ⟨h1, h2⟩ := hπ a
  · rw [h1, Flow.tensorModule_gen_inl, h2, h3]
    change prod (𝕜 := K) _ (f₁ (Voa.gen D₁ b) ⊗ₜ[K] f₂ (vac (𝕜 := K))) (θ v) + _ = _
    rw [f₂.map_vac]
    rfl
  · rw [h1, Flow.tensorModule_gen_inr, h2, h3]
    change prod (𝕜 := K) _ (f₁ (vac (𝕜 := K)) ⊗ₜ[K] f₂ (Voa.gen D₂ b)) (θ v) + _ = _
    rw [f₁.map_vac]
    rfl
  · rw [h1, h2, map_zero, map_zero, map_zero, zero_smul, ite_self, add_zero]

end W1Infinity.BRST.LinearOPE
