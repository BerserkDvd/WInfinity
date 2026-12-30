module

public import VertexAlgebraTools.Representations.ContravariantTypes

/-!
# Associativity and commutativity of tensor products

* `tensor_assoc`: the representations `(ρ ⊗ σ) ⊗ τ` and `ρ ⊗ (σ ⊗ τ)` are equivalent.
* `tensor_comm`: the representations `ρ ⊗ σ` and `σ ⊗ ρ` are equivalent. The isomorphism is
  `u ⊗ v ↦ (-1)^(|u||v|) v ⊗ u`.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open LinearOPE

namespace GlRep

variable {K : Type*} [Field K] {I : Type*} [DecidableEq I] {p : I → Parity} {J J' J'' : Type*}

/-- Two linear maps on the space with the basis `(J × J') × J''` are equal if they are equal on the vectors
`(u ⊗ v) ⊗ w`. -/
private theorem linearMap_ext_triple {M : Type*} [AddCommGroup M] [Module K M]
    {f g : ((J × J') × J'' →₀ K) →ₗ[K] M} (h : ∀ u v w, f (coordTensor (coordTensor u v) w) =
      g (coordTensor (coordTensor u v) w)) : f = g := by
  refine Finsupp.lhom_ext fun ⟨⟨j, j'⟩, j''⟩ c => ?_
  have h1 := h (Finsupp.single j c) (Finsupp.single j' 1) (Finsupp.single j'' 1)
  rwa [coordTensor_single, coordTensor_single, mul_one, mul_one] at h1

/-- **Associativity of the tensor product**: the representations `(ρ ⊗ σ) ⊗ τ` and `ρ ⊗ (σ ⊗ τ)` are equivalent. -/
theorem tensor_assoc (ρ : GlRep K p J) (σ : GlRep K p J') (τ : GlRep K p J'') :
    ((ρ.tensor σ).tensor τ).Equivalent (ρ.tensor (σ.tensor τ)) := by
  let f : ((J × J') × J'' →₀ K) ≃ₗ[K] (J × J' × J'' →₀ K) := Finsupp.domLCongr (Equiv.prodAssoc J J' J'')
  have hf : ∀ u v w, f (coordTensor (coordTensor u v) w) = coordTensor u (coordTensor v w) := fun u v w => by
    ext ⟨j, j', j''⟩
    have h1 : f (coordTensor (coordTensor u v) w) (j, j', j'') = coordTensor (coordTensor u v) w ((j, j'), j'') := by
      change Finsupp.equivMapDomain (Equiv.prodAssoc J J' J'') _ _ = _
      rw [Finsupp.equivMapDomain_apply]
      rfl
    rw [h1, coordTensor_apply, coordTensor_apply, coordTensor_apply, coordTensor_apply, mul_assoc]
  refine ⟨f, fun x => ?_, ?_⟩
  · refine LinearMap.congr_fun (linearMap_ext_triple (f := f.toLinearMap ∘ₗ ((ρ.tensor σ).tensor τ).op x)
      (g := (ρ.tensor (σ.tensor τ)).op x ∘ₗ f.toLinearMap) fun u v w => ?_)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hf, tensor_op, tensor_signOp, coordTensor_add_left,
      coordTensor_add_right, map_add, add_assoc]
  · refine LinearMap.congr_fun (linearMap_ext_triple (f := f.toLinearMap ∘ₗ ((ρ.tensor σ).tensor τ).signOp .odd)
      (g := (ρ.tensor (σ.tensor τ)).signOp .odd ∘ₗ f.toLinearMap) fun u v w => ?_)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hf, tensor_signOp]

/-- The map `u ⊗ v ↦ (-1)^(|u||v|) v ⊗ u` for the parities of two representations. -/
private def swapMap (ρ : GlRep K p J) (σ : GlRep K p J') : (J × J' →₀ K) →ₗ[K] (J' × J →₀ K) :=
  Finsupp.linearCombination K fun j => Finsupp.single (j.2, j.1) (Parity.koszulSign K (ρ.par j.1) (σ.par j.2))

/-- The coordinates of the image under the map `u ⊗ v ↦ (-1)^(|u||v|) v ⊗ u`. -/
private theorem swapMap_apply (ρ : GlRep K p J) (σ : GlRep K p J') (u : J × J' →₀ K) (j : J) (j' : J') :
    swapMap ρ σ u (j', j) = Parity.koszulSign K (ρ.par j) (σ.par j') * u (j, j') := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add, Finsupp.add_apply, hu, hv, Finsupp.add_apply, mul_add]
  | single i c =>
    rw [swapMap, Finsupp.linearCombination_single, Finsupp.smul_apply, smul_eq_mul]
    by_cases h : i = (j, j')
    · subst h
      rw [Finsupp.single_eq_same, Finsupp.single_eq_same, mul_comm]
    · rw [Finsupp.single_eq_of_ne (Ne.symm h), Finsupp.single_eq_of_ne fun h' => h (Prod.ext
        (congrArg Prod.snd h').symm (congrArg Prod.fst h').symm), mul_zero, mul_zero]

/-- The image of `u ⊗ v` for a vector `u` of the parity `q` is `s v ⊗ u`, where `s` is the sign operator for `q`. -/
private theorem swapMap_pair (ρ : GlRep K p J) (σ : GlRep K p J') {u : J →₀ K} {q : Parity}
    (hu : ∀ j, u j ≠ 0 → ρ.par j = q) (v : J' →₀ K) : swapMap ρ σ (coordTensor u v) = coordTensor (σ.signOp q v) u := by
  ext ⟨j', j⟩
  rw [swapMap_apply, coordTensor_apply, coordTensor_apply, signOp_apply]
  by_cases h : u j = 0
  · rw [h, zero_mul, mul_zero, mul_zero]
  · rw [hu j h]
    ring

/-- The maps for `(ρ, σ)` and `(σ, ρ)` are inverse to each other. -/
private theorem swapMap_swapMap (ρ : GlRep K p J) (σ : GlRep K p J') : swapMap σ ρ ∘ₗ swapMap ρ σ = LinearMap.id :=
  LinearMap.ext fun u => Finsupp.ext fun ⟨j, j'⟩ => by
    rw [LinearMap.comp_apply, swapMap_apply, swapMap_apply, Parity.koszulSign_comm K (σ.par j'), ← mul_assoc,
      Parity.koszulSign_mul_self, one_mul]
    rfl

/-- **Commutativity of the tensor product**: the representations `ρ ⊗ σ` and `σ ⊗ ρ` are equivalent. The isomorphism is
`u ⊗ v ↦ (-1)^(|u||v|) v ⊗ u`. -/
theorem tensor_comm (ρ : GlRep K p J) (σ : GlRep K p J') : (ρ.tensor σ).Equivalent (σ.tensor ρ) := by
  refine ⟨LinearEquiv.ofLinearMap (swapMap ρ σ) (swapMap σ ρ) (swapMap_swapMap σ ρ) (swapMap_swapMap ρ σ),
    fun x v => ?_, fun v => ?_⟩
  · change swapMap ρ σ ((ρ.tensor σ).op x v) = (σ.tensor ρ).op x (swapMap ρ σ v)
    induction v using Finsupp.induction_linear with
    | zero => simp only [map_zero]
    | add u v hu hv => simp only [map_add, hu, hv]
    | single i c =>
      obtain ⟨j, j'⟩ := i
      have h1 : Finsupp.single (j, j') c = coordTensor (Finsupp.single j 1) (Finsupp.single j' c) := by
        rw [coordTensor_single, one_mul]
      have h2 : ∀ k, Finsupp.single j (1 : K) k ≠ 0 → ρ.par k = ρ.par j := fun k hk => by
        by_cases h : k = j
        · rw [h]
        · exact absurd (Finsupp.single_eq_of_ne h) hk
      have h3 : ∀ k, ρ.op x (Finsupp.single j (1 : K)) k ≠ 0 → ρ.par k = p x.1 + p x.2 + ρ.par j := fun k hk => by
        rw [op_single, one_smul] at hk
        exact ρ.act_par x j k (Finsupp.mem_support_iff.mpr hk)
      have h4 : ρ.signOp (p x.1 + p x.2) (Finsupp.single j (1 : K)) =
          Parity.koszulSign K (p x.1 + p x.2) (ρ.par j) • Finsupp.single j 1 := by
        rw [signOp_single, Finsupp.smul_single, smul_eq_mul]
      rw [h1, tensor_op, map_add, swapMap_pair ρ σ h2, swapMap_pair ρ σ h3, h4, coordTensor_smul_left, map_smul,
        swapMap_pair ρ σ h2, tensor_op, op_signOp, coordTensor_smul_left, signOp_signOp,
          Parity.koszulSign_comm K (ρ.par j),
        add_comm]
  · change swapMap ρ σ ((ρ.tensor σ).signOp .odd v) = (σ.tensor ρ).signOp .odd (swapMap ρ σ v)
    ext ⟨j', j⟩
    rw [swapMap_apply, signOp_apply, signOp_apply, swapMap_apply]
    have h1 : (ρ.tensor σ).par (j, j') = (σ.tensor ρ).par (j', j) := Parity.add_comm _ _
    rw [h1]
    ring

end GlRep

end VertexAlgebraTools
