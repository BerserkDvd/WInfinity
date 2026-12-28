module

public import W1Infinity.BRST.LineOperators.Spaces.HomTensor

/-!
# Tensor products with a factor without currents

This file contains the special cases of `HomTensor` in which one of the two Lie superalgebras is zero: the set of its
indices is empty. It is assumed that the representation of the zero Lie superalgebra is one-dimensional, so its basis
has one element `*`. Then `homSpace X N σ` is the space `N`. In the applications this factor is a module of the algebra
`Y_{0,0,n}`, for example of a free boson (`n = 1`). The other representation is assumed to have a finite basis.

* `homTensorEquivLeft`: the second factor has no currents. Then `(Φ₁ ⊗ Φ₂)(j) = Φ₁(j) ⊗ Φ₂(*)` is an isomorphism from
  `homSpace X₁ N₁ σ₁ ⊗ homSpace X₂ N₂ σ₂` to `homSpace (X₁ ⊗ 1) (N₁ ⊗ N₂) σ₁`. Nothing is assumed about parities.
* `homTensorEquivRight`: the first factor has no currents, and all vectors of `N₁` have the same parity `r`. Then
  `(Φ₁ ⊗ Φ₂)(j) = (-1)^{r|j|} Φ₁(*) ⊗ Φ₂(j)` is an isomorphism from `homSpace X₁ N₁ σ₁ ⊗ homSpace X₂ N₂ σ₂` to
  `homSpace (1 ⊗ X₂) (N₁ ⊗ N₂) σ₂`.
* `isHom_homTensorEquivLeft`, `isHom_homTensorEquivRight`: these are isomorphisms of modules over `C₁ ⊗ C₂`, if the even
  vertex algebras `C₁` and `C₂` act on the two factors.
* `isHom_homTensorEquivLeft_symm_comp`, `isHom_homTensorEquivRight_symm_comp`: homomorphisms to the tensor product, for
  an algebra `C` with a homomorphism `C → C₁ ⊗ C₂`.
* `homSpace₂Right`: if the first family of currents is empty, then the families of `homSpace₂` are homomorphisms from
  the second representation, up to signs.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.VOA.CosetInvariants VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact
open Cohomology (Currents Form stab tmulSpan tmul_mem_tmulSpan)
open Cohomology.GlSuper (gl)
open scoped TensorProduct

variable {K : Type*} [Field K] [Algebra ℚ K] {I₁ I₂ J₁ J₂ : Type*} [Fintype I₁] [DecidableEq I₁] [Fintype I₂]
  [DecidableEq I₂] {p₁ : I₁ → Parity} {p₂ : I₂ → Parity} {κ₁ : Form (gl K p₁)} {κ₂ : Form (gl K p₂)}

/-! ### Homomorphisms for an empty set of indices -/

section Empty

variable {B : Type*} [AddCommGroup B] [Module K B] [VertexSuperAlgebra K B] {X₁ : Currents κ₁ B} {X₂ : Currents κ₂ B}
  {N : Submodule K B} {σ₁ : GlRep K p₁ J₁} {σ₂ : GlRep K p₂ J₂}

/-- If the set of the indices is empty, then every family of vectors of `N` is a homomorphism. -/
theorem mem_homSpace_of_isEmpty [IsEmpty I₁] {Φ : J₁ → B} (h : ∀ j, Φ j ∈ N) : Φ ∈ homSpace X₁ N σ₁ :=
  ⟨h, fun x => isEmptyElim x.1⟩

variable (X₁ X₂ N σ₁ σ₂) in
/-- **One family of currents.** If the first family of currents is empty and the basis of the first representation has
one element `*`, then `Φ ↦ (-1)^{|*||j|} Φ(*, j)` is an isomorphism from the space of the covariant families to the
space of the homomorphisms from the second representation. -/
def homSpace₂Right [IsEmpty I₁] [Unique J₁] : homSpace₂ X₁ X₂ N σ₁ σ₂ ≃ₗ[K] homSpace X₂ N σ₂ where
  toFun Φ := ⟨fun j => Parity.koszulSign K (σ₁.par default) (σ₂.par j) • Φ.1 (default, j),
    (mem_homSpace₂.mp Φ.2).2 default⟩
  map_add' Φ Ψ := Subtype.ext (funext fun j => smul_add _ _ _)
  map_smul' c Φ := Subtype.ext (funext fun j => smul_comm _ c _)
  invFun Ψ := ⟨fun j => Parity.koszulSign K (σ₁.par default) (σ₂.par j.2) • Ψ.1 j.2, mem_homSpace₂.mpr
    ⟨fun j => mem_homSpace_of_isEmpty fun _ => N.smul_mem _ (Ψ.2.1 j), fun i => by
      rw [Subsingleton.elim i default]
      simp only [smul_smul, Parity.koszulSign_mul_self, one_smul]
      exact Ψ.2⟩⟩
  left_inv Φ := Subtype.ext (funext fun ⟨i, j⟩ => by
    change Parity.koszulSign K (σ₁.par default) (σ₂.par j) • Parity.koszulSign K (σ₁.par default) (σ₂.par j) •
      Φ.1 (default, j) = _
    rw [smul_smul, Parity.koszulSign_mul_self, one_smul, Subsingleton.elim i default])
  right_inv Ψ := Subtype.ext (funext fun j => by
    change Parity.koszulSign K (σ₁.par default) (σ₂.par j) • Parity.koszulSign K (σ₁.par default) (σ₂.par j) •
      Ψ.1 j = _
    rw [smul_smul, Parity.koszulSign_mul_self, one_smul])

end Empty

variable {A₁ A₂ : Type*} [AddCommGroup A₁] [Module K A₁] [VertexSuperAlgebra K A₁] [AddCommGroup A₂] [Module K A₂]
  [VertexSuperAlgebra K A₂] {X₁ : Currents κ₁ A₁} {X₂ : Currents κ₂ A₂} {N₁ : Submodule K A₁} {N₂ : Submodule K A₂}
  {σ₁ : GlRep K p₁ J₁} {σ₂ : GlRep K p₂ J₂} {C₁ C₂ : Type*} [AddCommGroup C₁] [Module K C₁] [VertexAlgebra K C₁]
  [AddCommGroup C₂] [Module K C₂] [VertexAlgebra K C₂] (f₁ : VertexAlgHom K C₁ A₁) (f₂ : VertexAlgHom K C₂ A₂)
  (h₁ : ∀ (c : C₁) (x : I₁ × I₁) (n : ℕ), prod (𝕜 := K) (n : ℤ) (X₁.X x) (f₁ c) = 0)
  (h₂ : ∀ (c : C₂) (x : I₂ × I₂) (n : ℕ), prod (𝕜 := K) (n : ℤ) (X₂.X x) (f₂ c) = 0) (hs₁ : ∀ c, f₁ c ∈ stab N₁)
  (hs₂ : ∀ c, f₂ c ∈ stab N₂) {C U : Type*} [AddCommGroup C] [Module K C] [VertexAlgebra K C] [AddCommGroup U]
  [Module K U] [VertexModule K C U] (δ : VertexAlgHom K C (C₁ ⊗[K] C₂))

/-! ### The second factor has no currents -/

section Left

variable [IsEmpty I₂] [Unique J₂]

variable (X₁ X₂ N₁ N₂ σ₁ σ₂) in
/-- The linear map `(Φ₁ ⊗ Φ₂)(j) = Φ₁(j) ⊗ Φ₂(*)`. -/
def homTensorLeft : homSpace X₁ N₁ σ₁ ⊗[K] homSpace X₂ N₂ σ₂ →ₗ[K]
    homSpace (X₁.map (tensorInlHom (𝕜 := K) (W := A₂))) (tmulSpan N₁ N₂) σ₁ :=
  (LinearMap.pi fun j => LinearMap.proj (j, default) ∘ₗ familyTmul ∘ₗ
    TensorProduct.mapIncl (homSpace X₁ N₁ σ₁) (homSpace X₂ N₂ σ₂)).codRestrict _ fun u => by
      induction u using TensorProduct.inductionOn with
      | add x y hx hy => rw [map_add]; exact add_mem hx hy
      | tmul Φ₁ Φ₂ =>
        -- the map `v ↦ v ⊗ Φ₂(*)` commutes with the currents
        exact comp_mem_homSpace Φ₁.2 ((TensorProduct.mk K A₁ A₂).flip (Φ₂.1 default))
          (fun x n v => tensor_prod_vac_right_tmul (n : ℤ) (X₁.X x) v _)
          fun v hv => tmul_mem_tmulSpan hv (Φ₂.2.1 default)

variable [Finite J₁]

/-- The map `homTensorLeft` is bijective. -/
theorem homTensorLeft_bijective : Function.Bijective (homTensorLeft X₁ X₂ N₁ N₂ σ₁ σ₂) := by
  constructor
  · intro u u' h
    refine familyTmul_mapIncl_injective _ _ (funext fun ⟨i, j⟩ => ?_)
    rw [Subsingleton.elim j default]
    exact congrFun (congrArg Subtype.val h) i
  · intro Φ
    obtain ⟨u, hu⟩ := exists_familyTmul_eq (S := homSpace X₁ N₁ σ₁) (T := homSpace X₂ N₂ σ₂)
      (Φ := fun j : J₁ × J₂ => Φ.1 j.1)
      (fun j η => comp_mem_homSpace Φ.2 (evalSnd η) (fun x n v => (evalSnd_prod_inl η _ _ _).symm)
        fun v hv => evalSnd_mem η hv)
      fun i ξ => mem_homSpace_of_isEmpty fun _ => evalFst_mem ξ (Φ.2.1 i)
    exact ⟨u, Subtype.ext (funext fun j => congrFun hu (j, default))⟩

variable (X₁ X₂ N₁ N₂ σ₁ σ₂) in
/-- **The tensor product with a factor without currents on the right side**: `(Φ₁ ⊗ Φ₂)(j) = Φ₁(j) ⊗ Φ₂(*)` is an
isomorphism from `homSpace X₁ N₁ σ₁ ⊗ homSpace X₂ N₂ σ₂` to `homSpace (X₁ ⊗ 1) (N₁ ⊗ N₂) σ₁`, if the set of the indices
of the second Lie superalgebra is empty and the basis of its representation has one element `*`. -/
def homTensorEquivLeft : homSpace X₁ N₁ σ₁ ⊗[K] homSpace X₂ N₂ σ₂ ≃ₗ[K]
    homSpace (X₁.map (tensorInlHom (𝕜 := K) (W := A₂))) (tmulSpan N₁ N₂) σ₁ :=
  LinearEquiv.ofBijective _ homTensorLeft_bijective

/-- The formula `(Φ₁ ⊗ Φ₂)(j) = Φ₁(j) ⊗ Φ₂(*)`. -/
theorem homTensorEquivLeft_tmul (Φ₁ : homSpace X₁ N₁ σ₁) (Φ₂ : homSpace X₂ N₂ σ₂) (j : J₁) :
    (homTensorEquivLeft X₁ X₂ N₁ N₂ σ₁ σ₂ (Φ₁ ⊗ₜ Φ₂)).1 j = Φ₁.1 j ⊗ₜ[K] Φ₂.1 default := rfl

/-- **The isomorphism `homTensorEquivLeft` is compatible with the module structures** over `C₁ ⊗ C₂`. -/
theorem isHom_homTensorEquivLeft :
    letI := homModule σ₁ f₁ h₁ hs₁
    letI := homModule σ₂ f₂ h₂ hs₂
    letI : VertexModule K (C₁ ⊗[K] C₂) (homSpace X₁ N₁ σ₁ ⊗[K] homSpace X₂ N₂ σ₂) := VertexModule.tensor
    letI := homModule σ₁ (superTensorHom f₁ f₂) (superTensorHom_commute_inl f₁ f₂ h₁)
      (superTensorHom_mem_stab f₁ f₂ hs₁ hs₂)
    VertexModule.IsHom K (C₁ ⊗[K] C₂) (M := homSpace X₁ N₁ σ₁ ⊗[K] homSpace X₂ N₂ σ₂)
      (homTensorEquivLeft X₁ X₂ N₁ N₂ σ₁ σ₂).toLinearMap := by
  let := homModule σ₁ f₁ h₁ hs₁
  let := homModule σ₂ f₂ h₂ hs₂
  let : VertexModule K (C₁ ⊗[K] C₂) (homSpace X₁ N₁ σ₁ ⊗[K] homSpace X₂ N₂ σ₂) := VertexModule.tensor
  let := homModule σ₁ (superTensorHom f₁ f₂) (superTensorHom_commute_inl f₁ f₂ h₁)
      (superTensorHom_mem_stab f₁ f₂ hs₁ hs₂)
  refine VertexModule.isHom_of_tmul_vac (fun n a u => ?_) fun n b u => ?_
  · induction u using TensorProduct.inductionOn with
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul Φ₁ Φ₂ =>
      rw [VertexModule.tensor_act_left]
      refine Subtype.ext (funext fun j => ?_)
      change prod (𝕜 := K) n (f₁ a) (Φ₁.1 j) ⊗ₜ[K] Φ₂.1 default =
        prod (𝕜 := K) n (f₁ a ⊗ₜ[K] f₂ (vac (𝕜 := K))) (Φ₁.1 j ⊗ₜ[K] Φ₂.1 default)
      rw [f₂.map_vac, tensor_prod_vac_right_tmul]
  · induction u using TensorProduct.inductionOn with
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul Φ₁ Φ₂ =>
      rw [VertexModule.tensor_act_right]
      refine Subtype.ext (funext fun j => ?_)
      change Φ₁.1 j ⊗ₜ[K] prod (𝕜 := K) n (f₂ b) (Φ₂.1 default) =
        prod (𝕜 := K) n (f₁ (vac (𝕜 := K)) ⊗ₜ[K] f₂ b) (Φ₁.1 j ⊗ₜ[K] Φ₂.1 default)
      rw [f₁.map_vac, tensor_prod_vac_left_even_tmul _ (proj_even_hom f₂ b)]

/-- **Homomorphisms to the tensor product**, if the second factor has no currents: let `C` be an even vertex algebra
with a homomorphism `δ : C → C₁ ⊗ C₂`, and let `L` be a linear map from a module `U` over `C` to
`homSpace (X₁ ⊗ 1) (N₁ ⊗ N₂) σ₁` with `L(a₍ₙ₎u)(j) = (f₁ ⊗ f₂)(δ(a))₍ₙ₎L(u)(j)`. Then the composition of `L` with the
inverse of `homTensorEquivLeft` is a homomorphism of modules over `C`. -/
theorem isHom_homTensorEquivLeft_symm_comp
    (L : U →ₗ[K] homSpace (X₁.map (tensorInlHom (𝕜 := K) (W := A₂))) (tmulSpan N₁ N₂) σ₁)
    (hL : ∀ (n : ℤ) (a : C) (u : U) (j : J₁), (L (VertexModule.act (R := K) n a u)).1 j =
      prod (𝕜 := K) n (superTensorHom f₁ f₂ (δ a)) ((L u).1 j)) :
    letI := homModule σ₁ f₁ h₁ hs₁
    letI := homModule σ₂ f₂ h₂ hs₂
    letI : VertexModule K (C₁ ⊗[K] C₂) (homSpace X₁ N₁ σ₁ ⊗[K] homSpace X₂ N₂ σ₂) := VertexModule.tensor
    letI : VertexModule K C (homSpace X₁ N₁ σ₁ ⊗[K] homSpace X₂ N₂ σ₂) := VertexModule.comap δ
    VertexModule.IsHom K C (M' := homSpace X₁ N₁ σ₁ ⊗[K] homSpace X₂ N₂ σ₂)
      ((homTensorEquivLeft X₁ X₂ N₁ N₂ σ₁ σ₂).symm.toLinearMap ∘ₗ L) := by
  let := homModule σ₁ f₁ h₁ hs₁
  let := homModule σ₂ f₂ h₂ hs₂
  let : VertexModule K (C₁ ⊗[K] C₂) (homSpace X₁ N₁ σ₁ ⊗[K] homSpace X₂ N₂ σ₂) := VertexModule.tensor
  let := homModule σ₁ (superTensorHom f₁ f₂) (superTensorHom_commute_inl f₁ f₂ h₁)
      (superTensorHom_mem_stab f₁ f₂ hs₁ hs₂)
  exact VertexModule.isHom_symm_comp (isHom_homTensorEquivLeft f₁ f₂ h₁ h₂ hs₁ hs₂) δ L fun n a u =>
    Subtype.ext (funext fun j => hL n a u j)

end Left

/-! ### The first factor has no currents -/

section Right

variable [IsEmpty I₁] [Unique J₁] [Finite J₂] {r : Parity} (hr : ∀ v ∈ N₁, proj (𝕜 := K) r v = v)
include hr

omit [IsEmpty I₁] [Finite J₂] in
/-- If all vectors of `N₁` have the parity `r` and the basis has one element `*`, then the vectors `Φ(i)` of the
homomorphisms to `N₁` have the parity `|i| + c` with `c = |*| + r`. -/
theorem homSpace_parity_of_unique (Φ : J₁ → A₁) (h : Φ ∈ homSpace X₁ N₁ σ₁) (i : J₁) :
    proj (𝕜 := K) (σ₁.par i + (σ₁.par default + r)) (Φ i) = Φ i := by
  rw [Subsingleton.elim i default, ← Parity.add_assoc, Parity.add_self, Parity.even_add]
  exact hr _ (h.1 default)

/-- **The tensor product with a factor without currents on the left side**:
`(Φ₁ ⊗ Φ₂)(j) = (-1)^{r|j|} Φ₁(*) ⊗ Φ₂(j)` is an isomorphism from `homSpace X₁ N₁ σ₁ ⊗ homSpace X₂ N₂ σ₂` to
`homSpace (1 ⊗ X₂) (N₁ ⊗ N₂) σ₂`, if the set of the indices of the first Lie superalgebra is empty, the basis of its
representation has one element `*`, and all vectors of `N₁` have the parity `r`. -/
def homTensorEquivRight : homSpace X₁ N₁ σ₁ ⊗[K] homSpace X₂ N₂ σ₂ ≃ₗ[K]
    homSpace (X₂.map (tensorInrHom (𝕜 := K) (V := A₁))) (tmulSpan N₁ N₂) σ₂ :=
  (homTensorEquiv (homSpace_parity_of_unique hr)).trans (homSpace₂Right _ _ _ σ₁ σ₂)

/-- The formula `(Φ₁ ⊗ Φ₂)(j) = (-1)^{r|j|} Φ₁(*) ⊗ Φ₂(j)`. -/
theorem homTensorEquivRight_tmul (Φ₁ : homSpace X₁ N₁ σ₁) (Φ₂ : homSpace X₂ N₂ σ₂) (j : J₂) :
    (homTensorEquivRight hr (Φ₁ ⊗ₜ Φ₂)).1 j = Parity.koszulSign K r (σ₂.par j) • Φ₁.1 default ⊗ₜ[K] Φ₂.1 j := by
  change Parity.koszulSign K (σ₁.par default) (σ₂.par j) • Parity.koszulSign K (σ₁.par default + r) (σ₂.par j) •
    Φ₁.1 default ⊗ₜ[K] Φ₂.1 j = _
  rw [smul_smul, ← Parity.koszulSign_add_left, ← Parity.add_assoc, Parity.add_self, Parity.even_add]

/-- **The isomorphism `homTensorEquivRight` is compatible with the module structures** over `C₁ ⊗ C₂`. -/
theorem isHom_homTensorEquivRight :
    letI := homModule σ₁ f₁ h₁ hs₁
    letI := homModule σ₂ f₂ h₂ hs₂
    letI : VertexModule K (C₁ ⊗[K] C₂) (homSpace X₁ N₁ σ₁ ⊗[K] homSpace X₂ N₂ σ₂) := VertexModule.tensor
    letI := homModule σ₂ (superTensorHom f₁ f₂) (superTensorHom_commute_inr f₁ f₂ h₂)
      (superTensorHom_mem_stab f₁ f₂ hs₁ hs₂)
    VertexModule.IsHom K (C₁ ⊗[K] C₂) (M := homSpace X₁ N₁ σ₁ ⊗[K] homSpace X₂ N₂ σ₂)
      (homTensorEquivRight hr).toLinearMap := by
  intro n a u
  refine (congrArg (homSpace₂Right _ _ _ σ₁ σ₂) (isHom_homTensorEquiv f₁ f₂ h₁ h₂ hs₁ hs₂
    (homSpace_parity_of_unique hr) n a u)).trans (Subtype.ext (funext fun j => ?_))
  exact (map_smul (prod (𝕜 := K) n (superTensorHom f₁ f₂ a)) _ _).symm

/-- **Homomorphisms to the tensor product**, if the first factor has no currents: let `C` be an even vertex algebra with
a homomorphism `δ : C → C₁ ⊗ C₂`, and let `L` be a linear map from a module `U` over `C` to
`homSpace (1 ⊗ X₂) (N₁ ⊗ N₂) σ₂` with `L(a₍ₙ₎u)(j) = (f₁ ⊗ f₂)(δ(a))₍ₙ₎L(u)(j)`. Then the composition of `L` with the
inverse of `homTensorEquivRight` is a homomorphism of modules over `C`. -/
theorem isHom_homTensorEquivRight_symm_comp
    (L : U →ₗ[K] homSpace (X₂.map (tensorInrHom (𝕜 := K) (V := A₁))) (tmulSpan N₁ N₂) σ₂)
    (hL : ∀ (n : ℤ) (a : C) (u : U) (j : J₂), (L (VertexModule.act (R := K) n a u)).1 j =
      prod (𝕜 := K) n (superTensorHom f₁ f₂ (δ a)) ((L u).1 j)) :
    letI := homModule σ₁ f₁ h₁ hs₁
    letI := homModule σ₂ f₂ h₂ hs₂
    letI : VertexModule K (C₁ ⊗[K] C₂) (homSpace X₁ N₁ σ₁ ⊗[K] homSpace X₂ N₂ σ₂) := VertexModule.tensor
    letI : VertexModule K C (homSpace X₁ N₁ σ₁ ⊗[K] homSpace X₂ N₂ σ₂) := VertexModule.comap δ
    VertexModule.IsHom K C (M' := homSpace X₁ N₁ σ₁ ⊗[K] homSpace X₂ N₂ σ₂)
      ((homTensorEquivRight hr).symm.toLinearMap ∘ₗ L) := by
  let := homModule σ₁ f₁ h₁ hs₁
  let := homModule σ₂ f₂ h₂ hs₂
  let : VertexModule K (C₁ ⊗[K] C₂) (homSpace X₁ N₁ σ₁ ⊗[K] homSpace X₂ N₂ σ₂) := VertexModule.tensor
  let := homModule σ₂ (superTensorHom f₁ f₂) (superTensorHom_commute_inr f₁ f₂ h₂)
      (superTensorHom_mem_stab f₁ f₂ hs₁ hs₂)
  exact VertexModule.isHom_symm_comp (isHom_homTensorEquivRight f₁ f₂ h₁ h₂ hs₁ hs₂ hr) δ L fun n a u =>
    Subtype.ext (funext fun j => hL n a u j)

end Right

end W1Infinity.BRST
