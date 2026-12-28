module

public import W1Infinity.BRST.LineOperators.Spaces.HomTensorOne

import W1Infinity.VertexAlgebra.TensorHom

/-!
# Tensor products of spaces of homomorphisms with a second action

For `i = 1, 2` let `Aᵢ` be a vertex superalgebra with currents `Xᵢ` of `𝔤ᵢ = 𝔤𝔩(Mᵢ|Lᵢ)`, let `Nᵢ ⊆ Aᵢ` be a subspace,
and let `σᵢ` be a representation of `𝔤ᵢ` with a finite basis. Let the even vertex algebra `Cᵢ` act on the space `Aᵢ`
such that its modes commute with the nonnegative modes of the currents and preserve `Nᵢ`. This action does not have to
come from a homomorphism `Cᵢ → Aᵢ`. For example it can be the spectral flow of such an action. Then `Cᵢ` acts on the
space `homSpace Xᵢ Nᵢ σᵢ` of the homomorphisms from `σᵢ` to `Nᵢ` by its modes on every component (`homActModule`).

Suppose that one of the two Lie superalgebras is zero, and that the basis of its representation has one element `*`.
Then the tensor product of the two spaces of homomorphisms is a space of homomorphisms from the other representation to
`N₁ ⊗ N₂` (`HomTensorOne`):

* for `𝔤₁ = 0`, if all vectors of `N₁` have the same parity `r`, `homTensorEquivRight` is the isomorphism
  `(Φ₁ ⊗ Φ₂)(j) = (-1)^{r|j|} Φ₁(*) ⊗ Φ₂(j)` to `homSpace (1 ⊗ X₂) (N₁ ⊗ N₂) σ₂`;
* for `𝔤₂ = 0`, `homTensorEquivLeft` is the isomorphism `(Φ₁ ⊗ Φ₂)(j) = Φ₁(j) ⊗ Φ₂(*)` to
  `homSpace (X₁ ⊗ 1) (N₁ ⊗ N₂) σ₁`.

This file contains the following statements.

* `homTensorEquivRight_act`, `homTensorEquivLeft_act`: **these isomorphisms are compatible with the actions of
  `C₁ ⊗ C₂`** on the tensor product of the two spaces of homomorphisms and on the components, which are vectors of the
  tensor product of the modules `A₁` and `A₂`.
* `isHom_homTensorEquivRight_symm_comp_of_act`, `isHom_homTensorEquivLeft_symm_comp_of_act`: **homomorphisms to the
  tensor product**, for an algebra `C` with a homomorphism `C → C₁ ⊗ C₂`.

For actions that are given by homomorphisms `Cᵢ → Aᵢ` these statements are contained in `HomTensorOne`.

*Proof.* The map `Φᵢ ↦ Φᵢ(j)` is a homomorphism of modules over `Cᵢ` from the space of homomorphisms to `Aᵢ`, for every
`j`. So `Φ₁ ⊗ Φ₂ ↦ Φ₁(i) ⊗ Φ₂(j)` is a homomorphism of modules over `C₁ ⊗ C₂` (`VertexModule.isHom_tensorMap`). The
components of the two isomorphisms are multiples of such maps.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.VOA.CosetInvariants VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact
open Cohomology (Currents Form tmulSpan)
open Cohomology.GlSuper (gl)
open scoped TensorProduct

variable {K : Type*} [Field K] [Algebra ℚ K] {I₁ I₂ J₁ J₂ : Type*} [Fintype I₁] [DecidableEq I₁] [Fintype I₂]
  [DecidableEq I₂] {p₁ : I₁ → Parity} {p₂ : I₂ → Parity} {κ₁ : Form (gl K p₁)} {κ₂ : Form (gl K p₂)} {A₁ A₂ : Type*}
  [AddCommGroup A₁] [Module K A₁] [VertexSuperAlgebra K A₁] [AddCommGroup A₂] [Module K A₂] [VertexSuperAlgebra K A₂]
  {X₁ : Currents κ₁ A₁} {X₂ : Currents κ₂ A₂} {N₁ : Submodule K A₁} {N₂ : Submodule K A₂} {σ₁ : GlRep K p₁ J₁}
  {σ₂ : GlRep K p₂ J₂} {C₁ C₂ : Type*} [AddCommGroup C₁] [Module K C₁] [VertexAlgebra K C₁] [AddCommGroup C₂]
  [Module K C₂] [VertexAlgebra K C₂] (S₁ : VertexModule K C₁ A₁) (S₂ : VertexModule K C₂ A₂)
  (h₁ : ∀ c x (m : ℤ) (n : ℕ) v,
    prod (𝕜 := K) (n : ℤ) (X₁.X x) (S₁.act m c v) = S₁.act m c (prod (𝕜 := K) (n : ℤ) (X₁.X x) v))
  (hs₁ : ∀ c (m : ℤ), ∀ v ∈ N₁, S₁.act m c v ∈ N₁)
  (h₂ : ∀ c x (m : ℤ) (n : ℕ) v,
    prod (𝕜 := K) (n : ℤ) (X₂.X x) (S₂.act m c v) = S₂.act m c (prod (𝕜 := K) (n : ℤ) (X₂.X x) v))
  (hs₂ : ∀ c (m : ℤ), ∀ v ∈ N₂, S₂.act m c v ∈ N₂)
  {C U : Type*} [AddCommGroup C] [Module K C] [VertexAlgebra K C] [AddCommGroup U] [Module K U] [VertexModule K C U]

/-! ### Isomorphisms with components of the form `Φ₁(i) ⊗ Φ₂(j)` -/

section Components

variable [Finite J₁] [Finite J₂] {I J : Type*} [Fintype I] [DecidableEq I] {p : I → Parity} {κ : Form (gl K p)}
  {Y : Currents κ (A₁ ⊗[K] A₂)} {N : Submodule K (A₁ ⊗[K] A₂)} {σ : GlRep K p J}
  {E : homSpace X₁ N₁ σ₁ ⊗[K] homSpace X₂ N₂ σ₂ ≃ₗ[K] homSpace Y N σ} {a : J → J₁} {b : J → J₂} {c : J → K}
  (hE : ∀ Φ₁ Φ₂ j, (E (Φ₁ ⊗ₜ Φ₂)).1 j = c j • Φ₁.1 (a j) ⊗ₜ[K] Φ₂.1 (b j))
include hE

/-- Let `E` be an isomorphism from the tensor product of the two spaces of homomorphisms to a space of homomorphisms to
`A₁ ⊗ A₂` with `E(Φ₁ ⊗ Φ₂)(j) = c_j Φ₁(a_j) ⊗ Φ₂(b_j)`. Then `E(x₍ₙ₎u)(j) = x₍ₙ₎E(u)(j)` for the elements `x` of
`C₁ ⊗ C₂`. -/
private theorem act_of_components (n : ℤ) (x : C₁ ⊗[K] C₂) (u : homSpace X₁ N₁ σ₁ ⊗[K] homSpace X₂ N₂ σ₂) (j : J) :
    letI := homActModule σ₁ S₁ h₁ hs₁
    letI := homActModule σ₂ S₂ h₂ hs₂
    (E ((VertexModule.tensor : VertexModule K (C₁ ⊗[K] C₂)
      (homSpace X₁ N₁ σ₁ ⊗[K] homSpace X₂ N₂ σ₂)).act n x u)).1 j =
        (letI := S₁; letI := S₂; VertexModule.tensor : VertexModule K (C₁ ⊗[K] C₂) (A₁ ⊗[K] A₂)).act n x
          ((E u).1 j) := by
  let := homActModule σ₁ S₁ h₁ hs₁
  let := homActModule σ₂ S₂ h₂ hs₂
  let := S₁
  let := S₂
  -- the component `j` is a multiple of the tensor product of two homomorphisms of modules
  set F := TensorProduct.map (LinearMap.proj (a j) ∘ₗ (homSpace X₁ N₁ σ₁).subtype)
    (LinearMap.proj (b j) ∘ₗ (homSpace X₂ N₂ σ₂).subtype)
  have h : ∀ u, (E u).1 j = c j • F u := fun u => LinearMap.congr_fun
    (f := LinearMap.proj j ∘ₗ (homSpace Y N σ).subtype ∘ₗ E.toLinearMap) (g := c j • F)
    (TensorProduct.ext' fun Φ₁ Φ₂ => hE Φ₁ Φ₂ j) u
  rw [h, h, map_smul]
  exact congrArg _ (VertexModule.isHom_tensorMap (fun _ _ _ => rfl) (fun _ _ _ => rfl) n x u)

/-- Homomorphisms to the tensor product of the two spaces of homomorphisms, for an isomorphism `E` as in
`act_of_components`. -/
private theorem isHom_symm_comp_of_components (δ : VertexAlgHom K C (C₁ ⊗[K] C₂)) (L : U →ₗ[K] homSpace Y N σ)
    (hL : ∀ (n : ℤ) (a : C) (u : U) (j : J), (L (VertexModule.act (R := K) n a u)).1 j =
      (letI := S₁; letI := S₂; VertexModule.tensor : VertexModule K (C₁ ⊗[K] C₂) (A₁ ⊗[K] A₂)).act n (δ a)
        ((L u).1 j)) :
    letI := homActModule σ₁ S₁ h₁ hs₁
    letI := homActModule σ₂ S₂ h₂ hs₂
    letI : VertexModule K (C₁ ⊗[K] C₂) (homSpace X₁ N₁ σ₁ ⊗[K] homSpace X₂ N₂ σ₂) := VertexModule.tensor
    letI : VertexModule K C (homSpace X₁ N₁ σ₁ ⊗[K] homSpace X₂ N₂ σ₂) := VertexModule.comap δ
    VertexModule.IsHom K C (M' := homSpace X₁ N₁ σ₁ ⊗[K] homSpace X₂ N₂ σ₂) (E.symm.toLinearMap ∘ₗ L) := by
  let := homActModule σ₁ S₁ h₁ hs₁
  let := homActModule σ₂ S₂ h₂ hs₂
  let : VertexModule K (C₁ ⊗[K] C₂) (homSpace X₁ N₁ σ₁ ⊗[K] homSpace X₂ N₂ σ₂) := VertexModule.tensor
  intro n a u
  have hE' : ∀ u, E ((E.symm.toLinearMap ∘ₗ L) u) = L u := fun u => E.apply_symm_apply (L u)
  -- compare the components of the images under the isomorphism `E`
  refine E.injective (Subtype.ext (funext fun j => ?_))
  refine Eq.trans ?_ (act_of_components S₁ S₂ h₁ hs₁ h₂ hs₂ hE n (δ a) _ j).symm
  rw [hE', hE', hL]

end Components

/-! ### The first factor has no currents -/

section Right

variable [IsEmpty I₁] [Unique J₁] [Finite J₂] {r : Parity} (hr : ∀ v ∈ N₁, proj (𝕜 := K) r v = v)

/-- **The isomorphism `homTensorEquivRight` and the actions of `C₁ ⊗ C₂`.** Let `C₁` and `C₂` act on the spaces `A₁` and
`A₂` such that the modes commute with the nonnegative modes of the currents and preserve `N₁` and `N₂`. Let `x` be an
element of `C₁ ⊗ C₂`, and let `u` be an element of the tensor product of the two spaces of homomorphisms. The components
of the homomorphism that corresponds to `x₍ₙ₎u` are the vectors `x₍ₙ₎Φ(j)`, where the vectors `Φ(j)` are the components
of the homomorphism that corresponds to `u`. Here `C₁ ⊗ C₂` acts on `A₁ ⊗ A₂` as on the tensor product of two modules.
-/
theorem homTensorEquivRight_act (n : ℤ) (x : C₁ ⊗[K] C₂) (u : homSpace X₁ N₁ σ₁ ⊗[K] homSpace X₂ N₂ σ₂) (j : J₂) :
    letI := homActModule σ₁ S₁ h₁ hs₁
    letI := homActModule σ₂ S₂ h₂ hs₂
    (homTensorEquivRight hr ((VertexModule.tensor : VertexModule K (C₁ ⊗[K] C₂)
      (homSpace X₁ N₁ σ₁ ⊗[K] homSpace X₂ N₂ σ₂)).act n x u)).1 j =
        (letI := S₁; letI := S₂; VertexModule.tensor : VertexModule K (C₁ ⊗[K] C₂) (A₁ ⊗[K] A₂)).act n x
          ((homTensorEquivRight hr u).1 j) :=
  act_of_components S₁ S₂ h₁ hs₁ h₂ hs₂ (homTensorEquivRight_tmul hr) n x u j

/-- **Homomorphisms to the tensor product**, if the first factor has no currents: let `C` be an even vertex algebra with
a homomorphism `δ : C → C₁ ⊗ C₂`, and let `L` be a linear map from a module `U` over `C` to
`homSpace (1 ⊗ X₂) (N₁ ⊗ N₂) σ₂` with `L(a₍ₙ₎u)(j) = δ(a)₍ₙ₎L(u)(j)`. Here `C₁ ⊗ C₂` acts on `A₁ ⊗ A₂` as on the tensor
product of the two modules `A₁` and `A₂`. Then the composition of `L` with the inverse of `homTensorEquivRight` is a
homomorphism of modules over `C`. -/
theorem isHom_homTensorEquivRight_symm_comp_of_act (δ : VertexAlgHom K C (C₁ ⊗[K] C₂))
    (L : U →ₗ[K] homSpace (X₂.map (tensorInrHom (𝕜 := K) (V := A₁))) (tmulSpan N₁ N₂) σ₂)
    (hL : ∀ (n : ℤ) (a : C) (u : U) (j : J₂), (L (VertexModule.act (R := K) n a u)).1 j =
      (letI := S₁; letI := S₂; VertexModule.tensor : VertexModule K (C₁ ⊗[K] C₂) (A₁ ⊗[K] A₂)).act n (δ a)
        ((L u).1 j)) :
    letI := homActModule σ₁ S₁ h₁ hs₁
    letI := homActModule σ₂ S₂ h₂ hs₂
    letI : VertexModule K (C₁ ⊗[K] C₂) (homSpace X₁ N₁ σ₁ ⊗[K] homSpace X₂ N₂ σ₂) := VertexModule.tensor
    letI : VertexModule K C (homSpace X₁ N₁ σ₁ ⊗[K] homSpace X₂ N₂ σ₂) := VertexModule.comap δ
    VertexModule.IsHom K C (M' := homSpace X₁ N₁ σ₁ ⊗[K] homSpace X₂ N₂ σ₂)
      ((homTensorEquivRight hr).symm.toLinearMap ∘ₗ L) :=
  isHom_symm_comp_of_components S₁ S₂ h₁ hs₁ h₂ hs₂ (homTensorEquivRight_tmul hr) δ L hL

end Right

/-! ### The second factor has no currents -/

section Left

variable [IsEmpty I₂] [Unique J₂] [Finite J₁]

/-- The formula for `homTensorEquivLeft` with the coefficients `1`. -/
private theorem homTensorEquivLeft_components (Φ₁ : homSpace X₁ N₁ σ₁) (Φ₂ : homSpace X₂ N₂ σ₂) (j : J₁) :
    (homTensorEquivLeft X₁ X₂ N₁ N₂ σ₁ σ₂ (Φ₁ ⊗ₜ Φ₂)).1 j = (1 : K) • Φ₁.1 j ⊗ₜ[K] Φ₂.1 default :=
  (homTensorEquivLeft_tmul Φ₁ Φ₂ j).trans (one_smul K _).symm

/-- **The isomorphism `homTensorEquivLeft` and the actions of `C₁ ⊗ C₂`**: the components of the homomorphism that
corresponds to `x₍ₙ₎u` are the vectors `x₍ₙ₎Φ(j)`, where the vectors `Φ(j)` are the components of the homomorphism that
corresponds to `u`. The assumptions on the actions are those of `homTensorEquivRight_act`. -/
theorem homTensorEquivLeft_act (n : ℤ) (x : C₁ ⊗[K] C₂) (u : homSpace X₁ N₁ σ₁ ⊗[K] homSpace X₂ N₂ σ₂) (j : J₁) :
    letI := homActModule σ₁ S₁ h₁ hs₁
    letI := homActModule σ₂ S₂ h₂ hs₂
    (homTensorEquivLeft X₁ X₂ N₁ N₂ σ₁ σ₂ ((VertexModule.tensor : VertexModule K (C₁ ⊗[K] C₂)
      (homSpace X₁ N₁ σ₁ ⊗[K] homSpace X₂ N₂ σ₂)).act n x u)).1 j =
        (letI := S₁; letI := S₂; VertexModule.tensor : VertexModule K (C₁ ⊗[K] C₂) (A₁ ⊗[K] A₂)).act n x
          ((homTensorEquivLeft X₁ X₂ N₁ N₂ σ₁ σ₂ u).1 j) :=
  act_of_components S₁ S₂ h₁ hs₁ h₂ hs₂ homTensorEquivLeft_components n x u j

/-- **Homomorphisms to the tensor product**, if the second factor has no currents: let `C` be an even vertex algebra
with a homomorphism `δ : C → C₁ ⊗ C₂`, and let `L` be a linear map from a module `U` over `C` to
`homSpace (X₁ ⊗ 1) (N₁ ⊗ N₂) σ₁` with `L(a₍ₙ₎u)(j) = δ(a)₍ₙ₎L(u)(j)`. Here `C₁ ⊗ C₂` acts on `A₁ ⊗ A₂` as on the tensor
product of the two modules `A₁` and `A₂`. Then the composition of `L` with the inverse of `homTensorEquivLeft` is a
homomorphism of modules over `C`. -/
theorem isHom_homTensorEquivLeft_symm_comp_of_act (δ : VertexAlgHom K C (C₁ ⊗[K] C₂))
    (L : U →ₗ[K] homSpace (X₁.map (tensorInlHom (𝕜 := K) (W := A₂))) (tmulSpan N₁ N₂) σ₁)
    (hL : ∀ (n : ℤ) (a : C) (u : U) (j : J₁), (L (VertexModule.act (R := K) n a u)).1 j =
      (letI := S₁; letI := S₂; VertexModule.tensor : VertexModule K (C₁ ⊗[K] C₂) (A₁ ⊗[K] A₂)).act n (δ a)
        ((L u).1 j)) :
    letI := homActModule σ₁ S₁ h₁ hs₁
    letI := homActModule σ₂ S₂ h₂ hs₂
    letI : VertexModule K (C₁ ⊗[K] C₂) (homSpace X₁ N₁ σ₁ ⊗[K] homSpace X₂ N₂ σ₂) := VertexModule.tensor
    letI : VertexModule K C (homSpace X₁ N₁ σ₁ ⊗[K] homSpace X₂ N₂ σ₂) := VertexModule.comap δ
    VertexModule.IsHom K C (M' := homSpace X₁ N₁ σ₁ ⊗[K] homSpace X₂ N₂ σ₂)
      ((homTensorEquivLeft X₁ X₂ N₁ N₂ σ₁ σ₂).symm.toLinearMap ∘ₗ L) :=
  isHom_symm_comp_of_components S₁ S₂ h₁ hs₁ h₂ hs₂ homTensorEquivLeft_components δ L hL

end Left

end W1Infinity.BRST
