module

public import W1Infinity.BRST.LineOperators.Spaces.HomSpace

/-!
# Homomorphisms from a representation of `𝔤𝔩(M|L)` to a module over a vertex superalgebra

Let `V` be a vertex superalgebra with elements `X_x` for the matrix units `x` of `𝔤𝔩(M|L)`, for example currents of
`𝔤𝔩(M|L)`, let `S` be a module over `V` (`VertexSuperModule`), and let `σ` be a representation of `𝔤𝔩(M|L)` with the
basis `J`. This file contains the space of the homomorphisms from `σ` to `S`. These are the families `Φ = (Φ_j)` of
vectors with

    X_x₍ₙ₎Φ_j = δ_{n,0} ∑_i σ(x)_{ij} Φ_i      for all matrix units `x` and all `n ≥ 0`.

In `HomSpace` the vectors belong to a subspace of a vertex superalgebra that contains the currents, and the modes are
those of this vertex superalgebra. The definition in this file is also possible for other modules, for example for the
modules that arise by a spectral flow.

* `moduleHoms S X σ`: **the space of the homomorphisms.**
* `moduleHomsCongr`: isomorphic modules have isomorphic spaces of homomorphisms.
* `moduleHomsAct`: if `J` is finite and `X_x` has the parity of `x`, **an even vertex algebra with a homomorphism to `V`
  whose image commutes with the `X_x` acts on the space of the homomorphisms** by its modes on every component.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA VertexSuperAlgebra LinearOPE
open W1Infinity.Algebra hiding invFact
open Cohomology (VertexSuperModule)

variable {K : Type*} [Field K] [Algebra ℚ K] {I J : Type*} [DecidableEq I] {p : I → Parity} {V Y : Type*}
  [AddCommGroup V] [Module K V] [VertexSuperAlgebra K V] [AddCommGroup Y] [Module K Y]

/-- **The homomorphisms from a representation `σ` of `𝔤𝔩(M|L)` to a module.** Let the vertex superalgebra `V` contain
elements `X_x` for the matrix units `x`, for example currents of `𝔤𝔩(M|L)`, and let `S` be a module over `V` on the
space `Y`. The homomorphisms are the families `Φ` of vectors of `Y` on which the zero modes `X_x₍₀₎` act as on the basis
vectors of `σ`, and which are annihilated by the positive modes. -/
def moduleHoms (S : VertexSuperModule K V Y) (X : I × I → V) (σ : GlRep K p J) : Submodule K (J → Y) where
  carrier := {Φ | ∀ (x : I × I) (n : ℕ) (j : J),
    S.act n (X x) (Φ j) = if n = 0 then Finsupp.linearCombination K Φ (σ.act x j) else 0}
  zero_mem' x n j := by simp
  add_mem' {Φ Φ'} h h' x n j := by
    rw [Pi.add_apply, map_add, h, h']
    split_ifs
    · simp [Finsupp.linearCombination_apply, Finsupp.sum_add]
    · rw [add_zero]
  smul_mem' c Φ h x n j := by
    rw [Pi.smul_apply, map_smul, h]
    split_ifs
    · simp [Finsupp.linearCombination_apply, Finsupp.smul_sum, smul_comm c]
    · rw [smul_zero]

variable {S : VertexSuperModule K V Y} {X : I × I → V} {σ : GlRep K p J}

/-- The elements of `moduleHoms`. -/
theorem mem_moduleHoms {Φ : J → Y} : Φ ∈ moduleHoms S X σ ↔ ∀ (x : I × I) (n : ℕ) (j : J),
    S.act n (X x) (Φ j) = if n = 0 then Finsupp.linearCombination K Φ (σ.act x j) else 0 := Iff.rfl

/-! ### Isomorphic modules -/

section Congr

variable {V' Y' : Type*} [AddCommGroup V'] [Module K V'] [VertexSuperAlgebra K V'] [AddCommGroup Y'] [Module K Y']
  {S' : VertexSuperModule K V' Y'} {X' : I × I → V'}

/-- A linear map that transforms the nonnegative modes of the elements `X_x` into those of the elements `X'_x` maps
homomorphisms to homomorphisms. -/
theorem comp_mem_moduleHoms (θ : Y →ₗ[K] Y') (h : ∀ x (n : ℕ) y, θ (S.act n (X x) y) = S'.act n (X' x) (θ y))
    {Φ : J → Y} (hΦ : Φ ∈ moduleHoms S X σ) : (fun j => θ (Φ j)) ∈ moduleHoms S' X' σ := fun x n j => by
  rw [← h, hΦ x n j]
  split_ifs
  · exact map_linComb θ Φ _
  · exact map_zero θ

/-- **Isomorphic modules have isomorphic spaces of homomorphisms.** Let `e` be a linear isomorphism between two modules
that transforms the nonnegative modes of the elements `X_x` into those of the elements `X'_x`. Then `Φ ↦ (e(Φ_j))_j` is
an isomorphism of the spaces of homomorphisms. -/
def moduleHomsCongr (σ : GlRep K p J) (e : Y ≃ₗ[K] Y')
    (he : ∀ x (n : ℕ) y, e (S.act n (X x) y) = S'.act n (X' x) (e y)) :
    moduleHoms S X σ ≃ₗ[K] moduleHoms S' X' σ where
  toFun Φ := ⟨fun j => e (Φ.1 j), comp_mem_moduleHoms e.toLinearMap he Φ.2⟩
  map_add' Φ Φ' := Subtype.ext (funext fun j => map_add e _ _)
  map_smul' c Φ := Subtype.ext (funext fun j => map_smul e _ _)
  invFun Φ := ⟨fun j => e.symm (Φ.1 j), comp_mem_moduleHoms e.symm.toLinearMap (fun x n y => e.injective <| by
    rw [LinearEquiv.coe_coe, he, e.apply_symm_apply, e.apply_symm_apply]) Φ.2⟩
  left_inv Φ := Subtype.ext (funext fun j => e.symm_apply_apply _)
  right_inv Φ := Subtype.ext (funext fun j => e.apply_symm_apply _)

end Congr

/-! ### The action of the commutant -/

section Action

variable {C : Type*} [AddCommGroup C] [Module K C] [VertexAlgebra K C] (S X) (σ)
  (hX : ∀ x : I × I, proj (𝕜 := K) (p x.1 + p x.2) (X x) = X x) (f : VertexAlgHom K C V)
  (hf : ∀ c x (n : ℕ), prod (𝕜 := K) (n : ℤ) (X x) (f c) = 0)

include hX hf in
/-- The modes of elements that commute with the elements `X_x` map homomorphisms to homomorphisms. -/
theorem isSubmodule_moduleHoms [Finite J] : letI := (S.comap f).toVertexModule; letI := VertexModule.pi K C Y J
    VertexModule.IsSubmodule K C (moduleHoms S X σ) := by
  intro m c Φ hΦ x n j
  change S.act n (X x) (S.act m (f c) (Φ j)) = _
  rw [S.comm_formula (hX x) (proj_even_hom f c), Parity.koszulSign_even_right, one_smul, finiteSum_eq_zero fun i => by
    rw [hf, map_zero, LinearMap.zero_apply, smul_zero], add_zero, hΦ x n j]
  split_ifs
  · exact map_linComb (S.act m (f c)) Φ _
  · exact map_zero _

/-- **The action on the homomorphisms.** Let the basis of `σ` be finite, let `X_x` have the parity of the matrix unit
`x`, and let `C` be an even vertex algebra with a homomorphism `f` to `V` such that the `f(c)` commute with the `X_x`.
Then `C` acts by the modes of `f(c)` on every component. The module structure is a definition and not an instance. -/
@[reducible] def moduleHomsAct [Finite J] : VertexModule K C (moduleHoms S X σ) :=
  letI := (S.comap f).toVertexModule
  letI := VertexModule.pi K C Y J
  VertexModule.ofSubmodule (isSubmodule_moduleHoms S X σ hX f hf)

/-- The action of a mode on the components of a homomorphism. -/
theorem moduleHomsAct_act [Finite J] (m : ℤ) (c : C) (Φ : moduleHoms S X σ) (j : J) :
    ((moduleHomsAct S X σ hX f hf).act m c Φ).1 j = S.act m (f c) (Φ.1 j) := rfl

end Action

end W1Infinity.BRST
