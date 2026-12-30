module

public import VertexAlgebraTools.Constructions.TensorSubspaces
public import VertexAlgebraTools.MultiplicitySpaces.HomSpaces
public import VertexAlgebraTools.OperatorProducts.TensorEvaluations
public import VertexAlgebraTools.Constructions.SuperTensorHomomorphisms
public import VertexAlgebraTools.Modules.OverTensorProducts

import Mathlib.Tactic.Module

/-!
# Tensor products of spaces of homomorphisms

For `i = 1, 2` let `Aᵢ` be a vertex superalgebra with currents `Xᵢ` of `𝔤ᵢ = 𝔤𝔩(Mᵢ|Lᵢ)`, let `Nᵢ ⊆ Aᵢ` be a subspace,
and let `σᵢ` be a representation of `𝔤ᵢ` with a finite basis `Jᵢ`. In `A₁ ⊗ A₂` there are the currents `X₁ ⊗ 1` and
`1 ⊗ X₂`. This file identifies the families `Φ(i, j)` of vectors of `N₁ ⊗ N₂` that are covariant under both with the
tensor product of `homSpace X₁ N₁ σ₁` and `homSpace X₂ N₂ σ₂`.

* `homSpace₂ X₁ X₂ N σ₁ σ₂`: the families `Φ(i, j)` of vectors of a subspace `N` that are covariant under two families
  of currents `X₁`, `X₂` in one vertex superalgebra. By definition `Φ(i, j)` is an element of `homSpace X₁ N σ₁` for
  fixed `j`, and `(-1)^{|i||j|} Φ(i, j)` is an element of `homSpace X₂ N σ₂` for fixed `i`. This means for all `n ≥ 0`
  (`mem_homSpace₂_iff`)

      X₁_x₍ₙ₎Φ(i, j) = δ_{n,0} ∑_k σ₁(x)_{ki} Φ(k, j),    X₂_x₍ₙ₎Φ(i, j) = δ_{n,0} (-1)^{|i||x|} ∑_k σ₂(x)_{kj} Φ(i, k).

* `homModule₂`: an even vertex algebra `C` with a homomorphism `f : C → B` acts on `homSpace₂`, if the vectors `f(c)`
  commute with both families of currents and their modes preserve `N`.
* `homTensorEquiv`: **the isomorphism** from `homSpace X₁ N₁ σ₁ ⊗ homSpace X₂ N₂ σ₂` to the covariant families for the
  currents `X₁ ⊗ 1` and `1 ⊗ X₂` in `N₁ ⊗ N₂`. It is assumed that for a constant `c` all vectors `Φ₁(i)`,
  `Φ₁ ∈ homSpace X₁ N₁ σ₁`, have the parity `|i| + c`. Then the isomorphism is
  `(Φ₁ ⊗ Φ₂)(i, j) = (-1)^{c|j|} Φ₁(i) ⊗ Φ₂(j)`. For example, the assumption holds if `σ₁` is balanced
  (`GlRep.IsBalanced`), as every irreducible representation is, and if `N₁` is spanned by homogeneous eigenvectors of
  the charge `oddCharge X₁` whose parity is, up to a constant, the parity of the charge (see
  `VertexAlgebraTools.GeneralLinear.ChargeParity`).
* `isHom_homTensorEquiv`: let `C₁` and `C₂` be even vertex algebras that act on the two spaces through `f₁ : C₁ → A₁`
  and `f₂ : C₂ → A₂`. Then `homTensorEquiv` is an isomorphism of modules over `C₁ ⊗ C₂`. On the left side this is the
  tensor product of the two modules, and on the right side the modes of `f₁(a) ⊗ f₂(b)` act on every component.
  `isHom_homTensorEquiv_symm_comp` is the form in which this is used: a linear map `R` from a module over `C` to the
  covariant families, which is linear with respect to a homomorphism `δ : C → C₁ ⊗ C₂`, defines a homomorphism to the
  tensor product of the two spaces of homomorphisms.

*Proof that the map is surjective.* Let `Φ` be a covariant family. For a linear form `η` on `A₂` the partial evaluations
`(1 ⊗ η)Φ(i, j)` are a homomorphism from `σ₁`, because `1 ⊗ η` commutes with the modes of `X₁ ⊗ 1`. So the vectors
`Φ(i, j)` have the parity `|i| + c` in the first factor. Therefore the modes of `1 ⊗ X₂` act on them as `1 ⊗ X₂₍ₙ₎` with
the sign `(-1)^{(|i| + c)|x|}`, and for a linear form `ξ` on `A₁` the vectors `(-1)^{c|j|}(ξ ⊗ 1)Φ(i, j)` are a
homomorphism from `σ₂`. By `exists_familyTmul_eq` the family is a sum of tensor products of homomorphisms.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra
open GeneralLinear (gl)
open scoped TensorProduct

/-! ### Linear maps that commute with the currents up to signs -/

section Sign

variable {K : Type*} [Field K] [Algebra ℚ K] {I J : Type*} [Fintype I] [DecidableEq I] {p : I → Parity}
  {κ κ' : InvariantForm (gl K p)} {A A' : Type*} [AddCommGroup A] [Module K A] [VertexSuperAlgebra K A]
    [AddCommGroup A']
  [Module K A'] [VertexSuperAlgebra K A'] {X : AffineCurrents κ A} {X' : AffineCurrents κ' A'} {N : Submodule K A}
  {N' : Submodule K A'} {σ : GlRep K p J}

omit [Algebra ℚ K] [Fintype I] [VertexSuperAlgebra K A] in
/-- The signs `(-1)^{q|i|}` in a combination of vectors with the coefficients of a matrix unit. -/
private theorem linearCombination_sign (σ : GlRep K p J) (q : Parity) (φ : J → A) (x : I × I) (j : J) :
    Finsupp.linearCombination K (fun i => Parity.koszulSign K q (σ.par i) • φ i) (σ.act x j) =
      Parity.koszulSign K q (σ.par j) • Parity.koszulSign K q (p x.1 + p x.2) •
        Finsupp.linearCombination K φ (σ.act x j) := by
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.smul_sum, Finsupp.smul_sum]
  refine Finsupp.sum_congr fun i hi => ?_
  rw [σ.act_par x j i hi, Parity.koszulSign_add_right]
  module

/-- Signs in the condition on a homomorphism. The family `(-1)^{q|j|} φ_j` is a homomorphism if and only if the zero
modes of the currents act on the vectors `φ_j` by the representation with the additional sign `(-1)^{q|x|}`, and the
positive modes annihilate them. -/
private theorem sign_mem_homSpace_iff {q : Parity} {φ : J → A} :
    (fun j => Parity.koszulSign K q (σ.par j) • φ j) ∈ homSpace X N σ ↔ (∀ j, φ j ∈ N) ∧
      ∀ (x : I × I) (n : ℕ) (j : J), prod (𝕜 := K) (n : ℤ) (X.X x) (φ j) =
        if n = 0 then Parity.koszulSign K q (p x.1 + p x.2) • Finsupp.linearCombination K φ (σ.act x j) else 0 := by
  have h1 : ∀ (j : J) (u v : A), Parity.koszulSign K q (σ.par j) • u = Parity.koszulSign K q (σ.par j) • v ↔ u = v :=
    fun j u v => ⟨fun h => by
      have h2 := congrArg (Parity.koszulSign K q (σ.par j) • ·) h
      simpa only [smul_smul, Parity.koszulSign_mul_self, one_smul] using h2, fun h => by rw [h]⟩
  rw [mem_homSpace]
  refine and_congr (forall_congr' fun j => ⟨fun h => ?_, fun h => N.smul_mem _ h⟩)
    (forall_congr' fun x => forall_congr' fun n => forall_congr' fun j => ?_)
  · have h2 := N.smul_mem (Parity.koszulSign K q (σ.par j)) h
    rwa [smul_smul, Parity.koszulSign_mul_self, one_smul] at h2
  · rw [linearCombination_sign, map_smul]
    split_ifs with hn
    · exact h1 j _ _
    · rw [← smul_zero (Parity.koszulSign K q (σ.par j)), h1 j, smul_zero]

/-- Linear maps that commute with the currents up to the sign `(-1)^{q|x|}` map homomorphisms to homomorphisms, with the
additional sign `(-1)^{q|j|}`. -/
private theorem sign_mem_homSpace {Φ : J → A} (hΦ : Φ ∈ homSpace X N σ) (q : Parity) (L : A →ₗ[K] A')
    (hL : ∀ (x : I × I) (n : ℕ) (v : A), prod (𝕜 := K) (n : ℤ) (X'.X x) (L v) =
      Parity.koszulSign K q (p x.1 + p x.2) • L (prod (𝕜 := K) (n : ℤ) (X.X x) v))
    (hN : ∀ v ∈ N, L v ∈ N') : (fun j => Parity.koszulSign K q (σ.par j) • L (Φ j)) ∈ homSpace X' N' σ := by
  refine sign_mem_homSpace_iff.mpr ⟨fun j => hN _ (hΦ.1 j), fun x n j => ?_⟩
  rw [hL, hΦ.2]
  split_ifs
  · rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, map_finsuppSum]
    exact congrArg _ (Finsupp.sum_congr fun i _ => map_smul _ _ _)
  · rw [map_zero, smul_zero]

end Sign

/-! ### Families that are covariant under two families of currents -/

section Pair

variable {K : Type*} [Field K] [Algebra ℚ K] {I₁ I₂ J₁ J₂ : Type*} [Fintype I₁] [DecidableEq I₁] [Fintype I₂]
  [DecidableEq I₂] {p₁ : I₁ → Parity} {p₂ : I₂ → Parity} {κ₁ : InvariantForm (gl K p₁)} {κ₂ : InvariantForm (gl K p₂)}
    {B : Type*}
  [AddCommGroup B] [Module K B] [VertexSuperAlgebra K B]

/-- **The families that are covariant under two families of currents** `X₁`, `X₂` in one vertex superalgebra: the
families `Φ(i, j)` of vectors of `N` such that `Φ(i, j)` is a homomorphism from the representation `σ₁` to `N` for fixed
`j`, and `(-1)^{|i||j|} Φ(i, j)` is a homomorphism from the representation `σ₂` to `N` for fixed `i`. -/
def homSpace₂ (X₁ : AffineCurrents κ₁ B) (X₂ : AffineCurrents κ₂ B) (N : Submodule K B) (σ₁ : GlRep K p₁ J₁)
    (σ₂ : GlRep K p₂ J₂) :
    Submodule K (J₁ × J₂ → B) :=
  (⨅ j : J₂, (homSpace X₁ N σ₁).comap (LinearMap.funLeft K B fun i => (i, j))) ⊓
    ⨅ i : J₁, (homSpace X₂ N σ₂).comap
      (LinearMap.pi fun j => Parity.koszulSign K (σ₁.par i) (σ₂.par j) • LinearMap.proj (i, j))

variable {X₁ : AffineCurrents κ₁ B} {X₂ : AffineCurrents κ₂ B} {N : Submodule K B} {σ₁ : GlRep K p₁ J₁}
  {σ₂ : GlRep K p₂ J₂}

/-- The elements of `homSpace₂`. -/
theorem mem_homSpace₂ {Φ : J₁ × J₂ → B} : Φ ∈ homSpace₂ X₁ X₂ N σ₁ σ₂ ↔
    (∀ j, (fun i => Φ (i, j)) ∈ homSpace X₁ N σ₁) ∧
      ∀ i, (fun j => Parity.koszulSign K (σ₁.par i) (σ₂.par j) • Φ (i, j)) ∈ homSpace X₂ N σ₂ := by
  rw [homSpace₂, Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_iInf]
  rfl

/-- **The conditions on the covariant families in coordinates**:
`X₁_x₍ₙ₎Φ(i, j) = δ_{n,0} ∑_k σ₁(x)_{ki} Φ(k, j)` and
`X₂_x₍ₙ₎Φ(i, j) = δ_{n,0} (-1)^{|i||x|} ∑_k σ₂(x)_{kj} Φ(i, k)` for `n ≥ 0`. -/
theorem mem_homSpace₂_iff {Φ : J₁ × J₂ → B} : Φ ∈ homSpace₂ X₁ X₂ N σ₁ σ₂ ↔ (∀ j, Φ j ∈ N) ∧
    (∀ (x : I₁ × I₁) (n : ℕ) (i : J₁) (j : J₂), prod (𝕜 := K) (n : ℤ) (X₁.X x) (Φ (i, j)) =
      if n = 0 then Finsupp.linearCombination K (fun k => Φ (k, j)) (σ₁.act x i) else 0) ∧
    ∀ (x : I₂ × I₂) (n : ℕ) (i : J₁) (j : J₂), prod (𝕜 := K) (n : ℤ) (X₂.X x) (Φ (i, j)) =
      if n = 0 then Parity.koszulSign K (σ₁.par i) (p₂ x.1 + p₂ x.2) •
        Finsupp.linearCombination K (fun k => Φ (i, k)) (σ₂.act x j) else 0 := by
  rw [mem_homSpace₂, forall_congr' fun i => sign_mem_homSpace_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun j => (h1 j.2).1 j.1, fun x n i j => (h1 j).2 x n i, fun x n i j => (h2 i).2 x n j⟩
  · rintro ⟨h0, h1, h2⟩
    exact ⟨fun j => ⟨fun i => h0 _, fun x n i => h1 x n i j⟩, fun i => ⟨fun j => h0 _, fun x n j => h2 x n i j⟩⟩

variable {C : Type*} [AddCommGroup C] [Module K C] [VertexAlgebra K C] (f : VertexAlgHom K C B)
  (h₁ : ∀ (c : C) (x : I₁ × I₁) (n : ℕ), prod (𝕜 := K) (n : ℤ) (X₁.X x) (f c) = 0)
  (h₂ : ∀ (c : C) (x : I₂ × I₂) (n : ℕ), prod (𝕜 := K) (n : ℤ) (X₂.X x) (f c) = 0) (hs : ∀ c, f c ∈ stab N)
  (σ₁ σ₂) [Finite J₁] [Finite J₂]

include h₁ h₂ hs in
/-- The modes of the vectors `f(c)` preserve `homSpace₂`. -/
theorem isSubmodule_homSpace₂ : letI := algebraModule f; letI := VertexModule.pi K C B (J₁ × J₂)
    VertexModule.IsSubmodule K C (homSpace₂ X₁ X₂ N σ₁ σ₂) := by
  intro n c Φ hΦ
  obtain ⟨h3, h4⟩ := mem_homSpace₂.mp hΦ
  refine mem_homSpace₂.mpr ⟨fun j => isSubmodule_homSpace σ₁ f h₁ hs n c _ (h3 j), fun i => ?_⟩
  refine (congrArg (· ∈ homSpace X₂ N σ₂) (funext fun j => ?_)).mp (isSubmodule_homSpace σ₂ f h₂ hs n c _ (h4 i))
  exact map_smul (prod (𝕜 := K) n (f c)) _ _

/-- **The space of the covariant families is a module** over an even vertex algebra `C` with a homomorphism `f : C → B`,
if the vectors `f(c)` commute with both families of currents and their modes preserve `N`. The modes act on every
component. -/
@[reducible] def homModule₂ : VertexModule K C (homSpace₂ X₁ X₂ N σ₁ σ₂) :=
  letI := algebraModule f
  letI := VertexModule.pi K C B (J₁ × J₂)
  VertexModule.ofSubmodule (isSubmodule_homSpace₂ σ₁ σ₂ f h₁ h₂ hs)

/-- The action of a mode on the components of a covariant family. -/
theorem homModule₂_act (n : ℤ) (c : C) (Φ : homSpace₂ X₁ X₂ N σ₁ σ₂) (j : J₁ × J₂) :
    ((homModule₂ σ₁ σ₂ f h₁ h₂ hs).act n c Φ).1 j = prod (𝕜 := K) n (f c) (Φ.1 j) := rfl

end Pair

/-! ### Tensor products -/

section Tensor

variable {K : Type*} [Field K] [Algebra ℚ K] {I₁ I₂ J₁ J₂ : Type*} [Fintype I₁] [DecidableEq I₁] [Fintype I₂]
  [DecidableEq I₂] {p₁ : I₁ → Parity} {p₂ : I₂ → Parity} {κ₁ : InvariantForm (gl K p₁)} {κ₂ : InvariantForm (gl K p₂)}
    {A₁ A₂ : Type*}
  [AddCommGroup A₁] [Module K A₁] [VertexSuperAlgebra K A₁] [AddCommGroup A₂] [Module K A₂] [VertexSuperAlgebra K A₂]

omit [Algebra ℚ K] [VertexSuperAlgebra K A₁] [VertexSuperAlgebra K A₂] in
/-- The partial evaluations of the elements of `N₁ ⊗ N₂` in the second factor belong to `N₁`. -/
theorem evalSnd_mem {N₁ : Submodule K A₁} {N₂ : Submodule K A₂} (η : A₂ →ₗ[K] K) {t : A₁ ⊗[K] A₂}
    (ht : t ∈ tmulSpan N₁ N₂) : evalSnd η t ∈ N₁ := by
  refine (Submodule.span_le (p := N₁.comap (evalSnd η))).mpr ?_ ht
  rintro _ ⟨v, hv, w, -, rfl⟩
  exact N₁.smul_mem _ hv

omit [Algebra ℚ K] [VertexSuperAlgebra K A₁] [VertexSuperAlgebra K A₂] in
/-- The partial evaluations of the elements of `N₁ ⊗ N₂` in the first factor belong to `N₂`. -/
theorem evalFst_mem {N₁ : Submodule K A₁} {N₂ : Submodule K A₂} (ξ : A₁ →ₗ[K] K) {t : A₁ ⊗[K] A₂}
    (ht : t ∈ tmulSpan N₁ N₂) : evalFst ξ t ∈ N₂ := by
  refine (Submodule.span_le (p := N₂.comap (evalFst ξ))).mpr ?_ ht
  rintro _ ⟨v, -, w, hw, rfl⟩
  exact N₂.smul_mem _ hw

variable {X₁ : AffineCurrents κ₁ A₁} {X₂ : AffineCurrents κ₂ A₂} {N₁ : Submodule K A₁} {N₂ : Submodule K A₂}
  {σ₁ : GlRep K p₁ J₁}
  {σ₂ : GlRep K p₂ J₂} (c : Parity)

variable (X₁ X₂ N₁ N₂ σ₁ σ₂) in
/-- The linear map `(Φ₁ ⊗ Φ₂)(i, j) = (-1)^{c|j|} Φ₁(i) ⊗ Φ₂(j)` from the tensor product of two spaces of homomorphisms
to the families of vectors of `A₁ ⊗ A₂`. -/
def homTensorMap : homSpace X₁ N₁ σ₁ ⊗[K] homSpace X₂ N₂ σ₂ →ₗ[K] (J₁ × J₂ → A₁ ⊗[K] A₂) :=
  LinearMap.pi fun j => Parity.koszulSign K c (σ₂.par j.2) •
    LinearMap.proj j ∘ₗ familyTmul ∘ₗ TensorProduct.mapIncl (homSpace X₁ N₁ σ₁) (homSpace X₂ N₂ σ₂)

/-- The vectors of the family of `Φ₁ ⊗ Φ₂`. -/
theorem homTensorMap_tmul (Φ₁ : homSpace X₁ N₁ σ₁) (Φ₂ : homSpace X₂ N₂ σ₂) (j : J₁ × J₂) :
    homTensorMap X₁ X₂ N₁ N₂ σ₁ σ₂ c (Φ₁ ⊗ₜ Φ₂) j =
      Parity.koszulSign K c (σ₂.par j.2) • Φ₁.1 j.1 ⊗ₜ[K] Φ₂.1 j.2 := rfl

/-- The map from the tensor product of two spaces of homomorphisms to the families is injective. -/
theorem homTensorMap_injective [Finite J₁] [Finite J₂] : Function.Injective (homTensorMap X₁ X₂ N₁ N₂ σ₁ σ₂ c) := by
  intro u u' h
  refine familyTmul_mapIncl_injective _ _ (funext fun j => ?_)
  have h1 := congrArg (Parity.koszulSign K c (σ₂.par j.2) • ·) (congrFun h j)
  change Parity.koszulSign K c (σ₂.par j.2) • Parity.koszulSign K c (σ₂.par j.2) •
      familyTmul (TensorProduct.mapIncl _ _ u) j = Parity.koszulSign K c (σ₂.par j.2) •
        Parity.koszulSign K c (σ₂.par j.2) • familyTmul (TensorProduct.mapIncl _ _ u') j at h1
  rwa [smul_smul, smul_smul, Parity.koszulSign_mul_self, one_smul, one_smul] at h1

variable {c} (hc : ∀ Φ ∈ homSpace X₁ N₁ σ₁, ∀ i, proj (𝕜 := K) (σ₁.par i + c) (Φ i) = Φ i)
include hc

/-- The families of the elements of the tensor product are covariant under both families of currents. -/
theorem homTensorMap_mem (u : homSpace X₁ N₁ σ₁ ⊗[K] homSpace X₂ N₂ σ₂) : homTensorMap X₁ X₂ N₁ N₂ σ₁ σ₂ c u ∈
    homSpace₂ (X₁.map (tensorInlHom (𝕜 := K) (W := A₂))) (X₂.map (tensorInrHom (𝕜 := K) (V := A₁))) (tmulSpan N₁ N₂)
      σ₁ σ₂ := by
  induction u using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add]; exact add_mem hx hy
  | tmul Φ₁ Φ₂ =>
    refine mem_homSpace₂.mpr ⟨fun j => ?_, fun i => ?_⟩
    · -- the map `v ↦ ± v ⊗ Φ₂(j)` commutes with the currents of the first factor
      refine comp_mem_homSpace Φ₁.2 (Parity.koszulSign K c (σ₂.par j) • (TensorProduct.mk K A₁ A₂).flip (Φ₂.1 j))
        (fun x n v => ?_) fun v hv => Submodule.smul_mem _ _ (tmul_mem_tmulSpan hv (Φ₂.2.1 j))
      change prod (𝕜 := K) (n : ℤ) (X₁.X x ⊗ₜ[K] vac (𝕜 := K)) (Parity.koszulSign K c (σ₂.par j) • v ⊗ₜ[K] Φ₂.1 j) =
        Parity.koszulSign K c (σ₂.par j) • prod (𝕜 := K) (n : ℤ) (X₁.X x) v ⊗ₜ[K] Φ₂.1 j
      rw [map_smul, tensor_prod_vac_right_tmul]
    · -- the map `w ↦ Φ₁(i) ⊗ w` commutes with the currents of the second factor up to a sign
      have h := sign_mem_homSpace (X' := X₂.map (tensorInrHom (𝕜 := K) (V := A₁))) (N' := tmulSpan N₁ N₂) Φ₂.2
        (σ₁.par i + c) (TensorProduct.mk K A₁ A₂ (Φ₁.1 i)) (fun x n w =>
          (tensor_prod_vac_left_homog_tmul (n : ℤ) (X₂.par x) (hc _ Φ₁.2 i) w).trans (by
            rw [Parity.koszulSign_comm]; rfl)) fun w hw => tmul_mem_tmulSpan (Φ₁.2.1 i) hw
      refine (congrArg (· ∈ homSpace _ _ σ₂) (funext fun j => ?_)).mp h
      rw [homTensorMap_tmul, smul_smul, ← Parity.koszulSign_add_left]
      rfl

/-- **Every covariant family is a sum of tensor products of homomorphisms.** -/
theorem exists_homTensorMap_eq [Finite J₁] [Finite J₂] {Φ : J₁ × J₂ → A₁ ⊗[K] A₂}
    (hΦ : Φ ∈ homSpace₂ (X₁.map (tensorInlHom (𝕜 := K) (W := A₂))) (X₂.map (tensorInrHom (𝕜 := K) (V := A₁)))
      (tmulSpan N₁ N₂) σ₁ σ₂) : ∃ u, homTensorMap X₁ X₂ N₁ N₂ σ₁ σ₂ c u = Φ := by
  obtain ⟨h1, h2⟩ := mem_homSpace₂.mp hΦ
  -- the partial evaluations in the second factor are homomorphisms from `σ₁`
  have h3 : ∀ j η, (fun i => evalSnd η (Φ (i, j))) ∈ homSpace X₁ N₁ σ₁ := fun j η =>
    comp_mem_homSpace (h1 j) (evalSnd η) (fun x n v => (evalSnd_prod_inl η _ _ _).symm) fun v hv => evalSnd_mem η hv
  -- so the vectors `Φ(i, j)` have the parity `|i| + c` in the first factor
  have h4 : ∀ i j, (proj (𝕜 := K) (σ₁.par i + c)).rTensor A₂ (Φ (i, j)) = Φ (i, j) := fun i j => ext_evalSnd fun η => by
    have h : ∀ t : A₁ ⊗[K] A₂, evalSnd η ((proj (𝕜 := K) (σ₁.par i + c)).rTensor A₂ t) =
        proj (𝕜 := K) (σ₁.par i + c) (evalSnd η t) := fun t => by
      induction t using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul v w => rw [LinearMap.rTensor_tmul, evalSnd_tmul, evalSnd_tmul, map_smul]
    rw [h]
    exact hc _ (h3 j η) i
  -- the partial evaluations in the first factor are homomorphisms from `σ₂`, up to signs
  have h5 : ∀ i ξ, (fun j => Parity.koszulSign K c (σ₂.par j) • evalFst ξ (Φ (i, j))) ∈ homSpace X₂ N₂ σ₂ :=
    fun i ξ => by
      have h := sign_mem_homSpace (X' := X₂) (N' := N₂) (h2 i) (σ₁.par i + c)
        (evalFst (ξ ∘ₗ proj (𝕜 := K) (σ₁.par i + c))) (fun x n t => ?_) fun v hv => evalFst_mem _ hv
      · refine (congrArg (· ∈ homSpace X₂ N₂ σ₂) (funext fun j => ?_)).mp h
        have h6 : evalFst (ξ ∘ₗ proj (𝕜 := K) (σ₁.par i + c)) (Φ (i, j)) = evalFst ξ (Φ (i, j)) := by
          conv_rhs => rw [← h4]
          rw [evalFst, evalFst, LinearMap.rTensor_comp]
          rfl
        rw [map_smul, h6, smul_smul, Parity.koszulSign_add_left, mul_right_comm, Parity.koszulSign_mul_self, one_mul]
      · refine Eq.trans ?_ (congrArg _ (evalFst_prod_inr ξ (σ₁.par i + c) (X₂.par x) n t)).symm
        rw [smul_smul]
        exact (one_smul K _).symm.trans (congrArg (· • _) (Parity.koszulSign_mul_self K _ _).symm)
  obtain ⟨u, hu⟩ := exists_familyTmul_eq (S := homSpace X₁ N₁ σ₁) (T := homSpace X₂ N₂ σ₂)
    (Φ := fun j => Parity.koszulSign K c (σ₂.par j.2) • Φ j) (fun j η => by
      simp only [map_smul]
      exact Submodule.smul_mem _ _ (h3 j η)) fun i ξ => by
      simp only [map_smul]
      exact h5 i ξ
  refine ⟨u, funext fun j => ?_⟩
  change Parity.koszulSign K c (σ₂.par j.2) • familyTmul (TensorProduct.mapIncl _ _ u) j = Φ j
  rw [hu, smul_smul, Parity.koszulSign_mul_self, one_smul]

/-- **The covariant families in `N₁ ⊗ N₂` are the tensor product of the spaces of homomorphisms.** Let all vectors
`Φ₁(i)`, `Φ₁ ∈ homSpace X₁ N₁ σ₁`, have the parity `|i| + c`. Then `(Φ₁ ⊗ Φ₂)(i, j) = (-1)^{c|j|} Φ₁(i) ⊗ Φ₂(j)` defines
an isomorphism from `homSpace X₁ N₁ σ₁ ⊗ homSpace X₂ N₂ σ₂` to the space of the families in `N₁ ⊗ N₂` that are covariant
under the currents `X₁ ⊗ 1` and `1 ⊗ X₂`. -/
def homTensorEquiv [Finite J₁] [Finite J₂] : homSpace X₁ N₁ σ₁ ⊗[K] homSpace X₂ N₂ σ₂ ≃ₗ[K]
    homSpace₂ (X₁.map (tensorInlHom (𝕜 := K) (W := A₂))) (X₂.map (tensorInrHom (𝕜 := K) (V := A₁))) (tmulSpan N₁ N₂)
      σ₁ σ₂ :=
  LinearEquiv.ofBijective ((homTensorMap X₁ X₂ N₁ N₂ σ₁ σ₂ c).codRestrict _ (homTensorMap_mem hc))
    ⟨fun _ _ h => homTensorMap_injective c (congrArg Subtype.val h), fun Φ =>
      (exists_homTensorMap_eq hc Φ.2).imp fun _ h => Subtype.ext h⟩

/-- The formula `(Φ₁ ⊗ Φ₂)(i, j) = (-1)^{c|j|} Φ₁(i) ⊗ Φ₂(j)`. -/
theorem homTensorEquiv_tmul [Finite J₁] [Finite J₂] (Φ₁ : homSpace X₁ N₁ σ₁) (Φ₂ : homSpace X₂ N₂ σ₂) (j : J₁ × J₂) :
    (homTensorEquiv hc (Φ₁ ⊗ₜ Φ₂)).1 j = Parity.koszulSign K c (σ₂.par j.2) • Φ₁.1 j.1 ⊗ₜ[K] Φ₂.1 j.2 := rfl

end Tensor

/-! ### The module structures -/

section Modules

variable {K : Type*} [Field K] [Algebra ℚ K] {I₁ I₂ J₁ J₂ : Type*} [Fintype I₁] [DecidableEq I₁] [Fintype I₂]
  [DecidableEq I₂] {p₁ : I₁ → Parity} {p₂ : I₂ → Parity} {κ₁ : InvariantForm (gl K p₁)} {κ₂ : InvariantForm (gl K p₂)}
    {A₁ A₂ : Type*}
  [AddCommGroup A₁] [Module K A₁] [VertexSuperAlgebra K A₁] [AddCommGroup A₂] [Module K A₂] [VertexSuperAlgebra K A₂]
  {X₁ : AffineCurrents κ₁ A₁} {X₂ : AffineCurrents κ₂ A₂} {N₁ : Submodule K A₁} {N₂ : Submodule K A₂}
    {σ₁ : GlRep K p₁ J₁}
  {σ₂ : GlRep K p₂ J₂} {C₁ C₂ : Type*} [AddCommGroup C₁] [Module K C₁] [VertexAlgebra K C₁] [AddCommGroup C₂]
  [Module K C₂] [VertexAlgebra K C₂] (f₁ : VertexAlgHom K C₁ A₁) (f₂ : VertexAlgHom K C₂ A₂)
  (h₁ : ∀ (c : C₁) (x : I₁ × I₁) (n : ℕ), prod (𝕜 := K) (n : ℤ) (X₁.X x) (f₁ c) = 0)
  (h₂ : ∀ (c : C₂) (x : I₂ × I₂) (n : ℕ), prod (𝕜 := K) (n : ℤ) (X₂.X x) (f₂ c) = 0) (hs₁ : ∀ c, f₁ c ∈ stab N₁)
  (hs₂ : ∀ c, f₂ c ∈ stab N₂)

include h₁ in
/-- The vectors `(f₁ ⊗ f₂)(c)` commute with the currents of the first factor. -/
theorem superTensorHom_commute_inl (c : C₁ ⊗[K] C₂) (x : I₁ × I₁) (n : ℕ) :
    prod (𝕜 := K) (n : ℤ) ((X₁.map (tensorInlHom (𝕜 := K) (W := A₂))).X x) (superTensorHom f₁ f₂ c) = 0 := by
  induction c using TensorProduct.inductionOn with
  | add c d hc hd => rw [map_add, map_add, hc, hd, add_zero]
  | tmul a b =>
    change prod (𝕜 := K) (n : ℤ) (X₁.X x ⊗ₜ[K] vac (𝕜 := K)) (f₁ a ⊗ₜ[K] f₂ b) = 0
    rw [tensor_prod_vac_right_tmul, h₁, TensorProduct.zero_tmul]

include h₂ in
/-- The vectors `(f₁ ⊗ f₂)(c)` commute with the currents of the second factor. -/
theorem superTensorHom_commute_inr (c : C₁ ⊗[K] C₂) (x : I₂ × I₂) (n : ℕ) :
    prod (𝕜 := K) (n : ℤ) ((X₂.map (tensorInrHom (𝕜 := K) (V := A₁))).X x) (superTensorHom f₁ f₂ c) = 0 := by
  induction c using TensorProduct.inductionOn with
  | add c d hc hd => rw [map_add, map_add, hc, hd, add_zero]
  | tmul a b =>
    change prod (𝕜 := K) (n : ℤ) (vac (𝕜 := K) ⊗ₜ[K] X₂.X x) (f₁ a ⊗ₜ[K] f₂ b) = 0
    rw [tensor_prod_vac_left_homog_tmul _ (X₂.par x) (proj_even_hom f₁ a), h₂, TensorProduct.tmul_zero, smul_zero]

include hs₁ hs₂ in
/-- The modes of the vectors `(f₁ ⊗ f₂)(c)` preserve `N₁ ⊗ N₂`. -/
theorem superTensorHom_mem_stab (c : C₁ ⊗[K] C₂) : superTensorHom f₁ f₂ c ∈ stab (tmulSpan N₁ N₂) := by
  induction c using TensorProduct.inductionOn with
  | add c d hc hd => rw [map_add]; exact add_mem hc hd
  | tmul a b =>
    have hb : tensorInrHom (𝕜 := K) (V := A₁) (f₂ b) ∈ stab (tmulSpan N₁ N₂) := fun n t ht => by
      refine (Submodule.span_le (p := (tmulSpan N₁ N₂).comap
        (prod (𝕜 := K) n (tensorInrHom (𝕜 := K) (V := A₁) (f₂ b))))).mpr ?_ ht
      rintro _ ⟨v, hv, w, hw, rfl⟩
      change prod (𝕜 := K) n (vac (𝕜 := K) ⊗ₜ[K] f₂ b) (v ⊗ₜ[K] w) ∈ tmulSpan N₁ N₂
      rw [tensor_prod_vac_left_even_tmul n (proj_even_hom f₂ b)]
      exact tmul_mem_tmulSpan hv (hs₂ b n w hw)
    have h := VertexAlgebraTools.prod_mem_stab (𝕜 := K) (p := .even) (q := .even)
      (by rw [← VertexAlgHom.map_proj, proj_even_hom]) (by rw [← VertexAlgHom.map_proj, proj_even_hom])
      (VertexAlgebraTools.inl_mem_stab (W := A₂) (M := N₂) (hs₁ a)) hb (-1)
    rwa [tensorInlHom_apply, tensorInrHom_apply, tensor_prod_vac_right_tmul, prod_vac_neg_one] at h

variable [Finite J₁] [Finite J₂] {c : Parity}
  (hc : ∀ Φ ∈ homSpace X₁ N₁ σ₁, ∀ i, proj (𝕜 := K) (σ₁.par i + c) (Φ i) = Φ i)

/-- **The isomorphism is compatible with the module structures.** Let `C₁` and `C₂` be even vertex algebras that act on
`homSpace X₁ N₁ σ₁` and on `homSpace X₂ N₂ σ₂` through the homomorphisms `f₁ : C₁ → A₁` and `f₂ : C₂ → A₂`. Then
`homTensorEquiv` is a homomorphism from the tensor product of the two modules, which is a module over `C₁ ⊗ C₂`, to the
module of the covariant families, on which the modes of `f₁(a) ⊗ f₂(b)` act. -/
theorem isHom_homTensorEquiv :
    letI := homModule σ₁ f₁ h₁ hs₁
    letI := homModule σ₂ f₂ h₂ hs₂
    letI : VertexModule K (C₁ ⊗[K] C₂) (homSpace X₁ N₁ σ₁ ⊗[K] homSpace X₂ N₂ σ₂) := VertexModule.tensor
    letI := homModule₂ σ₁ σ₂ (superTensorHom f₁ f₂) (superTensorHom_commute_inl f₁ f₂ h₁)
      (superTensorHom_commute_inr f₁ f₂ h₂) (superTensorHom_mem_stab f₁ f₂ hs₁ hs₂)
    VertexModule.IsHom K (C₁ ⊗[K] C₂) (M := homSpace X₁ N₁ σ₁ ⊗[K] homSpace X₂ N₂ σ₂)
      (homTensorEquiv hc).toLinearMap := by
  let := homModule σ₁ f₁ h₁ hs₁
  let := homModule σ₂ f₂ h₂ hs₂
  let : VertexModule K (C₁ ⊗[K] C₂) (homSpace X₁ N₁ σ₁ ⊗[K] homSpace X₂ N₂ σ₂) := VertexModule.tensor
  let := homModule₂ σ₁ σ₂ (superTensorHom f₁ f₂) (superTensorHom_commute_inl f₁ f₂ h₁)
      (superTensorHom_commute_inr f₁ f₂ h₂) (superTensorHom_mem_stab f₁ f₂ hs₁ hs₂)
  refine VertexModule.isHom_of_tmul_vac (fun n a u => ?_) fun n b u => ?_
  · induction u using TensorProduct.inductionOn with
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul Φ₁ Φ₂ =>
      rw [VertexModule.tensor_act_left]
      refine Subtype.ext (funext fun j => ?_)
      change Parity.koszulSign K c (σ₂.par j.2) • prod (𝕜 := K) n (f₁ a) (Φ₁.1 j.1) ⊗ₜ[K] Φ₂.1 j.2 =
        prod (𝕜 := K) n (f₁ a ⊗ₜ[K] f₂ (vac (𝕜 := K)))
          (Parity.koszulSign K c (σ₂.par j.2) • Φ₁.1 j.1 ⊗ₜ[K] Φ₂.1 j.2)
      rw [f₂.map_vac, map_smul, tensor_prod_vac_right_tmul]
  · induction u using TensorProduct.inductionOn with
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul Φ₁ Φ₂ =>
      rw [VertexModule.tensor_act_right]
      refine Subtype.ext (funext fun j => ?_)
      change Parity.koszulSign K c (σ₂.par j.2) • Φ₁.1 j.1 ⊗ₜ[K] prod (𝕜 := K) n (f₂ b) (Φ₂.1 j.2) =
        prod (𝕜 := K) n (f₁ (vac (𝕜 := K)) ⊗ₜ[K] f₂ b)
          (Parity.koszulSign K c (σ₂.par j.2) • Φ₁.1 j.1 ⊗ₜ[K] Φ₂.1 j.2)
      rw [f₁.map_vac, map_smul, tensor_prod_vac_left_even_tmul _ (proj_even_hom f₂ b)]

/-- **Homomorphisms to the tensor product.** Let `C` be an even vertex algebra with a homomorphism `δ : C → C₁ ⊗ C₂`,
for example a coproduct, and let `U` be a module over `C`. Let `R` be a linear map from `U` to the covariant families in
`N₁ ⊗ N₂` such that `R(c₍ₙ₎u)(i, j) = (f₁ ⊗ f₂)(δ(c))₍ₙ₎R(u)(i, j)`. Then the composition of `R` with the inverse of
`homTensorEquiv` is a homomorphism from `U` to the tensor product of the modules `homSpace X₁ N₁ σ₁` and
`homSpace X₂ N₂ σ₂`, on which `C` acts through `δ`. -/
theorem isHom_homTensorEquiv_symm_comp {C U : Type*} [AddCommGroup C] [Module K C] [VertexAlgebra K C] [AddCommGroup U]
    [Module K U] [VertexModule K C U] (δ : VertexAlgHom K C (C₁ ⊗[K] C₂))
    (R : U →ₗ[K] homSpace₂ (X₁.map (tensorInlHom (𝕜 := K) (W := A₂))) (X₂.map (tensorInrHom (𝕜 := K) (V := A₁)))
      (tmulSpan N₁ N₂) σ₁ σ₂)
    (hR : ∀ (n : ℤ) (a : C) (u : U) (j : J₁ × J₂), (R (VertexModule.act (R := K) n a u)).1 j =
      prod (𝕜 := K) n (superTensorHom f₁ f₂ (δ a)) ((R u).1 j)) :
    letI := homModule σ₁ f₁ h₁ hs₁
    letI := homModule σ₂ f₂ h₂ hs₂
    letI : VertexModule K (C₁ ⊗[K] C₂) (homSpace X₁ N₁ σ₁ ⊗[K] homSpace X₂ N₂ σ₂) := VertexModule.tensor
    letI : VertexModule K C (homSpace X₁ N₁ σ₁ ⊗[K] homSpace X₂ N₂ σ₂) := VertexModule.comap δ
    VertexModule.IsHom K C (M' := homSpace X₁ N₁ σ₁ ⊗[K] homSpace X₂ N₂ σ₂)
      ((homTensorEquiv hc).symm.toLinearMap ∘ₗ R) := by
  let := homModule σ₁ f₁ h₁ hs₁
  let := homModule σ₂ f₂ h₂ hs₂
  let : VertexModule K (C₁ ⊗[K] C₂) (homSpace X₁ N₁ σ₁ ⊗[K] homSpace X₂ N₂ σ₂) := VertexModule.tensor
  let := homModule₂ σ₁ σ₂ (superTensorHom f₁ f₂) (superTensorHom_commute_inl f₁ f₂ h₁)
      (superTensorHom_commute_inr f₁ f₂ h₂) (superTensorHom_mem_stab f₁ f₂ hs₁ hs₂)
  exact VertexModule.isHom_symm_comp (isHom_homTensorEquiv f₁ f₂ h₁ h₂ hs₁ hs₂ hc) δ R fun n a u =>
    Subtype.ext (funext fun j => hR n a u j)

end Modules

end VertexAlgebraTools
