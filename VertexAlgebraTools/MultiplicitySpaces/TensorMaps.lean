module

public import VertexAlgebraTools.Constructions.TensorSubspaces
public import VertexAlgebraTools.Representations.TensorProducts

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Flat.Basic
import VertexAlgebraTools.Algebra.TensorFamilies

/-!
# The tensor product of two representations in a tensor product of vertex superalgebras

Let `V` and `W` be vertex superalgebras, and let `f : ρ₁ → V` and `g : ρ₂ → W` be linear maps from the spaces of two
representations with bases. For example, `f` and `g` are the maps `letterMap` for two lists of operator products with
letters. Then their values are the combinations of the letters.

* `tmulMap f g`: the linear map `u ⊗ v ↦ f(u) ⊗ g(v)` from `ρ₁ ⊗ ρ₂` to `V ⊗ W`. It is injective if `f` and `g` are
  (`tmulMap_injective`). Its image contains `N ⊗ M` if the images of `f` and `g` contain `N` and `M`
  (`exists_tmulMap_eq`).
* `prod_tmulMap_inl`: if a mode of `a ∈ V` acts on the values of `f` by an operator `A`, then the mode of `a ⊗ 1` acts
  on the values of `tmulMap f g` by `A ⊗ 1`.
* `prod_tmulMap_inr`: if a mode of a homogeneous vector `b ∈ W` acts on the values of `g` by an operator `A`, and if `f`
  preserves the parity, then the mode of `1 ⊗ b` maps the value for `u ⊗ v` to the value for `(-1)^{|b||u|} u ⊗ A v`.
  This is the action of the second algebra on the tensor product of two representations (`GlRep.outerOp`).
* `vacMap V h`: the linear map `u ↦ |0⟩ ⊗ h(u)`.
* `mem_of_tmul_mem`, `mem_of_tmul_mem_right`: let `v ⊗ w` belong to `N ⊗ M`. If `w ≠ 0`, then `v ∈ N`, and if `v ≠ 0`,
  then `w ∈ M`.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra
open scoped TensorProduct

/-! ### Tensor products of vectors -/

section Tensor

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- If `v ⊗ w` belongs to `N ⊗ M` and `w ≠ 0`, then `v` belongs to `N`. -/
theorem mem_of_tmul_mem {N : Submodule K V} {M : Submodule K W} {v : V} {w : W} (hw : w ≠ 0)
    (h : v ⊗ₜ[K] w ∈ tmulSpan N M) : v ∈ N := by
  obtain ⟨η, hη⟩ := Module.Projective.exists_dual_ne_zero K hw
  have h1 : tmulSpan N M ≤ N.comap (evalSnd η) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨v, hv, w, -, rfl⟩
    exact N.smul_mem (η w) hv
  exact (N.smul_mem_iff hη).mp (h1 h)

/-- If `v ⊗ w` belongs to `N ⊗ M` and `v ≠ 0`, then `w` belongs to `M`. -/
theorem mem_of_tmul_mem_right {N : Submodule K V} {M : Submodule K W} {v : V} {w : W} (hv : v ≠ 0)
    (h : v ⊗ₜ[K] w ∈ tmulSpan N M) : w ∈ M := by
  obtain ⟨ξ, hξ⟩ := Module.Projective.exists_dual_ne_zero K hv
  have h1 : tmulSpan N M ≤ M.comap (evalFst ξ) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨v, -, w, hw, rfl⟩
    exact M.smul_mem (ξ v) hw
  exact (M.smul_mem_iff hξ).mp (h1 h)

end Tensor

/-! ### Tensor products of two representations -/

section Tmul

variable {K V W J₁ J₂ : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  (f : (J₁ →₀ K) →ₗ[K] V) (g : (J₂ →₀ K) →ₗ[K] W)

/-- The linear map `m_i ⊗ m_j ↦ f(m_i) ⊗ g(m_j)` for two linear maps `f`, `g` from spaces with bases. -/
def tmulMap : (J₁ × J₂ →₀ K) →ₗ[K] V ⊗[K] W :=
  TensorProduct.map f g ∘ₗ (finsuppTensorFinsupp' K J₁ J₂).symm.toLinearMap

/-- The value of `tmulMap f g` on `u ⊗ v` is `f(u) ⊗ g(v)`. -/
theorem tmulMap_coordTensor (u : J₁ →₀ K) (v : J₂ →₀ K) : tmulMap f g (coordTensor u v) = f u ⊗ₜ g v := by
  change TensorProduct.map f g ((finsuppTensorFinsupp' K J₁ J₂).symm (finsuppTensorFinsupp' K J₁ J₂ (u ⊗ₜ v))) = _
  rw [LinearEquiv.symm_apply_apply, TensorProduct.map_tmul]

variable {f g}

/-- If `f` and `g` are injective, then `tmulMap f g` is injective. -/
theorem tmulMap_injective (hf : Function.Injective f) (hg : Function.Injective g) : Function.Injective (tmulMap f g) :=
  (TensorProduct.map_injective_of_flat_flat _ _ hf hg).comp (finsuppTensorFinsupp' K J₁ J₂).symm.injective

/-- If the image of `f` contains `N` and the image of `g` contains `M`, then the image of `tmulMap f g` contains
`N ⊗ M`. -/
theorem exists_tmulMap_eq {N : Submodule K V} {M : Submodule K W} (hN : ∀ v ∈ N, ∃ u, f u = v)
    (hM : ∀ w ∈ M, ∃ u, g u = w) {t : V ⊗[K] W} (ht : t ∈ tmulSpan N M) : ∃ u, tmulMap f g u = t := by
  refine (Submodule.span_le (p := LinearMap.range (tmulMap f g))).mpr ?_ ht
  rintro _ ⟨v, hv, w, hw, rfl⟩
  obtain ⟨u, rfl⟩ := hN v hv
  obtain ⟨u', rfl⟩ := hM w hw
  exact ⟨coordTensor u u', tmulMap_coordTensor f g u u'⟩

variable [Algebra ℚ K] [VertexSuperAlgebra K V] [VertexSuperAlgebra K W]

/-- The action of a mode of the first factor. If `a₍ₙ₎` acts on the values of `f` by an operator `A`, that is,
`a₍ₙ₎f(u) = f(A u)`, then `(a ⊗ |0⟩)₍ₙ₎` acts on the values of `tmulMap f g` by `A ⊗ 1`. -/
theorem prod_tmulMap_inl {a : V} {n : ℤ} {A : Module.End K (J₁ →₀ K)} (h : ∀ u, prod (𝕜 := K) n a (f u) = f (A u))
    (u : J₁ × J₂ →₀ K) :
    prod (𝕜 := K) n (a ⊗ₜ vac (𝕜 := K)) (tmulMap f g u) = tmulMap f g (mapPair A LinearMap.id u) := by
  refine LinearMap.congr_fun (linearMap_ext_coordTensor fun u v => ?_ : prod (𝕜 := K) n (a ⊗ₜ vac (𝕜 := K)) ∘ₗ tmulMap f
    g =
    tmulMap f g ∘ₗ mapPair A LinearMap.id) u
  rw [LinearMap.comp_apply, LinearMap.comp_apply, tmulMap_coordTensor, VertexAlgebraTools.tensor_prod_vac_right_tmul, h,
    mapPair_coordTensor, tmulMap_coordTensor, LinearMap.id_apply]

/-- The action of a mode of a homogeneous vector `b` of the second factor, if the vectors `f(m_j)` have the parity of
`m_j`. If `b₍ₙ₎` acts on the values of `g` by an operator `A`, then `(|0⟩ ⊗ b)₍ₙ₎` maps the value of `tmulMap f g` on
`m_j ⊗ v` to its value on `(-1)^{|b||m_j|} m_j ⊗ A v`. -/
theorem prod_tmulMap_inr {I₁ : Type*} [DecidableEq I₁] {p₁ : I₁ → Parity} {ρ₁ : GlRep K p₁ J₁}
    (hf : ∀ j, proj (𝕜 := K) (ρ₁.par j) (f (Finsupp.single j 1)) = f (Finsupp.single j 1)) {b : W} {r : Parity}
    (hb : proj (𝕜 := K) r b = b) {n : ℤ} {A : Module.End K (J₂ →₀ K)} (h : ∀ u, prod (𝕜 := K) n b (g u) = g (A u))
    (u : J₁ × J₂ →₀ K) :
    prod (𝕜 := K) n (vac (𝕜 := K) ⊗ₜ b) (tmulMap f g u) = tmulMap f g (mapPair (ρ₁.signOp r) A u) := by
  refine LinearMap.congr_fun (Finsupp.lhom_ext' fun j => LinearMap.ext_ring ?_ :
    prod (𝕜 := K) n (vac (𝕜 := K) ⊗ₜ b) ∘ₗ tmulMap f g = tmulMap f g ∘ₗ mapPair (ρ₁.signOp r) A) u
  have h1 : Finsupp.single j (1 : K) = coordTensor (Finsupp.single j.1 1) (Finsupp.single j.2 1) := by
    rw [coordTensor_single, mul_one]
  change prod (𝕜 := K) n (vac (𝕜 := K) ⊗ₜ b) (tmulMap f g (Finsupp.single j 1)) =
    tmulMap f g (mapPair (ρ₁.signOp r) A (Finsupp.single j 1))
  have h2 : ρ₁.signOp r (Finsupp.single j.1 1) = Parity.koszulSign K r (ρ₁.par j.1) • Finsupp.single j.1 1 := by
    rw [GlRep.signOp_single, Finsupp.smul_single, smul_eq_mul]
  rw [h1, tmulMap_coordTensor, VertexAlgebraTools.tensor_prod_vac_left_homog_tmul _ hb (hf j.1), h, mapPair_coordTensor,
    tmulMap_coordTensor, h2, map_smul, TensorProduct.smul_tmul']

variable (V) in
/-- The linear map `u ↦ |0⟩ ⊗ h(u)` for a linear map `h` from a space with a basis. -/
def vacMap (h : (J₁ →₀ K) →ₗ[K] W) : (J₁ →₀ K) →ₗ[K] V ⊗[K] W := TensorProduct.mk K V W (vac (𝕜 := K)) ∘ₗ h

omit [VertexSuperAlgebra K W] in
/-- The value of `vacMap V h` on `u` is `|0⟩ ⊗ h(u)`. -/
theorem vacMap_apply (h : (J₁ →₀ K) →ₗ[K] W) (u : J₁ →₀ K) : vacMap V h u = vac (𝕜 := K) ⊗ₜ h u := rfl

omit [VertexSuperAlgebra K W] in
/-- If the vacuum of `V` is not zero and `h` is injective, then `vacMap V h` is injective. -/
theorem vacMap_injective (h0 : vac (𝕜 := K) (V := V) ≠ 0) {h : (J₁ →₀ K) →ₗ[K] W} (hh : Function.Injective h) :
    Function.Injective (vacMap V h) := fun u v e =>
  hh (tmul_left_injective h0 (congrArg (TensorProduct.comm K V W) e : h u ⊗ₜ[K] vac (𝕜 := K) = h v ⊗ₜ[K] vac (𝕜 := K)))

end Tmul

end VertexAlgebraTools
