module

public import Mathlib.LinearAlgebra.TensorProduct.Associator

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.Flat.Basic

/-!
# Families of tensors

Linear algebra for families of vectors in a tensor product `V ⊗ W`. The base ring `K` is a field, except in the
definitions and the first properties of partial evaluations, where it is a commutative ring.

* `evalSnd η`, `evalFst ξ`: the partial evaluations `v ⊗ w ↦ η(w) v` and `v ⊗ w ↦ ξ(v) w` of tensors by linear forms.
  `evalSnd_map`, `evalFst_map` and the lemmas after them are the rules for the image of a tensor under `f ⊗ g`. A tensor
  is determined by its partial evaluations in one of the factors (`ext_evalSnd`, `ext_evalFst`). So the maps `f_k ⊗ 1`
  are jointly injective if the linear maps `f_k` are jointly injective (`eq_zero_of_map_id`).
* `exists_mapIncl_eq`: let `S ⊆ V` and `T ⊆ W` be subspaces. A tensor belongs to `S ⊗ T` if all its partial
  evaluations belong to `S` and to `T`.
* `familyTmul`: the tensor product of two families, `(v ⊗ w)(i, j) = v(i) ⊗ w(j)`, as a linear map from
  `(J₁ → V) ⊗ (J₂ → W)` to the families `J₁ × J₂ → V ⊗ W`. For finite `J₁` and `J₂` it is bijective
  (`familyTmul_bijective`).
* `exists_familyTmul_eq`: let `J₁` and `J₂` be finite, let `S` and `T` be spaces of families in `V` and in `W`, and let
  `Φ(i, j)` be a family in `V ⊗ W`. If all partial evaluations of `Φ` belong to `S`, as families in `i`, and to `T`, as
  families in `j`, then `Φ` is a sum of tensor products of families of `S` and of `T`. This representation is unique
  (`familyTmul_mapIncl_injective`).

For example, `S` and `T` can be spaces of homomorphisms from representations to modules of currents, see
`VertexAlgebraTools.MultiplicitySpaces.HomTensor`.

*Proof of the second statement.* With a basis of `W` write the tensor as `∑ sᵢ ⊗ wᵢ`. The vectors `sᵢ` are partial
evaluations, so they belong to `S`. With a basis of `S` write the tensor as `∑ sᵢ ⊗ tᵢ`, now with basis vectors `sᵢ`.
The coordinate forms of the basis extend to linear forms on `V`, so the vectors `tᵢ` are partial evaluations, and they
belong to `T`.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open scoped TensorProduct

/-! ### Partial evaluations -/

section Evaluation

variable {K V W V' W' : Type*} [CommRing K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup V'] [Module K V'] [AddCommGroup W'] [Module K W']

/-- The partial evaluation `v ⊗ w ↦ η(w) v` of a tensor by a linear form `η` on the second factor. -/
def evalSnd (η : W →ₗ[K] K) : V ⊗[K] W →ₗ[K] V := (TensorProduct.rid K V).toLinearMap ∘ₗ η.lTensor V

/-- The partial evaluation `v ⊗ w ↦ ξ(v) w` of a tensor by a linear form `ξ` on the first factor. -/
def evalFst (ξ : V →ₗ[K] K) : V ⊗[K] W →ₗ[K] W := (TensorProduct.lid K W).toLinearMap ∘ₗ ξ.rTensor W

/-- The value of the partial evaluation on `v ⊗ w`. -/
@[simp] theorem evalSnd_tmul (η : W →ₗ[K] K) (v : V) (w : W) : evalSnd η (v ⊗ₜ[K] w) = η w • v := rfl

/-- The value of the partial evaluation on `v ⊗ w`. -/
@[simp] theorem evalFst_tmul (ξ : V →ₗ[K] K) (v : V) (w : W) : evalFst ξ (v ⊗ₜ[K] w) = ξ v • w := rfl

/-- The partial evaluation in the second factor of the image of a tensor under `f ⊗ g`. -/
theorem evalSnd_map (η : W' →ₗ[K] K) (f : V →ₗ[K] V') (g : W →ₗ[K] W') (t : V ⊗[K] W) :
    evalSnd η (TensorProduct.map f g t) = f (evalSnd (η ∘ₗ g) t) := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul v w => rw [TensorProduct.map_tmul, evalSnd_tmul, evalSnd_tmul, map_smul, LinearMap.comp_apply]

/-- The partial evaluation in the first factor of the image of a tensor under `f ⊗ g`. -/
theorem evalFst_map (ξ : V' →ₗ[K] K) (f : V →ₗ[K] V') (g : W →ₗ[K] W') (t : V ⊗[K] W) :
    evalFst ξ (TensorProduct.map f g t) = g (evalFst (ξ ∘ₗ f) t) := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul v w => rw [TensorProduct.map_tmul, evalFst_tmul, evalFst_tmul, map_smul, LinearMap.comp_apply]

/-- Partial evaluations in the first factor commute with linear maps of the second factor. -/
theorem evalFst_lTensor (ξ : V →ₗ[K] K) (D : W →ₗ[K] W') (t : V ⊗[K] W) :
    evalFst ξ (D.lTensor V t) = D (evalFst ξ t) := evalFst_map ξ LinearMap.id D t

/-- The partial evaluation in the first factor after a linear map of the first factor. -/
theorem evalFst_rTensor (ξ : V' →ₗ[K] K) (A : V →ₗ[K] V') (t : V ⊗[K] W) :
    evalFst ξ (A.rTensor W t) = evalFst (ξ ∘ₗ A) t := evalFst_map ξ A LinearMap.id t

/-- The partial evaluation in the second factor commutes with linear maps of the first factor. -/
theorem evalSnd_rTensor (η : W →ₗ[K] K) (A : V →ₗ[K] V') (t : V ⊗[K] W) :
    evalSnd η (A.rTensor W t) = A (evalSnd η t) := evalSnd_map η A LinearMap.id t

end Evaluation

section Field

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- Two tensors are equal if all their partial evaluations by linear forms on the second factor are equal. -/
theorem ext_evalSnd {t t' : V ⊗[K] W} (h : ∀ η : W →ₗ[K] K, evalSnd η t = evalSnd η t') : t = t' := by
  classical
  let b := Module.Basis.ofVectorSpace K W
  refine (TensorProduct.equivFinsuppOfBasisRight b).injective (Finsupp.ext fun i => ?_)
  rw [TensorProduct.equivFinsuppOfBasisRight_apply, TensorProduct.equivFinsuppOfBasisRight_apply]
  exact h (b.coord i)

/-- Two tensors are equal if all their partial evaluations by linear forms on the first factor are equal. -/
theorem ext_evalFst {t t' : V ⊗[K] W} (h : ∀ ξ : V →ₗ[K] K, evalFst ξ t = evalFst ξ t') : t = t' := by
  classical
  let b := Module.Basis.ofVectorSpace K V
  refine (TensorProduct.equivFinsuppOfBasisLeft b).injective (Finsupp.ext fun i => ?_)
  rw [TensorProduct.equivFinsuppOfBasisLeft_apply, TensorProduct.equivFinsuppOfBasisLeft_apply]
  exact h (b.coord i)

/-- **Joint injectivity.** Let `f k` be linear maps from `V` to spaces `V₁ k` such that only the zero vector is mapped
to zero by all of them. Then only the zero vector of `V ⊗ W` is mapped to zero by all maps `f k ⊗ 1`. -/
theorem eq_zero_of_map_id {κ : Type*} {V₁ : κ → Type*} [∀ k, AddCommGroup (V₁ k)] [∀ k, Module K (V₁ k)]
    {f : ∀ k, V →ₗ[K] V₁ k} (hf : ∀ v, (∀ k, f k v = 0) → v = 0) {t : V ⊗[K] W}
    (h : ∀ k, TensorProduct.map (f k) LinearMap.id t = 0) : t = 0 :=
  ext_evalSnd fun η => (hf _ fun k => by
    have h1 := congrArg (evalSnd η) (h k)
    rwa [evalSnd_map, map_zero] at h1).trans (map_zero _).symm

/-- The map `v ↦ v ⊗ w` is injective for `w ≠ 0`. -/
theorem tmul_left_injective {w : W} (hw : w ≠ 0) : Function.Injective fun v : V => v ⊗ₜ[K] w := by
  obtain ⟨η, hη⟩ := Module.Projective.exists_dual_ne_zero K hw
  exact fun u v h => smul_right_injective V hη (congrArg (evalSnd η) h)

/-- **A tensor belongs to `S ⊗ T`** if its partial evaluations by the linear forms on the second factor belong to `S`
and those by the linear forms on the first factor belong to `T`. -/
theorem exists_mapIncl_eq {S : Submodule K V} {T : Submodule K W} {t : V ⊗[K] W}
    (h₁ : ∀ η : W →ₗ[K] K, evalSnd η t ∈ S) (h₂ : ∀ ξ : V →ₗ[K] K, evalFst ξ t ∈ T) :
    ∃ u : S ⊗[K] T, TensorProduct.mapIncl S T u = t := by
  classical
  -- a basis of `W` shows that the tensor belongs to `S ⊗ W`
  obtain ⟨u, rfl⟩ : ∃ u : S ⊗[K] W, S.subtype.rTensor W u = t := by
    let b := Module.Basis.ofVectorSpace K W
    obtain ⟨c, hc⟩ := TensorProduct.eq_repr_basis_right b t
    have hcS : ∀ i, c i ∈ S := fun i => by
      have h := h₁ (b.coord i)
      rwa [show evalSnd (b.coord i) t = c i from
        (TensorProduct.equivFinsuppOfBasisRight_apply b t i).symm.trans (by
          rw [← hc, ← TensorProduct.equivFinsuppOfBasisRight_symm_apply, LinearEquiv.apply_symm_apply])] at h
    refine ⟨∑ i ∈ c.support, (⟨c i, hcS i⟩ : S) ⊗ₜ[K] b i, ?_⟩
    rw [map_sum, ← hc]
    rfl
  -- a basis of `S` shows that it belongs to `S ⊗ T`
  let b := Module.Basis.ofVectorSpace K S
  obtain ⟨c, hc⟩ := TensorProduct.eq_repr_basis_left b u
  have hcT : ∀ i, c i ∈ T := fun i => by
    obtain ⟨ξ, hξ⟩ := LinearMap.exists_extend (b.coord i)
    have h := h₂ ξ
    rw [evalFst_rTensor, hξ] at h
    rwa [show evalFst (b.coord i) u = c i from
      (TensorProduct.equivFinsuppOfBasisLeft_apply b u i).symm.trans (by
        rw [← hc, ← TensorProduct.equivFinsuppOfBasisLeft_symm_apply, LinearEquiv.apply_symm_apply])] at h
  refine ⟨∑ i ∈ c.support, b i ⊗ₜ[K] (⟨c i, hcT i⟩ : T), ?_⟩
  rw [map_sum, ← hc, Finsupp.sum, map_sum]
  rfl

end Field

/-! ### Families -/

section Families

variable {K V W J₁ J₂ : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- **The tensor product of two families of vectors**: `(v ⊗ w)(i, j) = v(i) ⊗ w(j)`. -/
def familyTmul : (J₁ → V) ⊗[K] (J₂ → W) →ₗ[K] (J₁ × J₂ → V ⊗[K] W) :=
  LinearMap.pi fun j => TensorProduct.map (LinearMap.proj j.1) (LinearMap.proj j.2)

/-- The vectors of the tensor product of two families. -/
@[simp] theorem familyTmul_tmul (v : J₁ → V) (w : J₂ → W) (j : J₁ × J₂) :
    familyTmul (K := K) (v ⊗ₜ w) j = v j.1 ⊗ₜ w j.2 := rfl

variable [Finite J₁] [Finite J₂]

/-- For finite index sets every family of tensors is a sum of tensor products of families, in a unique way. -/
theorem familyTmul_bijective : Function.Bijective (familyTmul (K := K) (V := V) (W := W) (J₁ := J₁) (J₂ := J₂)) := by
  classical
  have := Fintype.ofFinite J₁
  have := Fintype.ofFinite J₂
  let e : (J₁ → V) ⊗[K] (J₂ → W) ≃ₗ[K] (J₁ × J₂ → V ⊗[K] W) :=
    TensorProduct.piLeft K (J₂ → W) (fun _ : J₁ => V) ≪≫ₗ
      LinearEquiv.piCongrRight (fun _ => TensorProduct.piRight K K V fun _ : J₂ => W) ≪≫ₗ
        (LinearEquiv.curry K (V ⊗[K] W) J₁ J₂).symm
  have h : familyTmul = e.toLinearMap := TensorProduct.ext' fun v w => rfl
  rw [h]
  exact e.bijective

/-- A sum of tensor products of families of `S` and `T` determines the element of `S ⊗ T`. -/
theorem familyTmul_mapIncl_injective (S : Submodule K (J₁ → V)) (T : Submodule K (J₂ → W)) :
    Function.Injective fun u : S ⊗[K] T => familyTmul (TensorProduct.mapIncl S T u) :=
  familyTmul_bijective.1.comp (TensorProduct.map_injective_of_flat_flat _ _ S.subtype_injective T.subtype_injective)

/-- **Families whose partial evaluations belong to two subspaces.** Let `Φ(i, j)` be a family of tensors with finite
index sets, and let `S` and `T` be spaces of families of vectors. If the partial evaluations of `Φ(i, j)` belong to `S`
as families in `i`, and to `T` as families in `j`, then `Φ` is a sum of tensor products of families of `S` and `T`. -/
theorem exists_familyTmul_eq {S : Submodule K (J₁ → V)} {T : Submodule K (J₂ → W)} {Φ : J₁ × J₂ → V ⊗[K] W}
    (h₁ : ∀ (j : J₂) (η : W →ₗ[K] K), (fun i => evalSnd η (Φ (i, j))) ∈ S)
    (h₂ : ∀ (i : J₁) (ξ : V →ₗ[K] K), (fun j => evalFst ξ (Φ (i, j))) ∈ T) :
    ∃ u : S ⊗[K] T, familyTmul (TensorProduct.mapIncl S T u) = Φ := by
  classical
  have := Fintype.ofFinite J₁
  have := Fintype.ofFinite J₂
  obtain ⟨t, rfl⟩ := familyTmul_bijective.2 Φ
  -- a linear form on the families is a sum of linear forms on the vectors
  have e₁ : ∀ (η : (J₂ → W) →ₗ[K] K) (t : (J₁ → V) ⊗[K] (J₂ → W)), evalSnd η t =
      ∑ j, fun i => evalSnd (η ∘ₗ LinearMap.single K (fun _ => W) j) (familyTmul t (i, j)) := fun η t => by
    induction t using TensorProduct.inductionOn with
    | add x y hx hy =>
      rw [map_add, hx, hy, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => funext fun i => by rw [map_add, Pi.add_apply, Pi.add_apply, map_add]
    | tmul v w =>
      funext i
      rw [Finset.sum_apply]
      change η w • v i = ∑ j, η (Pi.single j (w j)) • v i
      rw [← Finset.sum_smul, ← map_sum, Finset.univ_sum_single]
  have e₂ : ∀ (ξ : (J₁ → V) →ₗ[K] K) (t : (J₁ → V) ⊗[K] (J₂ → W)), evalFst ξ t =
      ∑ i, fun j => evalFst (ξ ∘ₗ LinearMap.single K (fun _ => V) i) (familyTmul t (i, j)) := fun ξ t => by
    induction t using TensorProduct.inductionOn with
    | add x y hx hy =>
      rw [map_add, hx, hy, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => funext fun i => by rw [map_add, Pi.add_apply, Pi.add_apply, map_add]
    | tmul v w =>
      funext j
      rw [Finset.sum_apply]
      change ξ v • w j = ∑ i, ξ (Pi.single i (v i)) • w j
      rw [← Finset.sum_smul, ← map_sum, Finset.univ_sum_single]
  obtain ⟨u, rfl⟩ := exists_mapIncl_eq (S := S) (T := T) (t := t)
    (fun η => by rw [e₁]; exact sum_mem fun j _ => h₁ j _) fun ξ => by rw [e₂]; exact sum_mem fun i _ => h₂ i _
  exact ⟨u, rfl⟩

end Families

end VertexAlgebraTools
