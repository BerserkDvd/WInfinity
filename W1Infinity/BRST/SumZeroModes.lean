module

public import W1Infinity.BRST.Sum

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Zero modes that act on one factor of a tensor product

Let `D₁` and `D₂` be two systems of operator products over a field, where the generators of `D₁` are even. The algebra
of `D₁.sum D₂` is the tensor product of the two algebras. Consider homogeneous vectors `b x` in the algebra of `D₂`.
Their zero modes act on the second factor of the tensor product. The vectors that are annihilated by these zero modes
are the combinations of the vectors `u ⊗ w`, where `w` is annihilated by them. The statement `mem_of_zero_modes`
expresses this as an induction principle, in which tensor products do not occur. It is used for the zero modes of the
bilinears `y_a x_b`, which are the action of `𝔤𝔩(N|L)` on free pairs, when commuting currents are added.

*Proof.* Write a vector as a sum of vectors `u_i ⊗ w_i`, where the `u_i` belong to a basis of the first algebra. A
zero mode maps it to the sum of the vectors `u_i ⊗ b₍₀₎w_i`. If this sum is zero, all `b₍₀₎w_i` are zero.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE
open scoped TensorProduct

variable {K : Type*} [Field K] [Algebra ℚ K]
  {G₁ G₂ X : Type*} {D₁ : LinearOPE K G₁} {D₂ : LinearOPE K G₂}

/-- **Zero modes in a tensor product.** Let the generators of the first system be even, let `b x` be homogeneous
vectors in the algebra of the second system, and let `P` be a subspace of the algebra of both systems that is stable
under the creation operators `a₍ₘ₎`, `m < 0`, of the first system. If `P` contains the vectors of the second algebra
that are annihilated by the zero modes of all `b x`, it contains all vectors that are annihilated by these zero
modes. -/
theorem mem_of_zero_modes (hD : ∀ a, D₁.par a = Parity.even) {q : X → Parity} {b : X → D₂.Voa}
    (hb : ∀ x, proj (𝕜 := K) (q x) (b x) = b x) {P : Submodule K (D₁.sum D₂).Voa}
    (hP : ∀ w, (∀ x, prod (𝕜 := K) 0 (b x) w = 0) → inrHom D₁ D₂ w ∈ P)
    (hP' : ∀ a (m : ℤ), m < 0 → ∀ v ∈ P, Voa.op (D₁.sum D₂) (.inl a) m v ∈ P) {v : (D₁.sum D₂).Voa}
    (hv : ∀ x, prod (𝕜 := K) 0 (inrHom D₁ D₂ (b x)) v = 0) : v ∈ P := by
  -- `P` contains the vectors `u ⊗ w` if `w` is annihilated by the zero modes
  have h0 : ∀ w, (∀ x, prod (𝕜 := K) 0 (b x) w = 0) → ∀ u, ofTensor D₁ D₂ (u ⊗ₜ[K] w) ∈ P := fun w hw u => by
    have h : P.comap ((ofTensor D₁ D₂).comp ((TensorProduct.mk K D₁.Voa D₂.Voa).flip w)) = ⊤ := by
      rw [eq_top_iff, ← Voa.span_word D₁, Submodule.span_le]
      rintro _ ⟨l, hl, rfl⟩
      induction l with
      | nil =>
        change ofTensor D₁ D₂ (vac (𝕜 := K) ⊗ₜ[K] w) ∈ P
        rw [ofTensor_tmul, VertexAlgHom.map_vac, vac_neg_one]
        exact hP w hw
      | cons x l ih =>
        change ofTensor D₁ D₂ (Voa.op D₁ x.1 x.2 (Voa.word D₁ l) ⊗ₜ[K] w) ∈ P
        rw [← Voa.prod_gen, ← CosetInvariants.tensor_prod_vac_right_tmul, ofTensor_inl]
        exact hP' _ _ (hl x List.mem_cons_self) _ (ih fun y hy => hl y (List.mem_cons_of_mem _ hy))
    exact (h ▸ Submodule.mem_top : u ∈ P.comap _)
  -- the first algebra is even, so the zero modes act on the second factor
  have h1 : ∀ u : D₁.Voa, proj (𝕜 := K) Parity.even u = u := fun u => by
    refine Voa.linearMap_ext (f := proj (𝕜 := K) (V := D₁.Voa) Parity.even) (g := LinearMap.id) proj_vac
      (fun a m w _ hw => ?_) u
    have h2 := isHomog_prod (𝕜 := K) m (Voa.gen_homog D₁ a) hw
    rwa [Voa.prod_gen, hD] at h2
  have h2 : ∀ x (u : D₁.Voa) (w : D₂.Voa), prod (𝕜 := K) 0 (toTensor D₁ D₂ (inrHom D₁ D₂ (b x))) (u ⊗ₜ[K] w) =
      u ⊗ₜ[K] prod (𝕜 := K) 0 (b x) w := fun x u w => by
    have h3 : (toTensor D₁ D₂).comp (inrHom D₁ D₂) = CosetInvariants.tensorInrHom := Voa.hom_ext fun a =>
      (congrArg (toTensor D₁ D₂) (HasOPE.lift_gen _ a)).trans (toTensor_inr D₁ D₂ a)
    rw [show toTensor D₁ D₂ (inrHom D₁ D₂ (b x)) = vac (𝕜 := K) ⊗ₜ[K] b x from DFunLike.congr_fun h3 (b x),
      CosetInvariants.tensor_prod_vac_left_homog_tmul 0 (hb x) (h1 u), Parity.koszulSign_even_right, one_smul]
  -- they annihilate the coefficients of `v` with respect to a basis of the first algebra
  let ℬ := Module.Basis.ofVectorSpace K D₁.Voa
  obtain ⟨c, hc⟩ := TensorProduct.eq_repr_basis_left ℬ (toTensor D₁ D₂ v)
  have h3 : ∀ i x, prod (𝕜 := K) 0 (b x) (c i) = 0 := fun i x => by
    have h4 : c.mapRange (prod (𝕜 := K) 0 (b x)) (map_zero _) = 0 := by
      refine TensorProduct.sum_tmul_basis_left_eq_zero ℬ _ ?_
      rw [Finsupp.sum_mapRange_index fun _ => TensorProduct.tmul_zero _ _]
      have h5 := congrArg (toTensor D₁ D₂) (hv x)
      rw [VertexAlgHom.map_prod, ← hc, map_zero, Finsupp.sum, map_sum] at h5
      exact (Finset.sum_congr rfl fun i _ => (h2 x _ _).symm).trans h5
    exact DFunLike.congr_fun h4 i
  rw [← ofTensor_toTensor D₁ D₂ v, ← hc, Finsupp.sum, map_sum]
  exact sum_mem fun i _ => h0 _ (h3 i) _

end W1Infinity.BRST
