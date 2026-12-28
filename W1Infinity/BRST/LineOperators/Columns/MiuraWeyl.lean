module

public import W1Infinity.BRST.LineOperators.Columns.ColumnSplitDifferential

import W1Infinity.BRST.Cohomology.CoefficientsMap
import W1Infinity.BRST.LineOperators.Spaces.HomTensor
import W1Infinity.BRST.LineOperators.Spaces.HookWeyl
import W1Infinity.BRST.TensorFamilies

/-!
# The projection to two groups of columns for the closed vectors of a Weyl module

Let the columns be divided into two groups, let `ρ` be a representation of `𝔤𝔩(M+n|L)` with a weight basis, and let
`pr : ρ → ρ₁ ⊗ ρ₂` be a projection as in `ColumnSplit.IsLetterSplit`. It defines the homomorphism `f = splitNeg` from
the affine algebra of `𝔭` with the letters of `ρ` to the tensor product of the algebras of the two groups. In the second
and third statement the bases of `ρ`, `ρ₁`, `ρ₂` are finite.

* `ColumnSplit.splitNeg_mem_weyl`: `f` maps the Weyl module of `𝔭` to the tensor product of the two Weyl modules.
* `ColumnSplit.splitExt_extExtDiff`: on the Weyl module of the algebra with the ghosts `c` the projection commutes with
  the differentials.
* `ColumnSplit.splitNeg_mem_closedWeyl`: **`f` maps the closed vectors of the Weyl module of `𝔭` to the tensor product
  of the spaces of the closed vectors of the two Weyl modules.**
* `mem_tmulSpan_of_tensorDiff_eq_zero`: the general statement on closed vectors in a tensor product of two complexes
  that is used in the proof. It needs an operator that distinguishes the vectors `v` without ghosts from their
  differentials. This is the operator of the ghost number (`exists_ghostNumber`).

*Proof of the third statement.* Let `v` be closed, and `t = f(v)`. Then `(d₁ ⊗ 1 ± 1 ⊗ d₂)t = 0`. The first term has the
ghost number one in the first factor, and the second term has the ghost number zero there. So both terms vanish.
Therefore the partial evaluations of `t` by linear forms on one of the factors are closed vectors in the other factor. A
tensor with this property belongs to the tensor product of the two spaces of closed vectors.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE
open W1Infinity.VOA.CosetInvariants
open Cohomology (signTwist tmulSpan)
open scoped TensorProduct

/-! ### Closed vectors in a tensor product -/

section Tensor

/-- The partial evaluation in the second factor and the tensor product of two linear maps. -/
private theorem evalSnd_map {K V W V' W' : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [AddCommGroup V'] [Module K V'] [AddCommGroup W'] [Module K W'] (f : V →ₗ[K] V') (g : W →ₗ[K] W')
    (η : W' →ₗ[K] K) (t : V ⊗[K] W) : evalSnd η (TensorProduct.map f g t) = f (evalSnd (η ∘ₗ g) t) := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul v w => rw [TensorProduct.map_tmul, evalSnd_tmul, evalSnd_tmul, map_smul]; rfl

/-- The partial evaluation in the first factor and the tensor product of two linear maps. -/
private theorem evalFst_map {K V W V' W' : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [AddCommGroup V'] [Module K V'] [AddCommGroup W'] [Module K W'] (f : V →ₗ[K] V') (g : W →ₗ[K] W')
    (ξ : V' →ₗ[K] K) (t : V ⊗[K] W) : evalFst ξ (TensorProduct.map f g t) = g (evalFst (ξ ∘ₗ f) t) := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul v w => rw [TensorProduct.map_tmul, evalFst_tmul, evalFst_tmul, map_smul]; rfl

variable {K V₁ V₂ E₁ E₂ : Type*} [Field K] [Algebra ℚ K] [AddCommGroup V₁] [Module K V₁] [VertexSuperAlgebra K V₁]
  [AddCommGroup V₂] [Module K V₂] [VertexSuperAlgebra K V₂] [AddCommGroup E₁] [Module K E₁] [VertexSuperAlgebra K E₁]
  [AddCommGroup E₂] [Module K E₂] [VertexSuperAlgebra K E₂]

/-- **Closed vectors in a tensor product.** For `i = 1, 2` let `ιᵢ : Vᵢ → Eᵢ` be an injective homomorphism of vertex
superalgebras, let `dᵢ` be an operator on `Eᵢ`, and let `Wᵢ ⊆ Vᵢ` be a subspace. Suppose that there is an operator `N`
on `E₁`, a ghost number, that is zero on the vectors `ι₁(v)` and the identity on the vectors `d₁ι₁(v)`. Let
`t ∈ W₁ ⊗ W₂` be a tensor with `(d₁ ⊗ 1 ± 1 ⊗ d₂)(ι₁ ⊗ ι₂)t = 0`. Then `t` belongs to the tensor product of the
subspaces `{v ∈ Wᵢ : dᵢιᵢ(v) = 0}`. -/
theorem mem_tmulSpan_of_tensorDiff_eq_zero {ι₁ : VertexAlgHom K V₁ E₁} {ι₂ : VertexAlgHom K V₂ E₂}
    (h₁ : Function.Injective ι₁) (h₂ : Function.Injective ι₂) {d₁ N : Module.End K E₁} {d₂ : Module.End K E₂}
    (hN₀ : ∀ v, N (ι₁ v) = 0) (hN₁ : ∀ v, N (d₁ (ι₁ v)) = d₁ (ι₁ v)) {W₁ : Submodule K V₁} {W₂ : Submodule K V₂}
    {t : V₁ ⊗[K] V₂} (ht : t ∈ tmulSpan W₁ W₂) (hd : tensorDiff d₁ d₂ (superTensorHom ι₁ ι₂ t) = 0) :
    t ∈ tmulSpan (W₁ ⊓ LinearMap.ker (d₁ ∘ₗ ι₁.toLinearMap)) (W₂ ⊓ LinearMap.ker (d₂ ∘ₗ ι₂.toLinearMap)) := by
  -- the differential of `t` is the sum of two terms
  set A : V₁ →ₗ[K] E₁ := d₁ ∘ₗ ι₁.toLinearMap with hA
  set B : V₂ →ₗ[K] E₂ := d₂ ∘ₗ ι₂.toLinearMap with hB
  set P : V₁ →ₗ[K] E₁ := signTwist (𝕜 := K) .odd ∘ₗ ι₁.toLinearMap with hP
  have e1 : TensorProduct.map A ι₂.toLinearMap t + TensorProduct.map P B t = 0 := by
    have h : tensorDiff d₁ d₂ ∘ₗ (superTensorHom ι₁ ι₂).toLinearMap =
        TensorProduct.map A ι₂.toLinearMap + TensorProduct.map P B := TensorProduct.ext' fun v w => rfl
    exact (LinearMap.congr_fun h t).symm.trans hd
  have hsign : ∀ v, P v = ι₁ (signTwist (𝕜 := K) .odd v) := fun v => by
    change signTwist (𝕜 := K) .odd (ι₁ v) = _
    simp only [signTwist, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, VertexAlgHom.map_proj]
  -- the operator `N` is the identity on the first term, and it annihilates the second one, so both terms vanish
  have hNA : N ∘ₗ A = A := LinearMap.ext hN₁
  have hNP : N ∘ₗ P = 0 := LinearMap.ext fun v => (congrArg N (hsign v)).trans (hN₀ _)
  have e2 : TensorProduct.map A ι₂.toLinearMap t = 0 := by
    have h := congrArg (TensorProduct.map N LinearMap.id) e1
    rw [map_add, map_zero, ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
      ← TensorProduct.map_comp, hNA, hNP, TensorProduct.map_zero_left, LinearMap.zero_apply, add_zero] at h
    exact h
  have e3 : TensorProduct.map P B t = 0 := by rwa [e2, zero_add] at e1
  -- the homomorphisms are injective, so the partial evaluations of `t` are closed
  have hPi : Function.Injective P := fun v w hvw => by
    rw [hsign, hsign] at hvw
    rw [← signTwist_self (K := K) .odd v, h₁ hvw, signTwist_self]
  obtain ⟨g₂, hg₂⟩ := ι₂.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr h₂)
  obtain ⟨g₁, hg₁⟩ := P.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hPi)
  rw [Cohomology.tmulSpan_eq_range]
  exact exists_mapIncl_eq (S := W₁ ⊓ LinearMap.ker A) (T := W₂ ⊓ LinearMap.ker B) (t := t)
    (fun η => ⟨evalSnd_mem η ht, by
      have h := evalSnd_map A ι₂.toLinearMap (η ∘ₗ g₂) t
      rw [e2, map_zero, LinearMap.comp_assoc, hg₂, LinearMap.comp_id] at h
      exact h.symm⟩)
    fun ξ => ⟨evalFst_mem ξ ht, by
      have h := evalFst_map P B (ξ ∘ₗ g₁) t
      rw [e3, map_zero, LinearMap.comp_assoc, hg₁, LinearMap.comp_id] at h
      exact h.symm⟩

end Tensor

namespace Hook

variable {K : Type*} [Field K] [Algebra ℚ K] {I I₁ I₂ J J₁ J₂ : Type*} [Fintype I] [DecidableEq I] [Fintype I₁]
  [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂] {n n₁ n₂ : ℕ} {p : I → Parity} {q : Fin n} {p₁ : I₁ → Parity}
  {q₁ : Fin n₁} {p₂ : I₂ → Parity} {q₂ : Fin n₂}

/-- **The ghost number.** Let `d` be an operator on the algebra of the hatted currents, the ghosts `c` and the letters
that maps the vectors `v` without ghosts to vectors with one ghost. Then there is an operator `N` on this algebra that
annihilates the vectors `v` without ghosts and is the identity on the vectors `dv`. -/
theorem exists_ghostNumber (q : Fin n) (Ψ : K) (ρ : GlRep K (rowParity (n := n) p) J) [Finite J]
    {d : Module.End K (ExtExt q Ψ ρ)} (hd : ∀ v, d (negToExtExt q Ψ ρ v) ∈
      degSpan ((extOPE p q Ψ).extend (extRep q Ψ ρ)) (Sum.elim (ghostDeg I q) fun _ => 0) (0 + 1)) :
    ∃ N : Module.End K (ExtExt q Ψ ρ), (∀ v, N (negToExtExt q Ψ ρ v) = 0) ∧
      ∀ v, N (d (negToExtExt q Ψ ρ v)) = d (negToExtExt q Ψ ρ v) := by
  have hg : ModeAlg.IsDegree K ((extOPE p q Ψ).extend (extRep q Ψ ρ))
      fun a _ => ((Sum.elim (ghostDeg I q) (fun _ => 0) a : ℤ) : K) := (hookExactnessLetters q Ψ ρ).extend.degree
  refine ⟨degOp (δ := fun a _ => Sum.elim (ghostDeg I q) (fun _ => 0) a) hg, fun v => ?_, fun v => ?_⟩
  · rw [(mem_degSpan_iff hg).mp (negToExtExt_mem_degSpan q Ψ ρ v), Int.cast_zero, zero_smul]
  · rw [(mem_degSpan_iff hg).mp (hd v), zero_add, Int.cast_one, one_smul]

namespace ColumnSplit

variable (Ψ : K) {S : ColumnSplit p q p₁ q₁ p₂ q₂} {ρ : GlRep K (rowParity (n := n) p) J}
  {ρ₁ : GlRep K (rowParity (n := n₁) p₁) J₁} {ρ₂ : GlRep K (rowParity (n := n₂) p₂) J₂}
  {pr : (J →₀ K) →ₗ[K] (J₁ × J₂ →₀ K)} (h : S.IsLetterSplit ρ ρ₁ ρ₂ pr)
include h

/-! ### The Weyl modules and the closed vectors -/

/-- The projection maps the Weyl module of `𝔭` to the tensor product of the Weyl modules of `𝔭₁` and `𝔭₂`. -/
theorem splitNeg_mem_weyl {v : NegExt q Ψ ρ} (hv : v ∈ weyl (negRep q Ψ ρ)) :
    splitNeg Ψ h v ∈ tmulSpan (weyl (negRep q₁ Ψ ρ₁)) (weyl (negRep q₂ Ψ ρ₂)) := by
  refine weyl_le (negRep q Ψ ρ) (S := (tmulSpan (weyl (negRep q₁ Ψ ρ₁)) (weyl (negRep q₂ Ψ ρ₂))).comap
    (splitNeg Ψ h).toLinearMap) (fun j => ?_) (fun x m v _ hv => ?_) hv
  · change splitNeg Ψ h (letterVec (negRep q Ψ ρ) j) ∈ tmulSpan (weyl (negRep q₁ Ψ ρ₁)) (weyl (negRep q₂ Ψ ρ₂))
    rw [← letterMap_single, splitNeg_letterMap]
    exact letterPair_mem_weyl _ _
  · change splitNeg Ψ h v ∈ tmulSpan _ _ at hv
    change splitNeg Ψ h (Voa.op _ (.inl x) m v) ∈ tmulSpan _ _
    rw [← Voa.prod_gen, gen_inl, VertexAlgHom.map_prod]
    obtain ⟨⟨r, s⟩, hx⟩ := x
    dsimp only
    -- the modes of the images of the hatted currents preserve the tensor product of the Weyl modules
    obtain ⟨a | a, rfl⟩ := S.rows.surjective r <;> obtain ⟨b | b, rfl⟩ := S.rows.surjective s
    · rw [splitNeg_neg_inl]
      exact Cohomology.inl_mem_stab (fun m v hv => prod_mem_weyl _ _ m hv) m _ hv
    · have h1 := (S.exists_inl_iff _).mp ⟨a, rfl⟩
      have h2 := (S.exists_inr_iff _).mp ⟨b, rfl⟩
      rw [splitNeg_neg_eq_zero Ψ h fun h3 => absurd (h3.mp h1) (not_le.mpr h2), map_zero, LinearMap.zero_apply]
      exact zero_mem _
    · exact absurd (S.deg_inr_inl a b) (not_lt.mpr hx)
    · rw [splitNeg_neg_inr]
      refine Cohomology.inr_mem_stab (p := rowParity p₂ a + rowParity p₂ b) ?_ (fun r v hv => proj_mem_weyl _ r hv)
        (fun m v hv => prod_mem_weyl _ _ m hv) m _ hv
      rw [← VertexAlgHom.map_proj, neg_homog]

variable [Finite J] [Finite J₁] [Finite J₂]

/-- **The projection is compatible with the differentials** on the Weyl module of the algebra with the ghosts `c`:
`f(dv) = (d₁ ⊗ 1 ± 1 ⊗ d₂)f(v)`. -/
theorem splitExt_extExtDiff {v : ExtExt q Ψ ρ} (hv : v ∈ weyl (extRep q Ψ ρ)) :
    splitExt Ψ h (extExtDiff q Ψ ρ v) = tensorDiff (extExtDiff q₁ Ψ ρ₁) (extExtDiff q₂ Ψ ρ₂) (splitExt Ψ h v) := by
  refine weyl_le (extRep q Ψ ρ) (S := LinearMap.eqLocus ((splitExt Ψ h).toLinearMap ∘ₗ extExtDiff q Ψ ρ)
    (tensorDiff (extExtDiff q₁ Ψ ρ₁) (extExtDiff q₂ Ψ ρ₂) ∘ₗ (splitExt Ψ h).toLinearMap)) (fun j => ?_)
    (fun a m v _ hv => ?_) hv
  · rw [← letterMap_single]
    exact splitExt_extExtDiff_letterMap Ψ h _
  · exact splitExt_extExtDiff_op Ψ h a m hv

/-- **The projection maps the closed vectors of the Weyl module of `𝔭` to the tensor product of the spaces of the closed
vectors of the two Weyl modules.** -/
theorem splitNeg_mem_closedWeyl {v : NegExt q Ψ ρ} (hv : v ∈ closedWeyl q Ψ ρ) :
    splitNeg Ψ h v ∈ tmulSpan (closedWeyl q₁ Ψ ρ₁) (closedWeyl q₂ Ψ ρ₂) := by
  obtain ⟨hw, hc⟩ := (mem_closedWeyl_iff_extExtDiff q Ψ ρ).mp hv
  let X := (hookExactnessLetters q₁ Ψ ρ₁).extend
  obtain ⟨N, hN₀, hN₁⟩ := exists_ghostNumber q₁ Ψ ρ₁ fun v =>
    X.der.mem_degSpan X.degree X.degree_Q (negToExtExt_mem_degSpan q₁ Ψ ρ₁ v)
  refine Cohomology.tmulSpan_mono (fun x hx => (mem_closedWeyl_iff_extExtDiff q₁ Ψ ρ₁).mpr hx)
    (fun x hx => (mem_closedWeyl_iff_extExtDiff q₂ Ψ ρ₂).mpr hx)
    (mem_tmulSpan_of_tensorDiff_eq_zero (d₂ := extExtDiff q₂ Ψ ρ₂) (negToExtExt_injective q₁ Ψ ρ₁)
      (negToExtExt_injective q₂ Ψ ρ₂) hN₀ hN₁ (splitNeg_mem_weyl Ψ h hw) ?_)
  rw [superTensorHom_splitNeg, ← splitExt_extExtDiff Ψ h (negToExtExt_mem_weyl q Ψ ρ hw), hc, map_zero]

end ColumnSplit

end Hook

end W1Infinity.BRST
