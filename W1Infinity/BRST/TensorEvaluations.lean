module

public import W1Infinity.Foundation.TensorCurrents
public import W1Infinity.BRST.TensorFamilies
public import W1Infinity.BRST.Weights

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Partial evaluations in a tensor product of vertex superalgebras

Let `A₁` and `A₂` be vertex superalgebras over a field `K`. For a linear form `η` on `A₂` the partial evaluation
`evalSnd η : A₁ ⊗ A₂ → A₁` maps `v ⊗ w` to `η(w) v`, and `evalFst ξ` is the same for a linear form `ξ` on `A₁` (see
`TensorFamilies`). This file contains their relations with the modes of the vectors `a ⊗ 1` and `1 ⊗ b`.

* `Cohomology.signTwist q` is the operator `v ↦ (-1)^{q|v|} v` for a parity `q`. The modes of `1 ⊗ b` for a vector `b`
  of the parity `q` are `(1 ⊗ b)₍ₙ₎(v ⊗ w) = (-1)^{q|v|} v ⊗ b₍ₙ₎w` (`Cohomology.prod_inr_tmul`). The square of
  `signTwist q` is the identity (`signTwist_self`).
* `evalSnd_prod_inl`, `evalSnd_prod_inr`, `evalFst_prod_inr`: the partial evaluations of `(a ⊗ 1)₍ₙ₎t` and
  `(1 ⊗ b)₍ₙ₎t`.
* `eq_zero_of_evalSnd_singular`: **a criterion for the vanishing of a tensor.** Let `A₂ = Voa D` for a list `D` of
  linear operator products with conformal weights, let `B_x` be homogeneous vectors of the conformal weight one in `A₂`,
  and let `X_x` be vectors in `A₁`. Let `t ∈ A₁ ⊗ A₂` be annihilated by the modes `(X_x ⊗ 1 + 1 ⊗ B_x)₍ₘ₎`, `m ≥ 1`.
  Then `t = 0`, if every partial evaluation `f = (1 ⊗ μ)t` that is annihilated by the modes `X_x₍ₘ₎`, `m ≥ 1`, vanishes.

*Proof of the last statement.* It is enough to show that `f_μ = (1 ⊗ μ)t` vanishes for the linear forms `μ` that have a
weight `h`, that is, that vanish on all vectors of a weight different from `h`. For large `h` this is true. The equation
`(X_x ⊗ 1 + 1 ⊗ B_x)₍ₘ₎t = 0` says that `X_x₍ₘ₎f_μ` is, up to signs, the vector `f_ν` for the linear form
`ν = μ ∘ B_x₍ₘ₎`, which has the weight `h + m`. By descending induction on `h` this vector is zero. So `f_μ` is
annihilated by all `X_x₍ₘ₎` with `m ≥ 1`, and it vanishes by the assumption.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra W1Infinity.VOA.CosetInvariants VertexSuperAlgebra LinearOPE
open scoped TensorProduct

/-! ### Signs -/

namespace Cohomology

variable {𝕜 V W : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V] [AddCommGroup W] [Module 𝕜 W] [Algebra ℚ 𝕜]
  [VertexSuperAlgebra 𝕜 V]

/-- **The operator `v ↦ (-1)^{q|v|} v`** for a parity `q`. -/
def signTwist (q : Parity) : Module.End 𝕜 V :=
  proj (𝕜 := 𝕜) Parity.even + Parity.koszulSign 𝕜 q Parity.odd • proj (𝕜 := 𝕜) Parity.odd

/-- The value of `signTwist q` on a homogeneous vector. -/
theorem signTwist_of_homog (q : Parity) {p : Parity} {v : V} (hv : proj (𝕜 := 𝕜) p v = v) :
    signTwist (𝕜 := 𝕜) q v = Parity.koszulSign 𝕜 q p • v := by
  rw [signTwist, LinearMap.add_apply, LinearMap.smul_apply]
  cases p with
  | even => rw [hv, proj_eq_zero_of_homog (by decide) hv, smul_zero, add_zero, Parity.koszulSign_even_right, one_smul]
  | odd => rw [hv, proj_eq_zero_of_homog (by decide) hv, zero_add]

/-- The operator `v ↦ (-1)^{q|v|} v` commutes with the modes of a homogeneous vector `u` up to the sign
`(-1)^{q|u|}`. -/
theorem signTwist_prod (q : Parity) {p : Parity} {u : V} (hu : proj (𝕜 := 𝕜) p u = u) (n : ℤ) (v : V) :
    signTwist (𝕜 := 𝕜) q (prod (𝕜 := 𝕜) n u v) =
      Parity.koszulSign 𝕜 q p • prod (𝕜 := 𝕜) n u (signTwist (𝕜 := 𝕜) q v) := by
  have h : ∀ r, signTwist (𝕜 := 𝕜) q (prod (𝕜 := 𝕜) n u (proj (𝕜 := 𝕜) r v)) =
      Parity.koszulSign 𝕜 q p • prod (𝕜 := 𝕜) n u (signTwist (𝕜 := 𝕜) q (proj (𝕜 := 𝕜) r v)) := fun r => by
    rw [signTwist_of_homog q (isHomog_prod n hu (proj_self r v)), signTwist_of_homog q (proj_self r v),
      Parity.koszulSign_add_right, map_smul, smul_smul]
  rw [← proj_add (𝕜 := 𝕜) v]
  simp only [map_add, h, smul_add]

variable [VertexSuperAlgebra 𝕜 W]

/-- The modes of `1 ⊗ b` for a homogeneous vector `b` of the parity `q`:
`(1 ⊗ b)₍ₙ₎(v ⊗ w) = (-1)^{q|v|} v ⊗ b₍ₙ₎w`. -/
theorem prod_inr_tmul {q : Parity} {b : W} (hb : proj (𝕜 := 𝕜) q b = b) (n : ℤ) (v : V) (w : W) :
    prod (𝕜 := 𝕜) n (tensorInrHom (𝕜 := 𝕜) (V := V) b) (v ⊗ₜ[𝕜] w) =
      signTwist (𝕜 := 𝕜) q v ⊗ₜ[𝕜] prod (𝕜 := 𝕜) n b w := by
  have h : ∀ p, prod (𝕜 := 𝕜) n (tensorInrHom (𝕜 := 𝕜) (V := V) b) (proj (𝕜 := 𝕜) p v ⊗ₜ[𝕜] w) =
      signTwist (𝕜 := 𝕜) q (proj (𝕜 := 𝕜) p v) ⊗ₜ[𝕜] prod (𝕜 := 𝕜) n b w := fun p => by
    rw [tensorInrHom_apply, tensor_prod_vac_left_homog_tmul n hb (proj_self p v), signTwist_of_homog q (proj_self p v),
      TensorProduct.smul_tmul']
  rw [← proj_add (𝕜 := 𝕜) v, TensorProduct.add_tmul, map_add, h, h, map_add, TensorProduct.add_tmul]

end Cohomology

section Signs

open Cohomology (signTwist signTwist_of_homog)

variable {K A : Type*} [Field K] [Algebra ℚ K] [AddCommGroup A] [Module K A] [VertexSuperAlgebra K A]

/-- The product of the operators `v ↦ (-1)^{q|v|} v` for two parities. -/
theorem signTwist_signTwist (q q' : Parity) (v : A) :
    signTwist (𝕜 := K) q (signTwist (𝕜 := K) q' v) = signTwist (𝕜 := K) (q + q') v := by
  have h : ∀ r, signTwist (𝕜 := K) q (signTwist (𝕜 := K) q' (proj (𝕜 := K) r v)) =
      signTwist (𝕜 := K) (q + q') (proj (𝕜 := K) r v) := fun r => by
    rw [signTwist_of_homog q' (proj_self r v), map_smul, signTwist_of_homog q (proj_self r v),
      signTwist_of_homog _ (proj_self r v), smul_smul, Parity.koszulSign_add_left, mul_comm]
  rw [← proj_add (𝕜 := K) v]
  simp only [map_add, h]

/-- The operator `v ↦ (-1)^{q|v|} v` for the even parity `q` is the identity. -/
theorem signTwist_even (v : A) : signTwist (𝕜 := K) Parity.even v = v := by
  rw [signTwist, LinearMap.add_apply, LinearMap.smul_apply, Parity.koszulSign_even_left, one_smul, proj_add]

/-- The square of the operator `v ↦ (-1)^{q|v|} v` is the identity. -/
theorem signTwist_self (q : Parity) (v : A) : signTwist (𝕜 := K) q (signTwist (𝕜 := K) q v) = v := by
  rw [signTwist_signTwist, Parity.add_self, signTwist_even]

end Signs

/-! ### Partial evaluations and modes -/

section Modes

variable {K A₁ A₂ : Type*} [Field K] [Algebra ℚ K] [AddCommGroup A₁] [Module K A₁] [VertexSuperAlgebra K A₁]
  [AddCommGroup A₂] [Module K A₂] [VertexSuperAlgebra K A₂]

/-- A partial evaluation in the second factor commutes with the modes of `a ⊗ 1`. -/
theorem evalSnd_prod_inl (η : A₂ →ₗ[K] K) (a : A₁) (n : ℤ) (t : A₁ ⊗[K] A₂) :
    evalSnd η (prod (𝕜 := K) n (tensorInlHom (𝕜 := K) (W := A₂) a) t) = prod (𝕜 := K) n a (evalSnd η t) := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul v w =>
    change evalSnd η (prod (𝕜 := K) n (a ⊗ₜ[K] vac (𝕜 := K)) (v ⊗ₜ[K] w)) = _
    rw [tensor_prod_vac_right_tmul, evalSnd_tmul, evalSnd_tmul, map_smul]

/-- The partial evaluation of `(1 ⊗ b)₍ₙ₎t` by a linear form `η` on the second factor is, up to the signs
`(-1)^{|b||v|}`, the partial evaluation of `t` by the linear form `η ∘ b₍ₙ₎`. -/
theorem evalSnd_prod_inr (η : A₂ →ₗ[K] K) {q : Parity} {b : A₂} (hb : proj (𝕜 := K) q b = b) (n : ℤ)
    (t : A₁ ⊗[K] A₂) : evalSnd η (prod (𝕜 := K) n (tensorInrHom (𝕜 := K) (V := A₁) b) t) =
      Cohomology.signTwist (𝕜 := K) q (evalSnd (η ∘ₗ prod (𝕜 := K) n b) t) := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul v w => rw [Cohomology.prod_inr_tmul hb, evalSnd_tmul, evalSnd_tmul, map_smul]; rfl

/-- A partial evaluation in the first factor by a linear form on the vectors of the parity `r` commutes with the modes
of `1 ⊗ b` up to the sign `(-1)^{r|b|}`. -/
theorem evalFst_prod_inr (ξ : A₁ →ₗ[K] K) {q : Parity} (r : Parity) {b : A₂} (hb : proj (𝕜 := K) q b = b) (n : ℤ)
    (t : A₁ ⊗[K] A₂) : evalFst (ξ ∘ₗ proj (𝕜 := K) r) (prod (𝕜 := K) n (tensorInrHom (𝕜 := K) (V := A₁) b) t) =
      Parity.koszulSign K r q • prod (𝕜 := K) n b (evalFst (ξ ∘ₗ proj (𝕜 := K) r) t) := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]
  | tmul v w =>
    -- the vectors of the other parity do not contribute
    have h : ∀ s, evalFst (ξ ∘ₗ proj (𝕜 := K) r)
        (prod (𝕜 := K) n (tensorInrHom (𝕜 := K) (V := A₁) b) (proj (𝕜 := K) s v ⊗ₜ[K] w)) =
          Parity.koszulSign K r q • prod (𝕜 := K) n b (evalFst (ξ ∘ₗ proj (𝕜 := K) r) (proj (𝕜 := K) s v ⊗ₜ[K] w)) :=
      fun s => by
        rw [tensorInrHom_apply, tensor_prod_vac_left_homog_tmul n hb (proj_self s v), map_smul, evalFst_tmul,
          evalFst_tmul, map_smul]
        by_cases hs : s = r
        · rw [hs, Parity.koszulSign_comm]
        · rw [LinearMap.comp_apply, proj_ne r s (Ne.symm hs), map_zero, zero_smul, smul_zero, smul_zero]
    rw [← proj_add (𝕜 := K) v, TensorProduct.add_tmul]
    simp only [map_add, h, smul_add]

end Modes

/-! ### Linear forms of a given weight -/

section Weight

variable {K G A : Type*} [Field K] {D : LinearOPE K G} [AddCommGroup A] [Module K A]

/-- A linear form on `Voa D` has the weight `n` if it vanishes on the vectors of all other weights. -/
private def FunctionalHasWeight (w : Weight D) (n : ℕ) (μ : D.Voa →ₗ[K] K) : Prop :=
  ∀ m, m ≠ n → ∀ v ∈ w.wtSpace m, μ v = 0

/-- The partial evaluations of a tensor by linear forms of a large weight vanish. -/
private theorem exists_evalSnd_eq_zero (w : Weight D) (t : A ⊗[K] D.Voa) :
    ∃ N, ∀ n, N ≤ n → ∀ μ, FunctionalHasWeight w n μ → evalSnd μ t = 0 := by
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    obtain ⟨N, hN⟩ : ∃ N, ∀ n, N ≤ n → ∀ μ, FunctionalHasWeight w n μ → μ b = 0 := by
      refine Submodule.iSup_induction w.wtSpace
        (motive := fun b => ∃ N, ∀ n, N ≤ n → ∀ μ, FunctionalHasWeight w n μ → μ b = 0)
        (w.iSup_wtSpace ▸ Submodule.mem_top : b ∈ _) (fun m x hx => ⟨m + 1, fun n hn μ hμ => hμ m (by omega) x hx⟩)
        ⟨0, fun _ _ μ _ => map_zero μ⟩ ?_
      rintro x y ⟨M, hM⟩ ⟨N, hN⟩
      exact ⟨max M N, fun n hn μ hμ => by rw [map_add, hM n (by omega) μ hμ, hN n (by omega) μ hμ, add_zero]⟩
    exact ⟨N, fun n hn μ hμ => by rw [evalSnd_tmul, hN n hn μ hμ, zero_smul]⟩
  | add x y hx hy =>
    obtain ⟨M, hM⟩ := hx
    obtain ⟨N, hN⟩ := hy
    exact ⟨max M N, fun n hn μ hμ => by rw [map_add, hM n (by omega) μ hμ, hN n (by omega) μ hμ, add_zero]⟩

variable [Algebra ℚ K]

/-- A tensor is zero if its partial evaluations by all linear forms of a definite weight vanish. -/
private theorem eq_zero_of_evalSnd_weight (w : Weight D) {t : A ⊗[K] D.Voa}
    (ht : ∀ n μ, FunctionalHasWeight w n μ → evalSnd μ t = 0) : t = 0 := by
  classical
  have : CharZero K := algebraRat.charZero K
  -- a basis that consists of vectors of definite weight
  have hI : DirectSum.IsInternal w.wtSpace := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    ((Module.End.eigenspaces_iSupIndep w.energy).comp Nat.cast_injective) w.iSup_wtSpace
  let b := hI.collectedBasis fun n => Module.Basis.ofVectorSpace K (w.wtSpace n)
  refine (TensorProduct.equivFinsuppOfBasisRight b).map_eq_zero_iff.mp (Finsupp.ext fun i => ?_)
  rw [TensorProduct.equivFinsuppOfBasisRight_apply]
  exact ht i.1 (b.coord i) fun m hm v hv => hI.collectedBasis_repr_of_mem_ne _ hm hv

/-- **A criterion for the vanishing of a tensor.** Let `X_x` be vectors in a vertex superalgebra `A`, and let `B_x` be
homogeneous vectors of the conformal weight one in `Voa D`. (The weights are given in units of `1/2`.) Let
`t ∈ A ⊗ Voa D` be annihilated by the modes `(X_x ⊗ 1 + 1 ⊗ B_x)₍ₘ₎`, `m ≥ 1`. Suppose that every partial evaluation
`f = (1 ⊗ μ)t` with `X_x₍ₘ₎f = 0` for all `x` and all `m ≥ 1` vanishes. Then `t = 0`. -/
theorem eq_zero_of_evalSnd_singular [VertexSuperAlgebra K A] {ι : Type*} (w : Weight D) (hw : w.scale = 2) {X : ι → A}
    {B : ι → D.Voa} {q : ι → Parity} (hBq : ∀ x, proj (𝕜 := K) (q x) (B x) = B x) (hB : ∀ x, B x ∈ w.wtSpace 2)
    {t : A ⊗[K] D.Voa}
    (ht : ∀ x (n : ℕ), prod (𝕜 := K) ((n : ℤ) + 1) (X x ⊗ₜ[K] vac (𝕜 := K) + vac (𝕜 := K) ⊗ₜ[K] B x) t = 0)
    (h : ∀ μ : D.Voa →ₗ[K] K, (∀ x (n : ℕ), prod (𝕜 := K) ((n : ℤ) + 1) (X x) (evalSnd μ t) = 0) →
      evalSnd μ t = 0) : t = 0 := by
  obtain ⟨N, hN⟩ := exists_evalSnd_eq_zero w t
  refine eq_zero_of_evalSnd_weight w fun n μ hμ => ?_
  -- descending induction on the weight of the linear form
  have key : ∀ k n, N ≤ n + k → ∀ μ, FunctionalHasWeight w n μ → evalSnd μ t = 0 := by
    intro k
    induction k with
    | zero => exact fun n hn μ hμ => hN n hn μ hμ
    | succ k ih =>
      refine fun n hn μ hμ => h μ fun x j => ?_
      have h2 : FunctionalHasWeight w (n + 2 * (j + 1)) (μ ∘ₗ prod (𝕜 := K) ((j : ℤ) + 1) (B x)) := fun m hm v hv => by
        rw [LinearMap.comp_apply]
        by_cases h3 : 2 * (j + 1) ≤ m
        · refine hμ (m - 2 * (j + 1)) (by omega) _ (w.prod_mem_wtSpace (hB x) hv ?_)
          rw [hw]
          push_cast [Nat.cast_sub h3]
          ring
        · rw [w.prod_eq_zero_of_lt (hB x) hv (by rw [hw]; push_cast; omega), map_zero]
      have h3 := congrArg (evalSnd μ) (ht x j)
      rw [map_add, LinearMap.add_apply, map_add, ← tensorInlHom_apply, ← tensorInrHom_apply, evalSnd_prod_inl,
        evalSnd_prod_inr μ (hBq x), ih _ (by omega) _ h2, map_zero, add_zero, map_zero] at h3
      exact h3
  exact key N n (by omega) μ hμ

end Weight

end W1Infinity.BRST
