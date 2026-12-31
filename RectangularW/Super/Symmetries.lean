module

public import RectangularW.Super.Conjugation
public import RectangularW.Super.Coproduct
public import RectangularW.Super.Duality
public import RectangularW.Super.IndexMap

import RectangularW.Super.Generation
import RectangularW.Super.Points
import VertexAlgebraTools.Basic.LowPoles
import Mathlib.RingTheory.Regular.IsSMulRegular
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Relations between conjugation, duality, coproduct and conformal vector for even and odd indices

Let `p` be the parities of the matrix indices. This file contains the statements of `RectangularW.Symmetries` for this
case. Let `D` be the duality that exchanges the parameters `ε₂` and `ε₃` (`MatW1Inf.dualHom`), and let `P = ε₂T` be the
vector `MatW1Inf.preStress`, a multiple of the conformal vector `T`. The conjugation contains the sign
`τ(a,b) = (-1)^{|a|(1 + |b|)}` (`transposeSign`), and its square is the parity automorphism `x₀ + x₁ ↦ x₀ - x₁`, where
`x₀` is even and `x₁` is odd.

* `MatW1Inf.conj_virasoro`: the conjugation preserves the conformal vector. It commutes with a change of the set of
  matrix indices (`MatW1Inf.conj_indexMap`).
* `MatW1Inf.coprod_conj`: the conjugation exchanges the two factors of the coproduct. If `Δx = ∑ y ⊗ z` for the
  parameters `c₂`, `c₁`, with vectors `y` and `z` that are even or odd, then
  `Δ(conj x) = ∑ (-1)^{|y||z|} conj z ⊗ conj y` for the parameters `c₁`, `c₂`.
* `MatW1Inf.coprod_preStress`: `ΔP = P ⊗ 1 + 1 ⊗ P + (ε₁ε₃/2)(c₂ ∂str(u₀) ⊗ 1 - c₁ 1 ⊗ ∂str(u₀))`.
* `MatW1Inf.dualHom_conj`: the duality commutes with the conjugation.
* `MatW1Inf.coprod_dualHom`: the duality exchanges the two factors of the coproduct, with the same sign as the
  conjugation.

**The composition of the duality with the inverse of the conjugation**, `E = conj⁻¹ ∘ D` (`MatW1Inf.dualConjHom`), has
the values

`E(u₀^{ab}) = -τ(b,a) D(u₀^{ba})`,   `E(u₁^{ab}) = τ(b,a) (D(u₁^{ba}) + ε₃(ε₁c - 1) ∂D(u₀^{ba}))`

(`MatW1Inf.dualConjHom_gen_zero`, `MatW1Inf.dualConjHom_gen_one`). It is compatible with the coproduct, that is,
`Δ(E x) = (E ⊗ E)(Δx)` (`MatW1Inf.coprod_dualConjHom`). Let `ε₂` be a unit as well as `ε₃`, and let `D'` and `E'` be the
homomorphisms `D` and `E` with `ε₂` and `ε₃` exchanged. Then

* `E' ∘ E` is the parity automorphism (`MatW1Inf.dualConjHom_dualConjHom`);
* `conj ∘ D'` is the inverse of `E` (`MatW1Inf.dualConjHom_conj_dualHom`, `MatW1Inf.conj_dualHom_dualConjHom`). The
  values of `conj ∘ D` are those of `E` with `τ(a,b)` in the place of `τ(b,a)` (`MatW1Inf.conj_dualHom_gen_zero`,
  `MatW1Inf.conj_dualHom_gen_one`).

For even indices all signs are one, so there is no difference between `E` and `conj ∘ D`.

*Proof.* As for even indices it is enough to compare homomorphisms on the generators of weight one and two. The products
in a tensor product contain the sign for the exchange of two matrix entries, and so do the normally ordered products in
the opposite order (`MatW1Inf.gen_normal_comm`). In the sums over the inner index of a product of matrices this sign
cancels with those of the transposition, because `(-1)^{(|a|+|e|)(|e|+|b|)} τ(a,e) τ(e,b) = τ(a,b)`
(`koszulSign_mul_transposeSign`). The compatibility of `P` and of `E` with the coproduct follows from the formulas
`stressOf_coprod` and `dualTwo_coprod` for the matrices `u₀ ⊗ 1` and `1 ⊗ u₀`, whose entries supercommute.
-/

@[expose] public section

noncomputable section

namespace RectangularW.Super

open VertexAlgebraTools VertexSuperAlgebra
open scoped TensorProduct

namespace MatW1Inf

variable {I : Type*} [DecidableEq I] [Fintype I] [Nontrivial I] {p : I → Parity} {R : Type*} [CommRing R] [Algebra ℚ R]

/-! ### The conjugation -/

section Conjugation

variable {ε₁ ε₃ c : R}

/-- The inverse conjugation of the currents: `conj⁻¹ u₀^{ab} = -τ(b,a) u₀^{ba}`. -/
theorem conj_symm_gen_zero (a b : I) : (conj p ε₁ ε₃ c).symm (gen p ε₁ ε₃ c 0 a b) =
    -(transposeSign R p b a • gen p ε₁ ε₃ c 0 b a) := by
  rw [conj_symm_gen, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
  simp

/-- The inverse conjugation of the generators of weight two:
`conj⁻¹ u₁^{ab} = τ(b,a) (u₁^{ba} + ε₃(ε₁c - 1) ∂u₀^{ba})`. -/
theorem conj_symm_gen_one (a b : I) : (conj p ε₁ ε₃ c).symm (gen p ε₁ ε₃ c 1 a b) =
    transposeSign R p b a • (gen p ε₁ ε₃ c 1 b a + (ε₃ * (ε₁ * c - 1)) • T (𝕜 := R) (gen p ε₁ ε₃ c 0 b a)) := by
  rw [conj_symm_gen, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
  simp [smul_add, smul_comm (transposeSign R p b a)]

/-- The square of the inverse conjugation is the parity automorphism. -/
theorem conj_symm_conj_symm (x : MatW1Inf p R ε₁ ε₃ c) : (conj p ε₁ ε₃ c).symm ((conj p ε₁ ε₃ c).symm x) =
    proj (𝕜 := R) .even x - proj (𝕜 := R) .odd x := by
  rw [conj_symm_apply x, VertexAlgEquiv.symm_apply_apply]

/-- The vector `preStress` in terms of the formula `stressOf`. -/
theorem preStress_eq_stressOf (ε₁ ε₃ c : R) :
    preStress p ε₁ ε₃ c = stressOf p ε₁ ε₃ c (gen p ε₁ ε₃ c 0) (gen p ε₁ ε₃ c 1) := rfl

/-- The conjugation preserves the vector `preStress`. -/
theorem conj_preStress : conj p ε₁ ε₃ c (preStress p ε₁ ε₃ c) = preStress p ε₁ ε₃ c := by
  -- the supertrace of a transposed matrix, and of the square of a transposed matrix
  have ht (x : I → I → MatW1Inf p R ε₁ ε₃ c) :
      matTrace R p (fun a b => transposeSign R p a b • x b a) = matTrace R p x := by
    simp only [matTrace, transposeSign_self, one_smul]
  have ht' (x : I → I → MatW1Inf p R ε₁ ε₃ c) :
      matTrace R p (fun a b => -(transposeSign R p a b • x b a)) = -matTrace R p x := by
    simp only [matTrace, transposeSign_self, one_smul, smul_neg, Finset.sum_neg_distrib]
  have hxx (x : I → I → MatW1Inf p R ε₁ ε₃ c) : matTrace R p (matMul R (fun a b => -(transposeSign R p a b • x b a))
      fun a b => -(transposeSign R p a b • x b a)) = matTrace R p (matMul R x x) := by
    refine Eq.trans (Finset.sum_congr rfl fun a _ => congrArg _ (Finset.sum_congr rfl fun e _ => ?_))
      (supertrace_swap (p := p) fun a b => prod (𝕜 := R) (-1) (x a b) (x b a))
    rw [map_neg, map_neg, LinearMap.neg_apply, neg_neg, map_smul, map_smul, LinearMap.smul_apply, smul_smul,
      transposeSign_mul_symm, sgn_eq, Parity.add_comm (p a)]
  have h0 : (fun a b => conjHom p ε₁ ε₃ c (gen p ε₁ ε₃ c 0 a b)) = _ := funext fun a => funext (conj_gen_zero a)
  have h1 : (fun a b => conjHom p ε₁ ε₃ c (gen p ε₁ ε₃ c 1 a b)) = _ := funext fun a => funext (conj_gen_one a)
  refine (map_stressOf (isVertexHom_of_hom (conjHom p ε₁ ε₃ c)) ε₁ ε₃ c (gen p ε₁ ε₃ c 0) (gen p ε₁ ε₃ c 1)).trans
    ((congrArg₂ (stressOf p ε₁ ε₃ c) h0 h1).trans ?_)
  rw [preStress_eq_stressOf, stressOf, stressOf, hxx, ht', ht fun a b => gen p ε₁ ε₃ c 1 a b +
    (ε₃ * (ε₁ * c - 1)) • T (𝕜 := R) (gen p ε₁ ε₃ c 0 a b), matTrace_add, matTrace_smul, ← map_matTrace (T (𝕜 := R)),
    map_neg]
  linear_combination (norm := module) (-(ε₃ * (ε₁ * c - 1))) • two_mul_ratHalf (R := R) •
    T (𝕜 := R) (matTrace R p (gen p ε₁ ε₃ c 0))

/-- **The conjugation preserves the conformal vector.** -/
theorem conj_virasoro {e : R} (he : eps₂ p ε₁ ε₃ * e = 1) :
    conj p ε₁ ε₃ c (virasoro c he).omega = (virasoro (p := p) c he).omega := by
  rw [virasoro_omega, map_smul, conj_preStress]

/-- The conjugation commutes with the change of the index set. -/
theorem conj_indexMap {J : Type*} [DecidableEq J] [Fintype J] [Nontrivial J] {q : J → Parity} (ι : J ↪ I)
    (hι : ∀ j, p (ι j) = q j) (x : MatW1Inf q R ε₁ ε₃ c) :
    conj p ε₁ ε₃ c (indexMap ι hι x) = indexMap ι hι (conj q ε₁ ε₃ c x) := by
  have h : (conjHom p ε₁ ε₃ c).comp (indexMap ι hι) = (indexMap ι hι).comp (conjHom q ε₁ ε₃ c) :=
    hom_ext fun s a b => by
      have hτ : transposeSign R p (ι a) (ι b) = transposeSign R q a b := by simp only [transposeSign, hι]
      have hg (r : ℕ) (a b : J) : (indexMap ι hι).toLinearMap (gen q ε₁ ε₃ c r a b) = gen p ε₁ ε₃ c r (ι a) (ι b) :=
        indexMap_gen ι hι r a b
      have h1 := map_conjFamily (p := q) (isVertexHom_of_hom (indexMap ι hι)) ε₃ (ε₁ * c) (gen q ε₁ ε₃ c) s a b
      change conjHom p ε₁ ε₃ c (indexMap ι hι (gen q ε₁ ε₃ c s a b)) =
        indexMap ι hι (conjHom q ε₁ ε₃ c (gen q ε₁ ε₃ c s a b))
      rw [indexMap_gen, conjHom_gen, conjHom_gen]
      refine Eq.trans ?_ h1.symm
      simp only [conjFamily, RectangularW.conjFamily, hτ, hg, RingHom.id_apply]
  exact DFunLike.congr_fun h x

end Conjugation

/-! ### The conjugation and the coproduct -/

section ConjCoproduct

variable {ε₁ ε₃ c₁ c₂ : R}

/-- The two sides of `coprod_conj` agree if `ε₃` is not a zero divisor on the tensor product. -/
private theorem coprod_conj_of_isSMulRegular
    (hε : IsSMulRegular (MatW1Inf p R ε₁ ε₃ c₁ ⊗[R] MatW1Inf p R ε₁ ε₃ c₂) ε₃) :
    (coprod p ε₁ ε₃ c₁ c₂).comp (conjHom p ε₁ ε₃ (c₁ + c₂)) =
      (tensorHom (conjHom p ε₁ ε₃ c₁) (conjHom p ε₁ ε₃ c₂)).comp ((superTensorComm R _ _).comp
        ((coprod p ε₁ ε₃ c₂ c₁).comp (castC ε₁ ε₃ (add_comm c₁ c₂)))) := by
  have h0 : ∀ (c : R) (a b : I), conjHom p ε₁ ε₃ c (gen p ε₁ ε₃ c 0 a b) =
      -(transposeSign R p a b • gen p ε₁ ε₃ c 0 b a) := fun c a b => conj_gen_zero a b
  have h1 : ∀ (c : R) (a b : I), conjHom p ε₁ ε₃ c (gen p ε₁ ε₃ c 1 a b) = transposeSign R p a b •
      (gen p ε₁ ε₃ c 1 b a + (ε₃ * (ε₁ * c - 1)) • T (𝕜 := R) (gen p ε₁ ε₃ c 0 b a)) := fun c a b => conj_gen_one a b
  refine hom_ext_of_low hε (fun a b => ?_) fun a b _ => ?_
  · simp only [hom_comp_apply]
    rw [h0, map_neg, map_smul, coprod_gen_zero, castC_gen, coprod_gen_zero]
    simp only [map_add, superTensorComm_tmul_vac, superTensorComm_vac_tmul, tensorHom_tmul, VertexAlgHom.map_vac, h0,
      TensorProduct.neg_tmul, TensorProduct.tmul_neg, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
    module
  · -- the signs in the sums over the inner index
    have hS : tensorHom (conjHom p ε₁ ε₃ c₁) (conjHom p ε₁ ε₃ c₂) (superTensorComm R _ _
        (∑ e, gen p ε₁ ε₃ c₂ 0 a e ⊗ₜ[R] gen p ε₁ ε₃ c₁ 0 e b)) =
          transposeSign R p a b • ∑ e, gen p ε₁ ε₃ c₁ 0 b e ⊗ₜ[R] gen p ε₁ ε₃ c₂ 0 e a := by
      simp only [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [superTensorComm_tmul (gen_homog 0 a e) (gen_homog 0 e b), map_smul, tensorHom_tmul, h0, h0,
        TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_neg, TensorProduct.smul_tmul_smul, smul_smul,
        mul_comm (transposeSign R p e b), koszulSign_mul_transposeSign]
    simp only [hom_comp_apply]
    rw [h1, map_smul, map_add, map_smul, VertexAlgHom.map_T, coprod_gen_one, coprod_gen_zero, castC_gen, coprod_gen_one]
    simp only [map_add, map_sub, map_smul, hS, superTensorComm_tmul_vac, superTensorComm_vac_tmul, tensorHom_tmul,
      VertexAlgHom.map_vac, h0, h1, VertexAlgHom.map_T, TensorProduct.neg_tmul, TensorProduct.add_tmul,
      TensorProduct.tmul_add, map_neg, T_tmul, T_vac, TensorProduct.tmul_zero, TensorProduct.zero_tmul,
      ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
    module

/-- **The conjugation exchanges the factors of the coproduct**, for all parameters: if `Δx = ∑ y ⊗ z` for the parameters
`c₂`, `c₁`, with vectors `y` and `z` that are even or odd, then `Δ(conj x) = ∑ (-1)^{|y||z|} conj z ⊗ conj y`. -/
theorem coprod_conj : (coprod p ε₁ ε₃ c₁ c₂).comp (conjHom p ε₁ ε₃ (c₁ + c₂)) =
    (tensorHom (conjHom p ε₁ ε₃ c₁) (conjHom p ε₁ ε₃ c₂)).comp ((superTensorComm R _ _).comp
      ((coprod p ε₁ ε₃ c₂ c₁).comp (castC ε₁ ε₃ (add_comm c₁ c₂)))) := by
  refine hom_ext fun s a b => ?_
  -- the identity over the polynomial ring of the parameters
  have := Module.Free.of_basis (basis (p := p) (ε₁ := MatPar₃.e₁) (ε₃ := MatPar₃.e₃) (c := MatPar₃.c 0))
  have h := DFunLike.congr_fun (coprod_conj_of_isSMulRegular (p := p) (ε₁ := MatPar₃.e₁) (ε₃ := MatPar₃.e₃)
    (c₁ := MatPar₃.c 0) (c₂ := MatPar₃.c 1) (IsSMulRegular.lTensor _ (isSMulRegular MatPar₃.isSMulRegular_e₃)))
    (gen p _ _ _ s a b)
  -- specialization of the parameters
  let f := MatPar₃.hom ε₁ ε₃ ![c₁, c₂, 0]
  have h₁ : f MatPar₃.e₁ = ε₁ := MatPar₃.hom_e₁ _ _ _
  have h₃ : f MatPar₃.e₃ = ε₃ := MatPar₃.hom_e₃ _ _ _
  have hc₁ : f (MatPar₃.c 0) = c₁ := MatPar₃.hom_c _ _ _ 0
  have hc₂ : f (MatPar₃.c 1) = c₂ := MatPar₃.hom_c _ _ _ 1
  have hmap : ∀ z, TensorProduct.map (map (p := p) f h₁ h₃ hc₁) (map (p := p) f h₁ h₃ hc₂)
      (tensorHom (conjHom p _ _ _) (conjHom p _ _ _) (superTensorComm MatPar₃ _ _ z)) =
      tensorHom (conjHom p ε₁ ε₃ c₁) (conjHom p ε₁ ε₃ c₂) (superTensorComm R _ _
        (TensorProduct.map (map (p := p) f h₁ h₃ hc₂) (map (p := p) f h₁ h₃ hc₁) z)) := fun z => by
    rw [← map_superTensorComm (map_proj f h₁ h₃ hc₂) (map_proj f h₁ h₃ hc₁)]
    generalize superTensorComm MatPar₃ _ _ z = w
    induction w using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y =>
      rw [tensorHom_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul, tensorHom_tmul]
      exact congrArg₂ _ (map_conj f h₁ h₃ hc₁ x) (map_conj f h₁ h₃ hc₂ y)
  have h' := congrArg (TensorProduct.map (map (p := p) f h₁ h₃ hc₁) (map (p := p) f h₁ h₃ hc₂)) h
  simp only [hom_comp_apply] at h' ⊢
  rw [map_coprod, hmap, map_coprod, castC_gen, map_gen] at h'
  rw [castC_gen]
  refine Eq.trans ?_ h'
  exact congrArg _ ((congrArg (conjHom p ε₁ ε₃ (c₁ + c₂)) (map_gen f h₁ h₃ _ s a b).symm).trans
    (map_conj f h₁ h₃ _ _).symm)

end ConjCoproduct

/-! ### The coproduct of the conformal vector -/

section Stress

variable (ε₁ ε₃ c₁ c₂ : R)

/-- The generators of the first factor of the tensor product of two algebras. -/
private def fstGen (s : ℕ) (a b : I) : MatW1Inf p R ε₁ ε₃ c₁ ⊗[R] MatW1Inf p R ε₁ ε₃ c₂ :=
  gen p ε₁ ε₃ c₁ s a b ⊗ₜ vac (𝕜 := R)

/-- The generators of the second factor of the tensor product of two algebras. -/
private def sndGen (s : ℕ) (a b : I) : MatW1Inf p R ε₁ ε₃ c₁ ⊗[R] MatW1Inf p R ε₁ ε₃ c₂ :=
  vac (𝕜 := R) ⊗ₜ gen p ε₁ ε₃ c₂ s a b

/-- The generators of weight one of the two factors supercommute. -/
private theorem fstGen_sndGen (a b a' b' : I) :
    prod (𝕜 := R) (-1) (fstGen (p := p) ε₁ ε₃ c₁ c₂ 0 a b) (sndGen ε₁ ε₃ c₁ c₂ 0 a' b') =
      Parity.koszulSign R (p a + p b) (p a' + p b') •
        prod (𝕜 := R) (-1) (sndGen ε₁ ε₃ c₁ c₂ 0 a' b') (fstGen ε₁ ε₃ c₁ c₂ 0 a b) := by
  rw [fstGen, sndGen, prod_right_of_homogeneous (-1) _ (gen_homog 0 a b) (gen_homog 0 a' b'), prod_neg_one_vac,
    smul_smul, Parity.koszulSign_comm, Parity.koszulSign_mul_self, one_smul, ← tmul_eq_prod]

/-- The coproducts of the generators of weight one. -/
private theorem coprod_zero_eq : (fun a b => coprod p ε₁ ε₃ c₁ c₂ (gen p ε₁ ε₃ (c₁ + c₂) 0 a b)) =
    fun a b => fstGen ε₁ ε₃ c₁ c₂ 0 a b + sndGen ε₁ ε₃ c₁ c₂ 0 a b :=
  funext fun a => funext (coprod_gen_zero p ε₁ ε₃ c₁ c₂ a)

/-- The coproducts of the generators of weight two, with a product of matrices in the place of the sum. -/
private theorem coprod_one_eq : (fun a b => coprod p ε₁ ε₃ c₁ c₂ (gen p ε₁ ε₃ (c₁ + c₂) 1 a b)) = fun a b =>
    fstGen ε₁ ε₃ c₁ c₂ 1 a b + sndGen ε₁ ε₃ c₁ c₂ 1 a b -
      (ε₁ * ε₃ * c₁) • T (𝕜 := R) (sndGen ε₁ ε₃ c₁ c₂ 0 a b) +
        ε₁ • matMul R (fstGen ε₁ ε₃ c₁ c₂ 0) (sndGen ε₁ ε₃ c₁ c₂ 0) a b := by
  funext a b
  rw [coprod_gen_one, matMul]
  simp only [fstGen, sndGen, ← tmul_eq_prod, T_tmul, T_vac, TensorProduct.zero_tmul, zero_add]

/-- **The coproduct of the conformal vector**, for the multiple `P = ε₂T`. -/
theorem coprod_preStress : coprod p ε₁ ε₃ c₁ c₂ (preStress p ε₁ ε₃ (c₁ + c₂)) =
    preStress p ε₁ ε₃ c₁ ⊗ₜ vac (𝕜 := R) + vac (𝕜 := R) ⊗ₜ preStress p ε₁ ε₃ c₂ +
      (ratHalf R * (ε₁ * ε₃ * c₂)) • (T (𝕜 := R) (matTrace R p (gen p ε₁ ε₃ c₁ 0)) ⊗ₜ[R] vac (𝕜 := R)) -
      (ratHalf R * (ε₁ * ε₃ * c₁)) • (vac (𝕜 := R) ⊗ₜ[R] T (𝕜 := R) (matTrace R p (gen p ε₁ ε₃ c₂ 0))) := by
  have hl : T (𝕜 := R) (matTrace R p (gen p ε₁ ε₃ c₁ 0)) ⊗ₜ[R] vac (𝕜 := R) =
      T (𝕜 := R) (matTrace R p (fstGen ε₁ ε₃ c₁ c₂ 0)) :=
    ((tensorInl R _ _).map_T _).trans (congrArg _ (map_matTrace (tensorInl R _ _).toLinearMap _))
  have hr : vac (𝕜 := R) ⊗ₜ[R] T (𝕜 := R) (matTrace R p (gen p ε₁ ε₃ c₂ 0)) =
      T (𝕜 := R) (matTrace R p (sndGen ε₁ ε₃ c₁ c₂ 0)) :=
    ((tensorInr R _ _).map_T _).trans (congrArg _ (map_matTrace (tensorInr R _ _).toLinearMap _))
  have hl' : preStress p ε₁ ε₃ c₁ ⊗ₜ[R] vac (𝕜 := R) = stressOf p ε₁ ε₃ c₁ _ (fstGen ε₁ ε₃ c₁ c₂ 1) :=
    map_stressOf (isVertexHom_of_hom (tensorInl R _ _)) ε₁ ε₃ c₁ _ _
  have hr' : vac (𝕜 := R) ⊗ₜ[R] preStress p ε₁ ε₃ c₂ = stressOf p ε₁ ε₃ c₂ _ (sndGen ε₁ ε₃ c₁ c₂ 1) :=
    map_stressOf (isVertexHom_of_hom (tensorInr R _ _)) ε₁ ε₃ c₂ _ _
  rw [hl, hr, hl', hr']
  exact (map_stressOf (isVertexHom_of_hom (coprod p ε₁ ε₃ c₁ c₂)) ε₁ ε₃ (c₁ + c₂) _ _).trans
    ((congrArg₂ (stressOf p ε₁ ε₃ (c₁ + c₂)) (coprod_zero_eq ε₁ ε₃ c₁ c₂) (coprod_one_eq ε₁ ε₃ c₁ c₂)).trans
      (stressOf_coprod (fstGen_sndGen ε₁ ε₃ c₁ c₂) ε₁ ε₃ c₁ c₂ _ _))

end Stress

/-! ### The duality -/

section Duality

variable {ε₁ ε₂ ε₃ c c' κ κ' : R}

/-- The normally ordered products of two currents in the two orders differ by a sign and a derivative:
`x₍₋₁₎y = (-1)^{|x||y|} y₍₋₁₎x + ∂(x₍₀₎y)`. -/
theorem gen_normal_comm (a b x y : I) : prod (𝕜 := R) (-1) (gen p ε₁ ε₃ c 0 a b) (gen p ε₁ ε₃ c 0 x y) =
    Parity.koszulSign R (p a + p b) (p x + p y) •
        prod (𝕜 := R) (-1) (gen p ε₁ ε₃ c 0 x y) (gen p ε₁ ε₃ c 0 a b) +
      T (𝕜 := R) (triSign R p a b x • (dl R x b • gen p ε₁ ε₃ c 0 a y - dl R a y • gen p ε₁ ε₃ c 0 x b)) := by
  have H := gen_matrixOPE (p := p) (ε₁ := ε₁) (ε₃ := ε₃) (c := c)
  rw [prod_neg_one_comm_of_homogeneous (gen_homog 0 a b) (gen_homog 0 x y) (H.one_top 0 a b x y)
    fun n hn => H.one_gt (by omega) a b x y, H.one_zero]

/-- The conjugation of the square of the matrix of the currents, for the entries off the diagonal:
`conj (u₀u₀)^{ab} = τ(a,b) ((u₀u₀)^{ba} - (K₁ - K₂) ∂u₀^{ba})`. -/
private theorem conj_matMul_gen {a b : I} (hab : a ≠ b) :
    conjHom p ε₁ ε₃ c (matMul R (gen p ε₁ ε₃ c 0) (gen p ε₁ ε₃ c 0) a b) = transposeSign R p a b •
      (matMul R (gen p ε₁ ε₃ c 0) (gen p ε₁ ε₃ c 0) b a - sdim R p • T (𝕜 := R) (gen p ε₁ ε₃ c 0 b a)) := by
  have h0 (a b : I) : conjHom p ε₁ ε₃ c (gen p ε₁ ε₃ c 0 a b) = -(transposeSign R p a b • gen p ε₁ ε₃ c 0 b a) :=
    conj_gen_zero a b
  have h (e : I) : conjHom p ε₁ ε₃ c (prod (𝕜 := R) (-1) (gen p ε₁ ε₃ c 0 a e) (gen p ε₁ ε₃ c 0 e b)) =
      transposeSign R p a b • (prod (𝕜 := R) (-1) (gen p ε₁ ε₃ c 0 b e) (gen p ε₁ ε₃ c 0 e a) -
        sgn R (p e) • T (𝕜 := R) (gen p ε₁ ε₃ c 0 b a)) := by
    -- the signs of the transposition, of the exchange and of the simple pole
    have h1 := koszulSign_mul_transposeSign (R := R) (p := p) a e b
    have h2 := koszulSign_common (R := R) (p := p) e a b
    rw [Parity.add_comm (p a), Parity.add_comm (p e) (p b)] at h1
    rw [VertexAlgHom.map_prod, h0, h0, map_neg, map_neg, LinearMap.neg_apply, neg_neg, map_smul, map_smul,
      LinearMap.smul_apply, gen_normal_comm, dl_ne hab.symm, dl_self, zero_smul, one_smul, zero_sub, map_smul, map_neg]
    linear_combination (norm := module) h1 • prod (𝕜 := R) (-1) (gen p ε₁ ε₃ c 0 b e) (gen p ε₁ ε₃ c 0 e a) +
      (-(sgn R (p e) • h1) + (transposeSign R p a e * transposeSign R p e b * sgn R (p e)) • h2 +
        (triSign R p e a b * transposeSign R p a e * transposeSign R p e b) • sgn_mul_self (R := R) (p e)) •
          T (𝕜 := R) (gen p ε₁ ε₃ c 0 b a)
  rw [matMul, map_sum, Finset.sum_congr rfl fun e _ => h e, ← Finset.smul_sum, Finset.sum_sub_distrib, sum_sgn_smul]
  rfl

/-- **The duality commutes with the conjugation.** -/
theorem dualHom_conj (hκ : κ * ε₃ = ε₁) (hε₃ : IsUnit ε₃) (hK : sdim R p * ε₁ + ε₂ + ε₃ = 0)
    (hc : ε₃ * c = ε₂ * c') (x : MatW1Inf p R ε₁ ε₃ c) :
    dualHom p hκ hε₃ hK hc (conj p ε₁ ε₃ c x) = conj p ε₁ ε₂ c' (dualHom p hκ hε₃ hK hc x) := by
  let D := dualHom p hκ hε₃ hK hc
  have hD0 : ∀ a b, D (gen p ε₁ ε₃ c 0 a b) = dualOne p κ (gen p ε₁ ε₂ c' 0) a b := dualHom_gen_zero hκ hε₃ hK hc
  have hD1 : ∀ a b, D (gen p ε₁ ε₃ c 1 a b) = dualTwo p ε₁ ε₂ κ c' (gen p ε₁ ε₂ c' 0) (gen p ε₁ ε₂ c' 1) a b :=
    dualHom_gen_one hκ hε₃ hK hc
  have h0 : ∀ (ε₃ c : R) (a b : I), conjHom p ε₁ ε₃ c (gen p ε₁ ε₃ c 0 a b) =
      -(transposeSign R p a b • gen p ε₁ ε₃ c 0 b a) := fun ε₃ c a b => conj_gen_zero a b
  have h1 : ∀ (ε₃ c : R) (a b : I), conjHom p ε₁ ε₃ c (gen p ε₁ ε₃ c 1 a b) = transposeSign R p a b •
      (gen p ε₁ ε₃ c 1 b a + (ε₃ * (ε₁ * c - 1)) • T (𝕜 := R) (gen p ε₁ ε₃ c 0 b a)) := fun ε₃ c a b => conj_gen_one a b
  have ht : conjHom p ε₁ ε₂ c' (matTrace R p (gen p ε₁ ε₂ c' 0)) = -matTrace R p (gen p ε₁ ε₂ c' 0) := by
    simp only [matTrace, map_sum, map_smul, h0, transposeSign_self, one_smul, smul_neg, Finset.sum_neg_distrib]
  have h : D.comp (conjHom p ε₁ ε₃ c) = (conjHom p ε₁ ε₂ c').comp D := by
    refine hom_ext_of_low (hε₃.isSMulRegular _) (fun a b => ?_) fun a b hab => ?_
    · change D (conjHom p ε₁ ε₃ c (gen p ε₁ ε₃ c 0 a b)) = conjHom p ε₁ ε₂ c' (D (gen p ε₁ ε₃ c 0 a b))
      rw [h0, map_neg, map_smul, hD0, hD0]
      simp only [dualOne, map_add, map_smul, h0, ht, dl_comm b a]
      linear_combination (norm := module) (-κ) • dl_mul_transposeSign (R := R) (p := p) a b •
        matTrace R p (gen p ε₁ ε₂ c' 0)
    · change D (conjHom p ε₁ ε₃ c (gen p ε₁ ε₃ c 1 a b)) = conjHom p ε₁ ε₂ c' (D (gen p ε₁ ε₃ c 1 a b))
      rw [h1, map_smul, map_add, map_smul, VertexAlgHom.map_T, hD0, hD1, hD1]
      simp only [dualOne, dualTwo, dl_ne hab, dl_ne hab.symm, zero_smul, zero_mul, add_zero, map_add, map_sub, map_smul,
        VertexAlgHom.map_prod, VertexAlgHom.map_T, h0, h1, ht, conj_matMul_gen hab, map_neg, LinearMap.neg_apply,
        neg_neg, LinearMap.smul_apply]
      linear_combination (norm := module) (transposeSign R p a b) • (ε₁ • hc - hK) • T (𝕜 := R) (gen p ε₁ ε₂ c' 0 b a)
  exact DFunLike.congr_fun h x

/-- The duality commutes with the inverse of the conjugation. -/
theorem dualHom_conj_symm (hκ : κ * ε₃ = ε₁) (hε₃ : IsUnit ε₃) (hK : sdim R p * ε₁ + ε₂ + ε₃ = 0)
    (hc : ε₃ * c = ε₂ * c') (x : MatW1Inf p R ε₁ ε₃ c) :
    dualHom p hκ hε₃ hK hc ((conj p ε₁ ε₃ c).symm x) = (conj p ε₁ ε₂ c').symm (dualHom p hκ hε₃ hK hc x) := by
  have h := dualHom_conj hκ hε₃ hK hc ((conj p ε₁ ε₃ c).symm x)
  rw [VertexAlgEquiv.apply_symm_apply] at h
  rw [h, VertexAlgEquiv.symm_apply_apply]

variable (p) in
/-- **The duality followed by the inverse of the conjugation.** The values on the generators of weight one and two are
`dualConjHom_gen_zero` and `dualConjHom_gen_one`. -/
def dualConjHom (hκ : κ * ε₃ = ε₁) (hε₃ : IsUnit ε₃) (hK : sdim R p * ε₁ + ε₂ + ε₃ = 0) (hc : ε₃ * c = ε₂ * c') :
    VertexAlgHom R (MatW1Inf p R ε₁ ε₃ c) (MatW1Inf p R ε₁ ε₂ c') :=
  ((conj p ε₁ ε₂ c').symm.superHom ((conj p ε₁ ε₂ c').symm_proj conj_proj)).comp (dualHom p hκ hε₃ hK hc)

section Values

variable (hκ : κ * ε₃ = ε₁) (hε₃ : IsUnit ε₃) (hK : sdim R p * ε₁ + ε₂ + ε₃ = 0) (hc : ε₃ * c = ε₂ * c')

/-- The homomorphism `dualConjHom` is the duality followed by the inverse of the conjugation. -/
theorem dualConjHom_apply (x : MatW1Inf p R ε₁ ε₃ c) :
    dualConjHom p hκ hε₃ hK hc x = (conj p ε₁ ε₂ c').symm (dualHom p hκ hε₃ hK hc x) := rfl

/-- The value on the field of weight one: `u₀^{ab} ↦ -τ(b,a) (ũ₀ + κ str ũ₀)^{ba}`. -/
theorem dualConjHom_gen_zero (a b : I) : dualConjHom p hκ hε₃ hK hc (gen p ε₁ ε₃ c 0 a b) =
    -(transposeSign R p b a • dualOne p κ (gen p ε₁ ε₂ c' 0) b a) := by
  rw [dualConjHom_apply, ← dualHom_conj_symm, conj_symm_gen_zero, map_neg, map_smul, dualHom_gen_zero]

/-- The value on the field of weight two. -/
theorem dualConjHom_gen_one (a b : I) : dualConjHom p hκ hε₃ hK hc (gen p ε₁ ε₃ c 1 a b) =
    transposeSign R p b a • (dualTwo p ε₁ ε₂ κ c' (gen p ε₁ ε₂ c' 0) (gen p ε₁ ε₂ c' 1) b a +
      (ε₃ * (ε₁ * c - 1)) • T (𝕜 := R) (dualOne p κ (gen p ε₁ ε₂ c' 0) b a)) := by
  rw [dualConjHom_apply, ← dualHom_conj_symm, conj_symm_gen_one, map_smul, map_add, map_smul, VertexAlgHom.map_T,
    dualHom_gen_zero, dualHom_gen_one]

/-- The duality followed by the conjugation, on the field of weight one: `u₀^{ab} ↦ -τ(a,b) (ũ₀ + κ str ũ₀)^{ba}`. -/
theorem conj_dualHom_gen_zero (a b : I) : conj p ε₁ ε₂ c' (dualHom p hκ hε₃ hK hc (gen p ε₁ ε₃ c 0 a b)) =
    -(transposeSign R p a b • dualOne p κ (gen p ε₁ ε₂ c' 0) b a) := by
  rw [← dualHom_conj, conj_gen_zero, map_neg, map_smul, dualHom_gen_zero]

/-- The duality followed by the conjugation, on the field of weight two. -/
theorem conj_dualHom_gen_one (a b : I) : conj p ε₁ ε₂ c' (dualHom p hκ hε₃ hK hc (gen p ε₁ ε₃ c 1 a b)) =
    transposeSign R p a b • (dualTwo p ε₁ ε₂ κ c' (gen p ε₁ ε₂ c' 0) (gen p ε₁ ε₂ c' 1) b a +
      (ε₃ * (ε₁ * c - 1)) • T (𝕜 := R) (dualOne p κ (gen p ε₁ ε₂ c' 0) b a)) := by
  rw [← dualHom_conj, conj_gen_one, map_smul, map_add, map_smul, VertexAlgHom.map_T, dualHom_gen_zero, dualHom_gen_one]

variable (hκ' : κ' * ε₂ = ε₁) (hε₂ : IsUnit ε₂) (hK' : sdim R p * ε₁ + ε₃ + ε₂ = 0) (hc' : ε₂ * c' = ε₃ * c)

/-- **The homomorphism `dualConjHom`, applied twice** with `ε₂` and `ε₃` exchanged, is the parity automorphism. -/
theorem dualConjHom_dualConjHom (x : MatW1Inf p R ε₁ ε₃ c) :
    dualConjHom p hκ' hε₂ hK' hc' (dualConjHom p hκ hε₃ hK hc x) = proj (𝕜 := R) .even x - proj (𝕜 := R) .odd x := by
  rw [dualConjHom_apply, dualConjHom_apply, dualHom_conj_symm, dualHom_dualHom, conj_symm_conj_symm]

/-- **The inverse of `dualConjHom`** is the duality with `ε₂` and `ε₃` exchanged, followed by the conjugation. This is
the composition in one order. -/
theorem dualConjHom_conj_dualHom (x : MatW1Inf p R ε₁ ε₃ c) :
    dualConjHom p hκ' hε₂ hK' hc' (conj p ε₁ ε₂ c' (dualHom p hκ hε₃ hK hc x)) = x := by
  rw [dualConjHom_apply, dualHom_conj, dualHom_dualHom, VertexAlgEquiv.symm_apply_apply]

/-- The composition of `dualConjHom` and its inverse in the other order. -/
theorem conj_dualHom_dualConjHom (x : MatW1Inf p R ε₁ ε₃ c) :
    conj p ε₁ ε₃ c (dualHom p hκ' hε₂ hK' hc' (dualConjHom p hκ hε₃ hK hc x)) = x := by
  rw [dualConjHom_apply, dualHom_conj_symm, dualHom_dualHom, VertexAlgEquiv.apply_symm_apply]

end Values

/-- **The homomorphism `dualConjHom` is compatible with the coproduct.** -/
theorem coprod_dualConjHom {c₁ c₂ c₁' c₂' : R} (hκ : κ * ε₃ = ε₁) (hε₃ : IsUnit ε₃)
    (hK : sdim R p * ε₁ + ε₂ + ε₃ = 0) (h₁ : ε₃ * c₁ = ε₂ * c₁') (h₂ : ε₃ * c₂ = ε₂ * c₂')
    (h₁₂ : ε₃ * (c₁ + c₂) = ε₂ * (c₁' + c₂')) (x : MatW1Inf p R ε₁ ε₃ (c₁ + c₂)) :
    coprod p ε₁ ε₂ c₁' c₂' (dualConjHom p hκ hε₃ hK h₁₂ x) =
      tensorHom (dualConjHom p hκ hε₃ hK h₁) (dualConjHom p hκ hε₃ hK h₂) (coprod p ε₁ ε₃ c₁ c₂ x) := by
  let Δ := coprod p ε₁ ε₂ c₁' c₂'
  -- the matrices of the generators of the two factors, and the values of the formulas for the duality
  let u := fstGen (p := p) ε₁ ε₂ c₁' c₂'
  let v := sndGen (p := p) ε₁ ε₂ c₁' c₂'
  have hu0 (a b : I) : dualOne p κ (gen p ε₁ ε₂ c₁' 0) a b ⊗ₜ[R] vac (𝕜 := R) = dualOne p κ (u 0) a b :=
    map_dualOne (tensorInl R _ _).toLinearMap κ _ a b
  have hv0 (a b : I) : vac (𝕜 := R) ⊗ₜ[R] dualOne p κ (gen p ε₁ ε₂ c₂' 0) a b = dualOne p κ (v 0) a b :=
    map_dualOne (tensorInr R _ _).toLinearMap κ _ a b
  have hu1 (a b : I) : dualTwo p ε₁ ε₂ κ c₁' (gen p ε₁ ε₂ c₁' 0) (gen p ε₁ ε₂ c₁' 1) a b ⊗ₜ[R] vac (𝕜 := R) =
      dualTwo p ε₁ ε₂ κ c₁' (u 0) (u 1) a b := map_dualTwo (isVertexHom_of_hom (tensorInl R _ _)) ε₁ ε₂ κ c₁' _ _ a b
  have hv1 (a b : I) : vac (𝕜 := R) ⊗ₜ[R] dualTwo p ε₁ ε₂ κ c₂' (gen p ε₁ ε₂ c₂' 0) (gen p ε₁ ε₂ c₂' 1) a b =
      dualTwo p ε₁ ε₂ κ c₂' (v 0) (v 1) a b := map_dualTwo (isVertexHom_of_hom (tensorInr R _ _)) ε₁ ε₂ κ c₂' _ _ a b
  have hTu (a b : I) : T (𝕜 := R) (dualOne p κ (gen p ε₁ ε₂ c₁' 0) a b) ⊗ₜ[R] vac (𝕜 := R) =
      T (𝕜 := R) (dualOne p κ (u 0) a b) := by rw [← hu0, T_tmul, T_vac, TensorProduct.tmul_zero, add_zero]
  have hTv (a b : I) : vac (𝕜 := R) ⊗ₜ[R] T (𝕜 := R) (dualOne p κ (gen p ε₁ ε₂ c₂' 0) a b) =
      T (𝕜 := R) (dualOne p κ (v 0) a b) := by rw [← hv0, T_tmul, T_vac, TensorProduct.zero_tmul, zero_add]
  -- the coproducts of the formulas for the duality
  have hΔ0 (a b : I) : Δ (dualOne p κ (gen p ε₁ ε₂ (c₁' + c₂') 0) a b) =
      dualOne p κ (u 0) a b + dualOne p κ (v 0) a b := (map_dualOne Δ.toLinearMap κ _ a b).trans
    ((congrArg (fun x => dualOne p κ x a b) (coprod_zero_eq ε₁ ε₂ c₁' c₂')).trans (dualOne_add κ (u 0) (v 0) a b))
  have hΔ1 (a b : I) := (map_dualTwo (isVertexHom_of_hom Δ) ε₁ ε₂ κ (c₁' + c₂') (gen p ε₁ ε₂ (c₁' + c₂') 0)
    (gen p ε₁ ε₂ (c₁' + c₂') 1) a b).trans ((congrArg₂ (fun x y => dualTwo p ε₁ ε₂ κ (c₁' + c₂') x y a b)
      (coprod_zero_eq ε₁ ε₂ c₁' c₂') (coprod_one_eq ε₁ ε₂ c₁' c₂')).trans
        (dualTwo_coprod (fstGen_sndGen ε₁ ε₂ c₁' c₂') ε₁ ε₂ κ c₁' c₂' (u 1) (v 1) a b))
  have h : Δ.comp (dualConjHom p hκ hε₃ hK h₁₂) =
      (tensorHom (dualConjHom p hκ hε₃ hK h₁) (dualConjHom p hκ hε₃ hK h₂)).comp (coprod p ε₁ ε₃ c₁ c₂) := by
    refine hom_ext_of_low (hε₃.isSMulRegular _) (fun a b => ?_) fun a b _ => ?_
    · rw [hom_comp_apply, hom_comp_apply, dualConjHom_gen_zero, map_neg, map_smul, hΔ0, coprod_gen_zero, map_add,
        tensorHom_tmul, tensorHom_tmul, VertexAlgHom.map_vac, VertexAlgHom.map_vac, dualConjHom_gen_zero,
        dualConjHom_gen_zero, TensorProduct.neg_tmul, TensorProduct.tmul_neg, ← TensorProduct.smul_tmul',
        TensorProduct.tmul_smul, hu0, hv0]
      module
    · have hS : ∑ e, dualConjHom p hκ hε₃ hK h₁ (gen p ε₁ ε₃ c₁ 0 a e) ⊗ₜ[R]
          dualConjHom p hκ hε₃ hK h₂ (gen p ε₁ ε₃ c₂ 0 e b) =
            transposeSign R p b a • matMul R (dualOne p κ (v 0)) (dualOne p κ (u 0)) b a := by
        rw [matMul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [dualConjHom_gen_zero, dualConjHom_gen_zero, TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_neg,
          TensorProduct.smul_tmul_smul, ← hu0, ← hv0, prod_right_of_homogeneous (-1) _
            (dualOne_homog κ (gen_homog 0) e a) (dualOne_homog κ (gen_homog 0) b e), prod_neg_one_vac, smul_smul,
          ← koszulSign_mul_transposeSign b e a, mul_right_comm, Parity.koszulSign_mul_self, one_mul, mul_comm]
      rw [hom_comp_apply, hom_comp_apply, dualConjHom_gen_one, map_smul, map_add, map_smul, VertexAlgHom.map_T, hΔ0,
        show Δ _ = _ from hΔ1 b a, coprod_gen_one]
      simp only [map_add, map_sub, map_smul, map_sum, tensorHom_tmul, VertexAlgHom.map_vac, VertexAlgHom.map_T, hS]
      rw [dualConjHom_gen_one, dualConjHom_gen_one, dualConjHom_gen_zero]
      simp only [map_neg, map_smul, TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.tmul_neg,
        ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, hu1, hv1, hTu, hTv]
      linear_combination (norm := module) (transposeSign R p b a * ε₁) • h₂ • T (𝕜 := R) (dualOne p κ (u 0) b a)
  exact DFunLike.congr_fun h x

/-! ### The duality and the coproduct -/

/-- The identification for equal parameters is the identity. -/
private theorem castC_rfl (x : MatW1Inf p R ε₁ ε₃ c) : castC ε₁ ε₃ (rfl : c = c) x = x := by
  have h : castC (p := p) ε₁ ε₃ (rfl : c = c) = VertexAlgHom.id (𝕜 := R) _ :=
    hom_ext fun s a b => castC_gen _ _ rfl s a b
  exact DFunLike.congr_fun h x

/-- The map `dualConjHom` is compatible with the identification of algebras with equal parameters. -/
private theorem castC_dualConjHom {d d' : R} (hκ : κ * ε₃ = ε₁) (hε₃ : IsUnit ε₃)
    (hK : sdim R p * ε₁ + ε₂ + ε₃ = 0) (hc : ε₃ * c = ε₂ * c') (hd : ε₃ * d = ε₂ * d') (h : c = d) (h' : c' = d')
    (x : MatW1Inf p R ε₁ ε₃ c) :
    castC ε₁ ε₂ h' (dualConjHom p hκ hε₃ hK hc x) = dualConjHom p hκ hε₃ hK hd (castC ε₁ ε₃ h x) := by
  subst h h'
  rw [castC_rfl, castC_rfl]

/-- **The duality exchanges the factors of the coproduct**: if `Δx = ∑ y ⊗ z` for the parameters `c₂`, `c₁`, with
vectors `y` and `z` that are even or odd, then `Δ(D x) = ∑ (-1)^{|y||z|} D z ⊗ D y`. -/
theorem coprod_dualHom {c₁ c₂ c₁' c₂' : R} (hκ : κ * ε₃ = ε₁) (hε₃ : IsUnit ε₃)
    (hK : sdim R p * ε₁ + ε₂ + ε₃ = 0) (h₁ : ε₃ * c₁ = ε₂ * c₁') (h₂ : ε₃ * c₂ = ε₂ * c₂')
    (h₁₂ : ε₃ * (c₁ + c₂) = ε₂ * (c₁' + c₂')) (x : MatW1Inf p R ε₁ ε₃ (c₁ + c₂)) :
    coprod p ε₁ ε₂ c₁' c₂' (dualHom p hκ hε₃ hK h₁₂ x) =
      tensorHom (dualHom p hκ hε₃ hK h₁) (dualHom p hκ hε₃ hK h₂)
        (superTensorComm R _ _ (coprod p ε₁ ε₃ c₂ c₁ (castC ε₁ ε₃ (add_comm c₁ c₂) x))) := by
  have h₂₁ : ε₃ * (c₂ + c₁) = ε₂ * (c₂' + c₁') := by rw [add_comm c₂, h₁₂, add_comm c₁']
  have hD {c c' : R} (hc : ε₃ * c = ε₂ * c') (y : MatW1Inf p R ε₁ ε₃ c) :
      conjHom p ε₁ ε₂ c' (dualConjHom p hκ hε₃ hK hc y) = dualHom p hκ hε₃ hK hc y :=
    (conj p ε₁ ε₂ c').apply_symm_apply _
  have e := DFunLike.congr_fun (coprod_conj (p := p) (ε₁ := ε₁) (ε₃ := ε₂) (c₁ := c₁') (c₂ := c₂'))
    (dualConjHom p hκ hε₃ hK h₁₂ x)
  simp only [hom_comp_apply] at e
  rw [hD, castC_dualConjHom hκ hε₃ hK h₁₂ h₂₁ (add_comm c₁ c₂) (add_comm c₁' c₂'),
    coprod_dualConjHom hκ hε₃ hK h₂ h₁ h₂₁] at e
  have h := map_superTensorComm (dualConjHom p hκ hε₃ hK h₂).map_proj' (dualConjHom p hκ hε₃ hK h₁).map_proj'
    (coprod p ε₁ ε₃ c₂ c₁ (castC ε₁ ε₃ (add_comm c₁ c₂) x))
  rw [e]
  refine (congrArg (tensorHom (conjHom p ε₁ ε₂ c₁') (conjHom p ε₁ ε₂ c₂')) h.symm).trans ?_
  generalize superTensorComm R _ _ (coprod p ε₁ ε₃ c₂ c₁ (castC ε₁ ε₃ (add_comm c₁ c₂) x)) = z
  induction z using TensorProduct.inductionOn with
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul y z => exact congrArg₂ (· ⊗ₜ[R] ·) (hD h₁ y) (hD h₂ z)

end Duality

end MatW1Inf

end RectangularW.Super
