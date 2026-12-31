module

public import RectangularW.Conjugation
public import RectangularW.Coproduct
public import RectangularW.Duality
public import RectangularW.IndexMap

import RectangularW.Generation
import RectangularW.Points
import VertexAlgebraTools.Basic.LowPoles
import Mathlib.RingTheory.Regular.IsSMulRegular
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Relations between conjugation, duality, coproduct and conformal vector

Let `D` be the duality that exchanges the parameters `ε₂` and `ε₃` (`MatW1Inf.dualHom`), and let `P = ε₂T` be the vector
`MatW1Inf.preStress`, a multiple of the conformal vector `T`.

* `MatW1Inf.conj_virasoro`: the conjugation preserves the conformal vector. It commutes with a change of the set of
  matrix indices (`MatW1Inf.conj_indexMap`).
* `MatW1Inf.coprod_conj`: the conjugation exchanges the two factors of the coproduct. If `Δx = ∑ y ⊗ z` for the
  parameters `c₂`, `c₁`, then `Δ(conj x) = ∑ conj z ⊗ conj y` for the parameters `c₁`, `c₂`.
* `MatW1Inf.coprod_preStress`: `ΔP = P ⊗ 1 + 1 ⊗ P + (ε₁ε₃/2)(c₂ ∂tr(u₀) ⊗ 1 - c₁ 1 ⊗ ∂tr(u₀))`.
* `MatW1Inf.dualHom_conj`: the duality commutes with the conjugation.
* `MatW1Inf.coprod_dualConjHom`: the composition `E` of the duality and the conjugation is compatible with the
  coproduct, that is, `Δ(E x) = (E ⊗ E)(Δx)`.
* `MatW1Inf.coprod_dualHom`: the duality exchanges the two factors of the coproduct.

If `ε₂` is a unit as well as `ε₃`, then `D` and `E` are isomorphisms that exchange `ε₂` and `ε₃`. For matrices of size
one the formulas for `E` on the fields of weight one and two (`MatW1Inf.dualConjHom_gen_zero`,
`MatW1Inf.dualConjHom_gen_one`) become those of the transposition of `ε₂` and `ε₃` in the triality of `W_{1+∞}`, which
preserves the current. The library contains no proof of this comparison.

*Proof.* `conj_virasoro` and `coprod_preStress` are calculations with the vector `P`, and `conj_indexMap` is checked
on all generators, where the conjugation is explicit. The other statements are equalities of homomorphisms. It is
enough to compare them on the generators of weight one and two, because these generate the algebra if `ε₃` is a unit.
For `coprod_conj` with arbitrary parameters one proves the identity over the polynomial ring of the parameters, where
`ε₃` is not a zero divisor, and specializes.
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra
open scoped TensorProduct

namespace MatW1Inf

variable {I : Type*} [DecidableEq I] [Fintype I] [Nontrivial I] {R : Type*} [CommRing R] [Algebra ℚ R]

/-! ### The conjugation -/

section Conjugation

variable {ε₁ ε₃ c : R}

/-- The conjugation preserves the vector `preStress`. -/
theorem conj_preStress : conj ε₁ ε₃ c (preStress (I := I) ε₁ ε₃ c) = preStress ε₁ ε₃ c := by
  have h0 (a b : I) : conjHom ε₁ ε₃ c (gen ε₁ ε₃ c 0 a b) = -gen ε₁ ε₃ c 0 b a := conj_gen_zero a b
  have h1 (a b : I) : conjHom ε₁ ε₃ c (gen ε₁ ε₃ c 1 a b) =
    gen ε₁ ε₃ c 1 b a + (ε₃ * (ε₁ * c - 1)) • T (𝕜 := R) (gen ε₁ ε₃ c 0 b a) := conj_gen_one a b
  rw [conj_apply]
  simp only [preStress, map_add, map_sub, map_sum, map_smul, VertexAlgHom.map_prod, VertexAlgHom.map_T, h0, h1, map_neg,
    LinearMap.neg_apply, neg_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.smul_sum]
  rw [Finset.sum_comm (f := fun a b => prod (𝕜 := R) (-1) (gen ε₁ ε₃ c 0 b a) (gen ε₁ ε₃ c 0 a b))]
  have h := two_mul_ratHalf (R := R)
  linear_combination (norm := module)
    (-(ε₃ * (ε₁ * c - 1))) • (congrArg (· • ∑ a : I, T (𝕜 := R) (gen ε₁ ε₃ c 0 a a)) h)

/-- **The conjugation preserves the conformal vector.** -/
theorem conj_virasoro {e : R} (he : eps₂ I ε₁ ε₃ * e = 1) :
    conj ε₁ ε₃ c (virasoro (I := I) c he).omega = (virasoro (I := I) c he).omega := by
  rw [virasoro_omega, map_smul, conj_preStress]

/-- The conjugation commutes with the change of the index set. -/
theorem conj_indexMap {J : Type*} [DecidableEq J] [Fintype J] [Nontrivial J] (ι : J ↪ I) (x : MatW1Inf J R ε₁ ε₃ c) :
    conj ε₁ ε₃ c (indexMap ι x) = indexMap ι (conj ε₁ ε₃ c x) := by
  have h : (conjHom ε₁ ε₃ c).comp (indexMap ι) = (indexMap ι).comp (conjHom ε₁ ε₃ c) := hom_ext fun s a b => by
    change conjHom ε₁ ε₃ c (indexMap ι (gen ε₁ ε₃ c s a b)) = indexMap ι (conjHom ε₁ ε₃ c (gen ε₁ ε₃ c s a b))
    rw [indexMap_gen, conjHom_gen, conjHom_gen]
    refine Eq.trans ?_ (map_conjFamily (isVertexHom_of_hom (indexMap ι)) _ _ _ _ _ _).symm
    simp only [conjFamily, RingHom.id_apply]
    refine congrArg _ (Finset.sum_congr rfl fun p _ => ?_)
    exact congrArg (fun y => _ • ((T (𝕜 := R))^[p.1]) y) (indexMap_gen ι p.2 b a).symm
  exact DFunLike.congr_fun h x

end Conjugation

/-! ### The conjugation and the coproduct -/

section ConjCoproduct

variable {ε₁ ε₃ c₁ c₂ : R}

/-- The two sides of `coprod_conj` agree if `ε₃` is not a zero divisor on the tensor product. -/
private theorem coprod_conj_of_isSMulRegular
    (hε : IsSMulRegular (MatW1Inf I R ε₁ ε₃ c₁ ⊗[R] MatW1Inf I R ε₁ ε₃ c₂) ε₃) :
    (coprod (I := I) ε₁ ε₃ c₁ c₂).comp (conjHom ε₁ ε₃ (c₁ + c₂)) =
      (tensorHom (conjHom ε₁ ε₃ c₁) (conjHom ε₁ ε₃ c₂)).comp ((tensorComm R _ _).comp
        ((coprod ε₁ ε₃ c₂ c₁).comp (castC ε₁ ε₃ (add_comm c₁ c₂)))) := by
  have h0 : ∀ (c : R) (a b : I), conjHom ε₁ ε₃ c (gen ε₁ ε₃ c 0 a b) = -gen ε₁ ε₃ c 0 b a :=
    fun c a b => conj_gen_zero a b
  have h1 : ∀ (c : R) (a b : I), conjHom ε₁ ε₃ c (gen ε₁ ε₃ c 1 a b) =
      gen ε₁ ε₃ c 1 b a + (ε₃ * (ε₁ * c - 1)) • T (𝕜 := R) (gen ε₁ ε₃ c 0 b a) := fun c a b => conj_gen_one a b
  refine hom_ext_of_low hε (fun a b => ?_) fun a b _ => ?_
  · simp only [hom_comp_apply]
    rw [h0, map_neg, coprod_gen_zero, castC_gen, coprod_gen_zero]
    simp only [map_add, tensorComm_tmul, tensorHom_tmul, VertexAlgHom.map_vac, h0, TensorProduct.neg_tmul,
      TensorProduct.tmul_neg]
    module
  · simp only [hom_comp_apply]
    rw [h1, map_add, map_smul, VertexAlgHom.map_T, coprod_gen_one, coprod_gen_zero, castC_gen, coprod_gen_one]
    simp only [map_add, map_sub, map_smul, map_sum, tensorComm_tmul, tensorHom_tmul, VertexAlgHom.map_vac, h0, h1,
      VertexAlgHom.map_T, TensorProduct.neg_tmul, TensorProduct.tmul_neg, TensorProduct.add_tmul,
      TensorProduct.tmul_add, map_neg, T_tmul, T_vac, TensorProduct.tmul_zero, TensorProduct.zero_tmul,
      ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, neg_neg]
    module

/-- **The conjugation exchanges the factors of the coproduct**, for all parameters. -/
theorem coprod_conj : (coprod (I := I) ε₁ ε₃ c₁ c₂).comp (conjHom ε₁ ε₃ (c₁ + c₂)) =
    (tensorHom (conjHom ε₁ ε₃ c₁) (conjHom ε₁ ε₃ c₂)).comp ((tensorComm R _ _).comp
      ((coprod ε₁ ε₃ c₂ c₁).comp (castC ε₁ ε₃ (add_comm c₁ c₂)))) := by
  refine hom_ext fun s a b => ?_
  -- the identity over the polynomial ring of the parameters
  have := Module.Free.of_basis (basis (I := I) (ε₁ := MatPar₃.e₁) (ε₃ := MatPar₃.e₃) (c := MatPar₃.c 0))
  have h := DFunLike.congr_fun (coprod_conj_of_isSMulRegular (I := I) (ε₁ := MatPar₃.e₁) (ε₃ := MatPar₃.e₃)
    (c₁ := MatPar₃.c 0) (c₂ := MatPar₃.c 1) (IsSMulRegular.lTensor _ (isSMulRegular MatPar₃.isSMulRegular_e₃)))
    (gen _ _ _ s a b)
  -- specialization of the parameters
  let f := MatPar₃.hom ε₁ ε₃ ![c₁, c₂, 0]
  have h₁ : f MatPar₃.e₁ = ε₁ := MatPar₃.hom_e₁ _ _ _
  have h₃ : f MatPar₃.e₃ = ε₃ := MatPar₃.hom_e₃ _ _ _
  have hc₁ : f (MatPar₃.c 0) = c₁ := MatPar₃.hom_c _ _ _ 0
  have hc₂ : f (MatPar₃.c 1) = c₂ := MatPar₃.hom_c _ _ _ 1
  have hmap : ∀ z, TensorProduct.map (map (I := I) f h₁ h₃ hc₁) (map (I := I) f h₁ h₃ hc₂)
      (tensorHom (conjHom _ _ _) (conjHom _ _ _) (tensorComm MatPar₃ _ _ z)) =
      tensorHom (conjHom ε₁ ε₃ c₁) (conjHom ε₁ ε₃ c₂) (tensorComm R _ _
        (TensorProduct.map (map (I := I) f h₁ h₃ hc₂) (map (I := I) f h₁ h₃ hc₁) z)) := fun z => by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y =>
      rw [tensorComm_tmul, tensorHom_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul, tensorComm_tmul,
        tensorHom_tmul]
      exact congrArg₂ _ (map_conj f h₁ h₃ hc₁ y) (map_conj f h₁ h₃ hc₂ x)
  have h' := congrArg (TensorProduct.map (map (I := I) f h₁ h₃ hc₁) (map (I := I) f h₁ h₃ hc₂)) h
  simp only [hom_comp_apply] at h' ⊢
  rw [map_coprod, hmap, map_coprod, castC_gen, map_gen] at h'
  rw [castC_gen]
  refine Eq.trans ?_ h'
  exact congrArg _ ((congrArg (conjHom ε₁ ε₃ (c₁ + c₂)) (map_gen f h₁ h₃ _ s a b).symm).trans
    (map_conj f h₁ h₃ _ _).symm)

end ConjCoproduct

/-! ### The coproduct of the conformal vector -/

section Stress

variable (ε₁ ε₃ c₁ c₂ : R)

/-- The vector `preStress` in terms of the formula `stressOf`. -/
theorem preStress_eq_stressOf (ε₁ ε₃ c : R) :
    preStress (I := I) ε₁ ε₃ c = stressOf ε₁ ε₃ c (gen ε₁ ε₃ c 0) (gen ε₁ ε₃ c 1) := rfl

/-- **The coproduct of the conformal vector**, for the multiple `P = ε₂T`. -/
theorem coprod_preStress : coprod ε₁ ε₃ c₁ c₂ (preStress (I := I) ε₁ ε₃ (c₁ + c₂)) =
    preStress ε₁ ε₃ c₁ ⊗ₜ vac (𝕜 := R) + vac (𝕜 := R) ⊗ₜ preStress ε₁ ε₃ c₂ +
      (ratHalf R * (ε₁ * ε₃ * c₂)) • (T (𝕜 := R) (matTrace (gen ε₁ ε₃ c₁ 0)) ⊗ₜ[R] vac (𝕜 := R)) -
      (ratHalf R * (ε₁ * ε₃ * c₁)) • (vac (𝕜 := R) ⊗ₜ[R] T (𝕜 := R) (matTrace (gen ε₁ ε₃ c₂ 0))) := by
  have hh := two_mul_ratHalf (R := R)
  -- products of the images of the currents
  have h : ∀ a b : I, prod (𝕜 := R) (-1) (coprod ε₁ ε₃ c₁ c₂ (gen ε₁ ε₃ (c₁ + c₂) 0 a b))
      (coprod ε₁ ε₃ c₁ c₂ (gen ε₁ ε₃ (c₁ + c₂) 0 b a)) =
      prod (𝕜 := R) (-1) (gen ε₁ ε₃ c₁ 0 a b) (gen ε₁ ε₃ c₁ 0 b a) ⊗ₜ vac (𝕜 := R) +
        vac (𝕜 := R) ⊗ₜ prod (𝕜 := R) (-1) (gen ε₁ ε₃ c₂ 0 a b) (gen ε₁ ε₃ c₂ 0 b a) +
          (gen ε₁ ε₃ c₁ 0 a b ⊗ₜ[R] gen ε₁ ε₃ c₂ 0 b a + gen ε₁ ε₃ c₁ 0 b a ⊗ₜ[R] gen ε₁ ε₃ c₂ 0 a b) := fun a b => by
    rw [coprod_gen_zero, coprod_gen_zero, prod_neg_one_primitive]
  have hs : ∑ a : I, ∑ b : I, (gen ε₁ ε₃ c₁ 0 a b ⊗ₜ[R] gen ε₁ ε₃ c₂ 0 b a +
      gen ε₁ ε₃ c₁ 0 b a ⊗ₜ[R] gen ε₁ ε₃ c₂ 0 a b) =
        (2 : R) • ∑ a : I, ∑ b : I, gen ε₁ ε₃ c₁ 0 a b ⊗ₜ[R] gen ε₁ ε₃ c₂ 0 b a := by
    simp only [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun a b => gen ε₁ ε₃ c₁ 0 b a ⊗ₜ[R] gen ε₁ ε₃ c₂ 0 a b), two_smul]
  have hP : coprod ε₁ ε₃ c₁ c₂ (preStress (I := I) ε₁ ε₃ (c₁ + c₂)) =
      ∑ a, coprod ε₁ ε₃ c₁ c₂ (gen (I := I) ε₁ ε₃ (c₁ + c₂) 1 a a) -
        (ratHalf R * ε₁) • ∑ a, ∑ b, prod (𝕜 := R) (-1) (coprod ε₁ ε₃ c₁ c₂ (gen (I := I) ε₁ ε₃ (c₁ + c₂) 0 a b))
          (coprod ε₁ ε₃ c₁ c₂ (gen ε₁ ε₃ (c₁ + c₂) 0 b a)) +
        (ratHalf R * (ε₃ * (ε₁ * (c₁ + c₂) - 1))) • T (𝕜 := R) (∑ a, coprod ε₁ ε₃ c₁ c₂ (gen ε₁ ε₃ (c₁ + c₂) 0 a a)) :=
          by
    simp only [preStress, map_add, map_sub, map_sum, map_smul, VertexAlgHom.map_prod, VertexAlgHom.map_T]
  have h1 : ∑ a, coprod ε₁ ε₃ c₁ c₂ (gen (I := I) ε₁ ε₃ (c₁ + c₂) 1 a a) =
      matTrace (gen (I := I) ε₁ ε₃ c₁ 1) ⊗ₜ[R] vac (𝕜 := R) + vac (𝕜 := R) ⊗ₜ[R] matTrace (gen ε₁ ε₃ c₂ 1) -
        (ε₁ * ε₃ * c₁) • (vac (𝕜 := R) ⊗ₜ[R] T (𝕜 := R) (matTrace (gen ε₁ ε₃ c₂ 0))) +
          ε₁ • ∑ a : I, ∑ b : I, gen ε₁ ε₃ c₁ 0 a b ⊗ₜ[R] gen ε₁ ε₃ c₂ 0 b a := by
    simp only [coprod_gen_one, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum, matTrace, map_sum,
      TensorProduct.sum_tmul, TensorProduct.tmul_sum]
  have h2 : ∑ a, ∑ b, prod (𝕜 := R) (-1) (coprod ε₁ ε₃ c₁ c₂ (gen (I := I) ε₁ ε₃ (c₁ + c₂) 0 a b))
      (coprod ε₁ ε₃ c₁ c₂ (gen ε₁ ε₃ (c₁ + c₂) 0 b a)) =
      matTrace (matMul R (gen (I := I) ε₁ ε₃ c₁ 0) (gen ε₁ ε₃ c₁ 0)) ⊗ₜ[R] vac (𝕜 := R) +
        vac (𝕜 := R) ⊗ₜ[R] matTrace (matMul R (gen (I := I) ε₁ ε₃ c₂ 0) (gen ε₁ ε₃ c₂ 0)) +
          (2 : R) • ∑ a : I, ∑ b : I, gen ε₁ ε₃ c₁ 0 a b ⊗ₜ[R] gen ε₁ ε₃ c₂ 0 b a := by
    rw [← hs]
    simp only [h, Finset.sum_add_distrib, TensorProduct.sum_tmul, TensorProduct.tmul_sum, matTrace, matMul]
  have h3 : ∑ a, coprod ε₁ ε₃ c₁ c₂ (gen (I := I) ε₁ ε₃ (c₁ + c₂) 0 a a) =
      matTrace (gen (I := I) ε₁ ε₃ c₁ 0) ⊗ₜ[R] vac (𝕜 := R) + vac (𝕜 := R) ⊗ₜ[R] matTrace (gen ε₁ ε₃ c₂ 0) := by
    simp only [coprod_gen_zero, Finset.sum_add_distrib, matTrace, TensorProduct.sum_tmul, TensorProduct.tmul_sum]
  rw [hP, h1, h2, h3, map_add, T_tmul, T_tmul, T_vac, T_vac, TensorProduct.tmul_zero, TensorProduct.zero_tmul, add_zero,
    zero_add, preStress_eq_stressOf, preStress_eq_stressOf, stressOf, stressOf]
  simp only [TensorProduct.add_tmul, TensorProduct.sub_tmul, TensorProduct.tmul_add, TensorProduct.tmul_sub,
    ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  linear_combination (norm := module) (-(ε₁ • hh)) • ∑ a : I, ∑ b : I, gen ε₁ ε₃ c₁ 0 a b ⊗ₜ[R] gen ε₁ ε₃ c₂ 0 b a +
    ((ε₁ * ε₃ * c₁) • hh) • (vac (𝕜 := R) ⊗ₜ[R] T (𝕜 := R) (matTrace (gen (I := I) ε₁ ε₃ c₂ 0)))

end Stress

/-! ### The duality -/

section Duality

variable {ε₁ ε₂ ε₃ c c' κ : R}

/-- The normally ordered products of two currents in the two orders differ by a derivative:
`x₍₋₁₎y = y₍₋₁₎x + ∂(x₍₀₎y)`. -/
theorem gen_normal_comm (a b x y : I) :
    prod (𝕜 := R) (-1) (gen ε₁ ε₃ c 0 a b) (gen ε₁ ε₃ c 0 x y) =
      prod (𝕜 := R) (-1) (gen ε₁ ε₃ c 0 x y) (gen ε₁ ε₃ c 0 a b) +
        T (𝕜 := R) (dl R x b • gen ε₁ ε₃ c 0 a y - dl R a y • gen ε₁ ε₃ c 0 x b) := by
  have H := gen_matrixOPE (I := I) (ε₁ := ε₁) (ε₃ := ε₃) (c := c)
  rw [prod_neg_one_comm (H.one_top 0 a b x y) fun n hn => H.one_gt (by omega) a b x y, H.one_zero]

/-- **The duality commutes with the conjugation.** -/
theorem dualHom_conj (hκ : κ * ε₃ = ε₁) (hε₃ : IsUnit ε₃) (hK : Fintype.card I * ε₁ + ε₂ + ε₃ = 0)
    (hc : ε₃ * c = ε₂ * c') (x : MatW1Inf I R ε₁ ε₃ c) :
    dualHom I hκ hε₃ hK hc (conj ε₁ ε₃ c x) = conj ε₁ ε₂ c' (dualHom I hκ hε₃ hK hc x) := by
  let D := dualHom I hκ hε₃ hK hc
  have hD0 : ∀ a b, D (gen ε₁ ε₃ c 0 a b) = dualOne κ (gen ε₁ ε₂ c' 0) a b := dualHom_gen_zero hκ hε₃ hK hc
  have hD1 : ∀ a b, D (gen ε₁ ε₃ c 1 a b) = dualTwo ε₁ ε₂ κ c' (gen ε₁ ε₂ c' 0) (gen ε₁ ε₂ c' 1) a b :=
    dualHom_gen_one hκ hε₃ hK hc
  have h0 : ∀ (ε₃ c : R) (a b : I), conjHom ε₁ ε₃ c (gen ε₁ ε₃ c 0 a b) = -gen ε₁ ε₃ c 0 b a :=
    fun ε₃ c a b => conj_gen_zero a b
  have h1 : ∀ (ε₃ c : R) (a b : I), conjHom ε₁ ε₃ c (gen ε₁ ε₃ c 1 a b) =
      gen ε₁ ε₃ c 1 b a + (ε₃ * (ε₁ * c - 1)) • T (𝕜 := R) (gen ε₁ ε₃ c 0 b a) := fun ε₃ c a b => conj_gen_one a b
  have ht : ∀ ε₃ c : R, conjHom ε₁ ε₃ c (matTrace (gen (I := I) ε₁ ε₃ c 0)) = -matTrace (gen ε₁ ε₃ c 0) :=
    fun ε₃ c => by simp only [matTrace, map_sum, h0, Finset.sum_neg_distrib]
  have h : ((D.comp (conjHom ε₁ ε₃ c)).toLinearMap : MatW1Inf I R ε₁ ε₃ c →ₗ[R] _) =
      ((conjHom ε₁ ε₂ c').comp D).toLinearMap := by
    refine isVertexHom_ext_of_low (isVertexHom_of_hom _) (isVertexHom_of_hom _) (hε₃.isSMulRegular _) (fun a b => ?_)
      fun a b hab => ?_
    · change D (conjHom ε₁ ε₃ c (gen ε₁ ε₃ c 0 a b)) = conjHom ε₁ ε₂ c' (D (gen ε₁ ε₃ c 0 a b))
      rw [h0, map_neg, hD0, hD0]
      simp only [dualOne, map_add, map_smul, h0, ht, dl_comm b a]
      module
    · change D (conjHom ε₁ ε₃ c (gen ε₁ ε₃ c 1 a b)) = conjHom ε₁ ε₂ c' (D (gen ε₁ ε₃ c 1 a b))
      -- the square of the matrix of weight one
      have hxx : conjHom ε₁ ε₂ c' (matMul R (gen ε₁ ε₂ c' 0) (gen ε₁ ε₂ c' 0) a b) =
          matMul R (gen ε₁ ε₂ c' 0) (gen ε₁ ε₂ c' 0) b a -
            (Fintype.card I : R) • T (𝕜 := R) (gen ε₁ ε₂ c' 0 b a) := by
        simp only [matMul, map_sum, VertexAlgHom.map_prod, h0, map_neg, LinearMap.neg_apply, neg_neg]
        rw [Finset.sum_congr rfl fun e _ => gen_normal_comm e a b e]
        simp only [dl_ne hab.symm, dl_self, zero_smul, one_smul, zero_sub, map_neg, Finset.sum_add_distrib,
          Finset.sum_const, Finset.card_univ]
        rw [← Nat.cast_smul_eq_nsmul R]
        module
      rw [h1, map_add, map_smul, VertexAlgHom.map_T, hD0, hD1, hD1]
      simp only [dualOne, dualTwo, dl_ne hab, dl_ne hab.symm, zero_smul, zero_mul, add_zero, map_add, map_sub, map_smul,
        VertexAlgHom.map_prod, VertexAlgHom.map_T, h0, h1, ht, hxx, map_neg, LinearMap.neg_apply, neg_neg]
      linear_combination (norm := module) (ε₁ • hc - hK) • T (𝕜 := R) (gen ε₁ ε₂ c' 0 b a)
  exact LinearMap.congr_fun h x

variable (I) in
/-- The composition of the duality and the conjugation. -/
def dualConjHom (hκ : κ * ε₃ = ε₁) (hε₃ : IsUnit ε₃) (hK : Fintype.card I * ε₁ + ε₂ + ε₃ = 0)
    (hc : ε₃ * c = ε₂ * c') : VertexAlgHom R (MatW1Inf I R ε₁ ε₃ c) (MatW1Inf I R ε₁ ε₂ c') :=
  (conjHom ε₁ ε₂ c').comp (dualHom I hκ hε₃ hK hc)

/-- The value on the field of weight one. -/
theorem dualConjHom_gen_zero (hκ : κ * ε₃ = ε₁) (hε₃ : IsUnit ε₃) (hK : Fintype.card I * ε₁ + ε₂ + ε₃ = 0)
    (hc : ε₃ * c = ε₂ * c') (a b : I) : dualConjHom I hκ hε₃ hK hc (gen ε₁ ε₃ c 0 a b) =
      -dualOne κ (gen ε₁ ε₂ c' 0) b a := by
  have h := dualHom_conj hκ hε₃ hK hc (gen ε₁ ε₃ c 0 a b)
  rw [conj_gen_zero, map_neg, dualHom_gen_zero] at h
  exact h.symm

/-- The value on the field of weight two. -/
theorem dualConjHom_gen_one (hκ : κ * ε₃ = ε₁) (hε₃ : IsUnit ε₃) (hK : Fintype.card I * ε₁ + ε₂ + ε₃ = 0)
    (hc : ε₃ * c = ε₂ * c') (a b : I) : dualConjHom I hκ hε₃ hK hc (gen ε₁ ε₃ c 1 a b) =
      dualTwo ε₁ ε₂ κ c' (gen ε₁ ε₂ c' 0) (gen ε₁ ε₂ c' 1) b a +
        (ε₃ * (ε₁ * c - 1)) • T (𝕜 := R) (dualOne κ (gen ε₁ ε₂ c' 0) b a) := by
  have h := dualHom_conj hκ hε₃ hK hc (gen ε₁ ε₃ c 1 a b)
  rw [conj_gen_one, map_add, map_smul, VertexAlgHom.map_T, dualHom_gen_zero, dualHom_gen_one] at h
  exact h.symm

/-- **The duality composed with the conjugation is compatible with the coproduct.** -/
theorem coprod_dualConjHom {c₁ c₂ c₁' c₂' : R} (hκ : κ * ε₃ = ε₁) (hε₃ : IsUnit ε₃)
    (hK : Fintype.card I * ε₁ + ε₂ + ε₃ = 0) (h₁ : ε₃ * c₁ = ε₂ * c₁') (h₂ : ε₃ * c₂ = ε₂ * c₂')
    (h₁₂ : ε₃ * (c₁ + c₂) = ε₂ * (c₁' + c₂')) (x : MatW1Inf I R ε₁ ε₃ (c₁ + c₂)) :
    coprod ε₁ ε₂ c₁' c₂' (dualConjHom I hκ hε₃ hK h₁₂ x) =
      tensorHom (dualConjHom I hκ hε₃ hK h₁) (dualConjHom I hκ hε₃ hK h₂) (coprod ε₁ ε₃ c₁ c₂ x) := by
  let E := dualConjHom I hκ hε₃ hK h₁₂
  let E₁ := dualConjHom I hκ hε₃ hK h₁
  let E₂ := dualConjHom I hκ hε₃ hK h₂
  have ht : coprod ε₁ ε₂ c₁' c₂' (matTrace (gen (I := I) ε₁ ε₂ (c₁' + c₂') 0)) =
      matTrace (gen ε₁ ε₂ c₁' 0) ⊗ₜ[R] vac (𝕜 := R) + vac (𝕜 := R) ⊗ₜ[R] matTrace (gen ε₁ ε₂ c₂' 0) := by
    simp only [matTrace, map_sum, coprod_gen_zero, Finset.sum_add_distrib, TensorProduct.sum_tmul,
      TensorProduct.tmul_sum]
  have h : (((coprod ε₁ ε₂ c₁' c₂').comp E).toLinearMap : MatW1Inf I R ε₁ ε₃ (c₁ + c₂) →ₗ[R] _) =
      ((tensorHom E₁ E₂).comp (coprod ε₁ ε₃ c₁ c₂)).toLinearMap := by
    refine isVertexHom_ext_of_low (isVertexHom_of_hom _) (isVertexHom_of_hom _) (hε₃.isSMulRegular _) (fun a b => ?_)
      fun a b hab => ?_
    · change coprod ε₁ ε₂ c₁' c₂' (E (gen ε₁ ε₃ (c₁ + c₂) 0 a b)) =
        tensorHom E₁ E₂ (coprod ε₁ ε₃ c₁ c₂ (gen ε₁ ε₃ (c₁ + c₂) 0 a b))
      rw [dualConjHom_gen_zero, coprod_gen_zero, map_add, tensorHom_tmul, tensorHom_tmul, VertexAlgHom.map_vac,
        VertexAlgHom.map_vac, dualConjHom_gen_zero, dualConjHom_gen_zero]
      simp only [dualOne, map_neg, map_add, map_smul, coprod_gen_zero, ht, TensorProduct.neg_tmul,
        TensorProduct.tmul_neg, TensorProduct.add_tmul, TensorProduct.tmul_add, ← TensorProduct.smul_tmul',
        TensorProduct.tmul_smul]
      module
    · change coprod ε₁ ε₂ c₁' c₂' (E (gen ε₁ ε₃ (c₁ + c₂) 1 a b)) =
        tensorHom E₁ E₂ (coprod ε₁ ε₃ c₁ c₂ (gen ε₁ ε₃ (c₁ + c₂) 1 a b))
      have hM : coprod ε₁ ε₂ c₁' c₂' (matMul R (gen ε₁ ε₂ (c₁' + c₂') 0) (gen ε₁ ε₂ (c₁' + c₂') 0) b a) =
          matMul R (gen ε₁ ε₂ c₁' 0) (gen ε₁ ε₂ c₁' 0) b a ⊗ₜ[R] vac (𝕜 := R) +
            vac (𝕜 := R) ⊗ₜ[R] matMul R (gen ε₁ ε₂ c₂' 0) (gen ε₁ ε₂ c₂' 0) b a +
              (∑ e, gen ε₁ ε₂ c₁' 0 b e ⊗ₜ[R] gen ε₁ ε₂ c₂' 0 e a +
                ∑ e, gen ε₁ ε₂ c₁' 0 e a ⊗ₜ[R] gen ε₁ ε₂ c₂' 0 b e) := by
        simp only [matMul, map_sum, VertexAlgHom.map_prod, coprod_gen_zero, prod_neg_one_primitive,
          Finset.sum_add_distrib, TensorProduct.sum_tmul, TensorProduct.tmul_sum]
      have hS : ∑ e : I, dualOne κ (gen ε₁ ε₂ c₁' 0) e a ⊗ₜ[R] dualOne κ (gen ε₁ ε₂ c₂' 0) b e =
          ∑ e : I, gen ε₁ ε₂ c₁' 0 e a ⊗ₜ[R] gen ε₁ ε₂ c₂' 0 b e +
            κ • (gen ε₁ ε₂ c₁' 0 b a ⊗ₜ[R] matTrace (gen ε₁ ε₂ c₂' 0) +
              matTrace (gen ε₁ ε₂ c₁' 0) ⊗ₜ[R] gen ε₁ ε₂ c₂' 0 b a) := by
        have e1 := sum_dl_smul (R := R) b fun e => gen ε₁ ε₂ c₁' 0 e a ⊗ₜ[R] matTrace (gen (I := I) ε₁ ε₂ c₂' 0)
        have e2 := sum_dl_smul' (R := R) a fun e => matTrace (gen (I := I) ε₁ ε₂ c₁' 0) ⊗ₜ[R] gen ε₁ ε₂ c₂' 0 b e
        have e3 := sum_dl_smul (R := R) b fun e => dl R e a •
          matTrace (gen (I := I) ε₁ ε₂ c₁' 0) ⊗ₜ[R] matTrace (gen (I := I) ε₁ ε₂ c₂' 0)
        rw [dl_ne hab.symm, zero_smul] at e3
        have e4 : ∀ e, dualOne κ (gen ε₁ ε₂ c₁' 0) e a ⊗ₜ[R] dualOne κ (gen ε₁ ε₂ c₂' 0) b e =
            gen ε₁ ε₂ c₁' 0 e a ⊗ₜ[R] gen ε₁ ε₂ c₂' 0 b e +
              κ • dl R b e • gen ε₁ ε₂ c₁' 0 e a ⊗ₜ[R] matTrace (gen ε₁ ε₂ c₂' 0) +
              (κ • dl R e a • matTrace (gen ε₁ ε₂ c₁' 0) ⊗ₜ[R] gen ε₁ ε₂ c₂' 0 b e +
                κ ^ 2 • dl R b e • dl R e a •
                  matTrace (gen ε₁ ε₂ c₁' 0) ⊗ₜ[R] matTrace (gen ε₁ ε₂ c₂' 0)) := fun e => by
          simp only [dualOne, TensorProduct.add_tmul, TensorProduct.tmul_add, ← TensorProduct.smul_tmul',
            TensorProduct.tmul_smul]
          module
        simp only [e4, Finset.sum_add_distrib, ← Finset.smul_sum]
        rw [e1, e2, e3]
        module
      -- the images of the currents and their products
      have hE : ∑ e, E₁ (gen ε₁ ε₃ c₁ 0 a e) ⊗ₜ[R] E₂ (gen ε₁ ε₃ c₂ 0 e b) =
          ∑ e : I, dualOne κ (gen ε₁ ε₂ c₁' 0) e a ⊗ₜ[R] dualOne κ (gen ε₁ ε₂ c₂' 0) b e :=
        Finset.sum_congr rfl fun e _ => by
          rw [dualConjHom_gen_zero, dualConjHom_gen_zero, TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_neg]
      have hX : coprod ε₁ ε₂ c₁' c₂' (prod (𝕜 := R) (-1) (gen ε₁ ε₂ (c₁' + c₂') 0 b a)
          (matTrace (gen ε₁ ε₂ (c₁' + c₂') 0))) =
          prod (𝕜 := R) (-1) (gen ε₁ ε₂ c₁' 0 b a) (matTrace (gen ε₁ ε₂ c₁' 0)) ⊗ₜ[R] vac (𝕜 := R) +
            vac (𝕜 := R) ⊗ₜ[R] prod (𝕜 := R) (-1) (gen ε₁ ε₂ c₂' 0 b a) (matTrace (gen ε₁ ε₂ c₂' 0)) +
              (gen ε₁ ε₂ c₁' 0 b a ⊗ₜ[R] matTrace (gen ε₁ ε₂ c₂' 0) +
                matTrace (gen ε₁ ε₂ c₁' 0) ⊗ₜ[R] gen ε₁ ε₂ c₂' 0 b a) := by
        rw [VertexAlgHom.map_prod, ht, coprod_gen_zero, prod_neg_one_primitive]
      rw [dualConjHom_gen_one, coprod_gen_one]
      simp only [map_add, map_sub, map_smul, map_sum, tensorHom_tmul, VertexAlgHom.map_vac, VertexAlgHom.map_T, hE, hS]
      rw [dualConjHom_gen_one, dualConjHom_gen_one, dualConjHom_gen_zero]
      simp only [dualTwo, dualOne, dl_ne hab.symm, zero_smul, zero_mul, add_zero, map_add, map_sub, map_smul, map_neg,
        VertexAlgHom.map_T, hM, hX, coprod_gen_one, coprod_gen_zero, T_tmul, T_vac, TensorProduct.tmul_zero,
        TensorProduct.zero_tmul, zero_add, TensorProduct.add_tmul, TensorProduct.sub_tmul, TensorProduct.tmul_add,
        TensorProduct.tmul_sub, TensorProduct.tmul_neg, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
      linear_combination (norm := module) (ε₁ • h₂) • (T (𝕜 := R) (gen ε₁ ε₂ c₁' 0 b a) ⊗ₜ[R] vac (𝕜 := R))
  exact LinearMap.congr_fun h x

end Duality

/-! ### The duality and the coproduct -/

section DualCoproduct

variable {ε₁ ε₂ ε₃ c c' κ : R}

/-- The identification for equal parameters is the identity. -/
private theorem castC_rfl (x : MatW1Inf I R ε₁ ε₃ c) : castC ε₁ ε₃ (rfl : c = c) x = x := by
  have h : castC (I := I) ε₁ ε₃ (rfl : c = c) = VertexAlgHom.id (𝕜 := R) _ :=
    hom_ext fun s a b => castC_gen _ _ rfl s a b
  exact DFunLike.congr_fun h x

/-- The map `E` is compatible with the identification of algebras with equal parameters. -/
private theorem castC_dualConjHom {d d' : R} (hκ : κ * ε₃ = ε₁) (hε₃ : IsUnit ε₃)
    (hK : Fintype.card I * ε₁ + ε₂ + ε₃ = 0) (hc : ε₃ * c = ε₂ * c') (hd : ε₃ * d = ε₂ * d') (h : c = d) (h' : c' = d')
    (x : MatW1Inf I R ε₁ ε₃ c) :
    castC ε₁ ε₂ h' (dualConjHom I hκ hε₃ hK hc x) = dualConjHom I hκ hε₃ hK hd (castC ε₁ ε₃ h x) := by
  subst h h'
  rw [castC_rfl, castC_rfl]

/-- **The duality exchanges the factors of the coproduct**: `Δ(D x) = ∑ D z ⊗ D y`, if `Δx = ∑ y ⊗ z` for the parameters
`c₂`, `c₁`. -/
theorem coprod_dualHom {c₁ c₂ c₁' c₂' : R} (hκ : κ * ε₃ = ε₁) (hε₃ : IsUnit ε₃)
    (hK : Fintype.card I * ε₁ + ε₂ + ε₃ = 0) (h₁ : ε₃ * c₁ = ε₂ * c₁') (h₂ : ε₃ * c₂ = ε₂ * c₂')
    (h₁₂ : ε₃ * (c₁ + c₂) = ε₂ * (c₁' + c₂')) (x : MatW1Inf I R ε₁ ε₃ (c₁ + c₂)) :
    coprod ε₁ ε₂ c₁' c₂' (dualHom I hκ hε₃ hK h₁₂ x) =
      tensorHom (dualHom I hκ hε₃ hK h₁) (dualHom I hκ hε₃ hK h₂)
        (tensorComm R _ _ (coprod ε₁ ε₃ c₂ c₁ (castC ε₁ ε₃ (add_comm c₁ c₂) x))) := by
  have h₂₁ : ε₃ * (c₂ + c₁) = ε₂ * (c₂' + c₁') := by rw [add_comm c₂, h₁₂, add_comm c₁']
  have hD {c c' : R} (hc : ε₃ * c = ε₂ * c') (y : MatW1Inf I R ε₁ ε₃ c) :
      conjHom ε₁ ε₂ c' (dualConjHom I hκ hε₃ hK hc y) = dualHom I hκ hε₃ hK hc y := conjHom_conjHom _
  have e := DFunLike.congr_fun (coprod_conj (I := I) (ε₁ := ε₁) (ε₃ := ε₂) (c₁ := c₁') (c₂ := c₂'))
    (dualConjHom I hκ hε₃ hK h₁₂ x)
  simp only [hom_comp_apply] at e
  rw [hD, castC_dualConjHom hκ hε₃ hK h₁₂ h₂₁ (add_comm c₁ c₂) (add_comm c₁' c₂'),
    coprod_dualConjHom hκ hε₃ hK h₂ h₁ h₂₁] at e
  rw [e]
  generalize coprod ε₁ ε₃ c₂ c₁ (castC ε₁ ε₃ (add_comm c₁ c₂) x) = z
  induction z using TensorProduct.inductionOn with
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul y z => simp only [tensorHom_tmul, tensorComm_tmul, hD]

end DualCoproduct

end MatW1Inf

end RectangularW
