module

public import RectangularW.Sphere.KindParameters
public import RectangularW.Super.Calogero.KindFamilies
public import RectangularW.Super.Symmetries
public import RectangularW.Super.Weights

import RectangularW.Super.Calogero.TransposedFamilies
import VertexAlgebraTools.Conformal.Weights
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The two Miura operators of `W_{1+∞}` with matrix coefficients for even and odd indices

This is the version of `RectangularW.Sphere.MiuraOperators` for matrices whose indices can be even or odd. Let `K₁` be
the number of the even indices and `K₂` the number of the odd ones, `K₁ + K₂ ≥ 2`, and let `(K₁ - K₂)ε₁ + ε₂ + ε₃ = 0`.
The algebra `W_{1+∞}` with matrix coefficients and the parameters `ε₃` and `c` contains the coefficients of two Miura
operators. The first one is

`M(x) = ∑ₛ tₛ(x) (-ε₃∂)^{λ-s}`,   `t₀ = 1`,   `tₛ₊₁ = ε₁uₛ`,   `λ = ε₁c`,

where `uₛ` are the generators. The second one is the image of this operator of the algebra with the parameters `ε₂` and
`c' = ε₃c/ε₂` under the homomorphism `E` that is the duality followed by the inverse of the conjugation
(`MatW1Inf.dualConjHom`). Its derivatives are `-ε₂∂`, and its exponent is `ε₁c'`.

* `MatW1Inf.miuraField`: the coefficients of the two operators in one algebra, for units `ε₂` and `ε₃`. The kind is an
  element of `Bool`: `true` for the first operator and `false` for the second one. The numbers `ε₃`, `ε₂` and `ε₁c`,
  `ε₁c'` in the two operators are `kindMass` and `kindExponent` (`RectangularW.Sphere.KindParameters`).
* `MatW1Inf.isMatrixMiura_miuraField`: **both are Miura families for the same vectors `u₀^{ab}` and `u₁^{ab}`**, with
  the matrices `X^{ab} = (-1)^{|b|} E_ba + (ε₁/ε₃)δ_ab` for the first kind and `X^{ab} = -(-1)^{|a||b|} E_ab` for the
  second kind, where the `E_ab` are the matrix units.
* `MatW1Inf.miuraField_homog`, `MatW1Inf.miuraField_mem_wt`: the coefficients `tₛ^{ab}` of both operators have the
  parity `|a| + |b|` and the conformal weight `s`.
* `MatW1Inf.map_miuraField`: both operators are compatible with every homomorphism of the base rings.

*Proof.* As for even indices. Let `w₀` and `w₁` be the generators of weight one and two of the algebra with the
parameters `ε₂` and `c'`. Then `E` maps the family of the first kind to a family for the vectors `E(w₀^{ab})` and
`E(w₁^{ab})`. The inverse of `E` is the duality followed by the conjugation. Its values on `u₀` and `u₁` express these
fields by `E(w₀)` and `E(w₁)`, and `IsMatrixMiura.transpose` applies. The weights are preserved, because the duality and
the conjugation map the conformal vector to the conformal vector.

*The inverse of the conjugation.* With the conjugation in the place of its inverse the entries `(a, b)` of the second
operator would get the sign `(-1)^{|a|+|b|}`, and its matrices would be `X^{ab} = -(-1)^{|a|+|b|+|a||b|} E_ab`. For even
indices there is no difference.

*Sources.* See `RectangularW.Sphere.MiuraOperators`.
-/

@[expose] public section

noncomputable section

namespace RectangularW.Super

open VertexAlgebraTools VertexSuperAlgebra
open RectangularW.MatW1Inf (kindMass kindExponent kindExponent_true kindShift)

namespace MatW1Inf

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [Fintype I] [DecidableEq I] [Nontrivial I]
  {p : I → Parity} {ε₁ ε₂ ε₃ c c' κ κ' : R}

/-- **The Miura operator of the second kind.** Let `w₀, w₁, …` be the generators of `W_{1+∞}` with the parameters `ε₂`
and `c'`. Their images under `dualConjHom` are fields of `W_{1+∞}` with the parameters `ε₃` and `c`. For the generators
`u₀` and `u₁` of this algebra they are a Miura family of the second kind, with the mass `ε₂` and the exponent `ε₁c'`. -/
theorem isMatrixMiura_dualConjHom (hκ : κ' * ε₂ = ε₁) (hε₂ : IsUnit ε₂) (hK : sdim R p * ε₁ + ε₃ + ε₂ = 0)
    (hc : ε₂ * c' = ε₃ * c) (hκ₃ : κ * ε₃ = ε₁) (hε₃ : IsUnit ε₃) :
    IsMatrixMiura p ε₁ (gen p ε₁ ε₃ c 0) (gen p ε₁ ε₃ c 1) (kindData p false (0 : R)) ε₂ (ε₁ * c')
      fun s a b => dualConjHom p hκ hε₂ hK hc (miuraSeq ε₁ (gen p ε₁ ε₂ c') s a b) := by
  have hK₃ : sdim R p * ε₁ + ε₂ + ε₃ = 0 := by linear_combination hK
  have hκκ := dualParameters_add hκ₃ hε₃ hκ hε₂ hK₃
  let E := dualConjHom p hκ hε₂ hK hc
  -- the inverse of `E` is the duality followed by the conjugation
  have hE (x : MatW1Inf p R ε₁ ε₃ c) : E (conj p ε₁ ε₂ c' (dualHom p hκ₃ hε₃ hK₃ hc.symm x)) = x :=
    dualConjHom_conj_dualHom hκ₃ hε₃ hK₃ hc.symm hκ hε₂ hK hc x
  let u (a b : I) : MatW1Inf p R ε₁ ε₃ c := E (gen p ε₁ ε₂ c' 0 a b)
  let v (a b : I) : MatW1Inf p R ε₁ ε₃ c := E (gen p ε₁ ε₂ c' 1 a b)
  have hX : ∑ a : I, sgn R (p a) • kindData p true κ' a a = (1 + sdim R p * κ') • (1 : Matrix I I R) := by
    have h (a : I) : sgn R (p a) • kindData p true κ' a a = Matrix.single a a 1 + (sgn R (p a) * κ') • 1 := by
      rw [kindData, superKindMatrix, ite_eq_left rfl, dl_self, mul_one, smul_add, smul_smul, smul_smul, sgn_mul_self,
        one_smul]
    rw [Finset.sum_congr rfl fun a _ => h a, Finset.sum_add_distrib, Matrix.sum_single_one, ← Finset.sum_smul,
      ← Finset.sum_mul, add_smul, one_smul]
    rfl
  have h1 : IsMatrixMiura p ε₁ u v (kindData p true κ') ε₂ (ε₁ * c') _ :=
    ((gen_matrixOPE (p := p) (ε₁ := ε₁) (ε₃ := ε₂) (c := c')).isMatrixMiura hκ).map E
  have hu (a b : I) : proj (𝕜 := R) (p a + p b) (u a b) = u a b := by
    rw [← VertexAlgHom.map_proj, gen_homog]
  have h2 := h1.transpose hu hX (κ := κ) (u' := gen p ε₁ ε₃ c 0) (v' := gen p ε₁ ε₃ c 1) (fun a b => by
    rw [← hE (gen p ε₁ ε₃ c 0 a b), conj_dualHom_gen_zero, map_neg, map_smul]
    refine congrArg (fun y => -(transposeSign R p a b • y)) ((map_dualOne E.toLinearMap κ _ b a).trans ?_)
    rw [dualOne, dl_comm b a, mul_comm (dl R a b)]
    rfl) fun a b hab => by
      refine ⟨-(ε₁ * (sdim R p + ε₂ * c')) + ε₃ * (ε₁ * c - 1), ?_⟩
      rw [← hE (gen p ε₁ ε₃ c 1 a b), conj_dualHom_gen_one, dualOne, dualTwo, dl_ne hab.symm]
      simp only [zero_mul, zero_smul, add_zero, map_add, map_sub, map_smul, VertexAlgHom.map_prod, VertexAlgHom.map_T,
        matMul, matTrace, map_sum, u, v]
      module
  have h3 : (fun a b => -(transposeSign R p a b • kindData p true κ' b a) +
      (-(κ * (1 + sdim R p * κ')) * dl R a b) • 1) = kindData p false (0 : R) := funext fun a => funext fun b => by
    have h4 : transposeSign R p a b * sgn R (p a) = Parity.koszulSign R (p b) (p a) := by
      rw [transposeSign]; cases p a <;> cases p b <;> simp [sgn]
    rw [kindData, kindData, superKindMatrix, superKindMatrix, ite_eq_left rfl, ite_eq_right Bool.false_ne_true,
      dl_comm b a]
    linear_combination (norm := module) (-1 : R) • h4 • Matrix.single a b (1 : R) -
      κ' • dl_mul_transposeSign (R := R) (p := p) a b • (1 : Matrix I I R) - dl R a b • hκκ • (1 : Matrix I I R)
  exact h3 ▸ h2

/-- The homomorphism `dualConjHom` preserves the conformal weights, if `ε₂` and `ε₃` are units. -/
theorem dualConjHom_mem_wt (hκ : κ * ε₃ = ε₁) (hε₃ : IsUnit ε₃) (hε₂ : IsUnit ε₂)
    (hK : sdim R p * ε₁ + ε₂ + ε₃ = 0) (hc : ε₃ * c = ε₂ * c') {d : ℤ} {x : MatW1Inf p R ε₁ ε₃ c}
    (hx : x ∈ wt p ε₁ ε₃ c d) : dualConjHom p hκ hε₃ hK hc x ∈ wt p ε₁ ε₂ c' d := by
  obtain ⟨e, he⟩ := hε₂.exists_right_inv
  obtain ⟨e', he'⟩ := hε₃.exists_right_inv
  have h2 : eps₂ p ε₁ ε₃ * e = 1 := by rw [← he, eps₂]; linear_combination (-e) * hK
  have h3 : eps₂ p ε₁ ε₂ * e' = 1 := by rw [← he', eps₂]; linear_combination (-e') * hK
  refine (weightGrading_isCompatible (virasoro_prod_one c h2)).map_mem_wt
    (weightGrading_isCompatible (virasoro_prod_one c' h3)) (φ := (dualConjHom p hκ hε₃ hK hc).toLinearMap)
    (fun n a b => VertexAlgHom.map_prod _ n a b) ?_ hx
  change (conj p ε₁ ε₂ c').symm (dualHom p hκ hε₃ hK hc (virasoro c h2).omega) = _
  rw [dualHom_virasoro hκ hε₃ hK hc h2 h3]
  exact (congrArg _ (conj_virasoro h3).symm).trans (VertexAlgEquiv.symm_apply_apply _ _)

/-! ### The two Miura operators of one algebra -/

variable (p) (ε₁ : R) (ε₂ ε₃ : Rˣ) (hε : sdim R p * ε₁ + ε₂ + ε₃ = 0) (c : R)

/-- **The coefficients `tₛ^{ab}` of the Miura operators** `M(x) = ∑ₛ tₛ(x) (-e∂)^{λ-s}` of the two kinds in `W_{1+∞}`
with matrix coefficients, for the parities `p` of the matrix indices. For the first kind (`true`) these are
`t₀^{ab} = δ_ab` and `tₛ₊₁^{ab} = ε₁uₛ^{ab}`, with the generators `uₛ`. For the second kind (`false`) they are the
images of these fields of the algebra with the parameters `ε₂` and `c' = ε₃c/ε₂` under the duality followed by the
inverse of the conjugation (`dualConjHom`). -/
def miuraField : Bool → ℕ → I → I → MatW1Inf p R ε₁ ε₃ c
  | true, s, a, b => miuraSeq ε₁ (gen p ε₁ (ε₃ : R) c) s a b
  | false, s, a, b => dualConjHom p (κ := ε₁ * (ε₂⁻¹ : Rˣ)) (Units.inv_mul_cancel_right _ _) ε₂.isUnit
      (by linear_combination hε) (Units.mul_inv_cancel_left ε₂ (ε₃ * c)) (miuraSeq ε₁ (gen p ε₁ (ε₂ : R) _) s a b)

/-- The operator of the second kind, for any names of the parameters `c'` and `κ'`. They are determined by `ε₂c' = ε₃c`
and `κ'ε₂ = ε₁`. -/
theorem miuraField_false {κ' c' : R} (hκ : κ' * ε₂ = ε₁) (hK : sdim R p * ε₁ + ε₃ + ε₂ = 0)
    (hc : (ε₂ : R) * c' = ε₃ * c) (s : ℕ) (a b : I) : miuraField p ε₁ ε₂ ε₃ hε c false s a b =
      dualConjHom p hκ ε₂.isUnit hK hc (miuraSeq ε₁ (gen p ε₁ (ε₂ : R) c') s a b) := by
  obtain rfl : c' = (ε₂⁻¹ : Rˣ) * (ε₃ * c) := by rw [← hc, Units.inv_mul_cancel_left]
  obtain rfl : κ' = ε₁ * (ε₂⁻¹ : Rˣ) := by rw [← hκ, Units.mul_inv_cancel_right]
  rfl

/-- **The coefficients of the Miura operators of both kinds are Miura families** for the same vectors `u₀^{ab}` and
`u₁^{ab}`, for all parities of the matrix indices. -/
theorem isMatrixMiura_miuraField (k : Bool) :
    IsMatrixMiura p ε₁ (gen p ε₁ (ε₃ : R) c 0) (gen p ε₁ (ε₃ : R) c 1) (kindData p k (kindShift ε₁ ε₃ k))
      (kindMass ε₂ ε₃ k : R) (kindExponent ε₁ ε₂ ε₃ c k) (miuraField p ε₁ ε₂ ε₃ hε c k) := by
  cases k with
  | true =>
    rw [kindExponent_true]
    exact gen_matrixOPE.isMatrixMiura (Units.inv_mul_cancel_right _ _)
  | false => exact isMatrixMiura_dualConjHom _ _ _ _ (Units.inv_mul_cancel_right ε₁ ε₃) ε₃.isUnit

/-- The field `tₛ^{ab}` of each Miura operator has the parity `|a| + |b|`. -/
theorem miuraField_homog (k : Bool) (s : ℕ) (a b : I) :
    proj (𝕜 := R) (p a + p b) (miuraField p ε₁ ε₂ ε₃ hε c k s a b) = miuraField p ε₁ ε₂ ε₃ hε c k s a b :=
  (isMatrixMiura_miuraField p ε₁ ε₂ ε₃ hε c k).homog s a b

/-- The field `tₛ^{ab}` of each Miura operator has the conformal weight `s`. -/
theorem miuraField_mem_wt (k : Bool) (s : ℕ) (a b : I) :
    miuraField p ε₁ ε₂ ε₃ hε c k s a b ∈ wt p ε₁ (ε₃ : R) c s := by
  have h {ε₃ c : R} (s : ℕ) : miuraSeq ε₁ (gen p ε₁ ε₃ c) s a b ∈ wt p ε₁ ε₃ c s := by
    cases s with
    | zero => exact Submodule.smul_mem _ _ vac_mem_wt
    | succ s => exact Submodule.smul_mem _ _ (by exact_mod_cast gen_mem_wt s a b)
  cases k with
  | true => exact h s
  | false => exact dualConjHom_mem_wt _ _ ε₃.isUnit _ _ (h s)

/-- The leading coefficient of each Miura operator is the identity matrix. -/
theorem miuraField_zero (k : Bool) (a b : I) : miuraField p ε₁ ε₂ ε₃ hε c k 0 a b = dl R a b • vac (𝕜 := R) :=
  (isMatrixMiura_miuraField p ε₁ ε₂ ε₃ hε c k).leading a b

/-! ### Change of the parameters -/

variable {p} in
/-- **The two Miura operators are compatible with every homomorphism `f` of the base rings** that maps the parameters to
the parameters. -/
theorem map_miuraField {R' : Type*} [CommRing R'] [Algebra ℚ R'] {ε₁ c : R} {ε₂ ε₃ : Rˣ} {ε₁' c' : R'} {ε₂' ε₃' : R'ˣ}
    (f : R →+* R') (h₁ : f ε₁ = ε₁') (h₂ : f ε₂ = ε₂') (h₃ : f ε₃ = ε₃') (hc : f c = c')
    (hε : sdim R p * ε₁ + ε₂ + ε₃ = 0) (hε' : sdim R' p * ε₁' + ε₂' + ε₃' = 0) (k : Bool) (s : ℕ) (a b : I) :
    map f h₁ h₃ hc (miuraField p ε₁ ε₂ ε₃ hε c k s a b) = miuraField p ε₁' ε₂' ε₃' hε' c' k s a b := by
  have hseq {ε₃ c : R} {ε₃' c' : R'} (h₃ : f ε₃ = ε₃') (hc : f c = c') : map f h₁ h₃ hc
      (miuraSeq ε₁ (gen p ε₁ ε₃ c) s a b) = miuraSeq ε₁' (gen p ε₁' ε₃' c') s a b := by
    rw [map_miuraSeq (map_isVertexHom f h₁ h₃ hc), h₁]
    simp only [map_gen]
  cases k with
  | true => exact hseq h₃ hc
  | false =>
    have hi := map_inv_unit f h₂
    have hκ : f (ε₁ * (ε₂⁻¹ : Rˣ)) = ε₁' * (ε₂'⁻¹ : R'ˣ) := by rw [map_mul, h₁, hi]
    have hd : f ((ε₂⁻¹ : Rˣ) * (ε₃ * c)) = (ε₂'⁻¹ : R'ˣ) * (ε₃' * c') := by rw [map_mul, map_mul, hi, h₃, hc]
    have hs (y : MatW1Inf p R ε₁ (ε₃ : R) c) :
        map f h₁ h₃ hc ((conj p ε₁ ε₃ c).symm y) = (conj p ε₁' ε₃' c').symm (map f h₁ h₃ hc y) := by
      rw [← VertexAlgEquiv.symm_apply_apply (conj p ε₁' ε₃' c') (map f h₁ h₃ hc _), ← map_conj,
        VertexAlgEquiv.apply_symm_apply]
    rw [miuraField, miuraField, ← hseq h₂ hd]
    exact (hs _).trans (congrArg (conj p ε₁' ε₃' c').symm (map_dualHom f h₁ h₃ h₂ hd hc hκ _ _ _ _ _ _ _ _ _))

end MatW1Inf

end RectangularW.Super
