module

public import RectangularW.Calogero.KindFamilies
public import RectangularW.Symmetries
public import RectangularW.Vacuum
public import RectangularW.Weights

import RectangularW.Calogero.TransposedFamilies
import RectangularW.VacuumWeights
import VertexAlgebraTools.Correlators.Rationality
import VertexAlgebraTools.Conformal.Weights
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-!
# The two Miura operators of `W_{1+∞}` with matrix coefficients

Let `K ≥ 2` be the number of matrix indices, and let `Kε₁ + ε₂ + ε₃ = 0`. The algebra `W_{1+∞}` with matrix coefficients
and the parameters `ε₃` and `c` contains the coefficients of two Miura operators. The first one is

`M(x) = ∑ₛ tₛ(x) (-ε₃∂)^{λ-s}`,   `t₀ = 1`,   `tₛ₊₁ = ε₁uₛ`,   `λ = ε₁c`,

where `uₛ` are the generators. The second one is the image of this operator of the algebra with the parameters `ε₂` and
`c' = ε₃c/ε₂` under the composition `E` of the duality and the conjugation. Its derivatives are `-ε₂∂`, and its exponent
is `ε₁c'`.

* `MatW1Inf.dualConjHom_dualConjHom`: `E` is an involution, if `ε₂` and `ε₃` are exchanged the second time.
* `MatW1Inf.miuraField`: the coefficients of the two operators in one algebra, for units `ε₂` and `ε₃`. The kind is an
  element of `Bool`: `true` for the first operator and `false` for the second one.
* `MatW1Inf.isMatrixMiura_miuraField`: **both are Miura families for the same vectors `u₀^{ab}` and `u₁^{ab}`**, with
  the matrices `X^{ab} = E_ba + (ε₁/ε₃)δ_ab` for the first kind and `X^{ab} = -E_ab` for the second kind. So the rows
  and the columns of the second operator belong to the dual of the space of the first one.
* `MatW1Inf.miuraField_mem_wt`: the coefficients `tₛ` of both operators have the conformal weight `s`.
* `MatW1Inf.map_miuraField`: both operators are compatible with every homomorphism of the base rings.
* `MatW1Inf.killsCreation_gen_zero`, `MatW1Inf.vacExp_gen_one_zero`: the vacuum functional vanishes on the images of the
  creation modes of the `u₀^{ab}` and of the zero modes of the `u₁^{ab}`.

*Proof.* `E` maps the family of the first kind to a family for the images of `u₀` and `u₁`. The formulas for the duality
in weight one and two express `u₀` and `u₁` by these images, and `IsMatrixMiura.transpose` applies. The weights are
preserved, because `E` maps the conformal vector to the conformal vector.

*Sources.* That the exchange of `ε₂` and `ε₃` is what remains of the triality of the case `K = 1` is explained in
L. Eberhardt and T. Procházka, arXiv:1910.00041, §3. Matrix Miura operators of two kinds, defined as products of
degenerate fields, are in D. Gaiotto and K. Zeng, arXiv:2603.08783v2, §3.4. Here the second one is defined by the
duality.
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra

namespace MatW1Inf

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [Fintype I] [DecidableEq I] [Nontrivial I]
  {ε₁ ε₂ ε₃ c c' κ κ' : R}

/-- The composition of the duality and the conjugation, applied twice with `ε₂` and `ε₃` exchanged, is the identity. -/
theorem dualConjHom_dualConjHom (hκ : κ * ε₃ = ε₁) (hε₃ : IsUnit ε₃) (hK : Fintype.card I * ε₁ + ε₂ + ε₃ = 0)
    (hc : ε₃ * c = ε₂ * c') (hκ' : κ' * ε₂ = ε₁) (hε₂ : IsUnit ε₂) (hK' : Fintype.card I * ε₁ + ε₃ + ε₂ = 0)
    (hc' : ε₂ * c' = ε₃ * c) (x : MatW1Inf I R ε₁ ε₃ c) :
    dualConjHom I hκ' hε₂ hK' hc' (dualConjHom I hκ hε₃ hK hc x) = x := by
  change conj ε₁ ε₃ c (dualHom I hκ' hε₂ hK' hc' (conj ε₁ ε₂ c' (dualHom I hκ hε₃ hK hc x))) = x
  rw [dualHom_conj, conj_conj, dualHom_dualHom]

/-- **The Miura operator of the second kind.** Let `w₀, w₁, …` be the generators of `W_{1+∞}` with the parameters `ε₂`
and `c'`. Their images under the composition of the duality and the conjugation are fields of `W_{1+∞}` with the
parameters `ε₃` and `c`. For the generators `u₀` and `u₁` of this algebra they are a Miura family of the second kind,
with the mass `ε₂` and the exponent `ε₁c'`. -/
theorem isMatrixMiura_dualConjHom (hκ : κ' * ε₂ = ε₁) (hε₂ : IsUnit ε₂) (hK : Fintype.card I * ε₁ + ε₃ + ε₂ = 0)
    (hc : ε₂ * c' = ε₃ * c) (hκ₃ : κ * ε₃ = ε₁) (hε₃ : IsUnit ε₃) :
    IsMatrixMiura ε₁ (gen ε₁ ε₃ c 0) (gen ε₁ ε₃ c 1) (kindData false (κ := (0 : R))) ε₂ (ε₁ * c')
      fun s a b => dualConjHom I hκ hε₂ hK hc (miuraSeq ε₁ (gen ε₁ ε₂ c') s a b) := by
  have hK₃ : Fintype.card I * ε₁ + ε₂ + ε₃ = 0 := by linear_combination hK
  have hκκ : κ + κ' + Fintype.card I * κ * κ' = 0 := by
    refine hε₃.mul_left_cancel (hε₂.mul_left_cancel ?_)
    linear_combination (ε₂ + Fintype.card I * κ' * ε₂) * hκ₃ + (ε₃ + Fintype.card I * ε₁) * hκ + ε₁ * hK₃
  let E := dualConjHom I hκ hε₂ hK hc
  let D := dualConjHom I hκ₃ hε₃ hK₃ hc.symm
  have hED (x : MatW1Inf I R ε₁ ε₃ c) : E (D x) = x := dualConjHom_dualConjHom hκ₃ hε₃ hK₃ hc.symm hκ hε₂ hK hc x
  have hX : ∑ a : I, kindData true κ' a a = (1 + Fintype.card I * κ') • (1 : Matrix I I R) := by
    simp only [kindData, kindMatrix, ite_true, dl_self, mul_one, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Matrix.sum_single_one, add_smul, one_smul, mul_smul, Nat.cast_smul_eq_nsmul]
  have h1 := ((gen_matrixOPE (I := I) (ε₁ := ε₁) (ε₃ := ε₂) (c := c')).isMatrixMiura hκ).map E
  have h0 (a b : I) : -dualOne κ (fun a b => E (gen ε₁ ε₂ c' 0 a b)) b a = gen ε₁ ε₃ c 0 a b := by
    rw [← hED (gen ε₁ ε₃ c 0 a b)]
    change _ = E (dualConjHom I hκ₃ hε₃ hK₃ hc.symm (gen ε₁ ε₃ c 0 a b))
    rw [dualConjHom_gen_zero, map_neg]
    exact congrArg _ (map_dualOne E.toLinearMap κ _ b a).symm
  have h2 := h1.transpose hX (κ := κ) (v' := gen ε₁ ε₃ c 1) fun a b hab => by
    refine ⟨-(ε₁ * (Fintype.card I + ε₂ * c')) + ε₃ * (ε₁ * c - 1), ?_⟩
    rw [← hED (gen ε₁ ε₃ c 1 a b)]
    change E (dualConjHom I hκ₃ hε₃ hK₃ hc.symm (gen ε₁ ε₃ c 1 a b)) = _
    rw [dualConjHom_gen_one, dualOne, dualTwo, dl_ne hab.symm]
    simp only [zero_mul, zero_smul, add_zero, map_add, map_sub, map_smul, VertexAlgHom.map_prod, VertexAlgHom.map_T,
      matMul, matTrace, map_sum]
    module
  have h3 : (fun a b => -kindData true κ' b a + (-(κ * (1 + Fintype.card I * κ')) * dl R a b) • 1) =
      kindData (I := I) false (0 : R) := funext fun a => funext fun b => by
    rw [kindData, kindData, kindMatrix, kindMatrix, ite_eq_left rfl, ite_eq_right Bool.false_ne_true, dl_comm b a,
      neg_add, add_assoc, ← neg_smul, ← add_smul, zero_mul,
      show -(κ' * dl R a b) + -(κ * (1 + Fintype.card I * κ')) * dl R a b = 0 by linear_combination (-dl R a b) * hκκ]
  rw [show (fun a b => -dualOne κ (fun a b => E (gen ε₁ ε₂ c' 0 a b)) b a) = gen ε₁ ε₃ c 0 from
    funext fun a => funext (h0 a), h3] at h2
  exact h2

/-- The composition of the duality and the conjugation preserves the conformal weights, if `ε₂` and `ε₃` are units. -/
theorem dualConjHom_mem_wt (hκ : κ * ε₃ = ε₁) (hε₃ : IsUnit ε₃) (hε₂ : IsUnit ε₂)
    (hK : Fintype.card I * ε₁ + ε₂ + ε₃ = 0) (hc : ε₃ * c = ε₂ * c') {d : ℤ} {x : MatW1Inf I R ε₁ ε₃ c}
    (hx : x ∈ wt I ε₁ ε₃ c d) : dualConjHom I hκ hε₃ hK hc x ∈ wt I ε₁ ε₂ c' d := by
  obtain ⟨e, he⟩ := hε₂.exists_right_inv
  obtain ⟨e', he'⟩ := hε₃.exists_right_inv
  have h2 : eps₂ I ε₁ ε₃ * e = 1 := by rw [← he, eps₂]; linear_combination (-e) * hK
  have h3 : eps₂ I ε₁ ε₂ * e' = 1 := by rw [← he', eps₂]; linear_combination (-e') * hK
  refine (weightGrading_isCompatible (virasoro_prod_one c h2)).map_mem_wt
    (weightGrading_isCompatible (virasoro_prod_one c' h3)) (φ := (dualConjHom I hκ hε₃ hK hc).toLinearMap)
    (fun n a b => VertexAlgHom.map_prod _ n a b) ?_ hx
  change conj ε₁ ε₂ c' (dualHom I hκ hε₃ hK hc (virasoro c h2).omega) = _
  rw [dualHom_virasoro hκ hε₃ hK hc h2 h3, conj_virasoro]

/-! ### The two Miura operators of one algebra -/

/-- The mass `e` of the Miura operators of a kind: `ε₃` for the first kind (`true`) and `ε₂` for the second kind
(`false`). The operator contains the powers of `-e∂`, and the kinetic term of the Hamiltonian is `e∂²`, so `2e` is the
inverse mass in the usual sense. -/
def kindMass (ε₂ ε₃ : Rˣ) (k : Bool) : Rˣ := if k then ε₃ else ε₂

/-- The exponent `λ = ε₁ε₃c/e` of the Miura operator of a kind, where `e` is the mass. -/
def kindExponent (ε₁ : R) (ε₂ ε₃ : Rˣ) (c : R) (k : Bool) : R := ε₁ * (((kindMass ε₂ ε₃ k)⁻¹ : Rˣ) * (ε₃ * c))

omit [Algebra ℚ R] in
/-- The exponent of the first kind is `ε₁c`. -/
theorem kindExponent_true (ε₁ : R) (ε₂ ε₃ : Rˣ) (c : R) : kindExponent ε₁ ε₂ ε₃ c true = ε₁ * c := by
  rw [kindExponent, kindMass, ite_eq_left rfl, Units.inv_mul_cancel_left]

variable (ε₁ : R) (ε₂ ε₃ : Rˣ) (hε : (Fintype.card I : R) * ε₁ + ε₂ + ε₃ = 0) (c : R)

omit [Algebra ℚ R] [DecidableEq I] [Nontrivial I] in
include hε in
/-- The masses `ε₃` and `ε₂` of the two kinds satisfy `ε₃ + ε₂ + Kε₁ = 0`. -/
theorem kindMass_add {k k' : Bool} (h : k ≠ k') :
    (kindMass ε₂ ε₃ k : R) + kindMass ε₂ ε₃ k' + Fintype.card I * ε₁ = 0 := by
  rcases k <;> rcases k' <;> simp only [ne_eq, not_true_eq_false] at h ⊢ <;>
    simp only [kindMass, ite_true, Bool.false_eq_true, ite_false] <;> linear_combination hε

/-- **The coefficients `tₛ^{ab}` of the Miura operators** `M(x) = ∑ₛ tₛ(x) (-e∂)^{λ-s}` of the two kinds in `W_{1+∞}`
with matrix coefficients. For the first kind (`true`) these are `t₀^{ab} = δ_ab` and `tₛ₊₁^{ab} = ε₁uₛ^{ab}`, with the
generators `uₛ`. For the second kind (`false`) they are the images of these fields of the algebra with the parameters
`ε₂` and `c' = ε₃c/ε₂` under the composition of the duality and the conjugation. -/
def miuraField : Bool → ℕ → I → I → MatW1Inf I R ε₁ ε₃ c
  | true, s, a, b => miuraSeq ε₁ (gen ε₁ (ε₃ : R) c) s a b
  | false, s, a, b => dualConjHom I (κ := ε₁ * (ε₂⁻¹ : Rˣ)) (Units.inv_mul_cancel_right _ _) ε₂.isUnit
      (by linear_combination hε) (Units.mul_inv_cancel_left ε₂ (ε₃ * c)) (miuraSeq ε₁ (gen ε₁ (ε₂ : R) _) s a b)

/-- The operator of the second kind, for any names of the parameters `c'` and `κ'`. They are determined by `ε₂c' = ε₃c`
and `κ'ε₂ = ε₁`. -/
theorem miuraField_false {κ' c' : R} (hκ : κ' * ε₂ = ε₁) (hK : Fintype.card I * ε₁ + ε₃ + ε₂ = 0)
    (hc : (ε₂ : R) * c' = ε₃ * c) (s : ℕ) (a b : I) : miuraField ε₁ ε₂ ε₃ hε c false s a b =
      dualConjHom I hκ ε₂.isUnit hK hc (miuraSeq ε₁ (gen ε₁ (ε₂ : R) c') s a b) := by
  obtain rfl : c' = (ε₂⁻¹ : Rˣ) * (ε₃ * c) := by rw [← hc, Units.inv_mul_cancel_left]
  obtain rfl : κ' = ε₁ * (ε₂⁻¹ : Rˣ) := by rw [← hκ, Units.mul_inv_cancel_right]
  rfl

/-- The number `κ` in the matrices `kindData k κ` of the two Miura operators of `W_{1+∞}` with matrix coefficients:
`ε₁/ε₃` for the first kind and zero for the second kind. -/
def kindShift (ε₁ : R) (ε₃ : Rˣ) (k : Bool) : R := if k then ε₁ * (ε₃⁻¹ : Rˣ) else 0

/-- **The coefficients of the Miura operators of both kinds are Miura families** for the same vectors `u₀^{ab}` and
`u₁^{ab}`. -/
theorem isMatrixMiura_miuraField (k : Bool) :
    IsMatrixMiura ε₁ (gen ε₁ (ε₃ : R) c 0) (gen ε₁ (ε₃ : R) c 1) (kindData k (kindShift ε₁ ε₃ k))
      (kindMass ε₂ ε₃ k : R) (kindExponent ε₁ ε₂ ε₃ c k) (miuraField ε₁ ε₂ ε₃ hε c k) := by
  cases k with
  | true =>
    rw [kindExponent_true]
    exact gen_matrixOPE.isMatrixMiura (Units.inv_mul_cancel_right _ _)
  | false => exact isMatrixMiura_dualConjHom _ _ _ _ (Units.inv_mul_cancel_right ε₁ ε₃) ε₃.isUnit

/-- The field `tₛ^{ab}` of each Miura operator has the conformal weight `s`. -/
theorem miuraField_mem_wt (k : Bool) (s : ℕ) (a b : I) : miuraField ε₁ ε₂ ε₃ hε c k s a b ∈ wt I ε₁ (ε₃ : R) c s := by
  have h {ε₃ c : R} (s : ℕ) : miuraSeq ε₁ (gen ε₁ ε₃ c) s a b ∈ wt I ε₁ ε₃ c s := by
    cases s with
    | zero => exact Submodule.smul_mem _ _ vac_mem_wt
    | succ s => exact Submodule.smul_mem _ _ (by exact_mod_cast gen_mem_wt s a b)
  cases k with
  | true => exact h s
  | false => exact dualConjHom_mem_wt _ _ ε₃.isUnit _ _ (h s)

/-- The leading coefficient of each Miura operator is the identity matrix. -/
theorem miuraField_zero (k : Bool) (a b : I) : miuraField ε₁ ε₂ ε₃ hε c k 0 a b = dl R a b • vac (𝕜 := R) :=
  (isMatrixMiura_miuraField ε₁ ε₂ ε₃ hε c k).leading a b

/-! ### Change of the parameters -/

section Map

variable {R' : Type*} [CommRing R'] [Algebra ℚ R'] {ε₁ c : R} {ε₂ ε₃ : Rˣ} {ε₁' c' : R'} {ε₂' ε₃' : R'ˣ} (f : R →+* R')

omit [Algebra ℚ R] [Algebra ℚ R'] in
/-- The inverse of a unit under a homomorphism of rings. -/
private theorem map_inv_unit {u : Rˣ} {u' : R'ˣ} (h : f u = u') : f (u⁻¹ : Rˣ) = (u'⁻¹ : R'ˣ) := by
  rw [← Units.mul_right_inj u', Units.mul_inv, ← h, ← map_mul, Units.mul_inv, map_one]

variable (h₁ : f ε₁ = ε₁') (h₂ : f ε₂ = ε₂') (h₃ : f ε₃ = ε₃') (hc : f c = c')

include h₂ in
/-- **The two Miura operators are compatible with every homomorphism `f` of the base rings** that maps the parameters to
the parameters. -/
theorem map_miuraField (hε : (Fintype.card I : R) * ε₁ + ε₂ + ε₃ = 0)
    (hε' : (Fintype.card I : R') * ε₁' + ε₂' + ε₃' = 0) (k : Bool) (s : ℕ) (a b : I) :
    map f h₁ h₃ hc (miuraField ε₁ ε₂ ε₃ hε c k s a b) = miuraField ε₁' ε₂' ε₃' hε' c' k s a b := by
  have hseq {ε₃ c : R} {ε₃' c' : R'} (h₃ : f ε₃ = ε₃') (hc : f c = c') : map f h₁ h₃ hc
      (miuraSeq ε₁ (gen ε₁ ε₃ c) s a b) = miuraSeq ε₁' (gen ε₁' ε₃' c') s a b := by
    cases s with
    | zero => rw [miuraSeq, miuraSeq, map_smulₛₗ, (map_isVertexHom f h₁ h₃ hc).map_vac, map_dl]
    | succ s => rw [miuraSeq, miuraSeq, map_smulₛₗ, map_gen, h₁]
  cases k with
  | true => exact hseq h₃ hc
  | false =>
    have hi := map_inv_unit f h₂
    have hκ : f (ε₁ * (ε₂⁻¹ : Rˣ)) = ε₁' * (ε₂'⁻¹ : R'ˣ) := by rw [map_mul, h₁, hi]
    have hd : f ((ε₂⁻¹ : Rˣ) * (ε₃ * c)) = (ε₂'⁻¹ : R'ˣ) * (ε₃' * c') := by rw [map_mul, map_mul, hi, h₃, hc]
    rw [miuraField, miuraField, ← hseq h₂ hd]
    exact (map_conj f h₁ h₃ hc _).trans
      (congrArg (conj ε₁' ε₃' c') (map_dualHom f h₁ h₃ h₂ hd hc hκ _ _ _ _ _ _ _ _ _))

include h₂ h₃

omit [Algebra ℚ R] [Algebra ℚ R'] in
/-- The masses under a homomorphism of the base rings. -/
theorem map_kindMass (k : Bool) : f (kindMass ε₂ ε₃ k) = kindMass ε₂' ε₃' k := by
  cases k
  · exact h₂
  · exact h₃

include h₁ hc

omit [Algebra ℚ R] [Algebra ℚ R'] in
/-- The exponents under a homomorphism of the base rings. -/
theorem map_kindExponent (k : Bool) : f (kindExponent ε₁ ε₂ ε₃ c k) = kindExponent ε₁' ε₂' ε₃' c' k := by
  rw [kindExponent, kindExponent, map_mul, map_mul, map_mul, h₁, map_inv_unit f (map_kindMass f h₂ h₃ k), h₃, hc]

end Map

/-! ### The vacuum functional -/

/-- The vacuum functional vanishes on the images of the creation modes of the currents. -/
theorem killsCreation_gen_zero (ε₁ ε₃ c : R) (a b : I) : KillsCreation (vacExp I ε₁ ε₃ c) (gen ε₁ ε₃ c 0 a b) :=
  killsCreation_of_wt (weightGrading_cftType I ε₁ ε₃ c) (fun _ hd _ hx => vacExp_eq_zero_of_mem_wt hd hx) zero_lt_one
    (gen_mem_wt 0 a b)

/-- The vacuum functional vanishes on the images of the zero modes of the generators of weight two. -/
theorem vacExp_gen_one_zero (ε₁ ε₃ c : R) (a b : I) (w : MatW1Inf I R ε₁ ε₃ c) :
    vacExp I ε₁ ε₃ c (prod (𝕜 := R) 0 (gen ε₁ ε₃ c 1 a b) w) = 0 :=
  functional_prod_eq_zero (weightGrading_cftType I ε₁ ε₃ c) (fun _ hd _ hx => vacExp_eq_zero_of_mem_wt hd hx)
    (by norm_num) (gen_mem_wt 1 a b) w

end MatW1Inf

end RectangularW
