module

public import RectangularW.Miura.DualFactor

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The formulas for the duality `ε₂ ↔ ε₃`

Let `x` and `y` be matrices of vectors of a vertex algebra, with rows and columns in a finite set `I` with `K`
elements. Put `(xy)^{ab} = ∑ₑ x^{ae}₍₋₁₎y^{eb}` (`matMul`) and `tr x = ∑ₐ x^{aa}` (`matTrace`). A vector without
matrix indices stands for a multiple of the identity matrix. This file studies the expressions

`dualOne κ x = x + κ tr x`,

`dualTwo ε₁ ε₂ κ c x y = ε₁ xx - y + ε₁κ x tr x - ε₁(K + ε₂c) ∂x`
`  + (-κ tr y + (ε₁κ/2) tr(xx) + (ε₁κ²/2) (tr x)² + (ε₁ + ε₂κ/2 - ε₁ε₂κc) ∂tr x)`.

In `RectangularW.Duality` they are the images of the generators of weight one and two of `W_{1+∞}` with matrix
coefficients under an isomorphism that exchanges the parameters `ε₂` and `ε₃`, for `κ = ε₁/ε₃`. There `c` is the
parameter of the algebra `MatW1Inf I R ε₁ ε₂ c` that contains `x` and `y`. The calculations of this file hold in every
vertex algebra. Some of them need that the normally ordered products of `tr x` with the entries of `x`, or of the
entries of `J` with those of `x`, do not depend on the order; this is a hypothesis of the theorems.

* `dualOne_dualOne`, `dualTwo_dualTwo`: if one applies the formulas twice, with `ε₂` and `ε₃` exchanged, one gets `x`
  and `y`.
* `stressOf_dual`: they are compatible with the formulas for the conformal vectors.
* `dualTwo_add`: the change of the expressions, if one adds a factor `β∂ - J`, `β = ε₂/ε₁`, to the Miura operator with
  the coefficients `U₁ = x` and `U₂ = y/ε₁`, and a factor of the second kind to the dual realization.
* `dualFactor_one_eq`, `dualFactor_two_eq`: the coefficients of weight one and two of a factor of the second kind.
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra

/-! ### The images of the fields of weight one and two under the duality -/

section Formula

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V] {I : Type*}
  [DecidableEq I] [Fintype I]

omit [DecidableEq I] [VertexAlgebra R V] [CommRing R] [Algebra ℚ R] [Module R V] in
/-- The trace of a matrix of vectors. -/
def matTrace (x : I → I → V) : V := ∑ a, x a a

variable (R) in
/-- The normally ordered matrix product `(xy)^{ab} = ∑ₑ x^{ae}₍₋₁₎y^{eb}`. -/
def matMul (x y : I → I → V) (a b : I) : V := ∑ e, prod (𝕜 := R) (-1) (x a e) (y e b)

/-- The image of the field of weight one under the duality: `x + κ tr x`, for `κ = ε₁/ε₃`. -/
def dualOne (κ : R) (x : I → I → V) (a b : I) : V := x a b + (dl R a b * κ) • matTrace x

/-- The image of the field of weight two under the duality, for `κ = ε₁/ε₃`, where `c` is the parameter of the algebra
`MatW1Inf I R ε₁ ε₂ c` that contains `x` and `y`:

`ε₁ xx - y + ε₁κ x tr x - ε₁(K + ε₂c) ∂x`
`  + (-κ tr y + (ε₁κ/2) tr(xx) + (ε₁κ²/2) (tr x)² + (ε₁ + ε₂κ/2 - ε₁ε₂κc) ∂tr x) 1`. -/
def dualTwo (ε₁ ε₂ κ c : R) (x y : I → I → V) (a b : I) : V :=
  ε₁ • matMul R x x a b - y a b + (ε₁ * κ) • prod (𝕜 := R) (-1) (x a b) (matTrace x) -
    (ε₁ * (Fintype.card I + ε₂ * c)) • T (𝕜 := R) (x a b) +
    dl R a b • (-κ • matTrace y + (ε₁ * κ * ratHalf R) • matTrace (matMul R x x) +
      (ε₁ * κ ^ 2 * ratHalf R) • prod (𝕜 := R) (-1) (matTrace x) (matTrace x) +
      (ε₁ + ε₂ * κ * ratHalf R - ε₁ * ε₂ * c * κ) • T (𝕜 := R) (matTrace x))

omit [DecidableEq I] [Algebra ℚ R] [VertexAlgebra R V] in
/-- The trace is additive. -/
theorem matTrace_add (x y : I → I → V) : matTrace (fun a b => x a b + y a b) = matTrace x + matTrace y :=
  Finset.sum_add_distrib

omit [DecidableEq I] in
/-- The matrix product is additive in the first factor. -/
theorem matMul_add_left (x x' y : I → I → V) (a b : I) :
    matMul R (fun a b => x a b + x' a b) y a b = matMul R x y a b + matMul R x' y a b := by
  simp only [matMul, map_add, LinearMap.add_apply, Finset.sum_add_distrib]

omit [DecidableEq I] in
/-- The matrix product is additive in the second factor. -/
theorem matMul_add_right (x y y' : I → I → V) (a b : I) :
    matMul R x (fun a b => y a b + y' a b) a b = matMul R x y a b + matMul R x y' a b := by
  simp only [matMul, map_add, Finset.sum_add_distrib]

/-- One more factor in the formulas for the duality. The matrix `J` belongs to the additional factor, and its entries
commute with those of `x`. -/
theorem dualTwo_add {ε₁ ε₂ ε₃ α β κ e c : R} (hα : ε₁ * α = ε₃) (hβ : ε₁ * β = ε₂) (he : ε₁ * e = 1)
    (hK : Fintype.card I * ε₁ + ε₂ + ε₃ = 0) (x y J : I → I → V)
    (hcomm : ∀ a b a' b', prod (𝕜 := R) (-1) (J a b) (x a' b') = prod (𝕜 := R) (-1) (x a' b') (J a b)) (a b : I) :
    dualTwo ε₁ ε₂ κ (c + e) (fun a b => x a b + J a b)
        (fun a b => y a b + ε₁ • (matMul R J x a b - β • T (𝕜 := R) (x a b))) a b =
      dualTwo ε₁ ε₂ κ c x y a b +
        ε₁ • (matMul R J J a b + κ • prod (𝕜 := R) (-1) (J a b) (matTrace J) + α • T (𝕜 := R) (J a b) +
          dl R a b • (T (𝕜 := R) (matTrace J) + (κ * ratHalf R) • (matTrace (matMul R J J) +
            κ • prod (𝕜 := R) (-1) (matTrace J) (matTrace J) + (α + Fintype.card I) • T (𝕜 := R) (matTrace J)))) -
        (ε₁ * ε₂ * c) • T (𝕜 := R) (dualOne κ J a b) +
        ε₁ • matMul R (dualOne κ x) (dualOne κ J) a b := by
  have h2 : (2 : R) * ratHalf R = 1 := two_mul_ratHalf
  -- the entries of `J` and `x` may be exchanged
  have hc1 : prod (𝕜 := R) (-1) (J a b) (matTrace x) = prod (𝕜 := R) (-1) (matTrace x) (J a b) := by
    simp only [matTrace, map_sum, LinearMap.sum_apply, hcomm]
  have hc2 : prod (𝕜 := R) (-1) (matTrace J) (matTrace x) = prod (𝕜 := R) (-1) (matTrace x) (matTrace J) := by
    simp only [matTrace, map_sum, LinearMap.sum_apply, hcomm]
    exact Finset.sum_comm
  have hc3 : matTrace (matMul R J x) = matTrace (matMul R x J) := by
    simp only [matTrace, matMul, hcomm]
    exact Finset.sum_comm
  -- the trace of the field of weight two
  have hy : matTrace (fun a b => y a b + ε₁ • (matMul R J x a b - β • T (𝕜 := R) (x a b))) =
      matTrace y + ε₁ • (matTrace (matMul R J x) - β • T (𝕜 := R) (matTrace x)) := by
    simp only [matTrace, Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_sub_distrib, map_sum]
  have hxx : ∀ a b, matMul R (fun a b => x a b + J a b) (fun a b => x a b + J a b) a b =
      matMul R x x a b + matMul R x J a b + (matMul R J x a b + matMul R J J a b) := fun a b => by
    rw [matMul_add_left, matMul_add_right, matMul_add_right]
  have htxx : matTrace (matMul R (fun a b => x a b + J a b) (fun a b => x a b + J a b)) =
      matTrace (matMul R x x) + matTrace (matMul R x J) + (matTrace (matMul R J x) + matTrace (matMul R J J)) := by
    simp only [matTrace, hxx, Finset.sum_add_distrib]
  have hdd : matMul R (dualOne κ x) (dualOne κ J) a b = matMul R x J a b +
      κ • prod (𝕜 := R) (-1) (x a b) (matTrace J) + (κ • prod (𝕜 := R) (-1) (matTrace x) (J a b) +
        (dl R a b * κ ^ 2) • prod (𝕜 := R) (-1) (matTrace x) (matTrace J)) := by
    have e1 : ∑ e, dl R e b • prod (𝕜 := R) (-1) (x a e) (matTrace J) = prod (𝕜 := R) (-1) (x a b) (matTrace J) :=
      sum_dl_smul' b fun e => prod (𝕜 := R) (-1) (x a e) (matTrace J)
    have e2 : ∑ e, dl R a e • prod (𝕜 := R) (-1) (matTrace x) (J e b) = prod (𝕜 := R) (-1) (matTrace x) (J a b) :=
      sum_dl_smul a fun e => prod (𝕜 := R) (-1) (matTrace x) (J e b)
    have e3 : ∑ e, dl R a e • dl R e b • prod (𝕜 := R) (-1) (matTrace x) (matTrace J) =
        dl R a b • prod (𝕜 := R) (-1) (matTrace x) (matTrace J) :=
      sum_dl_smul a fun e => dl R e b • prod (𝕜 := R) (-1) (matTrace x) (matTrace J)
    have e : ∀ e, prod (𝕜 := R) (-1) (dualOne κ x a e) (dualOne κ J e b) = prod (𝕜 := R) (-1) (x a e) (J e b) +
        κ • dl R e b • prod (𝕜 := R) (-1) (x a e) (matTrace J) +
          (κ • dl R a e • prod (𝕜 := R) (-1) (matTrace x) (J e b) +
            κ ^ 2 • dl R a e • dl R e b • prod (𝕜 := R) (-1) (matTrace x) (matTrace J)) := fun e => by
      simp only [dualOne, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
      module
    simp only [matMul, e, Finset.sum_add_distrib, ← Finset.smul_sum, e1, e2, e3]
    module
  simp only [dualTwo, hxx, htxx, hy, hdd, matTrace_add, map_add, LinearMap.add_apply, hc1, hc2, hc3]
  rw [dualOne, map_add, map_smul]
  linear_combination (norm := module) (hβ - ε₂ • he) • T (𝕜 := R) (x a b) - (hK + ε₂ • he + hα) • T (𝕜 := R) (J a b) +
    ((dl R a b * κ) • (hβ - ε₂ • he)) • T (𝕜 := R) (matTrace x) +
    ((dl R a b * κ) • (ε₂ • h2 - ε₂ • he - ratHalf R • hK - ratHalf R • hα)) • T (𝕜 := R) (matTrace J) +
    ((dl R a b * ε₁ * κ) • h2) • matTrace (matMul R x J) +
    ((dl R a b * ε₁ * κ ^ 2) • h2) • prod (𝕜 := R) (-1) (matTrace x) (matTrace J)

omit [Algebra ℚ R] [VertexAlgebra R V] in
/-- The trace of the image of the field of weight one. -/
theorem matTrace_dualOne (κ : R) (x : I → I → V) :
    matTrace (dualOne κ x) = (1 + Fintype.card I * κ) • matTrace x := by
  simp only [matTrace, dualOne, dl_self, one_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul R]
  module

omit [Algebra ℚ R] [VertexAlgebra R V] in
/-- Exchanging `ε₂` and `ε₃` twice is the identity on the field of weight one. -/
theorem dualOne_dualOne {κ κ' : R} (h : κ + κ' + Fintype.card I * κ * κ' = 0) (x : I → I → V) (a b : I) :
    dualOne κ (dualOne κ' x) a b = x a b := by
  rw [dualOne, matTrace_dualOne, dualOne]
  linear_combination (norm := module) (dl R a b • h) • matTrace x

omit [DecidableEq I] in
/-- The trace of products with the trace. -/
theorem sum_mul_matTrace (x : I → I → V) : ∑ a, prod (𝕜 := R) (-1) (x a a) (matTrace x) =
    prod (𝕜 := R) (-1) (matTrace x) (matTrace x) := by
  rw [matTrace, map_sum (prod (𝕜 := R) (-1)), LinearMap.sum_apply]

/-- The square of the image of the field of weight one, if the products with the trace do not depend on the order. -/
theorem matMul_dualOne {κ : R} {x : I → I → V}
    (hcomm : ∀ a b, prod (𝕜 := R) (-1) (matTrace x) (x a b) = prod (𝕜 := R) (-1) (x a b) (matTrace x)) (a b : I) :
    matMul R (dualOne κ x) (dualOne κ x) a b = matMul R x x a b +
      (2 * κ) • prod (𝕜 := R) (-1) (x a b) (matTrace x) +
        (dl R a b * κ ^ 2) • prod (𝕜 := R) (-1) (matTrace x) (matTrace x) := by
  have e1 : ∑ e, dl R e b • prod (𝕜 := R) (-1) (x a e) (matTrace x) = prod (𝕜 := R) (-1) (x a b) (matTrace x) :=
    sum_dl_smul' b fun e => prod (𝕜 := R) (-1) (x a e) (matTrace x)
  have e2 : ∑ e, dl R a e • prod (𝕜 := R) (-1) (x e b) (matTrace x) = prod (𝕜 := R) (-1) (x a b) (matTrace x) :=
    sum_dl_smul a fun e => prod (𝕜 := R) (-1) (x e b) (matTrace x)
  have e3 : ∑ e, dl R a e • dl R e b • prod (𝕜 := R) (-1) (matTrace x) (matTrace x) =
      dl R a b • prod (𝕜 := R) (-1) (matTrace x) (matTrace x) :=
    sum_dl_smul a fun e => dl R e b • prod (𝕜 := R) (-1) (matTrace x) (matTrace x)
  have e : ∀ e, prod (𝕜 := R) (-1) (dualOne κ x a e) (dualOne κ x e b) = prod (𝕜 := R) (-1) (x a e) (x e b) +
      κ • dl R e b • prod (𝕜 := R) (-1) (x a e) (matTrace x) +
        (κ • dl R a e • prod (𝕜 := R) (-1) (x e b) (matTrace x) +
          κ ^ 2 • dl R a e • dl R e b • prod (𝕜 := R) (-1) (matTrace x) (matTrace x)) := fun e => by
    simp only [dualOne, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hcomm]
    module
  simp only [matMul, e, Finset.sum_add_distrib, ← Finset.smul_sum, e1, e2, e3]
  module

/-- The trace of the square of the image of the field of weight one. -/
theorem matTrace_matMul_dualOne {κ : R} {x : I → I → V}
    (hcomm : ∀ a b, prod (𝕜 := R) (-1) (matTrace x) (x a b) = prod (𝕜 := R) (-1) (x a b) (matTrace x)) :
    matTrace (matMul R (dualOne κ x) (dualOne κ x)) = matTrace (matMul R x x) +
      (2 * κ + Fintype.card I * κ ^ 2) • prod (𝕜 := R) (-1) (matTrace x) (matTrace x) := by
  have e3 : ∑ a, matMul R x x a a = matTrace (matMul R x x) := rfl
  rw [matTrace]
  simp only [matMul_dualOne hcomm, dl_self, one_mul, Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_const,
    Finset.card_univ, sum_mul_matTrace, e3]
  rw [← Nat.cast_smul_eq_nsmul R]
  module

/-- The trace of the image of the field of weight two. -/
theorem matTrace_dualTwo (ε₁ ε₂ κ c : R) (x y : I → I → V) : matTrace (dualTwo ε₁ ε₂ κ c x y) =
    ε₁ • matTrace (matMul R x x) - matTrace y + (ε₁ * κ) • prod (𝕜 := R) (-1) (matTrace x) (matTrace x) -
      (ε₁ * (Fintype.card I + ε₂ * c)) • T (𝕜 := R) (matTrace x) +
      (Fintype.card I : R) • (-κ • matTrace y + (ε₁ * κ * ratHalf R) • matTrace (matMul R x x) +
        (ε₁ * κ ^ 2 * ratHalf R) • prod (𝕜 := R) (-1) (matTrace x) (matTrace x) +
        (ε₁ + ε₂ * κ * ratHalf R - ε₁ * ε₂ * c * κ) • T (𝕜 := R) (matTrace x)) := by
  have e2 : ∑ a, T (𝕜 := R) (x a a) = T (𝕜 := R) (matTrace x) := (map_sum _ _ _).symm
  have e3 : ∑ a, matMul R x x a a = matTrace (matMul R x x) := rfl
  have e4 : ∑ a, y a a = matTrace y := rfl
  conv_lhs => rw [matTrace]
  simp only [dualTwo, dl_self, one_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum,
    Finset.sum_const, Finset.card_univ, sum_mul_matTrace, e2, e3, e4]
  simp only [← Nat.cast_smul_eq_nsmul R]
  module

/-- Exchanging `ε₂` and `ε₃` twice is the identity on the field of weight two, if the normally ordered products of
`tr x` with the entries of `x` do not depend on the order. -/
theorem dualTwo_dualTwo {ε₁ ε₂ ε₃ κ κ' c c' : R} (h₂ : κ' * ε₂ = ε₁) (h₃ : κ * ε₃ = ε₁)
    (h : κ + κ' + Fintype.card I * κ * κ' = 0) (hK : Fintype.card I * ε₁ + ε₂ + ε₃ = 0) (hc : ε₂ * c' = ε₃ * c)
    (x y : I → I → V)
    (hcomm : ∀ a b, prod (𝕜 := R) (-1) (matTrace x) (x a b) = prod (𝕜 := R) (-1) (x a b) (matTrace x)) (a b : I) :
    dualTwo ε₁ ε₂ κ c' (dualOne κ' x) (dualTwo ε₁ ε₃ κ' c x y) a b = y a b := by
  have hh : (2 : R) * ratHalf R = 1 := two_mul_ratHalf
  have hxt : prod (𝕜 := R) (-1) (dualOne κ' x a b) (matTrace x) = prod (𝕜 := R) (-1) (x a b) (matTrace x) +
      (dl R a b * κ') • prod (𝕜 := R) (-1) (matTrace x) (matTrace x) := by
    simp only [dualOne, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  have hTx : T (𝕜 := R) (dualOne κ' x a b) = T (𝕜 := R) (x a b) + (dl R a b * κ') • T (𝕜 := R) (matTrace x) := by
    simp only [dualOne, map_add, map_smul]
  have ha : ε₂ * (1 + Fintype.card I * κ') + ε₃ = 0 := by linear_combination hK + (Fintype.card I : R) * h₂
  have hb : ε₃ * (1 + Fintype.card I * κ) + ε₂ = 0 := by linear_combination hK + (Fintype.card I : R) * h₃
  rw [dualTwo, matMul_dualOne hcomm, matTrace_matMul_dualOne hcomm, matTrace_dualTwo, matTrace_dualOne]
  simp only [map_smul, LinearMap.smul_apply, hxt, hTx]
  rw [dualTwo]
  linear_combination (norm := module) (ε₁ • h) • prod (𝕜 := R) (-1) (x a b) (matTrace x) -
    (ε₁ • hc) • T (𝕜 := R) (x a b) + (dl R a b • h) • matTrace y +
    (dl R a b • ((ε₁ * κ) • hh - (ε₁ * ratHalf R) • h)) • matTrace (matMul R x x) +
    (dl R a b • ((ε₁ * ratHalf R * (κ + κ' + Fintype.card I * κ * κ')) • h -
      (ε₁ * (κ' ^ 2 + Fintype.card I * κ * κ' ^ 2)) • hh)) • prod (𝕜 := R) (-1) (matTrace x) (matTrace x) +
    (dl R a b • (ratHalf R • (κ • ha - κ' • hb + h₂ - h₃) - (ε₁ * (ε₂ * c' - ε₃ * c)) • h)) • T (𝕜 := R) (matTrace x)

/-- The vector `tr y - (ε₁/2) tr(xx) + (ε₃(ε₁c - 1)/2) ∂tr x`. For the fields of weight one and two it is a multiple
of the conformal vector. -/
def stressOf (ε₁ ε₃ c : R) (x y : I → I → V) : V :=
  matTrace y - (ratHalf R * ε₁) • matTrace (matMul R x x) + (ratHalf R * (ε₃ * (ε₁ * c - 1))) • T (𝕜 := R) (matTrace x)

/-- The formulas for the duality are compatible with the conformal vectors, if the normally ordered products of `tr x`
with the entries of `x` do not depend on the order. -/
theorem stressOf_dual {ε₁ ε₂ ε₃ κ c c' : R} (hκ : κ * ε₃ = ε₁) (hK : Fintype.card I * ε₁ + ε₂ + ε₃ = 0)
    (hc : ε₃ * c = ε₂ * c') (x y : I → I → V)
    (hcomm : ∀ a b, prod (𝕜 := R) (-1) (matTrace x) (x a b) = prod (𝕜 := R) (-1) (x a b) (matTrace x)) :
    ε₃ • stressOf ε₁ ε₃ c (dualOne κ x) (dualTwo ε₁ ε₂ κ c' x y) = ε₂ • stressOf ε₁ ε₂ c' x y := by
  have hh : (2 : R) * ratHalf R = 1 := two_mul_ratHalf
  have ha : ε₃ * (1 + Fintype.card I * κ) + ε₂ = 0 := by linear_combination hK + (Fintype.card I : R) * hκ
  rw [stressOf, stressOf, matTrace_dualTwo, matTrace_matMul_dualOne hcomm, matTrace_dualOne, map_smul]
  linear_combination (norm := module) (-ha) • matTrace y +
    ((ratHalf R * ε₁) • ha - (ε₃ * ε₁) • hh) • matTrace (matMul R x x) -
    ((ε₃ * ε₁ * κ) • hh) • prod (𝕜 := R) (-1) (matTrace x) (matTrace x) +
    ((ratHalf R * (ε₂ - ε₃ - ε₁ * ε₂ * c')) • ha + (ε₁ * ε₂ * c' * ε₃ * (1 + Fintype.card I * κ)) • hh +
      (ratHalf R * ε₁ * ε₃ * (1 + Fintype.card I * κ)) • hc) • T (𝕜 := R) (matTrace x)

/-! ### Homomorphisms and the formulas -/

section Hom

variable {S W : Type*} [CommRing S] [Algebra ℚ S] [AddCommGroup W] [Module S W] [VertexAlgebra S W] {σ : R →+* S}

omit [DecidableEq I] [Algebra ℚ R] [VertexAlgebra R V] [Algebra ℚ S] [VertexAlgebra S W] in
/-- Linear maps are compatible with the trace. -/
theorem map_matTrace (φ : V →ₛₗ[σ] W) (x : I → I → V) : φ (matTrace x) = matTrace fun a b => φ (x a b) := map_sum φ _ _

omit [Algebra ℚ R] [VertexAlgebra R V] [Algebra ℚ S] [VertexAlgebra S W] in
/-- Linear maps are compatible with the formula in weight one. -/
theorem map_dualOne (φ : V →ₛₗ[σ] W) (κ : R) (x : I → I → V) (a b : I) :
    φ (dualOne κ x a b) = dualOne (σ κ) (fun a b => φ (x a b)) a b := by
  rw [dualOne, map_add, map_smulₛₗ, map_matTrace, map_mul, map_dl]; rfl

/-- Homomorphisms of vertex algebras are compatible with the formula in weight two. -/
theorem map_dualTwo {φ : V →ₛₗ[σ] W} (hφ : IsVertexHom φ) (ε₁ ε₂ κ c : R) (x y : I → I → V) (a b : I) :
    φ (dualTwo ε₁ ε₂ κ c x y a b) =
      dualTwo (σ ε₁) (σ ε₂) (σ κ) (σ c) (fun a b => φ (x a b)) (fun a b => φ (y a b)) a b := by
  have h : ∀ a b, φ (matMul R x x a b) = matMul S (fun a b => φ (x a b)) (fun a b => φ (x a b)) a b := fun a b => by
    simp only [matMul, map_sum, hφ.map_prod]
  have ht : φ (matTrace (matMul R x x)) = matTrace (matMul S (fun a b => φ (x a b)) fun a b => φ (x a b)) := by
    rw [map_matTrace]
    simp only [h]
  simp only [dualTwo, map_add, map_sub, map_smulₛₗ, map_mul, map_neg, map_pow, map_dl, map_ratHalf, map_natCast, h, ht,
    hφ.map_prod, hφ.map_T, map_matTrace φ x, map_matTrace φ y]

omit [DecidableEq I] in
/-- Homomorphisms of vertex algebras are compatible with the formula for the conformal vector. -/
theorem map_stressOf {φ : V →ₛₗ[σ] W} (hφ : IsVertexHom φ) (ε₁ ε₃ c : R) (x y : I → I → V) :
    φ (stressOf ε₁ ε₃ c x y) = stressOf (σ ε₁) (σ ε₃) (σ c) (fun a b => φ (x a b)) fun a b => φ (y a b) := by
  have ht : φ (matTrace (matMul R x x)) = matTrace (matMul S (fun a b => φ (x a b)) fun a b => φ (x a b)) := by
    rw [map_matTrace]
    simp only [matMul, map_sum, hφ.map_prod]
    rfl
  simp only [stressOf, map_add, map_sub, map_smulₛₗ, map_mul, map_ratHalf, map_one, ht, hφ.map_T, map_matTrace φ x,
    map_matTrace φ y]

end Hom

end Formula

/-! ### The coefficients of weight one and two of the second kind of Miura factor -/

section Factor

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I] [Fintype I] {β α κ : R} (i : ℕ)

/-- The coefficient of weight one of a factor of the second kind. -/
theorem dualFactor_one_eq (a b : I) : dualFactor β α κ i 1 a b = dualOne κ (cur β i) a b := dualFactor_one i a b

/-- The coefficient of weight two of a factor of the second kind. -/
theorem dualFactor_two_eq (hκ : κ * α = 1) (a b : I) : dualFactor β α κ i 2 a b =
    matMul R (cur β i) (cur β i) a b + κ • prod (𝕜 := R) (-1) (cur β i a b) (matTrace (cur β i)) +
      α • T (𝕜 := R) (cur β i a b) + dl R a b • (T (𝕜 := R) (matTrace (cur β i)) + (κ * ratHalf R) •
        (matTrace (matMul R (cur β i) (cur β i)) +
          κ • prod (𝕜 := R) (-1) (matTrace (cur β i)) (matTrace (cur β i)) +
          (α + Fintype.card I) • T (𝕜 := R) (matTrace (cur β i)))) := by
  have h1 : ∀ a b : I, dualStep β α i (dualFactor β α κ i 1) a b = matMul R (cur β i) (cur β i) a b +
      κ • prod (𝕜 := R) (-1) (cur β i a b) (matTrace (cur β i)) + α • T (𝕜 := R) (cur β i a b) +
        dl R a b • T (𝕜 := R) (matTrace (cur β i)) := fun a b => by
    have e1 : ∑ x, dl R x b • prod (𝕜 := R) (-1) (cur β i a x) (matTrace (cur β i)) =
        prod (𝕜 := R) (-1) (cur β i a b) (matTrace (cur β i)) :=
      sum_dl_smul' b fun x => prod (𝕜 := R) (-1) (cur β i a x) (matTrace (cur β i))
    simp only [dualStep, dualFactor_one_eq, dualOne, map_add, map_smul, Finset.sum_add_distrib, mul_smul, matMul]
    rw [← e1, Finset.smul_sum]
    simp only [smul_comm κ]
    linear_combination (norm := module) (dl R a b • hκ) • T (𝕜 := R) (matTrace (cur β i))
  have h2 : dualTrace β α i (dualFactor (I := I) β α κ i 1) = matTrace (matMul R (cur β i) (cur β i)) +
      κ • prod (𝕜 := R) (-1) (matTrace (cur β i)) (matTrace (cur β i)) +
        (α + Fintype.card I) • T (𝕜 := R) (matTrace (cur β i)) := by
    have e1 : ∑ x : I, prod (𝕜 := R) (-1) (cur β i x x) (matTrace (cur β i)) =
        prod (𝕜 := R) (-1) (matTrace (cur β i)) (matTrace (cur β i)) := by
      rw [matTrace, map_sum (prod (𝕜 := R) (-1)), LinearMap.sum_apply]
    have e2 : ∑ x : I, T (𝕜 := R) (cur β i x x) = T (𝕜 := R) (matTrace (cur β i)) := (map_sum _ _ _).symm
    simp only [dualTrace, h1, Finset.sum_add_distrib, ← Finset.smul_sum, e1, e2, dl_self, one_smul, Finset.sum_const,
      Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul R]
    change matTrace _ + _ + _ + _ = _
    module
  change dualFactor β α κ i (1 + 1) a b = _
  rw [dualFactor_succ, h1, h2, ← ratHalf_eq_ratInv]
  module

/-- A vertex subalgebra that contains the currents of the copy `i` contains the coefficients of the factor. -/
theorem dualFactor_mem {S : VertexSubalgebra R (AffineCopies I β)} (h : ∀ a b, cur β i a b ∈ S.carrier) (m : ℕ)
    (a b : I) : dualFactor β α κ i m a b ∈ S.carrier := by
  have hstep : ∀ U : I → I → AffineCopies I β, (∀ a b, U a b ∈ S.carrier) →
      ∀ a b, dualStep β α i U a b ∈ S.carrier := fun U hU a b =>
    add_mem (sum_mem fun x _ => S.prod_mem' _ (h a x) (hU x b)) (Submodule.smul_mem _ _ (S.T_mem' (hU a b)))
  induction m generalizing a b with
  | zero => exact Submodule.smul_mem _ _ S.vac_mem'
  | succ m ih =>
    rw [dualFactor_succ]
    exact add_mem (hstep _ ih a b) (Submodule.smul_mem _ _ (sum_mem fun x _ => hstep _ ih x x))

end Factor

end RectangularW
