module

public import VertexAlgebraTools.Basic.MatrixProducts
public import RectangularW.Super.Miura.DualFactor

import Mathlib.Tactic.LinearCombination

/-!
# The formulas for the duality `ε₂ ↔ ε₃` for even and odd indices

Let `p` be the parities of the elements of a finite set `I`, let `K₁` be the number of the even indices and `K₂` the
number of the odd ones. Let `x` and `y` be matrices of vectors of a vertex superalgebra, with rows and columns in `I`.
This file contains the formulas of `RectangularW.Miura.DualRealization` for this case. The normally ordered product
`(xy)^{ab} = ∑ₑ x^{ae}₍₋₁₎y^{eb}` contains no signs (`matMul`). The trace becomes the supertrace
`str x = ∑ₐ (-1)^{|a|} x^{aa}` (`matTrace`), and the number of the indices becomes `K₁ - K₂`:

`dualOne p κ x = x + κ str x`,

`dualTwo p ε₁ ε₂ κ c x y = ε₁ xx - y + ε₁κ x str x - ε₁(K₁ - K₂ + ε₂c) ∂x`
`  + (-κ str y + (ε₁κ/2) str(xx) + (ε₁κ²/2) (str x)² + (ε₁ + ε₂κ/2 - ε₁ε₂κc) ∂str x)`,

where a vector without matrix indices stands for a multiple of the identity matrix. If the entries `(a, b)` of `x` and
`y` have the parities `|a| + |b|`, then so do those of these two matrices (`dualOne_homog`, `dualTwo_homog`).

In `RectangularW.Super.Duality` the two expressions are the images of the generators of weight one and two of `W_{1+∞}`
with matrix coefficients under the duality, for `κ = ε₁/ε₃` and the parameter `c` of the algebra
`MatW1Inf p R ε₁ ε₂ c` that contains `x` and `y`. The calculations of this file hold in every vertex superalgebra.

* `dualOne_dualOne`, `dualTwo_dualTwo`: if one applies the formulas twice, with `ε₂` and `ε₃` exchanged, one gets `x`
  and `y`. `stressOf_dual`: they are compatible with the formulas for the conformal vectors. In weight two these
  statements hold if the normally ordered products of `str x` with the entries of `x` do not depend on the order.
* `dualTwo_coprod`: the formulas exchange the two factors of the coproduct. `stressOf_coprod`: the formula for the
  conformal vector and the coproduct. In these statements the entries of two matrices `x` and `x'` supercommute,

  `x^{ab}₍₋₁₎x'^{cd} = (-1)^{(|a|+|b|)(|c|+|d|)} x'^{cd}₍₋₁₎x^{ab}`.

  The sign does not occur in the results, because `str x'` is even, so that its products with the entries of `x` do not
  depend on the order (`prod_matTrace_comm`), and because `str(xx') = str(x'x)` (`matTrace_matMul_comm`).
* `dualFactor_one_eq`, `dualFactor_two_eq`: the coefficients of weight one and two of a factor of the second kind. They
  are given by the formulas `dualOne` and `dualTwo` for one factor of the first kind (`smul_dualFactor_two`).
-/

@[expose] public section

noncomputable section

namespace RectangularW.Super

open VertexAlgebraTools VertexSuperAlgebra LinearOPE

/-! ### The images of the fields of weight one and two under the duality -/

section Formula

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V] {I : Type*}
  [DecidableEq I] [Fintype I] {p : I → Parity}

variable (R p) in
/-- **The supertrace** `str x = ∑ₐ (-1)^{|a|} x^{aa}` of a matrix of vectors. -/
def matTrace (x : I → I → V) : V := ∑ a, sgn R (p a) • x a a

variable (p) in
/-- The image of the field of weight one under the duality: `x + κ str x`, for `κ = ε₁/ε₃`. -/
def dualOne (κ : R) (x : I → I → V) (a b : I) : V := x a b + (dl R a b * κ) • matTrace R p x

variable (p) in
/-- The image of the field of weight two under the duality, for `κ = ε₁/ε₃`, where `c` is the parameter of the algebra
`MatW1Inf p R ε₁ ε₂ c` that contains `x` and `y`:

`ε₁ xx - y + ε₁κ x str x - ε₁(K₁ - K₂ + ε₂c) ∂x`
`  + (-κ str y + (ε₁κ/2) str(xx) + (ε₁κ²/2) (str x)² + (ε₁ + ε₂κ/2 - ε₁ε₂κc) ∂str x) 1`. -/
def dualTwo (ε₁ ε₂ κ c : R) (x y : I → I → V) (a b : I) : V :=
  ε₁ • matMul R x x a b - y a b + (ε₁ * κ) • prod (𝕜 := R) (-1) (x a b) (matTrace R p x) -
    (ε₁ * (sdim R p + ε₂ * c)) • T (𝕜 := R) (x a b) +
    dl R a b • (-κ • matTrace R p y + (ε₁ * κ * ratHalf R) • matTrace R p (matMul R x x) +
      (ε₁ * κ ^ 2 * ratHalf R) • prod (𝕜 := R) (-1) (matTrace R p x) (matTrace R p x) +
      (ε₁ + ε₂ * κ * ratHalf R - ε₁ * ε₂ * c * κ) • T (𝕜 := R) (matTrace R p x))

omit [DecidableEq I] in
/-- The supertrace is even, if the entries `(a, b)` of the matrix have the parities `|a| + |b|`. -/
theorem matTrace_even {x : I → I → V} (hx : ∀ a b, proj (𝕜 := R) (p a + p b) (x a b) = x a b) :
    proj (𝕜 := R) .even (matTrace R p x) = matTrace R p x := supertrace_even hx

/-- The entry `(a, b)` of `dualOne p κ x` has the parity `|a| + |b|`, if this holds for `x`. -/
theorem dualOne_homog (κ : R) {x : I → I → V} (hx : ∀ a b, proj (𝕜 := R) (p a + p b) (x a b) = x a b) (a b : I) :
    proj (𝕜 := R) (p a + p b) (dualOne p κ x a b) = dualOne p κ x a b := by
  rw [dualOne, mul_smul, map_add, hx, dl_smul_homog (by rw [map_smul, matTrace_even hx])]

/-- The entry `(a, b)` of `dualTwo p ε₁ ε₂ κ c x y` has the parity `|a| + |b|`, if this holds for `x` and `y`. -/
theorem dualTwo_homog (ε₁ ε₂ κ c : R) {x y : I → I → V} (hx : ∀ a b, proj (𝕜 := R) (p a + p b) (x a b) = x a b)
    (hy : ∀ a b, proj (𝕜 := R) (p a + p b) (y a b) = y a b) (a b : I) :
    proj (𝕜 := R) (p a + p b) (dualTwo p ε₁ ε₂ κ c x y a b) = dualTwo p ε₁ ε₂ κ c x y a b := by
  have ht := matTrace_even hx
  have hxx : ∀ a b, proj (𝕜 := R) (p a + p b) (matMul R x x a b) = matMul R x x a b := matrix_mul_homog hx hx (-1)
  have h1 : proj (𝕜 := R) (p a + p b) (prod (𝕜 := R) (-1) (x a b) (matTrace R p x)) = _ :=
    Parity.add_even (p a + p b) ▸ isHomog_prod (-1) (hx a b) ht
  have h2 : proj (𝕜 := R) .even (prod (𝕜 := R) (-1) (matTrace R p x) (matTrace R p x)) = _ := isHomog_prod (-1) ht ht
  rw [dualTwo, map_add, map_sub, map_add, map_sub, map_smul, map_smul, map_smul, hxx, hy, h1, isHomog_T (hx a b),
    dl_smul_homog]
  simp only [map_add, map_smul, matTrace_even hy, matTrace_even hxx, isHomog_T ht, h2]

section Trace

omit [Algebra ℚ R] [VertexSuperAlgebra R V]

omit [DecidableEq I] in
/-- The supertrace is additive. -/
theorem matTrace_add (x y : I → I → V) :
    matTrace R p (fun a b => x a b + y a b) = matTrace R p x + matTrace R p y := by
  simp only [matTrace, smul_add, Finset.sum_add_distrib]

omit [DecidableEq I] in
/-- The supertrace of a difference. -/
theorem matTrace_sub (x y : I → I → V) :
    matTrace R p (fun a b => x a b - y a b) = matTrace R p x - matTrace R p y := by
  simp only [matTrace, smul_sub, Finset.sum_sub_distrib]

omit [DecidableEq I] in
/-- The supertrace of a multiple of a matrix. -/
theorem matTrace_smul (r : R) (x : I → I → V) : matTrace R p (fun a b => r • x a b) = r • matTrace R p x := by
  simp only [matTrace, Finset.smul_sum, smul_comm r]

/-- The supertrace of a multiple of the identity matrix: `str (v · 1) = (K₁ - K₂) v`. -/
theorem matTrace_scalar (v : V) : matTrace R p (fun a b => dl R a b • v) = sdim R p • v := by
  simp only [matTrace, dl_self, one_smul, sum_sgn_smul]

omit [DecidableEq I] in
/-- Linear maps, which may be semilinear over a homomorphism of the base rings, are compatible with the supertrace. -/
theorem map_matTrace {S W : Type*} [CommRing S] [AddCommGroup W] [Module S W] {σ : R →+* S} (φ : V →ₛₗ[σ] W)
    (x : I → I → V) : φ (matTrace R p x) = matTrace S p fun a b => φ (x a b) := by
  simp only [matTrace, map_sum, map_smulₛₗ, map_sgn]

end Trace

omit [DecidableEq I] in
/-- The supertrace of the products of the entries of a matrix with a vector. -/
theorem matTrace_prod (x : I → I → V) (v : V) :
    matTrace R p (fun a b => prod (𝕜 := R) (-1) (x a b) v) = prod (𝕜 := R) (-1) (matTrace R p x) v :=
  (map_matTrace ((prod (𝕜 := R) (-1)).flip v) x).symm

omit [Algebra ℚ R] [VertexSuperAlgebra R V] in
/-- The matrix `x + κ str x` as the sum of `x` and a multiple of the identity matrix. -/
private theorem dualOne_eq (κ : R) (x : I → I → V) :
    dualOne p κ x = fun a b => x a b + dl R a b • κ • matTrace R p x := by
  funext a b
  rw [dualOne, mul_smul]

/-- The product of the images of two matrices in weight one. -/
theorem matMul_dualOne_dualOne (κ : R) (x y : I → I → V) (a b : I) : matMul R (dualOne p κ x) (dualOne p κ y) a b =
    matMul R x y a b + κ • prod (𝕜 := R) (-1) (x a b) (matTrace R p y) +
      κ • prod (𝕜 := R) (-1) (matTrace R p x) (y a b) +
        (dl R a b * κ ^ 2) • prod (𝕜 := R) (-1) (matTrace R p x) (matTrace R p y) := by
  rw [dualOne_eq, dualOne_eq, matMul_add_left, matMul_add_right, matMul_add_right, matMul_scalar_left,
    matMul_scalar_right, matMul_scalar_right]
  simp only [map_smul, LinearMap.smul_apply]
  module

omit [Algebra ℚ R] [VertexSuperAlgebra R V] in
/-- The formula for the field of weight one is additive. -/
theorem dualOne_add (κ : R) (x x' : I → I → V) (a b : I) :
    dualOne p κ (fun a b => x a b + x' a b) a b = dualOne p κ x a b + dualOne p κ x' a b := by
  rw [dualOne, dualOne, dualOne, matTrace_add]
  module

omit [Algebra ℚ R] [VertexSuperAlgebra R V] in
/-- The supertrace of the image of the field of weight one is `(1 + (K₁ - K₂)κ) str x`. -/
theorem matTrace_dualOne (κ : R) (x : I → I → V) :
    matTrace R p (dualOne p κ x) = (1 + sdim R p * κ) • matTrace R p x := by
  rw [dualOne_eq, matTrace_add, matTrace_scalar]
  module

omit [Algebra ℚ R] [VertexSuperAlgebra R V] in
/-- Exchanging `ε₂` and `ε₃` twice is the identity on the field of weight one. -/
theorem dualOne_dualOne {κ κ' : R} (h : κ + κ' + sdim R p * κ * κ' = 0) (x : I → I → V) (a b : I) :
    dualOne p κ (dualOne p κ' x) a b = x a b := by
  rw [dualOne, matTrace_dualOne, dualOne]
  linear_combination (norm := module) (dl R a b • h) • matTrace R p x

/-- The square of the image of the field of weight one, if the products with the supertrace do not depend on the
order. -/
theorem matMul_dualOne {κ : R} {x : I → I → V} (hcomm : ∀ a b, prod (𝕜 := R) (-1) (matTrace R p x) (x a b) =
      prod (𝕜 := R) (-1) (x a b) (matTrace R p x)) (a b : I) :
    matMul R (dualOne p κ x) (dualOne p κ x) a b = matMul R x x a b +
      (2 * κ) • prod (𝕜 := R) (-1) (x a b) (matTrace R p x) +
        (dl R a b * κ ^ 2) • prod (𝕜 := R) (-1) (matTrace R p x) (matTrace R p x) := by
  rw [matMul_dualOne_dualOne, hcomm]
  module

/-- The supertrace of the square of the image of the field of weight one. -/
theorem matTrace_matMul_dualOne {κ : R} {x : I → I → V} (hcomm : ∀ a b, prod (𝕜 := R) (-1) (matTrace R p x) (x a b) =
      prod (𝕜 := R) (-1) (x a b) (matTrace R p x)) :
    matTrace R p (matMul R (dualOne p κ x) (dualOne p κ x)) = matTrace R p (matMul R x x) +
      (2 * κ + sdim R p * κ ^ 2) • prod (𝕜 := R) (-1) (matTrace R p x) (matTrace R p x) := by
  rw [show matMul R (dualOne p κ x) (dualOne p κ x) = _ from funext fun a => funext (matMul_dualOne hcomm a)]
  simp only [mul_smul, matTrace_add, matTrace_smul, matTrace_prod, matTrace_scalar]
  module

/-- The supertrace of the image of the field of weight two. -/
theorem matTrace_dualTwo (ε₁ ε₂ κ c : R) (x y : I → I → V) : matTrace R p (dualTwo p ε₁ ε₂ κ c x y) =
    ε₁ • matTrace R p (matMul R x x) - matTrace R p y +
      (ε₁ * κ) • prod (𝕜 := R) (-1) (matTrace R p x) (matTrace R p x) -
      (ε₁ * (sdim R p + ε₂ * c)) • T (𝕜 := R) (matTrace R p x) +
      sdim R p • (-κ • matTrace R p y + (ε₁ * κ * ratHalf R) • matTrace R p (matMul R x x) +
        (ε₁ * κ ^ 2 * ratHalf R) • prod (𝕜 := R) (-1) (matTrace R p x) (matTrace R p x) +
        (ε₁ + ε₂ * κ * ratHalf R - ε₁ * ε₂ * c * κ) • T (𝕜 := R) (matTrace R p x)) := by
  rw [show dualTwo p ε₁ ε₂ κ c x y = fun a b => dualTwo p ε₁ ε₂ κ c x y a b from rfl]
  simp only [dualTwo, matTrace_add, matTrace_sub, matTrace_smul, matTrace_prod, matTrace_scalar,
    ← map_matTrace (T (𝕜 := R)) x]

/-- Exchanging `ε₂` and `ε₃` twice is the identity on the field of weight two, if the normally ordered products of
`str x` with the entries of `x` do not depend on the order. -/
theorem dualTwo_dualTwo {ε₁ ε₂ ε₃ κ κ' c c' : R} (h₂ : κ' * ε₂ = ε₁) (h₃ : κ * ε₃ = ε₁)
    (h : κ + κ' + sdim R p * κ * κ' = 0) (hK : sdim R p * ε₁ + ε₂ + ε₃ = 0) (hc : ε₂ * c' = ε₃ * c)
    (x y : I → I → V) (hcomm : ∀ a b, prod (𝕜 := R) (-1) (matTrace R p x) (x a b) =
      prod (𝕜 := R) (-1) (x a b) (matTrace R p x)) (a b : I) :
    dualTwo p ε₁ ε₂ κ c' (dualOne p κ' x) (dualTwo p ε₁ ε₃ κ' c x y) a b = y a b := by
  have hh : (2 : R) * ratHalf R = 1 := two_mul_ratHalf
  have hxt : prod (𝕜 := R) (-1) (dualOne p κ' x a b) (matTrace R p x) =
      prod (𝕜 := R) (-1) (x a b) (matTrace R p x) +
        (dl R a b * κ') • prod (𝕜 := R) (-1) (matTrace R p x) (matTrace R p x) := by
    simp only [dualOne, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  have hTx : T (𝕜 := R) (dualOne p κ' x a b) =
      T (𝕜 := R) (x a b) + (dl R a b * κ') • T (𝕜 := R) (matTrace R p x) := by
    simp only [dualOne, map_add, map_smul]
  have ha : ε₂ * (1 + sdim R p * κ') + ε₃ = 0 := by linear_combination hK + sdim R p * h₂
  have hb : ε₃ * (1 + sdim R p * κ) + ε₂ = 0 := by linear_combination hK + sdim R p * h₃
  rw [dualTwo, matMul_dualOne hcomm, matTrace_matMul_dualOne hcomm, matTrace_dualTwo, matTrace_dualOne]
  simp only [map_smul, LinearMap.smul_apply, hxt, hTx]
  rw [dualTwo]
  linear_combination (norm := module) (ε₁ • h) • prod (𝕜 := R) (-1) (x a b) (matTrace R p x) -
    (ε₁ • hc) • T (𝕜 := R) (x a b) + (dl R a b • h) • matTrace R p y +
    (dl R a b • ((ε₁ * κ) • hh - (ε₁ * ratHalf R) • h)) • matTrace R p (matMul R x x) +
    (dl R a b • ((ε₁ * ratHalf R * (κ + κ' + sdim R p * κ * κ')) • h -
      (ε₁ * (κ' ^ 2 + sdim R p * κ * κ' ^ 2)) • hh)) • prod (𝕜 := R) (-1) (matTrace R p x) (matTrace R p x) +
    (dl R a b • (ratHalf R • (κ • ha - κ' • hb + h₂ - h₃) - (ε₁ * (ε₂ * c' - ε₃ * c)) • h)) •
      T (𝕜 := R) (matTrace R p x)

variable (p) in
/-- The vector `str y - (ε₁/2) str(xx) + (ε₃(ε₁c - 1)/2) ∂str x`. For the fields of weight one and two it is a multiple
of the conformal vector. -/
def stressOf (ε₁ ε₃ c : R) (x y : I → I → V) : V := matTrace R p y - (ratHalf R * ε₁) • matTrace R p (matMul R x x) +
  (ratHalf R * (ε₃ * (ε₁ * c - 1))) • T (𝕜 := R) (matTrace R p x)

/-- The formulas for the duality are compatible with the conformal vectors, if the normally ordered products of `str x`
with the entries of `x` do not depend on the order. -/
theorem stressOf_dual {ε₁ ε₂ ε₃ κ c c' : R} (hκ : κ * ε₃ = ε₁) (hK : sdim R p * ε₁ + ε₂ + ε₃ = 0)
    (hc : ε₃ * c = ε₂ * c') (x y : I → I → V) (hcomm : ∀ a b, prod (𝕜 := R) (-1) (matTrace R p x) (x a b) =
      prod (𝕜 := R) (-1) (x a b) (matTrace R p x)) :
    ε₃ • stressOf p ε₁ ε₃ c (dualOne p κ x) (dualTwo p ε₁ ε₂ κ c' x y) = ε₂ • stressOf p ε₁ ε₂ c' x y := by
  have hh : (2 : R) * ratHalf R = 1 := two_mul_ratHalf
  have ha : ε₃ * (1 + sdim R p * κ) + ε₂ = 0 := by linear_combination hK + sdim R p * hκ
  rw [stressOf, stressOf, matTrace_dualTwo, matTrace_matMul_dualOne hcomm, matTrace_dualOne, map_smul]
  linear_combination (norm := module) (-ha) • matTrace R p y +
    ((ratHalf R * ε₁) • ha - (ε₃ * ε₁) • hh) • matTrace R p (matMul R x x) -
    ((ε₃ * ε₁ * κ) • hh) • prod (𝕜 := R) (-1) (matTrace R p x) (matTrace R p x) +
    ((ratHalf R * (ε₂ - ε₃ - ε₁ * ε₂ * c')) • ha + (ε₁ * ε₂ * c' * ε₃ * (1 + sdim R p * κ)) • hh +
      (ratHalf R * ε₁ * ε₃ * (1 + sdim R p * κ)) • hc) • T (𝕜 := R) (matTrace R p x)

/-! ### The formulas and the coproduct -/

section Coproduct

variable {x x' : I → I → V} (hcomm : ∀ a b a' b', prod (𝕜 := R) (-1) (x a b) (x' a' b') =
  Parity.koszulSign R (p a + p b) (p a' + p b') • prod (𝕜 := R) (-1) (x' a' b') (x a b))

include hcomm

omit [DecidableEq I] in
/-- Let the entries of `x` and `x'` supercommute. The supertrace of `x'` is even, so the entries of `x` may be exchanged
with it. -/
theorem prod_matTrace_comm (a b : I) :
    prod (𝕜 := R) (-1) (x a b) (matTrace R p x') = prod (𝕜 := R) (-1) (matTrace R p x') (x a b) := by
  simp only [matTrace, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hcomm, Parity.add_self,
    Parity.koszulSign_even_right, one_smul]

omit [DecidableEq I] in
/-- If the entries of `x` and `x'` supercommute, then `str(xx') = str(x'x)`. -/
theorem matTrace_matMul_comm : matTrace R p (matMul R x x') = matTrace R p (matMul R x' x) := by
  simp only [matTrace, matMul, hcomm]
  exact supertrace_swap fun a b => prod (𝕜 := R) (-1) (x' a b) (x b a)

omit [DecidableEq I] in
/-- If the entries of `x` and `x'` supercommute, then `str((x + x')²) = str(xx) + 2 str(xx') + str(x'x')`. -/
private theorem matTrace_matMul_add : matTrace R p (matMul R (fun a b => x a b + x' a b) fun a b => x a b + x' a b) =
    matTrace R p (matMul R x x) + (2 : R) • matTrace R p (matMul R x x') + matTrace R p (matMul R x' x') := by
  have h : matMul R (fun a b => x a b + x' a b) (fun a b => x a b + x' a b) =
      fun a b => matMul R x x a b + matMul R x x' a b + (matMul R x' x a b + matMul R x' x' a b) := by
    funext a b
    rw [matMul_add_left, matMul_add_right, matMul_add_right]
  rw [h, matTrace_add, matTrace_add, matTrace_add, ← matTrace_matMul_comm hcomm]
  module

/-- **The formulas for the duality exchange the two factors of the coproduct.** Let the entries of `x` and `x'`
supercommute. The coproduct of the fields of weight one and two is given by the matrices `x + x'` and
`y + y' - ε₁ε₂c ∂x' + ε₁ xx'`, if `x`, `y` are the fields of the first factor, with the parameter `c`, and `x'`, `y'`
those of the second factor, with the parameter `c'`. The image of the field of weight two under the duality is again of
this form, with the images of `x'`, `y'` as the fields of the first factor and those of `x`, `y` as the fields of the
second one. Here `ε₂c' = ε₃c₁`, where `c₁` is the parameter for the images of `x'` and `y'`. For the field of weight one
see `dualOne_add`. -/
theorem dualTwo_coprod (ε₁ ε₂ κ c c' : R) (y y' : I → I → V) (a b : I) :
    dualTwo p ε₁ ε₂ κ (c + c') (fun a b => x a b + x' a b)
        (fun a b => y a b + y' a b - (ε₁ * ε₂ * c) • T (𝕜 := R) (x' a b) + ε₁ • matMul R x x' a b) a b =
      dualTwo p ε₁ ε₂ κ c' x' y' a b + dualTwo p ε₁ ε₂ κ c x y a b -
        (ε₁ * ε₂ * c') • T (𝕜 := R) (dualOne p κ x a b) + ε₁ • matMul R (dualOne p κ x') (dualOne p κ x) a b := by
  have h : prod (𝕜 := R) (-1) (matTrace R p x) (matTrace R p x') =
      prod (𝕜 := R) (-1) (matTrace R p x') (matTrace R p x) := by
    rw [show matTrace R p x = ∑ a, sgn R (p a) • x a a from rfl]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, prod_matTrace_comm hcomm]
  simp only [dualTwo, matTrace_matMul_add hcomm, matMul_dualOne_dualOne, matMul_add_left, matMul_add_right,
    matTrace_add, matTrace_sub, matTrace_smul, ← map_matTrace (T (𝕜 := R)), map_add, LinearMap.add_apply,
    prod_matTrace_comm hcomm, h]
  rw [dualOne, map_add, map_smul]
  linear_combination (norm := module) (dl R a b * ε₁ * κ) • two_mul_ratHalf (R := R) • matTrace R p (matMul R x x') +
    (dl R a b * ε₁ * κ ^ 2) • two_mul_ratHalf (R := R) • prod (𝕜 := R) (-1) (matTrace R p x') (matTrace R p x)

omit [DecidableEq I] in
/-- **The formula for the conformal vector and the coproduct**, for matrices `x`, `y` and `x'`, `y'` as in
`dualTwo_coprod`. Here the parameters of the algebras are `ε₁`, `ε₃` and `c` or `c'`. -/
theorem stressOf_coprod (ε₁ ε₃ c c' : R) (y y' : I → I → V) :
    stressOf p ε₁ ε₃ (c + c') (fun a b => x a b + x' a b)
        (fun a b => y a b + y' a b - (ε₁ * ε₃ * c) • T (𝕜 := R) (x' a b) + ε₁ • matMul R x x' a b) =
      stressOf p ε₁ ε₃ c x y + stressOf p ε₁ ε₃ c' x' y' +
        (ratHalf R * (ε₁ * ε₃ * c')) • T (𝕜 := R) (matTrace R p x) -
        (ratHalf R * (ε₁ * ε₃ * c)) • T (𝕜 := R) (matTrace R p x') := by
  simp only [stressOf, matTrace_matMul_add hcomm, matTrace_add, matTrace_sub, matTrace_smul,
    ← map_matTrace (T (𝕜 := R)), map_add]
  linear_combination (norm := module) ((ε₁ * ε₃ * c) • two_mul_ratHalf (R := R)) • T (𝕜 := R) (matTrace R p x') -
    (ε₁ • two_mul_ratHalf (R := R)) • matTrace R p (matMul R x x')

end Coproduct

/-! ### Homomorphisms and the formulas -/

section Hom

variable {S W : Type*} [CommRing S] [Algebra ℚ S] [AddCommGroup W] [Module S W] [VertexSuperAlgebra S W] {σ : R →+* S}

omit [Algebra ℚ R] [VertexSuperAlgebra R V] [Algebra ℚ S] [VertexSuperAlgebra S W] in
/-- Linear maps are compatible with the formula in weight one. -/
theorem map_dualOne (φ : V →ₛₗ[σ] W) (κ : R) (x : I → I → V) (a b : I) :
    φ (dualOne p κ x a b) = dualOne p (σ κ) (fun a b => φ (x a b)) a b := by
  rw [dualOne, map_add, map_smulₛₗ, map_matTrace, map_mul, map_dl]; rfl

/-- Homomorphisms of vertex superalgebras are compatible with the formula in weight two. -/
theorem map_dualTwo {φ : V →ₛₗ[σ] W} (hφ : IsVertexHom φ) (ε₁ ε₂ κ c : R) (x y : I → I → V) (a b : I) :
    φ (dualTwo p ε₁ ε₂ κ c x y a b) =
      dualTwo p (σ ε₁) (σ ε₂) (σ κ) (σ c) (fun a b => φ (x a b)) (fun a b => φ (y a b)) a b := by
  simp only [dualTwo, map_add, map_sub, map_smulₛₗ, map_mul, map_neg, map_pow, map_dl, map_ratHalf, sdim, map_sum,
    map_sgn, map_matMul hφ, hφ.map_prod, hφ.map_T, map_matTrace φ]

omit [DecidableEq I] in
/-- Homomorphisms of vertex superalgebras are compatible with the formula for the conformal vector. -/
theorem map_stressOf {φ : V →ₛₗ[σ] W} (hφ : IsVertexHom φ) (ε₁ ε₃ c : R) (x y : I → I → V) :
    φ (stressOf p ε₁ ε₃ c x y) = stressOf p (σ ε₁) (σ ε₃) (σ c) (fun a b => φ (x a b)) fun a b => φ (y a b) := by
  simp only [stressOf, map_add, map_sub, map_smulₛₗ, map_mul, map_ratHalf, map_one, map_matMul hφ, hφ.map_T,
    map_matTrace φ]

end Hom

end Formula

/-! ### The coefficients of weight one and two of the second kind of Miura factor -/

section Factor

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I] [Fintype I] {p : I → Parity} {β α κ : R}
  (i : ℕ)

/-- The coefficient of weight one of a factor of the second kind. -/
theorem dualFactor_one_eq (a b : I) : dualFactor p β α κ i 1 a b = dualOne p κ (cur p β i) a b := dualFactor_one i a b

/-- The coefficient of weight two of a factor of the second kind. -/
theorem dualFactor_two_eq (hκ : κ * α = 1) (a b : I) : dualFactor p β α κ i 2 a b =
    matMul R (cur p β i) (cur p β i) a b + κ • prod (𝕜 := R) (-1) (cur p β i a b) (matTrace R p (cur p β i)) +
      α • T (𝕜 := R) (cur p β i a b) + dl R a b • (T (𝕜 := R) (matTrace R p (cur p β i)) + (κ * ratHalf R) •
        (matTrace R p (matMul R (cur p β i) (cur p β i)) +
          κ • prod (𝕜 := R) (-1) (matTrace R p (cur p β i)) (matTrace R p (cur p β i)) +
          (α + sdim R p) • T (𝕜 := R) (matTrace R p (cur p β i)))) := by
  have h1 : dualStep p β α i (dualFactor p β α κ i 1) = fun a b => matMul R (cur p β i) (cur p β i) a b +
      κ • prod (𝕜 := R) (-1) (cur p β i a b) (matTrace R p (cur p β i)) + α • T (𝕜 := R) (cur p β i a b) +
        dl R a b • T (𝕜 := R) (matTrace R p (cur p β i)) := by
    funext a b
    change matMul R (cur p β i) (dualFactor p β α κ i 1) a b + α • T (𝕜 := R) (dualFactor p β α κ i 1 a b) = _
    rw [show dualFactor p β α κ i 1 = dualOne p κ (cur p β i) from funext fun a => funext (dualFactor_one_eq i a),
      dualOne_eq, matMul_add_right, matMul_scalar_right]
    simp only [map_add, map_smul]
    linear_combination (norm := module) (dl R a b • hκ) • T (𝕜 := R) (matTrace R p (cur p β i))
  have h2 : dualTrace p β α i (dualFactor p β α κ i 1) = matTrace R p (matMul R (cur p β i) (cur p β i)) +
      κ • prod (𝕜 := R) (-1) (matTrace R p (cur p β i)) (matTrace R p (cur p β i)) +
        (α + sdim R p) • T (𝕜 := R) (matTrace R p (cur p β i)) := by
    change matTrace R p (dualStep p β α i (dualFactor p β α κ i 1)) = _
    rw [h1, matTrace_add, matTrace_add, matTrace_add, matTrace_smul, matTrace_smul, matTrace_prod, matTrace_scalar,
      ← map_matTrace (T (𝕜 := R)) (cur p β i)]
    module
  change dualFactor p β α κ i (1 + 1) a b = _
  rw [dualFactor_succ, h1, h2, ← ratHalf_eq_ratInv]
  module

/-- **The duality for one factor.** The coefficients of the factor `α∂ - J` of the first kind are `U₁ = J` and `U₂ = 0`.
The formula `dualTwo` for these matrices gives the coefficient of weight two of the factor of the second kind. Here
`e = 1/ε₁` and `α = ε₃/ε₁`. -/
theorem smul_dualFactor_two {ε₁ ε₂ ε₃ e : R} (hκ : κ * α = 1) (he : ε₁ * e = 1) (hα : ε₁ * α = ε₃)
    (hK : sdim R p * ε₁ + ε₂ + ε₃ = 0) (a b : I) :
    ε₁ • dualFactor p β α κ i 2 a b = dualTwo p ε₁ ε₂ κ e (cur p β i) (fun _ _ => 0) a b := by
  have h0 : matTrace R p (fun _ _ : I => (0 : AffineCopies p β)) = 0 := by
    simp only [matTrace, smul_zero, Finset.sum_const_zero]
  rw [dualFactor_two_eq i hκ, dualTwo, h0]
  linear_combination (norm := module) (hα + hK + ε₂ • he) • T (𝕜 := R) (cur p β i a b) +
    ((dl R a b * κ) • (ratHalf R • (hα + hK) + ε₂ • he - ε₂ • two_mul_ratHalf (R := R))) •
      T (𝕜 := R) (matTrace R p (cur p β i))

/-- A vertex subalgebra that contains the currents of the copy `i` contains the coefficients of the factor. -/
theorem dualFactor_mem {S : VertexSubalgebra R (AffineCopies p β)} (h : ∀ a b, cur p β i a b ∈ S.carrier) (m : ℕ)
    (a b : I) : dualFactor p β α κ i m a b ∈ S.carrier := by
  have hstep : ∀ U : I → I → AffineCopies p β, (∀ a b, U a b ∈ S.carrier) →
      ∀ a b, dualStep p β α i U a b ∈ S.carrier := fun U hU a b =>
    add_mem (sum_mem fun x _ => S.prod_mem' _ (h a x) (hU x b)) (Submodule.smul_mem _ _ (S.T_mem' (hU a b)))
  induction m generalizing a b with
  | zero => exact Submodule.smul_mem _ _ S.vac_mem'
  | succ m ih =>
    rw [dualFactor_succ]
    exact add_mem (hstep _ ih a b) (Submodule.smul_mem _ _
      (sum_mem fun x _ => Submodule.smul_mem _ _ (hstep _ ih x x)))

end Factor

end RectangularW.Super
