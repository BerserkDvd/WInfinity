module

public import RectangularW.Generation

import RectangularW.Miura.SpinTwoAll
import RectangularW.Points
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# All operator products of the fields of weight two

Let `uₛ^{ab}` be the generators of `W_{1+∞}` with matrix coefficients, where `uₛ` has the weight `s + 1`, let `λ = ε₁c`,
and let `[x]ⱼ = x(x-1)⋯(x-j+1)`. This file gives the operator products of `u₁` with all `uₛ`, for all matrix indices:

`u₁^{ab}(z) uₛ^{a'b'}(w) ~`
`  (δ_{a'b} uₛ₊₁^{ab'} - δ_{ab'} uₛ₊₁^{a'b} - ε₁ δ_{ab} ∂uₛ^{a'b'} - ε₃ δ_{a'b} ∂uₛ^{ab'})/(z - w)`
`  + ε₁ (:u₀^{a'b}(z)uₛ^{ab'}: - :u₀^{ab'}(z)uₛ^{a'b}:)/(z - w)`
`  - (ε₃ δ_{a'b} uₛ^{ab'} + ε₁ δ_{a'b'} uₛ^{ab} + s (ε₃ δ_{ab'} uₛ^{a'b} + ε₁ δ_{ab} uₛ^{a'b'}))/(z - w)²`
`  + ∑_{t<s} (-ε₃)^{s-t-1} [λ - (t + 1)]_{s-t}`
`      (ε₁² :u₀^{ab}(z)u_t^{a'b'}: + ε₁ε₃ :u₀^{ab'}(z)u_t^{a'b}:)/(z - w)^{s-t+1}`
`  + ∑_{t<s} Λ_{t,s-t-1}/(z - w)^{s-t+2}`
`  + (-ε₃)ˢ [λ]ₛ₊₁ (ε₁ δ_{a'b'} u₀^{ab}(z) + ε₃ δ_{a'b} u₀^{ab'}(z))/(z - w)^{s+2} + Cₛ/(z - w)^{s+3}`.

The fields without an argument are at the point `w`, and `:x(z)y: = ∑ⱼ (z - w)ʲ x₍₋₁₋ⱼ₎y`. The vector `Λ_{t,m}` is a
combination of the entries of `u_t`,

`Λ_{t,m} = [λ - (t + 1)]ₘ₊₁ (-ε₃)ᵐ (ε₁² δ_{a'b} u_t^{ab'} + ε₁ε₃ δ_{a'b'} u_t^{ab}`
`    + (ε₃² ((m + 1)λ + t) - ε₁² (m + 1)) δ_{ab'} u_t^{a'b} + ε₁ε₃ ((m + 1)λ + t - 1) δ_{ab} u_t^{a'b'})`
`  + [λ - (t + 1)]ₘ₊₁ (m/2) ε₁ (ε₁² + ε₃²) (-ε₃)ᵐ⁻¹ δ_{ab} u_t^{a'b'}`,

and `Cₛ` is a multiple of the vacuum with the coefficient

`Cₛ = c [λ - 1]ₛ (-ε₃)ˢ ((ε₃² ((s + 1)λ - 1) - ε₁² s) δ_{ab'}δ_{a'b} + ε₁ε₃ ((s + 1)λ - 1) δ_{ab}δ_{a'b'})`
`  + c [λ - 1]ₛ (s/2) ε₁ (ε₁² + ε₃²) (-ε₃)ˢ⁻¹ δ_{ab}δ_{a'b'}`.

All coefficients are polynomials in `ε₁`, `ε₃`, `c`, and they do not depend on the size of the matrices.

* `MatW1Inf.gen_one_prod`: the product `u₁^{ab}₍ₖ₎uₛ^{a'b'}` is the coefficient of `(z - w)⁻ᵏ⁻¹` on the right side
  (`spinTwoPole`), for all `k ≥ 0` and all parameters in every commutative `ℚ`-algebra.
* `SecondRow ε₁ ε₃ c u`: the matrices `u₀, u₁, u₂, …` of vectors of a vertex algebra have these operator products. This
  structure contains one formula for every kind of pole: order one, order two, order `m + 3` for the product of `u₁`
  and `u_{r+m+1}`, order `s + 3` for the product of `u₁` and `uₛ`, and no poles of higher order. The formula above
  follows from it (`SecondRow.two_prod`).
* `MatW1Inf.gen_secondRow`: the generators have these products. So do all matrices with at least two rows that have
  the operator products `MatrixOPE`, if multiplication by `ε₃` is injective on the base ring and on the vertex algebra
  (`MatrixOPE.secondRow`). For matrices of size one this is false, because `MatrixOPE` then contains no condition on
  the products of `u₁` with `u₁, u₂, …`.
* `miura_secondRow`: the coefficients `U₁, U₂, U₃, …` of the Miura operator with `L` factors have these products with
  `ε₁ = 1`, `ε₃ = α` and `c = L`, for matrices of any size. The same holds for the normalized coefficients
  `uₛ = ε₁ˢ Uₛ₊₁` with `ε₃ = ε₁α` and `ε₁c = L` (`SecondRow.of_miura`).
* `SecondRow.two_two_zero`, `SecondRow.two_two_one`, `SecondRow.two_two_two`, `SecondRow.two_two_three`: the products
  of two fields of weight two. In `u₁^{ab}(z) u₁^{a'b'}(w)` the pole of order four has the coefficient

  `c (λ - 1) (ε₁ (ε₃² (3/2 - 2λ) + ε₁²/2) δ_{ab}δ_{a'b'} + ε₃ (ε₃² (1 - 2λ) + ε₁²) δ_{ab'}δ_{a'b})`,

  and the pole of order three has the coefficient

  `(λ - 1) ((ε₃² λ - ε₁²)(δ_{ab'} u₀^{a'b} - δ_{a'b} u₀^{ab'}) + ε₁ε₃ (λ - 1)(δ_{ab} u₀^{a'b'} - δ_{a'b'} u₀^{ab}))`.

For two factors, `λ = 2`, these products are in Eberhardt and Procházka, arXiv:1910.00041, (3.7), in Rapčák,
arXiv:1910.00031, (4.6), and, without the trace current, in Creutzig and Hikida, arXiv:1812.07149, §3.3.

Eberhardt and Procházka, arXiv:1910.00041, §3.3, give conjectural closed formulas for the structure constants of all
products `UⱼUₖ` of the coefficients of the Miura operators. Only the products with `j = 2` are treated here.

*Proof.* The products for the Miura operator with `L` factors are in `RectangularW.Miura.SpinTwo`,
`RectangularW.Miura.SpinTwoDouble` and `RectangularW.Miura.SpinTwoAll`. After multiplication by `ε₁ˢ⁺¹` they have the
form above with `ε₃ = ε₁α` and `λ = L`. The terms with `U₀ = 1` contain the factor `[L]ₛ₊₁ = ε₁c [λ - 1]ₛ`, and so no
division by `ε₁` is needed. An identity with coefficients in `ℚ[ε₁, ε₃, c]` that holds at `c = L/ε₁` for all `L` holds
in the universal algebra over this ring (`MatW1Inf.ext_of_points`), and hence for all parameters.
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra

section SecondRow

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V] {I : Type*}
  [DecidableEq I]

/-! ### The coefficients of `(z - w)⁻ᵏ⁻¹` -/

/-- The coefficient of `(z - w)⁻ᵏ⁻¹` in `y(w)/(z - w)ⁿ`: the vector `y` for `k + 1 = n`, and zero otherwise. -/
def fieldPole (n : ℕ) (y : V) (k : ℕ) : V := if k + 1 = n then y else 0

variable (R) in
/-- The coefficient of `(z - w)⁻ᵏ⁻¹` in `:x(z)y(w):/(z - w)ⁿ`, where `:x(z)y(w): = ∑ⱼ (z - w)ʲ (x₍₋₁₋ⱼ₎y)(w)`: the
vector `x₍ₖ₋ₙ₎y` for `k < n`, and zero otherwise. -/
def normalPole (n : ℕ) (x y : V) (k : ℕ) : V := if k < n then prod (𝕜 := R) ((k : ℤ) - n) x y else 0

/-- If the order `n` of the pole is `k + 1`, the coefficient is `y`. -/
theorem fieldPole_of_eq {n k : ℕ} (h : k + 1 = n) (y : V) : fieldPole n y k = y := ite_eq_left h

/-- If the order `n` of the pole is not `k + 1`, the coefficient is zero. -/
theorem fieldPole_of_ne {n k : ℕ} (h : k + 1 ≠ n) (y : V) : fieldPole n y k = 0 := ite_eq_right h

/-- If the order `n` of the pole is larger than `k`, the coefficient is `x₍ₖ₋ₙ₎y`. -/
theorem normalPole_of_lt {n k : ℕ} (h : k < n) (x y : V) :
    normalPole R n x y k = prod (𝕜 := R) ((k : ℤ) - n) x y := ite_eq_left h

/-- If the order `n` of the pole is at most `k`, the coefficient is zero. -/
theorem normalPole_of_le {n k : ℕ} (h : n ≤ k) (x y : V) : normalPole R n x y k = 0 := ite_eq_right (Nat.not_lt.mpr h)

omit [VertexAlgebra R V] in
/-- For `r ≥ 1` these are the terms with the field `u_r` in the product `u₁^{ab}₍ₘ₊₂₎u_{r+m+1}^{a'b'}`. For `r = 0` the
product contains also `(-ε₃)ᵐ⁺¹ [λ]ₘ₊₂ (ε₁ δ_{a'b'} u₀^{ab} + ε₃ δ_{a'b} u₀^{ab'})`, see `SecondRow.two_succ_succ`. With
`λ = ε₁c` they are

`[λ - (r + 1)]ₘ₊₁ (-ε₃)ᵐ (ε₁² δ_{a'b} u_r^{ab'} + ε₁ε₃ δ_{a'b'} u_r^{ab}`
`    + (ε₃² ((m + 1)λ + r) - ε₁² (m + 1)) δ_{ab'} u_r^{a'b} + ε₁ε₃ ((m + 1)λ + r - 1) δ_{ab} u_r^{a'b'})`
`  + [λ - (r + 1)]ₘ₊₁ (m/2) ε₁ (ε₁² + ε₃²) (-ε₃)ᵐ⁻¹ δ_{ab} u_r^{a'b'}`. -/
def spinTwoLinear (ε₁ ε₃ c : R) (u : ℕ → I → I → V) (r m : ℕ) (a b a' b' : I) : V :=
  descPoch (ε₁ * c - ((r + 1 : ℕ) : R)) (m + 1) •
    ((-ε₃) ^ m • ((ε₁ ^ 2 * dl R a' b) • u r a b' + (ε₁ * ε₃ * dl R a' b') • u r a b +
        ((ε₃ ^ 2 * ((m + 1) * (ε₁ * c) + r) - ε₁ ^ 2 * (m + 1)) * dl R a b') • u r a' b +
        (ε₁ * ε₃ * ((m + 1) * (ε₁ * c) + r - 1) * dl R a b) • u r a' b') +
      (ratHalf R * m * (ε₁ * (ε₁ ^ 2 + ε₃ ^ 2)) * (-ε₃) ^ (m - 1) * dl R a b) • u r a' b')

/-- The coefficient of the vacuum in the product `u₁^{ab}₍ₛ₊₂₎uₛ^{a'b'}`: with `λ = ε₁c`

`c [λ - 1]ₛ (-ε₃)ˢ ((ε₃² ((s + 1)λ - 1) - ε₁² s) δ_{ab'}δ_{a'b} + ε₁ε₃ ((s + 1)λ - 1) δ_{ab}δ_{a'b'})`
`  + c [λ - 1]ₛ (s/2) ε₁ (ε₁² + ε₃²) (-ε₃)ˢ⁻¹ δ_{ab}δ_{a'b'}`. -/
def spinTwoCentral (ε₁ ε₃ c : R) (s : ℕ) (a b a' b' : I) : R :=
  c * descPoch (ε₁ * c - 1) s *
    ((-ε₃) ^ s * ((ε₃ ^ 2 * ((s + 1) * (ε₁ * c) - 1) - ε₁ ^ 2 * s) * (dl R a b' * dl R a' b) +
        ε₁ * ε₃ * ((s + 1) * (ε₁ * c) - 1) * (dl R a b * dl R a' b')) +
      ratHalf R * s * (ε₁ * (ε₁ ^ 2 + ε₃ ^ 2)) * (-ε₃) ^ (s - 1) * (dl R a b * dl R a' b'))

/-- **The right side of the operator product** of `u₁^{ab}(z)` and `uₛ^{a'b'}(w)`: the coefficient of `(z - w)⁻ᵏ⁻¹` in
the sum of the following terms, where `λ = ε₁c`, and the fields without an argument are at the point `w`.

* `(δ_{a'b} uₛ₊₁^{ab'} - δ_{ab'} uₛ₊₁^{a'b} - ε₁ δ_{ab} ∂uₛ^{a'b'} - ε₃ δ_{a'b} ∂uₛ^{ab'})/(z - w)`
* `ε₁ (:u₀^{a'b}(z)uₛ^{ab'}: - :u₀^{ab'}(z)uₛ^{a'b}:)/(z - w)`
* `-(ε₃ δ_{a'b} uₛ^{ab'} + ε₁ δ_{a'b'} uₛ^{ab} + s (ε₃ δ_{ab'} uₛ^{a'b} + ε₁ δ_{ab} uₛ^{a'b'}))/(z - w)²`
* `(-ε₃)^{s-t-1} [λ - (t + 1)]_{s-t} (ε₁² :u₀^{ab}(z)u_t^{a'b'}: + ε₁ε₃ :u₀^{ab'}(z)u_t^{a'b}:)/(z - w)^{s-t+1}` for
  all `t < s`
* `Λ_{t,s-t-1}/(z - w)^{s-t+2}` for all `t < s`, where `Λ_{t,m}` is `spinTwoLinear ε₁ ε₃ c u t m a b a' b'`
* `(-ε₃)ˢ [λ]ₛ₊₁ (ε₁ δ_{a'b'} u₀^{ab}(z) + ε₃ δ_{a'b} u₀^{ab'}(z))/(z - w)^{s+2}`
* `Cₛ/(z - w)^{s+3}`, where `Cₛ` is `spinTwoCentral ε₁ ε₃ c s a b a' b'` -/
def spinTwoPole (ε₁ ε₃ c : R) (u : ℕ → I → I → V) (s : ℕ) (a b a' b' : I) (k : ℕ) : V :=
  fieldPole 1 (dl R a' b • u (s + 1) a b' - dl R a b' • u (s + 1) a' b - (ε₁ * dl R a b) • T (𝕜 := R) (u s a' b') -
      (ε₃ * dl R a' b) • T (𝕜 := R) (u s a b')) k +
    ε₁ • (normalPole R 1 (u 0 a' b) (u s a b') k - normalPole R 1 (u 0 a b') (u s a' b) k) -
    fieldPole 2 ((ε₃ * dl R a' b) • u s a b' + (ε₁ * dl R a' b') • u s a b +
      (s : R) • ((ε₃ * dl R a b') • u s a' b + (ε₁ * dl R a b) • u s a' b')) k +
    ∑ t ∈ Finset.range s, ((-ε₃) ^ (s - t - 1) * descPoch (ε₁ * c - ((t + 1 : ℕ) : R)) (s - t)) •
      (ε₁ ^ 2 • normalPole R (s - t + 1) (u 0 a b) (u t a' b') k +
        (ε₁ * ε₃) • normalPole R (s - t + 1) (u 0 a b') (u t a' b) k) +
    ∑ t ∈ Finset.range s, fieldPole (s - t + 2) (spinTwoLinear ε₁ ε₃ c u t (s - t - 1) a b a' b') k +
    ((-ε₃) ^ s * descPoch (ε₁ * c) (s + 1)) •
      ((ε₁ * dl R a' b') • normalPole R (s + 2) (u 0 a b) (vac (𝕜 := R)) k +
        (ε₃ * dl R a' b) • normalPole R (s + 2) (u 0 a b') (vac (𝕜 := R)) k) +
    fieldPole (s + 3) (spinTwoCentral ε₁ ε₃ c s a b a' b' • vac (𝕜 := R)) k

/-! ### The products of the fields of weight two with all fields -/

/-- **All products of the fields of weight two with all fields**: the second row in the table of the operator products
of `uᵣ` and `uₛ`. The poles of order one and two are those of `SpinTwoOPE`. The coefficients are polynomials in `ε₁`,
`ε₃` and `c`. They do not depend on the size of the matrices. For all products in one formula see
`SecondRow.two_prod`. -/
structure SecondRow (ε₁ ε₃ c : R) (u : ℕ → I → I → V) : Prop extends SpinTwoOPE ε₁ ε₃ c u where
  /-- The poles of order `m + 3` of `u₁u_{r+m+1}`. The products of two fields contain only the `u_t` with `t < r`, and
  the terms with one field are multiples of `u_r` and derivatives of `u₀`. -/
  two_succ_succ : ∀ (r m : ℕ) (a b a' b' : I),
    prod (𝕜 := R) ((m + 2 : ℕ) : ℤ) (u 1 a b) (u (r + m + 1) a' b') =
      ∑ t ∈ Finset.range r, ((-ε₃) ^ (r + m - t) * descPoch (ε₁ * c - ((t + 1 : ℕ) : R)) (r + m + 1 - t)) •
          (ε₁ ^ 2 • prod (𝕜 := R) ((t : ℤ) - r) (u 0 a b) (u t a' b') +
            (ε₁ * ε₃) • prod (𝕜 := R) ((t : ℤ) - r) (u 0 a b') (u t a' b)) +
        ((-ε₃) ^ (r + m + 1) * descPoch (ε₁ * c) (r + m + 2)) •
          ((ε₁ * dl R a' b') • prod (𝕜 := R) (-((r + 1 : ℕ) : ℤ)) (u 0 a b) (vac (𝕜 := R)) +
            (ε₃ * dl R a' b) • prod (𝕜 := R) (-((r + 1 : ℕ) : ℤ)) (u 0 a b') (vac (𝕜 := R))) +
        spinTwoLinear ε₁ ε₃ c u r m a b a' b'
  /-- The highest pole of `u₁uₛ`, of the order `s + 3`. It is a multiple of the vacuum. -/
  two_top : ∀ (s : ℕ) (a b a' b' : I), prod (𝕜 := R) ((s + 2 : ℕ) : ℤ) (u 1 a b) (u s a' b') =
    spinTwoCentral ε₁ ε₃ c s a b a' b' • vac (𝕜 := R)
  /-- There are no poles of higher order. -/
  two_gt : ∀ {n s : ℕ}, s + 2 < n → ∀ a b a' b' : I, prod (𝕜 := R) (n : ℤ) (u 1 a b) (u s a' b') = 0

namespace SecondRow

variable {ε₁ ε₃ c : R} {u : ℕ → I → I → V}

section Map

variable {S : Type*} [CommRing S] [Algebra ℚ S] (σ : R →+* S)

omit [VertexAlgebra R V] in
private theorem map_spinTwoLinear {σ : R →+* S} {W : Type*} [AddCommGroup W] [Module S W] (φ : V →ₛₗ[σ] W) (r m : ℕ)
    (a b a' b' : I) : φ (spinTwoLinear ε₁ ε₃ c u r m a b a' b') =
      spinTwoLinear (σ ε₁) (σ ε₃) (σ c) (fun s a b => φ (u s a b)) r m a b a' b' := by
  simp only [spinTwoLinear, map_smulₛₗ, map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_natCast, map_dl,
    map_ratHalf, map_descPoch]

private theorem map_spinTwoCentral (s : ℕ) (a b a' b' : I) :
    σ (spinTwoCentral ε₁ ε₃ c s a b a' b') = spinTwoCentral (σ ε₁) (σ ε₃) (σ c) s a b a' b' := by
  simp only [spinTwoCentral, map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_natCast, map_dl, map_ratHalf,
    map_descPoch]

variable {σ}

/-- The image of the operator products under a homomorphism. -/
theorem map {W : Type*} [AddCommGroup W] [Module S W] [VertexAlgebra S W] (H : SecondRow ε₁ ε₃ c u) {φ : V →ₛₗ[σ] W}
    (h : IsVertexHom φ) : SecondRow (σ ε₁) (σ ε₃) (σ c) fun s a b => φ (u s a b) where
  toSpinTwoOPE := H.toSpinTwoOPE.map h
  two_succ_succ r m a b a' b' := by
    rw [← h.map_prod, H.two_succ_succ]
    simp only [map_sum, map_smulₛₗ, map_add, map_sub, map_mul, map_pow, map_neg, map_descPoch, map_natCast, map_dl,
      h.map_prod, h.map_vac, map_spinTwoLinear]
  two_top s a b a' b' := by rw [← h.map_prod, H.two_top, map_smulₛₗ, h.map_vac, map_spinTwoCentral]
  two_gt hn a b a' b' := by rw [← h.map_prod, H.two_gt hn, map_zero]

/-- The operator products can be checked on the images under homomorphisms that separate the vectors. -/
theorem of_family {J : Type*} {S : J → Type*} [∀ j, CommRing (S j)] [∀ j, Algebra ℚ (S j)] {σ : ∀ j, R →+* S j}
    {W : J → Type*} [∀ j, AddCommGroup (W j)] [∀ j, Module (S j) (W j)] [∀ j, VertexAlgebra (S j) (W j)]
    {φ : ∀ j, V →ₛₗ[σ j] W j} (h : ∀ j, IsVertexHom (φ j)) (hφ : ∀ x y : V, (∀ j, φ j x = φ j y) → x = y)
    (H : ∀ j, SecondRow (σ j ε₁) (σ j ε₃) (σ j c) fun s a b => φ j (u s a b)) : SecondRow ε₁ ε₃ c u where
  toSpinTwoOPE := .of_family h hφ fun j => (H j).toSpinTwoOPE
  two_succ_succ r m a b a' b' := hφ _ _ fun j => by
    rw [(h j).map_prod, (H j).two_succ_succ]
    simp only [map_sum, map_smulₛₗ, map_add, map_sub, map_mul, map_pow, map_neg, map_descPoch, map_natCast, map_dl,
      (h j).map_prod, (h j).map_vac, map_spinTwoLinear]
  two_top s a b a' b' := hφ _ _ fun j => by
    rw [(h j).map_prod, (H j).two_top, map_smulₛₗ, (h j).map_vac, map_spinTwoCentral]
  two_gt hn a b a' b' := hφ _ _ fun j => by rw [(h j).map_prod, (H j).two_gt hn, map_zero]

end Map

/-! ### All products in one formula -/

section OneFormula

omit [DecidableEq I] in
/-- The sum `tail` with the coefficients `(-ε₃)ᵏ` in terms of the sum with the coefficients `(-ε₃)ᵏ⁻¹` for `k ≥ 1`. -/
private theorem tail_pow (x : R) (u : ℕ → I → I → V) (s : ℕ) (a b a' b' : I) :
    tail (fun k => (-ε₃) ^ k) x u s a b a' b' = prod (𝕜 := R) (-1) (u 0 a b) (u s a' b') -
      ε₃ • tail (fun k => if k = 0 then 0 else (-ε₃) ^ (k - 1)) x u s a b a' b' := by
  rcases s with _ | s
  · simp [tail]
  · simp only [tail, Finset.Nat.sum_antidiagonal_succ, descPoch_zero, pow_zero, ite_true,
      ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel, zero_mul, zero_smul, zero_add, one_mul, one_smul,
      Nat.cast_zero, sub_eq_add_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl fun p _ => by rw [pow_succ]; module

omit [DecidableEq I] in
/-- The products of two fields in the poles of order one and two. -/
private theorem sum_normalPole {k : ℕ} (hk : k ≤ 1) (x y z : R) (u : ℕ → I → I → V) (s : ℕ) (a b a' b' : I) :
    ∑ t ∈ Finset.range s, ((-ε₃) ^ (s - t - 1) * descPoch (x - ((t + 1 : ℕ) : R)) (s - t)) •
        (y • normalPole R (s - t + 1) (u 0 a b) (u t a' b') k +
          z • normalPole R (s - t + 1) (u 0 a b') (u t a' b) k) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal s,
        ((if p.1 = 0 then 0 else (-ε₃) ^ (p.1 - 1)) * descPoch (x - ((p.2 + 1 : ℕ) : R)) p.1) •
          (y • prod (𝕜 := R) (k - 1 - (p.1 : ℤ)) (u 0 a b) (u p.2 a' b') +
            z • prod (𝕜 := R) (k - 1 - (p.1 : ℤ)) (u 0 a b') (u p.2 a' b)) := by
  rw [sum_antidiagonal_eq_add_sum_range s fun j t =>
    ((if j = 0 then 0 else (-ε₃) ^ (j - 1)) * descPoch (x - ((t + 1 : ℕ) : R)) j) •
      (y • prod (𝕜 := R) (k - 1 - (j : ℤ)) (u 0 a b) (u t a' b') +
        z • prod (𝕜 := R) (k - 1 - (j : ℤ)) (u 0 a b') (u t a' b)), ite_eq_left rfl, zero_mul, zero_smul, zero_add]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht := Finset.mem_range.mp ht
  rw [ite_eq_right (by omega), normalPole_of_lt (by omega), normalPole_of_lt (by omega),
    show (k : ℤ) - ((s - t + 1 : ℕ) : ℤ) = k - 1 - ((s - t : ℕ) : ℤ) by push_cast; ring]

/-- **All products in one formula**: for every `k ≥ 0` the product `u₁^{ab}₍ₖ₎uₛ^{a'b'}` is the coefficient of
`(z - w)⁻ᵏ⁻¹` that is described in the definition of `spinTwoPole`. -/
theorem two_prod (H : SecondRow ε₁ ε₃ c u) (k s : ℕ) (a b a' b' : I) :
    prod (𝕜 := R) (k : ℤ) (u 1 a b) (u s a' b') = spinTwoPole ε₁ ε₃ c u s a b a' b' k := by
  -- the terms `Λ_{t,s-t-1}` contribute only to the product with `k = s - t + 1`
  have h1 : ∀ t < s, k + 1 ≠ s - t + 2 →
      fieldPole (s - t + 2) (spinTwoLinear ε₁ ε₃ c u t (s - t - 1) a b a' b') k = 0 := fun t _ h => fieldPole_of_ne h _
  rcases k with _ | _ | m
  · -- the poles of order one
    have h2 : ε₁ ^ 2 • tail (fun k => if k = 0 then 0 else (-ε₃) ^ (k - 1)) (ε₁ * c) u s a b a' b' +
        (ε₁ * ε₃) • tail (fun k => if k = 0 then 0 else (-ε₃) ^ (k - 1)) (ε₁ * c) u s a b' a' b =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal s,
          ((if p.1 = 0 then 0 else (-ε₃) ^ (p.1 - 1)) * descPoch (ε₁ * c - ((p.2 + 1 : ℕ) : R)) p.1) •
            (ε₁ ^ 2 • prod (𝕜 := R) (((0 : ℕ) : ℤ) - 1 - (p.1 : ℤ)) (u 0 a b) (u p.2 a' b') +
              (ε₁ * ε₃) • prod (𝕜 := R) (((0 : ℕ) : ℤ) - 1 - (p.1 : ℤ)) (u 0 a b') (u p.2 a' b)) := by
      rw [tail, tail, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => by rw [Nat.cast_zero, zero_sub]; module
    rw [spinTwoPole, sum_normalPole zero_le_one, ← h2, Finset.sum_eq_zero fun t ht =>
      h1 t (Finset.mem_range.mp ht) (by omega), fieldPole_of_eq rfl, fieldPole_of_ne (by omega),
      fieldPole_of_ne (by omega), normalPole_of_lt one_pos, normalPole_of_lt one_pos, normalPole_of_lt (Nat.succ_pos _),
      normalPole_of_lt (Nat.succ_pos _), Nat.cast_zero, H.two_zero, tail_pow,
      show (0 : ℤ) - ((1 : ℕ) : ℤ) = -1 by norm_num,
      show (0 : ℤ) - ((s + 2 : ℕ) : ℤ) = -1 - ((s + 1 : ℕ) : ℤ) by push_cast; ring]
    module
  · -- the poles of order two
    have h2 : ∀ j : ℤ, ((0 + 1 : ℕ) : ℤ) - 1 - j = -j := fun j => by push_cast; ring
    rw [spinTwoPole, sum_normalPole le_rfl, Finset.sum_eq_zero fun t ht =>
      h1 t (Finset.mem_range.mp ht) (by have := Finset.mem_range.mp ht; omega), fieldPole_of_ne (by omega),
      fieldPole_of_eq rfl, fieldPole_of_ne (by omega), normalPole_of_le le_rfl, normalPole_of_le le_rfl,
      normalPole_of_lt (by omega), normalPole_of_lt (by omega),
      show ((0 + 1 : ℕ) : ℤ) - ((s + 2 : ℕ) : ℤ) = -((s + 1 : ℕ) : ℤ) by push_cast; ring]
    simp only [h2]
    rw [zero_add, Nat.cast_one, H.two_one]
    module
  · -- the poles of order `m + 3`
    have h2 : ∀ t < s, s ≤ t + m + 1 → ((-ε₃) ^ (s - t - 1) * descPoch (ε₁ * c - ((t + 1 : ℕ) : R)) (s - t)) •
        (ε₁ ^ 2 • normalPole R (s - t + 1) (u 0 a b) (u t a' b') (m + 1 + 1) +
          (ε₁ * ε₃) • normalPole R (s - t + 1) (u 0 a b') (u t a' b) (m + 1 + 1)) = 0 := fun t _ h => by
      rw [normalPole_of_le (by omega), normalPole_of_le (by omega), smul_zero, smul_zero, add_zero, smul_zero]
    rw [spinTwoPole, fieldPole_of_ne (by omega), fieldPole_of_ne (by omega), normalPole_of_le (by omega),
      normalPole_of_le (by omega), sub_zero, sub_zero, smul_zero, add_zero, zero_add]
    rcases lt_trichotomy m s with h | rfl | h
    · obtain ⟨r, rfl⟩ : ∃ r, s = r + m + 1 := ⟨s - m - 1, by omega⟩
      rw [Finset.sum_eq_single r (fun t ht hne => h1 t (Finset.mem_range.mp ht) (by omega))
          fun h => absurd (Finset.mem_range.mpr (by omega)) h,
        ← Finset.sum_subset (Finset.range_subset_range.mpr (by omega : r ≤ r + m + 1)) fun t ht hr =>
          h2 t (Finset.mem_range.mp ht) (by rw [Finset.mem_range] at hr; omega),
        fieldPole_of_eq (by omega), fieldPole_of_ne (by omega), normalPole_of_lt (by omega),
        normalPole_of_lt (by omega), add_zero, H.two_succ_succ, show r + m + 1 - r - 1 = m by omega, add_right_comm,
        show ((m + 1 + 1 : ℕ) : ℤ) - ((r + m + 1 + 2 : ℕ) : ℤ) = -((r + 1 : ℕ) : ℤ) by push_cast; ring]
      congr 2
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht := Finset.mem_range.mp ht
      rw [normalPole_of_lt (by omega), normalPole_of_lt (by omega), show r + m + 1 - t - 1 = r + m - t by omega,
        show ((m + 1 + 1 : ℕ) : ℤ) - ((r + m + 1 - t + 1 : ℕ) : ℤ) = t - r by omega]
    · rw [Finset.sum_eq_zero fun t ht => h2 t (Finset.mem_range.mp ht) (by omega),
        Finset.sum_eq_zero fun t ht => h1 t (Finset.mem_range.mp ht) (by omega), fieldPole_of_eq rfl,
        normalPole_of_le le_rfl, normalPole_of_le le_rfl, H.two_top]
      module
    · rw [Finset.sum_eq_zero fun t ht => h2 t (Finset.mem_range.mp ht) (by omega),
        Finset.sum_eq_zero fun t ht => h1 t (Finset.mem_range.mp ht) (by omega), fieldPole_of_ne (by omega),
        normalPole_of_le (by omega), normalPole_of_le (by omega), H.two_gt (by omega)]
      module

end OneFormula

/-! ### The products of the fields of weight two with each other -/

section WeightTwo

variable (H : SecondRow ε₁ ε₃ c u) (a b a' b' : I)
include H

/-- **The pole of order four** in the product of two fields of weight two: with `λ = ε₁c`

`u₁^{ab}₍₃₎u₁^{a'b'} = c (λ - 1) (ε₁ (ε₃² (3/2 - 2λ) + ε₁²/2) δ_{ab}δ_{a'b'}`
`  + ε₃ (ε₃² (1 - 2λ) + ε₁²) δ_{ab'}δ_{a'b})|0⟩`.

The products `u₁₍ₙ₎u₁` with `n > 3` vanish by `SecondRow.two_gt`. -/
theorem two_two_three : prod (𝕜 := R) 3 (u 1 a b) (u 1 a' b') =
    (c * (ε₁ * c - 1) *
      (ε₁ * (ε₃ ^ 2 * (3 * ratHalf R - 2 * (ε₁ * c)) + ratHalf R * ε₁ ^ 2) * (dl R a b * dl R a' b') +
        ε₃ * (ε₃ ^ 2 * (1 - 2 * (ε₁ * c)) + ε₁ ^ 2) * (dl R a b' * dl R a' b))) • vac (𝕜 := R) := by
  refine (H.two_top 1 a b a' b').trans (congrArg (· • vac (𝕜 := R)) ?_)
  rw [spinTwoCentral, descPoch_one]
  push_cast
  linear_combination -(c * (ε₁ * c - 1) * (ε₁ * ε₃ ^ 2) * (dl R a b * dl R a' b')) * two_mul_ratHalf (R := R)

/-- **The pole of order three** in the product of two fields of weight two: with `λ = ε₁c`

`u₁^{ab}₍₂₎u₁^{a'b'} = (λ - 1) ((ε₃² λ - ε₁²)(δ_{ab'} u₀^{a'b} - δ_{a'b} u₀^{ab'})`
`  + ε₁ε₃ (λ - 1)(δ_{ab} u₀^{a'b'} - δ_{a'b'} u₀^{ab}))`. -/
theorem two_two_two : prod (𝕜 := R) 2 (u 1 a b) (u 1 a' b') =
    (ε₁ * c - 1) • ((ε₃ ^ 2 * (ε₁ * c) - ε₁ ^ 2) • (dl R a b' • u 0 a' b - dl R a' b • u 0 a b') +
      (ε₁ * ε₃ * (ε₁ * c - 1)) • (dl R a b • u 0 a' b' - dl R a' b' • u 0 a b)) := by
  refine (H.two_succ_succ 0 0 a b a' b').trans ?_
  simp only [Finset.range_zero, Finset.sum_empty, spinTwoLinear, zero_add, Nat.cast_one, prod_vac_neg_one,
    descPoch_zero, descPoch_succ_left, pow_zero, pow_one, Nat.cast_zero]
  module

/-- **The pole of order two** in the product of two fields of weight two: with `λ = ε₁c`

`u₁^{ab}₍₁₎u₁^{a'b'} = ε₁ (λ - 1) (ε₁ u₀^{ab}₍₋₁₎u₀^{a'b'} + ε₃ u₀^{ab'}₍₋₁₎u₀^{a'b})`
`  - ε₃ λ(λ - 1) (ε₁ δ_{a'b'} ∂u₀^{ab} + ε₃ δ_{a'b} ∂u₀^{ab'})`
`  - ε₁ (δ_{ab} u₁^{a'b'} + δ_{a'b'} u₁^{ab}) - ε₃ (δ_{ab'} u₁^{a'b} + δ_{a'b} u₁^{ab'})`. -/
theorem two_two_one : prod (𝕜 := R) 1 (u 1 a b) (u 1 a' b') =
    (ε₁ * (ε₁ * c - 1)) • (ε₁ • prod (𝕜 := R) (-1) (u 0 a b) (u 0 a' b') +
        ε₃ • prod (𝕜 := R) (-1) (u 0 a b') (u 0 a' b)) -
      (ε₃ * (ε₁ * c) * (ε₁ * c - 1)) • ((ε₁ * dl R a' b') • T (𝕜 := R) (u 0 a b) +
        (ε₃ * dl R a' b) • T (𝕜 := R) (u 0 a b')) -
      ε₁ • (dl R a b • u 1 a' b' + dl R a' b' • u 1 a b) - ε₃ • (dl R a b' • u 1 a' b + dl R a' b • u 1 a b') := by
  rw [H.two_one, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    show -((1 + 1 : ℕ) : ℤ) = -2 from rfl, prod_neg_two_vac, prod_neg_two_vac]
  simp only [ite_true, zero_add, one_ne_zero, ite_false, Nat.sub_self, descPoch_zero, descPoch_succ_left, Nat.cast_one,
    pow_zero, pow_one]
  module

/-- **The pole of order one** in the product of two fields of weight two: with `λ = ε₁c`

`u₁^{ab}₍₀₎u₁^{a'b'} = δ_{a'b} u₂^{ab'} - δ_{ab'} u₂^{a'b} - ε₁ δ_{ab} ∂u₁^{a'b'} - ε₃ δ_{a'b} ∂u₁^{ab'}`
`  + ε₁ (u₀^{a'b}₍₋₁₎u₁^{ab'} - u₀^{ab'}₍₋₁₎u₁^{a'b}) + ε₁ (λ - 1) (ε₁ u₀^{ab}₍₋₂₎u₀^{a'b'} + ε₃ u₀^{ab'}₍₋₂₎u₀^{a'b})`
`  - ε₃ λ(λ - 1) (ε₁ δ_{a'b'} u₀^{ab}₍₋₃₎|0⟩ + ε₃ δ_{a'b} u₀^{ab'}₍₋₃₎|0⟩)`,

where `x₍₋₂₎y = (∂x)₍₋₁₎y` and `x₍₋₃₎|0⟩ = ½ ∂²x`. -/
theorem two_two_zero : prod (𝕜 := R) 0 (u 1 a b) (u 1 a' b') =
    dl R a' b • u 2 a b' - dl R a b' • u 2 a' b - (ε₁ * dl R a b) • T (𝕜 := R) (u 1 a' b') -
      (ε₃ * dl R a' b) • T (𝕜 := R) (u 1 a b') +
      ε₁ • (prod (𝕜 := R) (-1) (u 0 a' b) (u 1 a b') - prod (𝕜 := R) (-1) (u 0 a b') (u 1 a' b)) +
      (ε₁ * (ε₁ * c - 1)) • (ε₁ • prod (𝕜 := R) (-2) (u 0 a b) (u 0 a' b') +
        ε₃ • prod (𝕜 := R) (-2) (u 0 a b') (u 0 a' b)) -
      (ε₃ * (ε₁ * c) * (ε₁ * c - 1)) • ((ε₁ * dl R a' b') • prod (𝕜 := R) (-3) (u 0 a b) (vac (𝕜 := R)) +
        (ε₃ * dl R a' b) • prod (𝕜 := R) (-3) (u 0 a b') (vac (𝕜 := R))) := by
  rw [H.two_zero, tail, tail, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.antidiagonal_zero, Finset.sum_singleton, Finset.sum_singleton,
    show -1 - ((1 + 1 : ℕ) : ℤ) = -3 from rfl, show -1 - ((0 + 1 : ℕ) : ℤ) = -2 from rfl]
  simp only [ite_true, zero_add, one_ne_zero, ite_false, Nat.sub_self, descPoch_zero, descPoch_succ_left, Nat.cast_one,
    Nat.cast_zero, sub_zero, pow_zero, pow_one, Nat.reduceAdd]
  module

end WeightTwo

/-! ### The Miura fields -/

section Miura

variable [Fintype I] {α : R} {L : ℕ}

/-- **The normalized Miura fields** `uₛ = ε₁ˢ Uₛ₊₁` of `L` factors have these operator products, if `ε₁α = ε₃` and
`ε₁c = L`. The matrices can have any size, also size one. -/
theorem of_miura (hα : ε₁ * α = ε₃) (hc : ε₁ * c = L) : SecondRow (I := I) ε₁ ε₃ c (normMiura ε₁ α L) := by
  -- the last term in `spinTwoLinear` and `spinTwoCentral`
  have hm : ∀ m : ℕ, m * (ε₁ ^ (m + 2) * ((1 + α ^ 2) * (-α) ^ (m - 1))) =
      m * (ε₁ * (ε₁ ^ 2 + ε₃ ^ 2) * (-ε₃) ^ (m - 1)) := fun m => by
    rcases m with _ | m
    · simp
    · rw [Nat.add_sub_cancel, ← pow_mul_neg_pow hα m, ← hα]
      ring
  refine ⟨.of_miura hα hc, fun r m a b a' b' => ?_, fun s a b a' b' => ?_, fun h a b a' b' => ?_⟩
  · rw [normMiura_one_prod, show r + m + 1 + 1 = r + 1 + m + 1 by ring, miura_two_prod_succ_succ,
      Finset.sum_range_succ', hc, smul_add, smul_add, Finset.smul_sum]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun t ht => ?_) ?_) ?_
    · obtain ⟨i, rfl⟩ : ∃ i, r = t + i + 1 := ⟨r - t - 1, by have := Finset.mem_range.mp ht; omega⟩
      rw [show t + i + 1 + 1 + m - (t + 1) = i + 1 + m by omega, show t + i + 1 + m - t = i + 1 + m by omega,
        show t + i + 1 + 1 + m + 1 - (t + 1) = i + 1 + m + 1 by omega,
        show t + i + 1 + m + 1 - t = i + 1 + m + 1 by omega,
        show ((t + 1 : ℕ) : ℤ) - ((t + i + 1 + 1 : ℕ) : ℤ) = t - ((t + i + 1 : ℕ) : ℤ) by push_cast; ring,
        ← pow_mul_neg_pow hα (i + 1 + m), ← hα]
      simp only [normMiura, map_smul, zero_add, pow_zero, one_smul]
      module
    · rw [Nat.sub_zero, Nat.sub_zero, Nat.cast_zero, Nat.cast_zero, sub_zero, zero_sub, miura_zero, miura_zero,
        show r + 1 + m = r + m + 1 by ring, ← pow_mul_neg_pow hα (r + m + 1), ← hα]
      simp only [normMiura, map_smul, zero_add, pow_zero, one_smul]
      module
    · simp only [normMiura, spinTwoLinear, hc]
      push_cast
      rw [← pow_mul_neg_pow hα m]
      subst hα
      linear_combination (norm := module)
        (ε₁ ^ r * ratHalf R * dl R a b * descPoch ((L : R) - (r + 1)) (m + 1)) • hm m • miura α L (r + 1) a' b'
  · have h := miura_two_prod_succ_succ α L 0 s a b a' b'
    rw [zero_add] at h
    rw [normMiura_one_prod, h, Finset.range_zero, Finset.sum_empty, zero_add, spinTwoCentral, hc,
      ← pow_mul_neg_pow hα s, Nat.cast_zero, sub_zero, descPoch_succ_left]
    simp only [miura_zero, smul_smul, ← add_smul]
    have h1 : ∀ x : R, ε₁ ^ (s + 1) * (L * descPoch ((L : R) - 1) s * x) =
        c * descPoch ((L : R) - 1) s * (ε₁ ^ (s + 2) * x) := fun x => by
      linear_combination (-(ε₁ ^ (s + 1) * descPoch ((L : R) - 1) s * x)) * hc
    rw [h1]
    congr 2
    subst hα
    linear_combination (ratHalf R * (dl R a b * dl R a' b')) * hm s
  · rw [normMiura_one_prod, miura_two_prod_of_lt α L (by omega), smul_zero]

end Miura

end SecondRow

variable (I) in
/-- **All products of `U₂`.** The coefficients `U₁, U₂, U₃, …` of the Miura operator with `L` factors `α∂ - J` have the
operator products `SecondRow` with `ε₁ = 1`, `ε₃ = α` and `c = L`. The matrices can have any size, also size one. -/
theorem miura_secondRow [Fintype I] (α : R) (L : ℕ) :
    SecondRow 1 α (L : R) fun s (a b : I) => miura α L (s + 1) a b := by
  have h := SecondRow.of_miura (I := I) (c := (L : R)) (one_mul α) (one_mul _)
  rwa [show normMiura 1 α L = fun s (a b : I) => miura α L (s + 1) a b from
    funext fun s => funext₂ fun a b => by rw [normMiura, one_pow, one_smul]] at h

end SecondRow

/-! ### The universal algebra -/

section Universal

variable {I : Type*} [DecidableEq I] [Fintype I] [Nontrivial I] {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₃ c : R}

namespace MatW1Inf

/-- **The products of the generators of weight two with all generators**, for all parameters in every commutative
`ℚ`-algebra. There is one formula for every kind of pole. -/
theorem gen_secondRow : SecondRow ε₁ ε₃ c (gen (I := I) ε₁ ε₃ c) := by
  have h : SecondRow MatPar.e₁ MatPar.e₃ MatPar.c (gen (I := I) MatPar.e₁ MatPar.e₃ MatPar.c) :=
    .of_family (pointHom_isVertexHom (I := I)) (fun _ _ => ext_of_points) fun L => by
      simp only [pointHom_gen]
      rw [MatPar.e₁, MatPar.e₃, MatPar.c, genPt_X_zero, genPt_X_one, genPt_X_two]
      exact .of_miura GenRing.eps₁_mul_alpha (GenRing.eps₁_mul_charge L)
  simpa only [map_gen, matParHom_e₁, matParHom_e₃, matParHom_c] using
    h.map (map_isVertexHom (matParHom ε₁ ε₃ c) (matParHom_e₁ ε₁ ε₃ c) (matParHom_e₃ ε₁ ε₃ c) (matParHom_c ε₁ ε₃ c))

/-- **All operator products of the generators of weight two** in one formula, for all parameters in every commutative
`ℚ`-algebra: for `k ≥ 0` the product `u₁^{ab}₍ₖ₎uₛ^{a'b'}` is the coefficient of `(z - w)⁻ᵏ⁻¹` that is described in the
definition of `spinTwoPole`. -/
theorem gen_one_prod (k s : ℕ) (a b a' b' : I) : prod (𝕜 := R) (k : ℤ) (gen ε₁ ε₃ c 1 a b) (gen ε₁ ε₃ c s a' b') =
    spinTwoPole ε₁ ε₃ c (gen ε₁ ε₃ c) s a b a' b' k := gen_secondRow.two_prod k s a b a' b'

end MatW1Inf

/-- **The operator products `MatrixOPE` imply all operator products of the fields of weight two**, if there are at least
two matrix indices, and if multiplication by `ε₃` is injective on the base ring and on the vertex algebra. -/
theorem MatrixOPE.secondRow {V : Type*} [AddCommGroup V] [Module R V] [VertexAlgebra R V] {u : ℕ → I → I → V}
    (hR : IsSMulRegular R ε₃) (hV : IsSMulRegular V ε₃) (H : MatrixOPE ε₁ ε₃ c u) : SecondRow ε₁ ε₃ c u := by
  simpa only [MatW1Inf.eval_gen, RingHom.id_apply] using MatW1Inf.gen_secondRow.map (MatW1Inf.eval_isVertexHom hR hV H)

end Universal

end RectangularW
