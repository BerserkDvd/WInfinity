module

public import RectangularW.Presentation
public import VertexAlgebraTools.Basic.LinearProducts

import RectangularW.Points
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The algebra at `ε₁ = 0`

At `ε₁ = 0` the singular operator products of the generators `uₛ^{ab}` of `W_{1+∞}` with matrix coefficients contain no
products of two fields. This file proves a closed formula for all of them. Let `X` be the shift `uₛ ↦ uₛ₊₁`, and let
`[s]ₙ = s(s-1)⋯(s-n+1)`. For all `s, r, n ≥ 0`

`uₛ^{ab}₍ₙ₎u_r^{a'b'} = δ_{a'b} (-ε₃)ⁿ [s]ₙ (X - ε₃∂)ˢ⁻ⁿu_r^{ab'} - δ_{ab'} ε₃ⁿ [r]ₙ u_{s+r-n}^{a'b}`
`  + δ_{n,s+r+1} (-1)ˢ ε₃ˢ⁺ʳ⁺¹ s! r! c δ_{ab'} δ_{a'b}`,

where `(X - ε₃∂)ᵐu_r = ∑_{i+j=m} C(m,i) (-ε₃)ⁱ ∂ⁱu_{r+j}`. With `[x_λ y] = ∑ₙ λⁿ/n! x₍ₙ₎y` the formula reads

`[uₛ^{ab}_λ u_r^{a'b'}] = δ_{a'b} (X - ε₃(λ + ∂))ˢu_r^{ab'} - δ_{ab'} (X + ε₃λ)ʳuₛ^{a'b}`

plus a multiple of the vacuum. The matrices have at least two rows, and `ε₃`, `c` are arbitrary elements of a
commutative `ℚ`-algebra.

* `MatW1Inf.gen_hasLinearProducts`: the formula for the generators. The right side is called `linearProd`, and
  `HasLinearProducts ε₃ c u` says that the products of a family `u` are given by it.
* `MatW1Inf.prod_mem_linearPart`: the span of the vacuum and of all derivatives `∂ʳuₛ^{ab}` is closed under the
  products `x₍ₙ₎y` with `n ≥ 0`. This subspace consists of the combinations of the basis vectors with at most one
  letter (`MatW1Inf.mem_linearPart_iff`).
* `MatW1Inf.commutator_mem_modeSpan`: so the span of the modes of these vectors is closed under commutators. It is a
  Lie algebra of operators that contains the identity.
* `MatW1Inf.eval_isVertexHom_of_linear`, `MatW1Inf.linearHomEquiv`: the universal property. Every family of vectors
  with these products is the image of the generators under a homomorphism. Here `ε₃` may be a zero divisor.
* `MatrixOPE.hasLinearProducts`, `HasLinearProducts.matrixOPE`: the formula contains the operator products
  `MatrixOPE 0 ε₃ c`, that is, those of the fields of weight one with all fields and the products
  `u₁^{ab}₍₀₎uₛ` with `a ≠ b`. If multiplication by `ε₃` is injective, it follows from them.

*Proof of the formula.* Let first multiplication by `ε₃` be injective, and let `F(s,a,b; r,a',b'; n)` be the difference
of the two sides. The definition of `MatrixOPE` says that `F = 0` for `s = 0`. For `x ≠ y` the operator
`D^{xy} = u₁^{xy}₍₀₎` commutes with `∂`, it is a derivation of all products, and

`D^{xy}uₛ^{ab} = δ_{ay} (X - ε₃∂)uₛ^{xb} - δ_{xb} Xuₛ^{ay}`.

The right side of the formula is compatible with this rule. For example, for the terms with `u_r^{xb'}` this is the
identity `(X - ε₃(λ + ∂))ˢ⁺¹ + ε₃λ (X - ε₃(λ + ∂))ˢ = (X - ε₃(λ + ∂))ˢ(X - ε₃∂)`. So `D^{xy}F` is the sum of the values
of `F` at the images of the first and of the second factor. Suppose that `F` vanishes for some `s`, for all `r`, `n`
and all indices. Then the equation for `D^{xy}F(s,a,b)` says that `F(s+1,x,b) = 0` for `b ≠ x` and that
`F(s+1,x,x) = F(s+1,y,y)`. In the sum of the equations for `D^{xy}F(s+1,y,x) = 0` and `D^{yx}F(s+1,x,y) = 0` the terms
with `s + 2` cancel, and what remains is `2ε₃n F(s+1,x,x; r,a',b'; n-1) = 0`. So `F` vanishes for `s + 1`.

This applies to the algebra with the parameters `0`, `ε₃`, `c` over the polynomial ring `ℚ[ε₁, ε₃, c]`. The formula for
arbitrary parameters follows by specialization.

Gaiotto, Rapčák and Zhou, arXiv:2309.16929, §4.9, list the operator products of the generators at `ε₁ = 0`, for the
coefficients on the other side of the derivatives, and realize the algebra in free fields. They also describe it by a
central extension of the differential operators on the circle with values in the matrices; this identification is not
proved here. See also Costello, arXiv:1610.04144, §15. Linear algebras with matrices and their realizations in free
fields go back to I. Bakas and E. Kiritsis, Mod. Phys. Lett. A 5 (1990) 2039, for the weights from two on, and to S.
Odake and T. Sano, Phys. Lett. B 258 (1991) 369, with the currents. For matrices of size one this is the linear algebra
`W_{1+∞}` of Pope, Romans and Shen.
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V] {I : Type*}
  {ε₃ c : R} {u : ℕ → I → I → V}

/-! ### The formula for the products -/

/-- The vectors `(X - ε₃∂)ᵐu_r = ∑_{i+j=m} C(m,i) (-ε₃)ⁱ ∂ⁱu_{r+j}`, where `X` is the shift `u_r ↦ u_{r+1}`. -/
def shiftPow (ε₃ : R) (u : ℕ → I → I → V) (m r : ℕ) (a b : I) : V :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
    ((m.choose p.1 : R) * (-ε₃) ^ p.1) • ((T (𝕜 := R))^[p.1]) (u (r + p.2) a b)

omit [Algebra ℚ R] in
/-- The coefficient of the vacuum: `(-1)ˢ ε₃ˢ⁺ʳ⁺¹ s! r! c` for `n = s + r + 1`, and zero otherwise. -/
def centralCoeff (ε₃ c : R) (s r n : ℕ) : R :=
  if n = s + r + 1 then (-1) ^ s * ε₃ ^ (s + r + 1) * (s.factorial * r.factorial * c) else 0

variable [DecidableEq I]

/-- The right side of the formula for the products `uₛ^{ab}₍ₙ₎u_r^{a'b'}`, `n ≥ 0`, at `ε₁ = 0`:

`δ_{a'b} (-ε₃)ⁿ [s]ₙ (X - ε₃∂)ˢ⁻ⁿu_r^{ab'} - δ_{ab'} ε₃ⁿ [r]ₙ u_{s+r-n}^{a'b}`
`  + δ_{n,s+r+1} (-1)ˢ ε₃ˢ⁺ʳ⁺¹ s! r! c δ_{ab'} δ_{a'b}`.

The falling factorial `[s]ₙ = s(s-1)⋯(s-n+1)` is zero for `n > s`. -/
def linearProd (ε₃ c : R) (u : ℕ → I → I → V) (s r n : ℕ) (a b a' b' : I) : V :=
  dl R a' b • ((-ε₃) ^ n * (s.descFactorial n : R)) • shiftPow ε₃ u (s - n) r a b' -
    dl R a b' • (ε₃ ^ n * (r.descFactorial n : R)) • u (s + r - n) a' b +
    (dl R a b' * dl R a' b) • centralCoeff ε₃ c s r n • vac (𝕜 := R)

/-- **The operator products at `ε₁ = 0`**: all products `uₛ^{ab}₍ₙ₎u_r^{a'b'}`, `n ≥ 0`, are given by the formula
`linearProd`. -/
def HasLinearProducts (ε₃ c : R) (u : ℕ → I → I → V) : Prop := ∀ (s r n : ℕ) (a b a' b' : I),
  prod (𝕜 := R) (n : ℤ) (u s a b) (u r a' b') = linearProd ε₃ c u s r n a b a' b'

/-! ### Recursions for the terms of the formula -/

section Recursion

omit [DecidableEq I]

/-- The vectors without a factor `X - ε₃∂`. -/
@[simp] theorem shiftPow_zero (r : ℕ) (a b : I) : shiftPow ε₃ u 0 r a b = u r a b := by simp [shiftPow]

/-- One more factor `X - ε₃∂`. -/
theorem shiftPow_succ (m r : ℕ) (a b : I) : shiftPow ε₃ u (m + 1) r a b =
    shiftPow ε₃ u m (r + 1) a b - ε₃ • T (𝕜 := R) (shiftPow ε₃ u m r a b) := by
  have h := Finset.sum_antidiagonal_choose_succ_nsmul
    (fun i j => (-ε₃) ^ i • ((T (𝕜 := R))^[i]) (u (r + j) a b)) m
  simp only [← Nat.cast_smul_eq_nsmul R, smul_smul] at h
  rw [shiftPow, h, shiftPow, shiftPow, map_sum, Finset.smul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  refine congrArg₂ _ (Finset.sum_congr rfl fun p _ => ?_) (Finset.sum_congr rfl fun p hp => ?_)
  · rw [Nat.add_right_comm r 1 p.2, Nat.add_assoc r p.2 1]
  · rw [Nat.choose_symm_of_eq_add (Finset.HasAntidiagonal.mem_antidiagonal.mp hp).symm, Function.iterate_succ_apply',
      map_smul, smul_smul, ← neg_smul]
    congr 1
    ring

omit [Algebra ℚ R] in
/-- `[s+1]ₙ = [s]ₙ + n [s]ₙ₋₁`. -/
theorem cast_succ_descFactorial (s n : ℕ) :
    ((s + 1).descFactorial n : R) = s.descFactorial n + n * s.descFactorial (n - 1) := by
  rcases n with _ | n
  · simp
  · rcases le_or_gt n s with h | h
    · rw [Nat.succ_descFactorial_succ, Nat.descFactorial_succ, Nat.add_sub_cancel]
      push_cast [Nat.cast_sub h]
      ring
    · rw [Nat.descFactorial_of_lt (by omega), Nat.descFactorial_of_lt (by omega), Nat.descFactorial_of_lt (by omega)]
      simp

/-- The first term of the formula for `s + 1`. -/
private theorem first_succ (s r n : ℕ) (a b : I) :
    ((-ε₃) ^ n * ((s + 1).descFactorial n : R)) • shiftPow ε₃ u (s + 1 - n) r a b =
      ((-ε₃) ^ n * (s.descFactorial n : R)) • shiftPow ε₃ u (s - n) (r + 1) a b -
        ε₃ • ((-ε₃) ^ n * (s.descFactorial n : R)) • T (𝕜 := R) (shiftPow ε₃ u (s - n) r a b) -
        (ε₃ * n) • ((-ε₃) ^ (n - 1) * (s.descFactorial (n - 1) : R)) • shiftPow ε₃ u (s - (n - 1)) r a b := by
  have h1 : (s.descFactorial n : R) • shiftPow ε₃ u (s + 1 - n) r a b = (s.descFactorial n : R) •
      (shiftPow ε₃ u (s - n) (r + 1) a b - ε₃ • T (𝕜 := R) (shiftPow ε₃ u (s - n) r a b)) := by
    rcases le_or_gt n s with h | h
    · rw [Nat.succ_sub h, Nat.succ_eq_add_one, shiftPow_succ]
    · rw [Nat.descFactorial_of_lt h, Nat.cast_zero, zero_smul, zero_smul]
  have h2 : ((-ε₃) ^ n * n : R) • shiftPow ε₃ u (s + 1 - n) r a b =
      -(ε₃ * n * (-ε₃) ^ (n - 1)) • shiftPow ε₃ u (s - (n - 1)) r a b := by
    rcases n with _ | n
    · simp
    · rw [Nat.add_sub_add_right, Nat.add_sub_cancel]
      congr 1
      ring
  rw [cast_succ_descFactorial]
  linear_combination (norm := module) (-ε₃) ^ n • h1 + (s.descFactorial (n - 1) : R) • h2

omit [VertexAlgebra R V] [Algebra ℚ R] in
/-- The second term of the formula for `r + 1`. -/
private theorem second_succ (s r n : ℕ) (a b : I) :
    (ε₃ ^ n * ((r + 1).descFactorial n : R)) • u (s + (r + 1) - n) a b =
      (ε₃ ^ n * (r.descFactorial n : R)) • u (s + 1 + r - n) a b +
        (ε₃ * n) • (ε₃ ^ (n - 1) * (r.descFactorial (n - 1) : R)) • u (s + r - (n - 1)) a b := by
  rw [cast_succ_descFactorial, Nat.add_right_comm s 1 r, ← Nat.add_assoc s r 1]
  rcases n with _ | n
  · simp
  · rw [Nat.add_sub_cancel, Nat.add_sub_add_right]
    module

omit [Algebra ℚ R] in
/-- The coefficients of the vacuum for `s + 1` and for `r + 1`. -/
private theorem centralCoeff_succ (s r n : ℕ) :
    centralCoeff ε₃ c (s + 1) r n + ε₃ * n * centralCoeff ε₃ c s r (n - 1) = centralCoeff ε₃ c s (r + 1) n := by
  rcases n with _ | n
  · simp [centralCoeff]
  · simp only [centralCoeff, Nat.add_sub_cancel]
    by_cases h : n = s + r + 1
    · subst h
      rw [ite_eq_left (by omega), ite_eq_left rfl, ite_eq_left (by omega), Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    · rw [ite_eq_right (by omega), ite_eq_right h, ite_eq_right (by omega), mul_zero, add_zero]

end Recursion

/-! ### The operators `u₁^{xy}₍₀₎` -/

section ZeroModes

/-- The action of the operator `u₁^{xy}₍₀₎` on the two factors of the products `uₛ^{ab}₍ₙ₎u_r^{a'b'}`, for an arbitrary
function `F` of `s`, `r`, `n` and of the matrix indices in place of the products. -/
private def act (ε₃ : R) (x y : I) (F : ℕ → ℕ → ℕ → I → I → I → I → V) (s r n : ℕ) (a b a' b' : I) : V :=
  dl R a y • F (s + 1) r n x b a' b' - dl R x b • F (s + 1) r n a y a' b' +
    (ε₃ * n * dl R a y) • F s r (n - 1) x b a' b' +
  (dl R a' y • F s (r + 1) n a b x b' - dl R x b' • F s (r + 1) n a b a' y -
    (ε₃ * dl R a' y) • (T (𝕜 := R) (F s r n a b x b') + (n : R) • F s r (n - 1) a b x b'))

variable {x y : I}

/-- The operator `u₁^{xy}₍₀₎` is a derivation of the products. -/
private theorem prod_act (h : ∀ (s : ℕ) (a b : I), prod (𝕜 := R) 0 (u 1 x y) (u s a b) =
      dl R a y • u (s + 1) x b - dl R x b • u (s + 1) a y - (ε₃ * dl R a y) • T (𝕜 := R) (u s x b))
    (s r n : ℕ) (a b a' b' : I) :
    prod (𝕜 := R) 0 (u 1 x y) (prod (𝕜 := R) (n : ℤ) (u s a b) (u r a' b')) =
      act ε₃ x y (fun s r n a b a' b' => prod (𝕜 := R) (n : ℤ) (u s a b) (u r a' b')) s r n a b a' b' := by
  have h1 : ∀ v w : V, (n : R) • prod (𝕜 := R) ((n : ℤ) - 1) v w = (n : R) • prod (𝕜 := R) ((n - 1 : ℕ) : ℤ) v w :=
    fun v w => by rcases n with _ | n <;> simp
  rw [prod_zero_leibniz, h, h, act]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, prod_T_left, prod_T_right, neg_smul,
    Int.cast_natCast, h1]
  module

/-- The right side of the formula is compatible with the operator `u₁^{xy}₍₀₎`. -/
private theorem linearProd_act {D : V →ₗ[R] V} (hT : ∀ v, D (T (𝕜 := R) v) = T (𝕜 := R) (D v))
    (hv : D (vac (𝕜 := R)) = 0) (h : ∀ (s : ℕ) (a b : I), D (u s a b) =
      dl R a y • u (s + 1) x b - dl R x b • u (s + 1) a y - (ε₃ * dl R a y) • T (𝕜 := R) (u s x b))
    (s r n : ℕ) (a b a' b' : I) :
    D (linearProd ε₃ c u s r n a b a' b') = act ε₃ x y (linearProd ε₃ c u) s r n a b a' b' := by
  have h1 : ∀ (m r : ℕ) (a b : I), D (shiftPow ε₃ u m r a b) = dl R a y • (shiftPow ε₃ u m (r + 1) x b -
      ε₃ • T (𝕜 := R) (shiftPow ε₃ u m r x b)) - dl R x b • shiftPow ε₃ u m (r + 1) a y := fun m => by
    induction m with
    | zero => intro r a b; simp only [shiftPow_zero, h]; module
    | succ m ih => intro r a b; simp only [shiftPow_succ, map_sub, map_smul, hT, ih]; module
  have h2 : ∀ a b, (ε₃ ^ n * (r.descFactorial n : R)) • D (u (s + r - n) a b) =
      (ε₃ ^ n * (r.descFactorial n : R)) • (dl R a y • u (s + 1 + r - n) x b - dl R x b • u (s + 1 + r - n) a y -
        (ε₃ * dl R a y) • T (𝕜 := R) (u (s + r - n) x b)) := fun a b => by
    rcases le_or_gt n r with hn | hn
    · rw [h, show s + r - n + 1 = s + 1 + r - n by omega]
    · rw [Nat.descFactorial_of_lt hn, Nat.cast_zero, mul_zero, zero_smul, zero_smul]
  have h3 := congrArg (· • vac (𝕜 := R) (V := V)) (centralCoeff_succ (ε₃ := ε₃) (c := c) s r n)
  simp only [act, linearProd, map_add, map_sub, map_smul, hv, h1, h2, first_succ, second_succ, T_vac]
  linear_combination (norm := module) (dl R x b * dl R a b' * dl R a' y - dl R a y * dl R x b' * dl R a' b) • h3

/-- **Uniqueness.** Let `F` be a function that vanishes for `s = 0` and that transforms like the products
`uₛ^{ab}₍ₙ₎u_r^{a'b'}` under all operators `u₁^{xy}₍₀₎`, `x ≠ y`. If multiplication by `ε₃` is injective, then
`F = 0`. -/
private theorem eq_zero_of_act [Nontrivial I] (hε : IsSMulRegular V ε₃) {D : I → I → V →ₗ[R] V}
    {F : ℕ → ℕ → ℕ → I → I → I → I → V} (h₀ : ∀ r n a b a' b', F 0 r n a b a' b' = 0)
    (hD : ∀ x y, x ≠ y → ∀ s r n a b a' b', D x y (F s r n a b a' b') = act ε₃ x y F s r n a b a' b')
    (s r n : ℕ) (a b a' b' : I) : F s r n a b a' b' = 0 := by
  induction s generalizing r n a b a' b' with
  | zero => exact h₀ r n a b a' b'
  | succ s ih =>
    -- the entries off the diagonal vanish, and the diagonal entries are equal
    have h1 : ∀ x y, x ≠ y → ∀ r n a b a' b', dl R a y • F (s + 1) r n x b a' b' =
        dl R x b • F (s + 1) r n a y a' b' := fun x y hxy r n a b a' b' => by
      have h := hD x y hxy s r n a b a' b'
      simp only [act, ih, map_zero, smul_zero, add_zero, sub_zero] at h
      exact sub_eq_zero.mp h.symm
    have h2 : ∀ x y, x ≠ y → ∀ r n a' b', F (s + 1) r n x y a' b' = 0 := fun x y hxy r n a' b' => by
      have h := h1 x y hxy r n y y a' b'
      rwa [dl_self, one_smul, dl_ne hxy, zero_smul] at h
    have h3 : ∀ x y, x ≠ y → ∀ r n a' b', F (s + 1) r n x x a' b' = F (s + 1) r n y y a' b' :=
      fun x y hxy r n a' b' => by
        have h := h1 x y hxy r n y x a' b'
        rwa [dl_self, dl_self, one_smul, one_smul] at h
    -- the operator `u₁^{xy}₍₀₎` on the entry `(y, x)`
    have h4 : ∀ x y, x ≠ y → ∀ r n a' b', F (s + 2) r (n + 1) x x a' b' - F (s + 2) r (n + 1) y y a' b' +
        (ε₃ * (n + 1 : ℕ)) • F (s + 1) r n x x a' b' = 0 := fun x y hxy r n a' b' => by
      have h := hD x y hxy (s + 1) r (n + 1) y x a' b'
      simp only [act, h2 _ _ hxy.symm, map_zero, smul_zero, add_zero, sub_zero, dl_self, one_smul, mul_one,
        Nat.add_sub_cancel] at h
      exact h.symm
    by_cases hab : a = b
    · subst hab
      obtain ⟨y, hy⟩ := exists_ne a
      have h5 := h4 a y hy.symm r n a' b'
      have h6 := h4 y a hy r n a' b'
      rw [← h3 a y hy.symm] at h6
      refine eq_zero_of_natCast_smul (R := R) (n := 2 * (n + 1)) (by omega) (hε ?_)
      push_cast at h5 h6 ⊢
      linear_combination (norm := module) h5 + h6
    · exact h2 a b hab r n a' b'

/-- **The products are determined by the weights one and two.** Let `I` have at least two elements, and let
multiplication by `ε₃` be injective. If the formula holds for the products of the currents `u₀` with all fields, and if
the operators `u₁^{ab}₍₀₎`, `a ≠ b`, act on all fields as in the formula, then the formula holds for
all products. -/
theorem HasLinearProducts.of_zero_modes [Nontrivial I] (hε : IsSMulRegular V ε₃)
    (h₀ : ∀ (r n : ℕ) (a b a' b' : I),
      prod (𝕜 := R) (n : ℤ) (u 0 a b) (u r a' b') = linearProd ε₃ c u 0 r n a b a' b')
    (h₁ : ∀ x y : I, x ≠ y → ∀ (s : ℕ) (a b : I), prod (𝕜 := R) 0 (u 1 x y) (u s a b) =
      dl R a y • u (s + 1) x b - dl R x b • u (s + 1) a y - (ε₃ * dl R a y) • T (𝕜 := R) (u s x b)) :
    HasLinearProducts ε₃ c u := fun s r n a b a' b' => by
  refine sub_eq_zero.mp (eq_zero_of_act hε (D := fun x y => prod (𝕜 := R) 0 (u 1 x y))
    (F := fun s r n a b a' b' => prod (𝕜 := R) (n : ℤ) (u s a b) (u r a' b') - linearProd ε₃ c u s r n a b a' b')
    (fun r n a b a' b' => sub_eq_zero.mpr (h₀ r n a b a' b')) (fun x y hxy s r n a b a' b' => ?_) s r n a b a' b')
  rw [map_sub, prod_act (h₁ x y hxy), linearProd_act (fun v => ?_) (prod_vac_nonneg _ _ le_rfl) (h₁ x y hxy)]
  · simp only [act, map_sub]
    module
  · rw [prod_T_right, Int.cast_zero, zero_smul, add_zero]

end ZeroModes

/-! ### The operator products `MatrixOPE` at `ε₁ = 0` -/

section MatrixOPE

/-- The formula for the products of the currents `u₀` with all fields. -/
theorem linearProd_zero_left (r n : ℕ) (a b a' b' : I) : linearProd ε₃ c u 0 r n a b a' b' =
    (if n = 0 then dl R a' b • u r a b' else 0) - (dl R a b' * (ε₃ ^ n * r.descFactorial n)) • u (r - n) a' b +
      (dl R a b' * dl R a' b * if n = r + 1 then ε₃ ^ (r + 1) * (r.factorial * c) else 0) • vac (𝕜 := R) := by
  rw [linearProd, centralCoeff, zero_add, smul_smul, smul_smul _ _ (u _ _ _), smul_smul _ _ (vac (𝕜 := R)), pow_zero,
    one_mul, Nat.factorial_zero, Nat.cast_one, one_mul]
  rcases n with _ | n <;> simp

omit [Algebra ℚ R] in
/-- `[-(r+1)]ₖ = (-1)ᵏ (r+k)!/r!`. -/
private theorem descPoch_neg (r k : ℕ) :
    descPoch (-((r + 1 : ℕ) : R)) k = (-1) ^ k * ((r + k).descFactorial k : R) := by
  induction k generalizing r with
  | zero => simp
  | succ k ih =>
    rw [descPoch_succ_left, show -((r + 1 : ℕ) : R) - 1 = -((r + 1 + 1 : ℕ) : R) by push_cast; ring, ih,
      ← Nat.add_assoc, Nat.add_right_comm r k 1, Nat.descFactorial_succ, Nat.add_sub_cancel]
    push_cast
    ring

omit [Algebra ℚ R] in
private theorem pow_succ_eq (n : ℕ) : ε₃ ^ (n + 1) = (-ε₃) ^ n * (-1) ^ n * ε₃ := by
  rw [← mul_pow, neg_mul_neg, mul_one, pow_succ]

/-- The products `u₀₍₀₎u_r`. -/
private theorem linearProd_one_zero (r : ℕ) (a b a' b' : I) :
    linearProd ε₃ c u 0 r 0 a b a' b' = dl R a' b • u r a b' - dl R a b' • u r a' b := by
  simp [linearProd_zero_left]

/-- The products of `u₀` with a field on the right side. -/
private theorem linearProd_one_succ (r n : ℕ) (a b a' b' : I) : linearProd ε₃ c u 0 (r + n + 1) (n + 1) a b a' b' =
    ((-ε₃) ^ n * descPoch (0 * c - ((r + 1 : ℕ) : R)) (n + 1)) •
      ((ε₃ * dl R a b') • u r a' b + (0 * dl R a b) • u r a' b') := by
  rw [linearProd_zero_left, zero_mul, zero_sub, descPoch_neg, ite_eq_right (Nat.succ_ne_zero n),
    ite_eq_right (by omega), show r + n + 1 - (n + 1) = r by omega, pow_succ_eq, Nat.add_assoc r n 1]
  module

/-- The highest pole of `u₀`. -/
private theorem linearProd_one_top (s : ℕ) (a b a' b' : I) : linearProd ε₃ c u 0 s (s + 1) a b a' b' =
    ((-ε₃) ^ s * (c * descPoch (0 * c - 1) s) * (ε₃ * (dl R a b' * dl R a' b) + 0 * (dl R a b * dl R a' b'))) •
      vac (𝕜 := R) := by
  have h := descPoch_neg (R := R) 0 s
  rw [zero_add, Nat.cast_one, zero_add, Nat.descFactorial_self] at h
  rw [linearProd_zero_left, zero_mul, zero_sub, h, Nat.descFactorial_of_lt (Nat.lt_succ_self s),
    ite_eq_right (Nat.succ_ne_zero s), ite_eq_left rfl, pow_succ_eq]
  module

/-- The products of `u₀` that vanish. -/
private theorem linearProd_one_gt {n s : ℕ} (h : s + 1 < n) (a b a' b' : I) :
    linearProd ε₃ c u 0 s n a b a' b' = 0 := by
  rw [linearProd_zero_left, Nat.descFactorial_of_lt (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  simp

/-- The products `u₁₍₀₎uₛ`. -/
private theorem linearProd_two_zero (s : ℕ) (a b a' b' : I) : linearProd ε₃ c u 1 s 0 a b a' b' =
    dl R a' b • u (s + 1) a b' - dl R a b' • u (s + 1) a' b - (ε₃ * dl R a' b) • T (𝕜 := R) (u s a b') := by
  rw [linearProd, Nat.sub_zero, shiftPow_succ, shiftPow_zero, shiftPow_zero, centralCoeff, ite_eq_right (by omega),
    Nat.sub_zero, Nat.add_comm 1 s, Nat.descFactorial_zero, Nat.descFactorial_zero, pow_zero, pow_zero, Nat.cast_one]
  module

/-- **The formula for all products.** Let `I` have at least two elements, and let multiplication by `ε₃` be injective.
If the family `u` has the operator products `MatrixOPE 0 ε₃ c`, then all its products are given by `linearProd`. -/
theorem MatrixOPE.hasLinearProducts [Nontrivial I] (H : MatrixOPE 0 ε₃ c u) (hε : IsSMulRegular V ε₃) :
    HasLinearProducts ε₃ c u := by
  refine .of_zero_modes hε (fun r n a b a' b' => ?_) fun x y hxy s a b => ?_
  · rcases n with _ | n
    · rw [Nat.cast_zero, H.one_zero, linearProd_one_zero]
    · rcases lt_trichotomy n r with h | rfl | h
      · obtain ⟨q, rfl⟩ : ∃ q, r = q + n + 1 := ⟨r - n - 1, by omega⟩
        rw [H.one_succ, linearProd_one_succ]
      · rw [H.one_top, linearProd_one_top]
      · rw [H.one_gt (by omega), linearProd_one_gt (by omega)]
  · rw [H.two_zero x y hxy]
    simp [descPoch_succ_left]

/-- Conversely, the formula contains the operator products `MatrixOPE 0 ε₃ c`, for all `ε₃`. -/
theorem HasLinearProducts.matrixOPE (h : HasLinearProducts ε₃ c u) : MatrixOPE 0 ε₃ c u where
  one_zero s a b a' b' := (h 0 s 0 a b a' b').trans (linearProd_one_zero s a b a' b')
  one_succ r n a b a' b' := (h _ _ _ a b a' b').trans (linearProd_one_succ r n a b a' b')
  one_top s a b a' b' := (h _ _ _ a b a' b').trans (linearProd_one_top s a b a' b')
  one_gt hn a b a' b' := (h _ _ _ a b a' b').trans (linearProd_one_gt hn a b a' b')
  two_zero a b _ s a' b' := by
    have h1 := (h 1 s 0 a b a' b').trans (linearProd_two_zero s a b a' b')
    rw [Nat.cast_zero] at h1
    rw [h1]
    simp [descPoch_succ_left]

end MatrixOPE

/-! ### Homomorphisms, pairs, rescaling and words -/

section Map

variable {S W : Type*} [CommRing S] [Algebra ℚ S] {σ : R →+* S} [AddCommGroup W] [Module S W] [VertexAlgebra S W]
  {φ : V →ₛₗ[σ] W}

omit [DecidableEq I] in
/-- Homomorphisms are compatible with the operators `(X - ε₃∂)ᵐ`. -/
theorem map_shiftPow (hφ : IsVertexHom φ) (m r : ℕ) (a b : I) :
    φ (shiftPow ε₃ u m r a b) = shiftPow (σ ε₃) (fun s a b => φ (u s a b)) m r a b := by
  simp only [shiftPow, map_sum, map_smulₛₗ, hφ.map_iter_T, map_mul, map_pow, map_neg, map_natCast]

/-- The formula is compatible with homomorphisms and with a change of the base ring. -/
theorem HasLinearProducts.map (h : HasLinearProducts ε₃ c u) (hφ : IsVertexHom φ) :
    HasLinearProducts (σ ε₃) (σ c) fun s a b => φ (u s a b) := fun s r n a b a' b' => by
  rw [← hφ.map_prod, h]
  simp only [linearProd, centralCoeff, map_add, map_sub, map_smulₛₗ, map_shiftPow hφ, map_mul, map_pow, map_neg,
    map_natCast, map_dl, apply_ite σ, map_one, map_zero, hφ.map_vac]

end Map

namespace HasLinearProducts

/-- Two families with the products `linearProd` give one in the product of the vertex algebras. -/
theorem pair {W : Type*} [AddCommGroup W] [Module R W] [VertexAlgebra R W] {u' : ℕ → I → I → W}
    (h : HasLinearProducts ε₃ c u) (h' : HasLinearProducts ε₃ c u') :
    HasLinearProducts ε₃ c fun s a b => (u s a b, u' s a b) := fun s r n a b a' b' => by
  have h1 : ∀ m r a b, shiftPow ε₃ (fun s a b => (u s a b, u' s a b)) m r a b =
      (shiftPow ε₃ u m r a b, shiftPow ε₃ u' m r a b) := fun m r a b =>
    Prod.ext (map_shiftPow (isVertexHom_fst R V W) m r a b) (map_shiftPow (isVertexHom_snd R V W) m r a b)
  rw [linearProd, h1]
  exact Prod.ext (h s r n a b a' b') (h' s r n a b a' b')

/-- **Rescaling.** If the vectors `uₛ` have the products for the parameters `ε₃`, `tc`, then the vectors `tˢuₛ` have the
products for the parameters `tε₃`, `c`. -/
theorem smul {t : R} (h : HasLinearProducts ε₃ (t * c) u) :
    HasLinearProducts (t * ε₃) c fun s a b => t ^ s • u s a b := fun s r n a b a' b' => by
  have h1 : ∀ m a b, shiftPow (t * ε₃) (fun s a b => t ^ s • u s a b) m r a b =
      t ^ (r + m) • shiftPow ε₃ u m r a b := fun m a b => by
    simp only [shiftPow, Finset.smul_sum, ← pow_apply_eq_iterate, map_smul, smul_smul]
    refine Finset.sum_congr rfl fun p hp => congrArg (· • _) ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hp]
    ring
  have h2 : ∀ e k l, (n ≤ l → n + e = k + l) →
      t ^ n * t ^ e * (l.descFactorial n : R) = t ^ (k + l) * l.descFactorial n := fun e k l he => by
    rcases le_or_gt n l with hn | hn
    · rw [← pow_add, he hn]
    · rw [Nat.descFactorial_of_lt hn, Nat.cast_zero, mul_zero, mul_zero]
  have h3 : t ^ (s + r) * centralCoeff ε₃ (t * c) s r n = centralCoeff (t * ε₃) c s r n := by
    unfold centralCoeff
    split_ifs
    · ring
    · rw [mul_zero]
  rw [map_smul, map_smul, LinearMap.smul_apply, h, linearProd, linearProd, h1, ← h3, ← mul_neg, mul_pow, mul_pow]
  linear_combination (norm := module)
    -(dl R a' b * (-ε₃) ^ n) • congrArg (· • shiftPow ε₃ u (s - n) r a b') (h2 (r + (s - n)) r s (by omega)) +
      (dl R a b' * ε₃ ^ n) • congrArg (· • u (s + r - n) a' b) (h2 (s + r - n) s r (by omega))

/-- The products are combinations of words of at most the expected weight. -/
theorem wtBound (h : HasLinearProducts ε₃ c u) (Δ : ℕ) : WtBound R (matGen u) matWt Δ where
  pos _ := Nat.succ_pos _
  pole := by
    rintro ⟨s, a, b⟩ ⟨r, a', b'⟩ n -
    simp only [matGen, matWt, h s r n a b a' b', linearProd]
    refine add_mem (sub_mem (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)) (Submodule.smul_mem _ _ ?_)
    · rcases le_or_gt n s with hn | hn
      · refine Submodule.smul_mem _ _ (sum_mem fun p hp => Submodule.smul_mem _ _ ?_)
        have hp := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        refine wtSpan_mono ?_ ?_ (iter_T_mem_wtSpan p.1 (SpinTwoData.gen_mem (R := R) (u := u) a b' le_rfl le_rfl))
        · push_cast; omega
        · omega
      · rw [Nat.descFactorial_of_lt hn, Nat.cast_zero, mul_zero, zero_smul]; exact zero_mem _
    · rcases le_or_gt n r with hn | hn
      · exact Submodule.smul_mem _ _ (SpinTwoData.gen_mem _ _ (by push_cast; omega) (by omega))
      · rw [Nat.descFactorial_of_lt hn, Nat.cast_zero, mul_zero, zero_smul]; exact zero_mem _
    · rw [centralCoeff]
      split_ifs with hn
      · exact Submodule.smul_mem _ _ (vac_mem_wtSpan (by push_cast; omega))
      · rw [zero_smul]; exact zero_mem _

end HasLinearProducts

/-- If the products of the family are given by `linearProd`, then its linear part is closed under the products `x₍ₙ₎y`
with `n ≥ 0`. -/
theorem HasLinearProducts.prod_mem_linearPart (h : HasLinearProducts ε₃ c u) {x y : V}
    (hx : x ∈ linearPart R (matGen u)) (hy : y ∈ linearPart R (matGen u)) (n : ℕ) :
    prod (𝕜 := R) (n : ℤ) x y ∈ linearPart R (matGen u) := by
  refine linearPart_prod_mem (fun i j n => ?_) hx hy n
  rw [matGen, matGen, h, linearProd]
  refine add_mem (sub_mem (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (sum_mem fun p _ =>
    Submodule.smul_mem _ _ ?_))) (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)))
    (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ vac_mem_linearPart))
  · exact iter_T_mem_linearPart (R := R) (g := matGen u) (j.1 + p.2, i.2.1, j.2.2) p.1
  · exact iter_T_mem_linearPart (R := R) (g := matGen u) (i.1 + j.1 - n, j.2.1, i.2.2) 0

/-! ### The algebra `MatW1Inf` at `ε₁ = 0` -/

namespace MatW1Inf

variable [Fintype I] [Nontrivial I]

section LinearPart

variable {ε₁ : R}

/-- The basis vector with the single letter `((s, a, b), r)` is `∂ʳuₛ^{ab}/r!`. -/
theorem basis_singleton_eq_iter_T (s : ℕ) (a b : I) (r : ℕ) : (basis {((s, a, b), r)} : MatW1Inf I R ε₁ ε₃ c) =
    invFact R r • (T (𝕜 := R))^[r] (gen ε₁ ε₃ c s a b) := by
  rw [basis_eq_modeWord, ordered, Multiset.toList_singleton, modeWord_cons, modeWord_nil, prod_neg_succ_vac]
  rfl

/-- The linear part is spanned by the basis vectors with at most one letter. -/
theorem linearPart_gen : linearPart R (matGen (gen (I := I) ε₁ ε₃ c)) =
    Submodule.span R (basis '' {m : MatMonomial I | Multiset.card m ≤ 1}) := by
  refine le_antisymm (Submodule.span_le.mpr (Set.insert_subset ?_ (Set.range_subset_iff.mpr ?_)))
    (Submodule.span_le.mpr ?_)
  · rw [vac_eq_basis]
    exact Submodule.subset_span ⟨0, by simp, rfl⟩
  · rintro ⟨⟨s, a, b⟩, r⟩
    have h : (T (𝕜 := R))^[r] (gen ε₁ ε₃ c s a b) = (r.factorial : R) • basis {((s, a, b), r)} := by
      rw [basis_singleton_eq_iter_T, smul_smul, fact_mul_invFact, one_smul]
    exact h ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, by simp, rfl⟩)
  · rintro _ ⟨m, hm, rfl⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with h | h
    · rw [Multiset.card_eq_zero.mp h, ← vac_eq_basis]
      exact vac_mem_linearPart
    · obtain ⟨⟨⟨s, a, b⟩, r⟩, rfl⟩ := Multiset.card_eq_one.mp h
      rw [basis_singleton_eq_iter_T]
      exact Submodule.smul_mem _ _ (iter_T_mem_linearPart (g := matGen (gen ε₁ ε₃ c)) (s, a, b) r)

/-- A vector belongs to the linear part if and only if its coordinates at all monomials with two or more letters
vanish. -/
theorem mem_linearPart_iff {x : MatW1Inf I R ε₁ ε₃ c} : x ∈ linearPart R (matGen (gen ε₁ ε₃ c)) ↔
    ∀ m : MatMonomial I, 1 < Multiset.card m → x.coeff m = 0 := by
  rw [linearPart_gen, Module.Basis.mem_span_image]
  constructor
  · intro h m hm
    by_contra hne
    exact absurd (h (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hne))) (by simpa using hm)
  · intro h m hm
    by_contra hne
    exact (Finsupp.mem_support_iff.mp hm) (h m (by simpa using hne))

end LinearPart

variable (I ε₃ c) in
/-- **The products of the generators at `ε₁ = 0`** are given by the formula `linearProd`, for all `ε₃`, `c` in every
commutative `ℚ`-algebra. -/
theorem gen_hasLinearProducts : HasLinearProducts ε₃ c (gen (I := I) 0 ε₃ c) := by
  have h := ((gen_matrixOPE (I := I) (ε₁ := (0 : MatPar)) (ε₃ := MatPar.e₃) (c := MatPar.c)).hasLinearProducts
    (isSMulRegular MatPar.isSMulRegular_e₃)).map
      (map_isVertexHom (matParHom 0 ε₃ c) (map_zero _) (matParHom_e₃ 0 ε₃ c) (matParHom_c 0 ε₃ c))
  simpa only [map_gen, matParHom_e₃, matParHom_c] using h

/-- **The linear part is closed** under the products `x₍ₙ₎y` with `n ≥ 0`, for `ε₁ = 0` and all `ε₃`, `c` in every
commutative `ℚ`-algebra. -/
theorem prod_mem_linearPart {x y : MatW1Inf I R 0 ε₃ c} (hx : x ∈ linearPart R (matGen (gen 0 ε₃ c)))
    (hy : y ∈ linearPart R (matGen (gen 0 ε₃ c))) (n : ℕ) :
    prod (𝕜 := R) (n : ℤ) x y ∈ linearPart R (matGen (gen 0 ε₃ c)) :=
  (gen_hasLinearProducts I ε₃ c).prod_mem_linearPart hx hy n

/-- **The modes of the linear part form a Lie algebra** for `ε₁ = 0`: the span of the operators `x₍ₘ₎`, `m ∈ ℤ`, for the
vectors `x` of the linear part is closed under commutators. It contains the identity (`one_mem_modeSpan`). -/
theorem commutator_mem_modeSpan {f g : Module.End R (MatW1Inf I R 0 ε₃ c)}
    (hf : f ∈ modeSpan (linearPart R (matGen (gen 0 ε₃ c)))) (hg : g ∈ modeSpan (linearPart R (matGen (gen 0 ε₃ c)))) :
    f * g - g * f ∈ modeSpan (linearPart R (matGen (gen 0 ε₃ c))) :=
  VertexAlgebraTools.commutator_mem_modeSpan (fun _ hx _ hy => prod_mem_linearPart hx hy) hf hg

variable {W : Type*} [AddCommGroup W] [Module R W] [VertexAlgebra R W]

/-- **The universal property at `ε₁ = 0`.** If the products of the vectors `uₛ^{ab}` are given by `linearProd`, then
`eval u` is a homomorphism of vertex algebras. There is no condition on `ε₃`. -/
theorem eval_isVertexHom_of_linear {u : ℕ → I → I → W} (h : HasLinearProducts ε₃ c u) :
    IsVertexHom (eval u : MatW1Inf I R 0 ε₃ c →ₗ[R] W) :=
  eval_isVertexHom_of_wtBound u ((gen_hasLinearProducts I ε₃ c).pair h).wtBound

/-- **Homomorphisms out of the algebra at `ε₁ = 0`** correspond to the families of vectors whose products are given by
`linearProd`, for all `ε₃`. -/
def linearHomEquiv : VertexAlgHom R (MatW1Inf I R 0 ε₃ c) W ≃ {u : ℕ → I → I → W // HasLinearProducts ε₃ c u} where
  toFun f := ⟨fun s a b => f (gen 0 ε₃ c s a b), (gen_hasLinearProducts I ε₃ c).map (isVertexHom_of_hom f)⟩
  invFun u := (eval_isVertexHom_of_linear u.2).toHom
  left_inv f := hom_ext fun s a b => eval_gen (fun s a b => f (gen 0 ε₃ c s a b)) s a b
  right_inv u := Subtype.ext (funext fun s => funext fun a => funext fun b => eval_gen u.1 s a b)

end MatW1Inf

end RectangularW
