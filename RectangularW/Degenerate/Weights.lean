module

public import RectangularW.Degenerate.ZeroModes
public import RectangularW.Sphere.PairCorrelators
public import VertexAlgebraTools.DifferentialOperators.TwoSpinPairs

import RectangularW.Degenerate.Existence
import RectangularW.Degenerate.IrreducibleSpin
import VertexAlgebraTools.Modules.ModesOfProducts
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The weights of the multiplets of the two kinds, and four-point functions

Let `K ≥ 2` be the number of matrix indices, let `Kε₁ + ε₂ + ε₃ = 0`, and let `ε₂` and `ε₃` be units. A degenerate field
of `W_{1+∞}` with matrix coefficients creates from the vacuum a multiplet of vectors `w_f`, `f ∈ I`
(`RectangularW.Degenerate.Multiplets`). There are two kinds. For the first kind the mass is `ε₃` and the matrices are
`X^{ab} = E_ba + κ δ_ab` with `κ = ε₁/ε₃`. For the second kind the mass is `ε₂` and `X^{ab} = -E_ab`. For each kind
there are fields `φ⁻`, whose vectors form a column, and fields `φ⁺`, whose vectors form a row.

**The zero modes** `U_s^{ab} = (u_s^{ab})₍ₛ₎` of the generators of all weights act on these vectors as follows. Let
`b_s = (-ε₃)ˢ (1² - κ²)(2² - κ²) ⋯ (s² - κ²)/s!` (`leftWeightCoeff`), and let `λ = ε₁c` be the exponent of the first
kind.

* `φ⁻` of the first kind (`IsLeftMultiplet.act_gen_first`): `U_s^{ab} w_f = b_s (δ_{fb} w_a + (κ/(s+1)) δ_{ab} w_f)`.
* `φ⁻` of the second kind (`IsLeftMultiplet.act_gen_second`): `U_s^{ab} w_f = 0` for `s ≥ 1`, and
  `U_0^{ab} w_f = -δ_{fa} w_b`.
* `φ⁺` of the first kind (`IsRightMultiplet.act_gen_first`):
  `U_s^{ab} w_f = (-1)ˢ⁺¹ ∑_{j+r=s} (-ε₃)ʲ C(λ - r - 1, j) s(s-1)⋯(s-j+1) b_r (δ_{af} w_b + (κ/(r+1)) δ_{ab} w_f)`.
* `φ⁺` of the second kind (`IsRightMultiplet.act_gen_second`): `U_s^{ab} w_f = ε₃ˢ (λ-1)(λ-2)⋯(λ-s) δ_{bf} w_a`.

The zero modes for `φ⁻` do not depend on the parameter `c`. The formulas for both kinds together are
`IsLeftMultiplet.act_gen` and `IsRightMultiplet.act_gen`, with the matrices `leftWeight` and `rightWeight`.

**The coefficients of the two Miura operators.** For the Miura operator of the first kind they are `t_{s+1} = ε₁u_s`.
The zero modes of the coefficients of the operator of the second kind are given by the same formulas with the two kinds
exchanged, that is, with `ε₂` and `ε₁ε₃c/ε₂` in the place of `ε₃` and `ε₁c` (`IsLeftMultiplet.act_miuraField_same`,
`IsLeftMultiplet.act_miuraField_ne`, `IsRightMultiplet.act_miuraField_same`, `IsRightMultiplet.act_miuraField_ne`). In
particular, on the vectors of `φ⁻` the zero modes of `t₂, t₃, …` vanish for the Miura operator of the other kind.

**The conformal weight** (`IsLeftMultiplet.act_virasoro`, `IsRightMultiplet.act_virasoro`). The vectors of both fields
of the kind `k` have the weight `(1 + λ_k)/2`, where `λ_k` is the exponent of the kind: `λ_k = ε₁c` for the first kind
and `λ_k = ε₁ε₃c/ε₂` for the second kind.

**Four-point functions.** Consider a pair of degenerate fields of the kind `k` in the channel of the vacuum,
`φ⁻_a(x) φ^{+b}(x') = (x' - x)^{-1-λ_k} ∑_d W_d^{ab}(x) (x' - x)^d`, up to a constant factor, with `W_0^{ab} = δ_ab`
(`MatW1Inf.pairField`), and let all numbers `1 + λ_k - m`, `m = 0, 1, 2, …`, be units. On the vectors `w_f` of a third
field at the point `0` only the zero modes of the `W_d` preserve the energy. So, without the power of `x' - x`, the
four-point function of the pair, of the third field at `0` and of its dual at infinity is given by the vectors
`∑_d tᵈ (W_d^{ab})₍d₋₁₎ w_f` with `t = (x' - x)/x`. With `t' = t/(1 + t) = (x' - x)/x'` they are:

* `A(-t) δ_ab w_f + B(-t) δ_fb w_a` for `φ⁻` of the same kind (`IsLeftMultiplet.act_pairField_same`);
* `A(t') δ_ab w_f + B(t') δ_af w_b` for `φ⁺` of the same kind (`IsRightMultiplet.act_pairField_same`);
* `δ_ab w_f + (t/(ε₃c)) δ_fa w_b` for `φ⁻` of the other kind (`IsLeftMultiplet.act_pairField_ne`);
* `δ_ab w_f - (t'/(ε₃c)) δ_bf w_a` for `φ⁺` of the other kind (`IsRightMultiplet.act_pairField_ne`).

Here `A(η) = ₂F₁(g, -g; -λ_k; η)` and `B(η) = (g/λ_k) η ₂F₁(1+g, 1-g; 1-λ_k; η)`, where `g` is `ε₁` divided by the mass
of the kind `k`. These are the functions of the cross ratio `η` in `RectangularW.Sphere.FourPoint`, if one point of the
second pair is `0` and the other one is infinity: `η = -t` for `φ⁻` at `0` and `η = t'` for `φ⁺` at `0`.

*Proof.* The zero modes for `φ⁻` are determined by the equations of `RectangularW.Degenerate.ZeroModes`, and the
matrices in the formulas satisfy these equations (`isZeroModeFamily_leftWeight`). For the first kind this is a
calculation with matrix units, which uses `b_{s+1} = -b_s ((s+1)²ε₃² - ε₁²)/((s+1)ε₃)`. For the second kind the right
side of the recursion vanishes at `s = 0`, because `ε₂ + ε₃ + Kε₁ = 0`. The conjugation exchanges `φ⁻` and `φ⁺`, and it
preserves the conformal vector. For a pair of the first kind the fields `W_{s+1}` are multiples of the generators `u_s`,
and the numbers `b_s` give the coefficients of `A` and `B`. For a pair of the second kind one uses the isomorphism with
the algebra in which the two kinds are exchanged.

*Source.* Without the contribution of the current `tr u₀` the two weights are those of the basic states of the coset in
Creutzig and Hikida, arXiv:1906.05868, (3.59) and (3.60).
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra Calogero MatW1Inf
open VertexModule (act)
open Finset.HasAntidiagonal (antidiagonal)

/-! ### The matrices of the two kinds on rows of numbers -/

section Rows

variable {R : Type*} [CommRing R] {I : Type*} [DecidableEq I] [Fintype I] (x : I → R) (y : R) (a b : I)

/-- The matrix of the first kind on a row `x` of numbers: `x (E_ba + y δ_ab) = x_b e_a + y δ_ab x`. -/
private theorem vecMul_kindData_true : Matrix.vecMul x (kindData true y a b) =
    x b • Pi.single a 1 + (y * dl R a b) • x := by
  rw [kindData, kindMatrix, ite_eq_left rfl, Matrix.vecMul_add, Matrix.vecMul_smul, Matrix.vecMul_one]
  congr 1
  funext g
  rw [Matrix.vecMul, dotProduct, Finset.sum_eq_single_of_mem b (Finset.mem_univ b) fun f _ hf => by
    rw [Matrix.single_apply_of_row_ne hf.symm, mul_zero], Matrix.single_apply, Pi.smul_apply, Pi.single_apply]
  simp [eq_comm]

/-- The matrix of the second kind on a row `x` of numbers: `x (-E_ab + y δ_ab) = -x_a e_b + y δ_ab x`. -/
private theorem vecMul_kindData_false : Matrix.vecMul x (kindData false y a b) =
    -(x a • Pi.single b 1) + (y * dl R a b) • x := by
  rw [kindData, kindMatrix, ite_eq_right Bool.false_ne_true, Matrix.vecMul_add, Matrix.vecMul_smul, Matrix.vecMul_one,
    Matrix.vecMul_neg]
  congr 2
  funext g
  rw [Matrix.vecMul, dotProduct, Finset.sum_eq_single_of_mem a (Finset.mem_univ a) fun f _ hf => by
    rw [Matrix.single_apply_of_row_ne hf.symm, mul_zero], Matrix.single_apply, Pi.smul_apply, Pi.single_apply]
  simp [eq_comm]

end Rows

/-! ### The matrices of the zero modes -/

section Matrices

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I]

/-- The coefficients of the matrices `leftWeight`. For the first kind (`true`) they are
`b_s = (-ε₃)ˢ (1² - κ²)(2² - κ²) ⋯ (s² - κ²)/s!` with `κ = ε₁/ε₃`. For the second kind they are `1` for `s = 0` and `0`
for `s ≥ 1`. -/
def leftWeightCoeff (ε₁ : R) (ε₃ : Rˣ) : Bool → ℕ → R
  | true, s => (-ε₃) ^ s * invFact R s * ∏ j ∈ Finset.range s, (((j : R) + 1) ^ 2 - (ε₁ * (ε₃⁻¹ : Rˣ)) ^ 2)
  | false, s => if s = 0 then 1 else 0

/-- **The matrices of the zero modes on the vectors of a field `φ⁻`** of the kind `k`:
`(u_s^{ab})₍ₛ₎ w_f = ∑_g leftWeight(s, a, b)_{fg} w_g` (`IsLeftMultiplet.act_gen`). For the first kind (`true`) they are
`b_s (E_ba + (κ/(s+1)) δ_ab)` with `κ = ε₁/ε₃`. For the second kind they are `-E_ab` for `s = 0` and `0` for `s ≥ 1`. -/
def leftWeight (ε₁ : R) (ε₃ : Rˣ) (k : Bool) (s : ℕ) (a b : I) : Matrix I I R :=
  leftWeightCoeff ε₁ ε₃ k s • kindData k (kindShift ε₁ ε₃ k * ratInv R (s + 1)) a b

/-- **The matrices of the zero modes on the vectors of a field `φ⁺`** of the kind `k`:
`(u_s^{ab})₍ₛ₎ w_f = ∑_g rightWeight(s, a, b)_{gf} w_g` (`IsRightMultiplet.act_gen`). They are the combinations
`(-1)ˢ⁺¹ ∑_{j+r=s} (-ε₃)ʲ C(ε₁c - r - 1, j) s(s-1)⋯(s-j+1) leftWeight(r, a, b)`. -/
def rightWeight (ε₁ : R) (ε₃ : Rˣ) (c : R) (k : Bool) (s : ℕ) (a b : I) : Matrix I I R :=
  (-1 : R) ^ (s + 1) • ∑ p ∈ antidiagonal s, ((-ε₃ : R) ^ p.1 * genChoose (ε₁ * c - ((p.2 + 1 : ℕ) : R)) p.1 *
    (s.descFactorial p.1 : R)) • leftWeight ε₁ ε₃ k p.2 a b

variable {ε₁ : R} {ε₂ ε₃ : Rˣ}

/-- For `s = 0` the matrices are those of the kind. -/
theorem leftWeight_zero (k : Bool) : leftWeight (I := I) ε₁ ε₃ k 0 = kindData k (kindShift ε₁ ε₃ k) := by
  funext a b
  cases k <;> simp [leftWeight, leftWeightCoeff, ratInv]

omit [Algebra ℚ R] in
/-- The transposition of the matrices of a kind exchanges the indices `a` and `b`. -/
theorem transpose_kindData (k : Bool) (κ : R) (a b : I) : (kindData k κ b a).transpose = kindData k κ a b := by
  rw [kindData, kindData, kindMatrix, kindMatrix, dl_comm b a]
  cases k <;> simp [Matrix.transpose_single]

/-- The transposition of the matrices `leftWeight` exchanges the indices `a` and `b`. -/
theorem transpose_leftWeight (k : Bool) (s : ℕ) (a b : I) :
    (leftWeight ε₁ ε₃ k s b a).transpose = leftWeight ε₁ ε₃ k s a b := by
  rw [leftWeight, leftWeight, Matrix.transpose_smul, transpose_kindData]

/-- The recursion `b_{s+1} = -b_s ((s+1)ε₃ - ε₁κ/(s+1))`, `κ = ε₁/ε₃`. -/
private theorem leftWeightCoeff_succ (s : ℕ) : leftWeightCoeff ε₁ ε₃ true (s + 1) = -(leftWeightCoeff ε₁ ε₃ true s *
    (((s + 1 : ℕ) : R) * ε₃ - ε₁ * (kindShift ε₁ ε₃ true * ratInv R (s + 1)))) := by
  have h1 : ((s + 1 : ℕ) : R) * ratInv R (s + 1) = 1 := mul_ratInv R (Nat.succ_pos s)
  have h2 : (ε₃ : R) * (ε₁ * (ε₃⁻¹ : Rˣ)) = ε₁ := by rw [mul_comm ε₁, Units.mul_inv_cancel_left]
  have h3 := invFact_succ_mul (𝕜 := R) s
  rw [leftWeightCoeff, leftWeightCoeff, kindShift, ite_eq_left rfl, Finset.prod_range_succ, ← h3, pow_succ]
  push_cast at h1 ⊢
  let P := (-ε₃ : R) ^ s * invFact R (s + 1) * ∏ j ∈ Finset.range s, (((j : R) + 1) ^ 2 - (ε₁ * (ε₃⁻¹ : Rˣ)) ^ 2)
  linear_combination (-(P * ε₁ * (ε₁ * (ε₃⁻¹ : Rˣ)))) * h1 + (P * (ε₁ * (ε₃⁻¹ : Rˣ))) * h2

variable [Fintype I] (hε : (Fintype.card I : R) * ε₁ + ε₂ + ε₃ = 0)

/-- The matrices of the first kind solve the equations for the zero modes. -/
private theorem isZeroModeFamily_true :
    IsZeroModeFamily (I := I) ε₁ (ε₃ : R) (ε₃ : R) fun s a b => (leftWeight ε₁ ε₃ true s a b).vecMulLinear := by
  let κ := kindShift ε₁ ε₃ true
  have hκ : (ε₃ : R) * κ = ε₁ := by
    change (ε₃ : R) * (ε₁ * (ε₃⁻¹ : Rˣ)) = ε₁
    rw [mul_comm ε₁, Units.mul_inv_cancel_left]
  have h0 (x : I → R) (a b : I) : (leftWeight ε₁ ε₃ true 0 a b).vecMulLinear x =
      x b • Pi.single a 1 + (κ * dl R a b) • x := by
    rw [leftWeight_zero, Matrix.vecMulLinear_apply, vecMul_kindData_true]
  have h0' (x : I → R) (a b g : I) : (leftWeight ε₁ ε₃ true 0 a b).vecMulLinear x g =
      dl R g a * x b + κ * (dl R a b * x g) := by
    rw [h0, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, smul_eq_mul, dl, dl]
    ring
  have h1 (s : ℕ) (x : I → R) (a b : I) : (leftWeight ε₁ ε₃ true s a b).vecMulLinear x =
      leftWeightCoeff ε₁ ε₃ true s • (x b • Pi.single a 1 + (κ * ratInv R (s + 1) * dl R a b) • x) := by
    rw [Matrix.vecMulLinear_apply, leftWeight, Matrix.vecMul_smul, vecMul_kindData_true]
  -- the products of the operators for `s` and for `0`
  have h2 (s : ℕ) (x : I → R) (a b a' b' : I) :
      (leftWeight ε₁ ε₃ true s a' b').vecMulLinear ((leftWeight ε₁ ε₃ true 0 a b).vecMulLinear x) =
        leftWeightCoeff ε₁ ε₃ true s • ((dl R b' a * x b + κ * (dl R a b * x b')) • Pi.single a' 1 +
          (κ * ratInv R (s + 1) * dl R a' b') • (x b • Pi.single a 1 + (κ * dl R a b) • x)) := by
    rw [h1, h0', h0]
  have h3 (s : ℕ) (x : I → R) (a b : I) :
      ∑ h, (leftWeight ε₁ ε₃ true s h b).vecMulLinear ((leftWeight ε₁ ε₃ true 0 a h).vecMulLinear x) =
        leftWeightCoeff ε₁ ε₃ true s • (dl R b a • x + (κ * x b) • Pi.single a 1 +
          (κ * ratInv R (s + 1)) • (x b • Pi.single a 1 + (κ * dl R a b) • x)) := by
    simp only [h1 s, h0', add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, sum_dl_smul, sum_dl_smul',
      ← pi_eq_sum_univ' x]
    rw [h0]
    simp only [mul_smul]
  refine ⟨fun {a b} hab s a' b' x => ?_, fun {a b} hab s x => ?_⟩
  · have hy : ((s + 1 : ℕ) : R) * ratInv R (s + 1) = 1 := mul_ratInv R (Nat.succ_pos s)
    simp only [h3]
    simp only [h2]
    simp only [h1, leftWeightCoeff_succ]
    rw [dl_ne hab, dl_comm b' a, dl_comm b' a']
    linear_combination (norm := module) (-(leftWeightCoeff ε₁ ε₃ true s * dl R a' b' * x b) *
      (ε₁ * hy + ((s + 1 : ℕ) : R) * ratInv R (s + 1) * hκ)) • (Pi.single a 1 : I → R) +
        (leftWeightCoeff ε₁ ε₃ true s * dl R a' b * dl R a b' *
          (ε₁ * hy + ((s + 1 : ℕ) : R) * ratInv R (s + 1) * hκ)) • x
  · have hy : ((s + 1 : ℕ) : R) * ratInv R (s + 1) = 1 := mul_ratInv R (Nat.succ_pos s)
    simp only [h3]
    simp only [h2]
    simp only [h1, dl_ne hab, dl_ne hab.symm, dl_self]
    linear_combination (norm := module) (2 * leftWeightCoeff ε₁ ε₃ true s *
      (ε₁ * hy + ((s + 1 : ℕ) : R) * ratInv R (s + 1) * hκ)) • x

include hε in
/-- The matrices of the second kind solve the equations for the zero modes. -/
private theorem isZeroModeFamily_false :
    IsZeroModeFamily (I := I) ε₁ (ε₃ : R) (ε₂ : R) fun s a b => (leftWeight ε₁ ε₃ false s a b).vecMulLinear := by
  have h0 (x : I → R) (a b : I) : (leftWeight ε₁ ε₃ false 0 a b).vecMulLinear x = -(x a • Pi.single b 1) := by
    rw [leftWeight_zero, Matrix.vecMulLinear_apply, vecMul_kindData_false, kindShift, ite_eq_right Bool.false_ne_true,
      zero_mul, zero_smul, add_zero]
  have h1 (s : ℕ) (x : I → R) (a b : I) : (leftWeight ε₁ ε₃ false (s + 1) a b).vecMulLinear x = 0 := by
    rw [Matrix.vecMulLinear_apply, leftWeight, leftWeightCoeff, ite_eq_right s.succ_ne_zero, zero_smul,
      Matrix.vecMul_zero]
  have h2 (x : I → R) (a b a' b' : I) : (leftWeight ε₁ ε₃ false 0 a' b').vecMulLinear
      ((leftWeight ε₁ ε₃ false 0 a b).vecMulLinear x) = (dl R a' b * x a) • Pi.single b' 1 := by
    rw [h0, h0, Pi.neg_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, dl]
    module
  refine ⟨fun {a b} hab s a' b' x => ?_, fun {a b} hab s x => ?_⟩
  · cases s with
    | zero =>
      simp only [h2, h1]
      simp only [h0, dl_self, one_mul, Finset.sum_const, Finset.card_univ, dl_ne hab, zero_mul, zero_smul]
      rw [← Nat.cast_smul_eq_nsmul R]
      push_cast
      linear_combination (norm := module) (-(dl R a' b * x a) * hε) • (Pi.single b' 1 : I → R)
    | succ s => simp [h1]
  · cases s with
    | zero =>
      simp only [h2]
      simp only [h0, dl_self, one_mul, Finset.sum_const, Finset.card_univ, dl_ne hab, dl_ne hab.symm, zero_mul,
        zero_smul]
      rw [← Nat.cast_smul_eq_nsmul R, ← Nat.cast_smul_eq_nsmul R]
      push_cast
      linear_combination (norm := module) (-(x a) * hε) • (Pi.single a 1 : I → R) -
        (x b * hε) • (Pi.single b 1 : I → R)
    | succ s => simp [h1]

include hε in
/-- **The matrices `leftWeight` solve the equations for the zero modes**, for the mass of the kind. They act on rows of
numbers from the right. -/
theorem isZeroModeFamily_leftWeight (k : Bool) : IsZeroModeFamily (I := I) ε₁ (ε₃ : R) (kindMass ε₂ ε₃ k : R)
    fun s a b => (leftWeight ε₁ ε₃ k s a b).vecMulLinear := by
  cases k with
  | true => exact isZeroModeFamily_true
  | false => exact isZeroModeFamily_false hε

end Matrices

/-! ### The zero modes on multiplets -/

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I] [Fintype I] [Nontrivial I]
  {ε₁ : R} {ε₂ ε₃ : Rˣ} (hε : (Fintype.card I : R) * ε₁ + ε₂ + ε₃ = 0) {c : R} {M : Type*} [AddCommGroup M] [Module R M]
  [VertexModule R (MatW1Inf I R ε₁ (ε₃ : R) c) M] {k : Bool} {w : I → M}

section Left

include hε

/-- **The zero modes of all generators on the vectors of `φ⁻`**, for both kinds:
`(u_s^{ab})₍ₛ₎ w_f = ∑_g leftWeight(s, a, b)_{fg} w_g`. -/
theorem IsLeftMultiplet.act_gen
    (h : IsLeftMultiplet ε₁ ε₂ (ε₃ : R) c (kindMass ε₂ ε₃ k) (kindData k (kindShift ε₁ ε₃ k)) w) (s : ℕ) (a b f : I) :
    act (R := R) s (gen ε₁ (ε₃ : R) c s a b) (w f) = ∑ g, leftWeight ε₁ ε₃ k s a b f g • w g :=
  h.act_gen_of_isZeroModeFamily hε ε₃.isUnit (leftWeight_zero k) (isZeroModeFamily_leftWeight hε k) s a b f

/-- **`φ⁻` of the first kind.** Let `κ = ε₁/ε₃` and `b_s = (-ε₃)ˢ (1² - κ²)(2² - κ²) ⋯ (s² - κ²)/s!`. Then
`(u_s^{ab})₍ₛ₎ w_f = b_s (δ_{fb} w_a + (κ/(s+1)) δ_{ab} w_f)`. -/
theorem IsLeftMultiplet.act_gen_first
    (h : IsLeftMultiplet ε₁ ε₂ (ε₃ : R) c (kindMass ε₂ ε₃ true) (kindData true (kindShift ε₁ ε₃ true)) w)
    (s : ℕ) (a b f : I) : act (R := R) s (gen ε₁ (ε₃ : R) c s a b) (w f) = leftWeightCoeff ε₁ ε₃ true s •
      (dl R f b • w a + (ε₁ * (ε₃⁻¹ : Rˣ) * ratInv R (s + 1) * dl R a b) • w f) := by
  have h1 := sum_kindData_true (kindShift ε₁ ε₃ true * ratInv R (s + 1)) a b f w
  rw [h.act_gen hε, ← show kindShift ε₁ ε₃ true = ε₁ * (ε₃⁻¹ : Rˣ) from ite_eq_left rfl, ← h1]
  simp only [leftWeight, Matrix.smul_apply, smul_assoc, ← Finset.smul_sum]

omit hε in
/-- **`φ⁻` of the second kind.** The zero modes of weight one: `J^{ab}_0 w_f = -δ_{fa} w_b`. -/
theorem IsLeftMultiplet.charge_second
    (h : IsLeftMultiplet ε₁ ε₂ (ε₃ : R) c (kindMass ε₂ ε₃ false) (kindData false (kindShift ε₁ ε₃ false)) w)
    (a b f : I) : modeJ ε₁ (ε₃ : R) c M a b 0 (w f) = -(dl R f a • w b) := by
  rw [h.charge, show kindShift ε₁ ε₃ false = 0 from ite_eq_right Bool.false_ne_true, sum_kindData_false, zero_mul,
    zero_smul, add_zero]

/-- **`φ⁻` of the second kind.** The zero modes of the generators of weight at least two annihilate the vectors:
`(u_s^{ab})₍ₛ₎ w_f = 0` for `s ≥ 1`. -/
theorem IsLeftMultiplet.act_gen_second
    (h : IsLeftMultiplet ε₁ ε₂ (ε₃ : R) c (kindMass ε₂ ε₃ false) (kindData false (kindShift ε₁ ε₃ false)) w)
    (s : ℕ) (a b f : I) : act (R := R) ((s + 1 : ℕ) : ℤ) (gen ε₁ (ε₃ : R) c (s + 1) a b) (w f) = 0 := by
  rw [h.act_gen hε]
  simp [leftWeight, leftWeightCoeff]

end Left

section Right

/-- **The conjugation preserves the kinds**: a multiplet of `φ⁺` of a kind is a multiplet of `φ⁻` of the same kind in
the conjugate module, on which a vector `a` of the algebra acts as its image under the conjugation. -/
theorem IsRightMultiplet.conj_kindData
    (h : IsRightMultiplet ε₁ ε₂ (ε₃ : R) c (kindMass ε₂ ε₃ k) (kindData k (kindShift ε₁ ε₃ k)) w) :
    letI := VertexModule.comap (M := M) (conjHom (I := I) ε₁ (ε₃ : R) c)
    IsLeftMultiplet ε₁ ε₂ (ε₃ : R) c (kindMass ε₂ ε₃ k) (kindData k (kindShift ε₁ ε₃ k)) w := by
  have h1 := h.conj
  simp only [transpose_kindData] at h1
  exact h1

include hε

/-- The zero modes on the vectors of `φ⁺`, in terms of the matrices for `φ⁻`. -/
private theorem act_gen_right_eq_sum
    (h : IsRightMultiplet ε₁ ε₂ (ε₃ : R) c (kindMass ε₂ ε₃ k) (kindData k (kindShift ε₁ ε₃ k)) w) (s : ℕ) (a b f : I) :
    act (R := R) s (gen ε₁ (ε₃ : R) c s a b) (w f) = (-1 : R) ^ (s + 1) • ∑ p ∈ antidiagonal s,
      ((-ε₃ : R) ^ p.1 * genChoose (ε₁ * c - ((p.2 + 1 : ℕ) : R)) p.1 * (s.descFactorial p.1 : R)) •
        ∑ g, leftWeight ε₁ ε₃ k p.2 a b g f • w g := by
  have h1 := h.conj_kindData
  -- the zero modes on the conjugate module
  have h2 (r : ℕ) : act (R := R) r (conjHom ε₁ (ε₃ : R) c (gen ε₁ (ε₃ : R) c r b a)) (w f) =
      ∑ g, leftWeight ε₁ ε₃ k r a b g f • w g := by
    let := VertexModule.comap (M := M) (conjHom (I := I) ε₁ (ε₃ : R) c)
    refine (h1.act_gen hε r b a f).trans (Finset.sum_congr rfl fun g _ => ?_)
    rw [← transpose_leftWeight k r a b, Matrix.transpose_apply]
  rw [act_gen_eq_sum_conj]
  refine congrArg _ (Finset.sum_congr rfl fun p hp => ?_)
  have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [show (s : ℤ) - p.1 = p.2 by omega, h2, Int.cast_natCast, descPoch_natCast]

/-- **The zero modes of all generators on the vectors of `φ⁺`**, for both kinds:
`(u_s^{ab})₍ₛ₎ w_f = ∑_g rightWeight(s, a, b)_{gf} w_g`. -/
theorem IsRightMultiplet.act_gen
    (h : IsRightMultiplet ε₁ ε₂ (ε₃ : R) c (kindMass ε₂ ε₃ k) (kindData k (kindShift ε₁ ε₃ k)) w) (s : ℕ) (a b f : I) :
    act (R := R) s (gen ε₁ (ε₃ : R) c s a b) (w f) = ∑ g, rightWeight ε₁ ε₃ c k s a b g f • w g := by
  rw [act_gen_right_eq_sum hε h]
  simp only [rightWeight, Matrix.smul_apply, Matrix.sum_apply, smul_assoc, Finset.sum_smul, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  simp only [← Finset.smul_sum]

/-- **`φ⁺` of the first kind.** Let `κ = ε₁/ε₃` and `b_r = (-ε₃)ʳ (1² - κ²)(2² - κ²) ⋯ (r² - κ²)/r!`. Then

`(u_s^{ab})₍ₛ₎ w_f`
`  = (-1)ˢ⁺¹ ∑_{j+r=s} (-ε₃)ʲ C(ε₁c - r - 1, j) s(s-1)⋯(s-j+1) b_r (δ_{af} w_b + (κ/(r+1)) δ_{ab} w_f)`. -/
theorem IsRightMultiplet.act_gen_first
    (h : IsRightMultiplet ε₁ ε₂ (ε₃ : R) c (kindMass ε₂ ε₃ true) (kindData true (kindShift ε₁ ε₃ true)) w)
    (s : ℕ) (a b f : I) : act (R := R) s (gen ε₁ (ε₃ : R) c s a b) (w f) =
      (-1 : R) ^ (s + 1) • ∑ p ∈ antidiagonal s, ((-ε₃ : R) ^ p.1 * genChoose (ε₁ * c - ((p.2 + 1 : ℕ) : R)) p.1 *
        (s.descFactorial p.1 : R) * leftWeightCoeff ε₁ ε₃ true p.2) •
          (dl R a f • w b + (ε₁ * (ε₃⁻¹ : Rˣ) * ratInv R (p.2 + 1) * dl R a b) • w f) := by
  rw [act_gen_right_eq_sum hε h]
  refine congrArg _ (Finset.sum_congr rfl fun p _ => ?_)
  have h1 := sum_kindData_true' (kindShift ε₁ ε₃ true * ratInv R (p.2 + 1)) a b f w
  rw [← show kindShift ε₁ ε₃ true = ε₁ * (ε₃⁻¹ : Rˣ) from ite_eq_left rfl, ← h1,
    mul_smul _ (leftWeightCoeff _ _ _ _)]
  simp only [leftWeight, Matrix.smul_apply, smul_assoc, ← Finset.smul_sum]

/-- **`φ⁺` of the second kind.** With the exponent `λ = ε₁c` of the first kind

`(u_s^{ab})₍ₛ₎ w_f = ε₃ˢ (λ-1)(λ-2)⋯(λ-s) δ_{bf} w_a`. -/
theorem IsRightMultiplet.act_gen_second
    (h : IsRightMultiplet ε₁ ε₂ (ε₃ : R) c (kindMass ε₂ ε₃ false) (kindData false (kindShift ε₁ ε₃ false)) w)
    (s : ℕ) (a b f : I) : act (R := R) s (gen ε₁ (ε₃ : R) c s a b) (w f) =
      ((ε₃ : R) ^ s * descPoch (ε₁ * c - 1) s * dl R b f) • w a := by
  -- only the term with `r = 0` is not zero
  rw [act_gen_right_eq_sum hε h, Finset.sum_eq_single_of_mem (s, 0) (by simp) fun p hp hp0 => ?_]
  · rw [leftWeight_zero, show kindShift ε₁ ε₃ false = 0 from ite_eq_right Bool.false_ne_true,
      sum_kindData_false', zero_mul, zero_smul, add_zero, Nat.descFactorial_self, zero_add, Nat.cast_one,
      ← invFact_mul_descPoch, neg_pow (ε₃ : R), pow_succ]
    have h2 := fact_mul_invFact (𝕜 := R) s
    have h3 : (-1 : R) ^ s * (-1) ^ s = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    linear_combination (norm := module) (((ε₃ : R) ^ s * descPoch (ε₁ * c - 1) s * dl R b f) *
      ((-1 : R) ^ s * (-1) ^ s * h2 + h3)) • w a
  · have h2 : p.2 ≠ 0 := fun h => hp0 (Prod.ext (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp; omega) h)
    simp [leftWeight, leftWeightCoeff, h2]

end Right

/-! ### The conformal weight -/

section Weight

/-- **The operator `P₍₁₎` on a vector that the modes `J^{ab}_n`, `n > 0`, annihilate:**

`P₍₁₎x = ∑ₐ (u₁^{aa})₍₁₎x - (ε₁/2) ∑_{a,b} J^{ba}_0 J^{ab}_0 x - (ε₃(ε₁c - 1)/2) ∑ₐ J^{aa}_0 x`. -/
theorem MatW1Inf.act_preStress_one {ε₃ : R} [VertexModule R (MatW1Inf I R ε₁ ε₃ c) M] {x : M}
    (hx : ∀ (a b : I) (n : ℤ), 0 < n → modeJ ε₁ ε₃ c M a b n x = 0) :
    act (R := R) 1 (preStress (I := I) ε₁ ε₃ c) x = ∑ a : I, act (R := R) 1 (gen ε₁ ε₃ c 1 a a) x -
      (ratHalf R * ε₁) • ∑ a : I, ∑ b, modeJ ε₁ ε₃ c M b a 0 (modeJ ε₁ ε₃ c M a b 0 x) -
        (ratHalf R * (ε₃ * (ε₁ * c - 1))) • ∑ a : I, modeJ ε₁ ε₃ c M a a 0 x := by
  have h1 (a b : I) : act (R := R) 1 (prod (𝕜 := R) (-1) (gen ε₁ ε₃ c 0 a b) (gen ε₁ ε₃ c 0 b a)) x =
      modeJ ε₁ ε₃ c M b a 0 (modeJ ε₁ ε₃ c M a b 0 x) := by
    have h2 := act_prod_neg_of_positive (R := R) (n := 1) 0 (fun i hi => hx a b i hi) fun i hi => hx b a i (by omega)
    rwa [Nat.cast_zero, sub_zero, pow_zero, one_smul, sub_zero, sub_self] at h2
  simp only [preStress, map_add, map_sub, map_smul, map_sum, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.sum_apply, h1, VertexModule.act_T, Int.cast_one, neg_one_smul, sub_self,
    Finset.sum_neg_distrib, smul_neg, ← sub_eq_add_neg]
  rfl

include hε

/-- The operator `P₍₁₎ = ε₂L₀` on the vectors of `φ⁻`: `P₍₁₎ w_f = (ε₂/2)(1 + λ_k) w_f`. -/
theorem IsLeftMultiplet.act_preStress_one
    (h : IsLeftMultiplet ε₁ ε₂ (ε₃ : R) c (kindMass ε₂ ε₃ k) (kindData k (kindShift ε₁ ε₃ k)) w) (f : I) :
    act (R := R) 1 (preStress (I := I) ε₁ (ε₃ : R) c) (w f) =
      (ratHalf R * ε₂ * (1 + kindExponent ε₁ ε₂ ε₃ c k)) • w f := by
  rw [MatW1Inf.act_preStress_one fun a b n hn => h.positive a b n hn f]
  have h2 := two_mul_ratHalf (R := R)
  cases k with
  | true =>
    let κ : R := ε₁ * (ε₃⁻¹ : Rˣ)
    have hκ : (ε₃ : R) * κ = ε₁ := by rw [mul_comm, Units.inv_mul_cancel_right]
    have h1 (a b f : I) : modeJ ε₁ (ε₃ : R) c M a b 0 (w f) = dl R f b • w a + (κ * dl R a b) • w f := by
      have h3 := h.act_gen_first hε 0 a b f
      change act (R := R) 0 (gen ε₁ (ε₃ : R) c 0 a b) (w f) = _
      simpa [leftWeightCoeff, ratInv, κ] using h3
    have h4 (a : I) : act (R := R) 1 (gen ε₁ (ε₃ : R) c 1 a a) (w f) =
        (-(ε₃ * (1 - κ ^ 2))) • (dl R f a • w a + (κ * ratHalf R) • w f) := by
      have h3 := h.act_gen_first hε 1 a a f
      rw [Nat.cast_one, dl_self, mul_one, ← ratHalf_eq_ratInv] at h3
      rw [h3, leftWeightCoeff]
      simp [κ]
    simp only [h4, h1, map_add, map_smul, dl_self, mul_one, smul_add, Finset.sum_add_distrib, ← Finset.smul_sum,
      sum_dl_smul, Finset.sum_const, Finset.card_univ, mul_smul, ← Nat.cast_smul_eq_nsmul R, kindExponent_true]
    linear_combination (norm := module) (ε₃ * (1 - κ ^ 2) * h2 +
      ratHalf R * (Fintype.card I * (κ ^ 2 - ε₁ * c) + 2 * κ) * hκ - ratHalf R * (1 + ε₁ * c) * hε) • w f
  | false =>
    have h4 (a : I) : act (R := R) 1 (gen ε₁ (ε₃ : R) c 1 a a) (w f) = 0 := h.act_gen_second hε 0 a a f
    have h5 : (ε₂ : R) * kindExponent ε₁ ε₂ ε₃ c false = ε₃ * (ε₁ * c) := by
      rw [kindExponent, kindMass, ite_eq_right Bool.false_ne_true, mul_left_comm, Units.mul_inv_cancel_left]
      ring
    simp only [h4, h.charge_second, map_neg, map_smul, dl_self, neg_neg, smul_neg, Finset.sum_neg_distrib,
      ← Finset.smul_sum, sum_dl_smul, one_smul, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul R]
    linear_combination (norm := module) (-(ratHalf R) * hε - ratHalf R * h5) • w f

variable {e : R} (he : eps₂ I ε₁ (ε₃ : R) * e = 1)

/-- **The conformal weight of the vectors of `φ⁻`** of the kind `k` is `(1 + λ_k)/2`, where `λ_k` is the exponent of the
kind. -/
theorem IsLeftMultiplet.act_virasoro
    (h : IsLeftMultiplet ε₁ ε₂ (ε₃ : R) c (kindMass ε₂ ε₃ k) (kindData k (kindShift ε₁ ε₃ k)) w) (f : I) :
    act (R := R) 1 (virasoro c he).omega (w f) = (ratHalf R * (1 + kindExponent ε₁ ε₂ ε₃ c k)) • w f := by
  rw [virasoro_omega, map_smul, LinearMap.smul_apply, h.act_preStress_one hε, smul_smul]
  rw [eps₂] at he
  linear_combination (norm := module) (ratHalf R * (1 + kindExponent ε₁ ε₂ ε₃ c k)) • (e • hε + he) • w f

/-- **The conformal weight of the vectors of `φ⁺`** of the kind `k` is `(1 + λ_k)/2`, where `λ_k` is the exponent of the
kind. -/
theorem IsRightMultiplet.act_virasoro
    (h : IsRightMultiplet ε₁ ε₂ (ε₃ : R) c (kindMass ε₂ ε₃ k) (kindData k (kindShift ε₁ ε₃ k)) w) (f : I) :
    act (R := R) 1 (virasoro c he).omega (w f) = (ratHalf R * (1 + kindExponent ε₁ ε₂ ε₃ c k)) • w f := by
  have h1 := h.conj_kindData
  have h2 : act (R := R) 1 (virasoro (I := I) c he).omega (w f) =
      act (R := R) 1 (conjHom ε₁ (ε₃ : R) c (virasoro (I := I) c he).omega) (w f) := by
    rw [show conjHom ε₁ (ε₃ : R) c (virasoro (I := I) c he).omega = (virasoro c he).omega from conj_virasoro he]
  let := VertexModule.comap (M := M) (conjHom (I := I) ε₁ (ε₃ : R) c)
  exact h2.trans (h1.act_virasoro hε he f)

end Weight

/-! ### The coefficients of the two Miura operators -/

section Miura

omit [Algebra ℚ R] in
/-- The parameter `c' = ε₃c/ε₂` of the algebra in which the two kinds are exchanged. -/
private theorem exchange_level : (ε₂ : R) * ((ε₂⁻¹ : Rˣ) * (ε₃ * c)) = ε₃ * c := Units.mul_inv_cancel_left ε₂ (ε₃ * c)

omit [Algebra ℚ R] [DecidableEq I] [Nontrivial I] in
include hε in
/-- The relation of the parameters after the exchange of the two kinds. -/
private theorem exchange_eps : (Fintype.card I : R) * ε₁ + ε₃ + ε₂ = 0 := by linear_combination hε

variable (s : ℕ) (a b f : I)

/-- The coefficients of the Miura operator of the first kind are multiples of the generators. -/
private theorem act_miuraField_true (n : ℤ) (x : M) : act (R := R) n (miuraField ε₁ ε₂ ε₃ hε c true (s + 1) a b) x =
    ε₁ • act (R := R) n (gen ε₁ (ε₃ : R) c s a b) x := by
  rw [← LinearMap.smul_apply, ← map_smul]
  rfl

/-- The coefficients of the Miura operator of the second kind act as those of the first kind of the algebra in which the
two kinds are exchanged. -/
private theorem act_miuraField_false (n : ℤ) (x : M) : act (R := R) n (miuraField ε₁ ε₂ ε₃ hε c false (s + 1) a b) x =
    letI := exchangeModule (exchange_eps hε) (exchange_level (ε₂ := ε₂) (ε₃ := ε₃) (c := c)) (M := M)
    ε₁ • act (R := R) n (gen (I := I) ε₁ (ε₂ : R) ((ε₂⁻¹ : Rˣ) * (ε₃ * c)) s a b) x := by
  let := exchangeModule (exchange_eps hε) (exchange_level (ε₂ := ε₂) (ε₃ := ε₃) (c := c)) (M := M)
  rw [← LinearMap.smul_apply, ← map_smul]
  rfl

/-- **The Miura operator of the same kind on the vectors of `φ⁻`.** Let the `w_f` be the vectors of a field `φ⁻` of the
kind `k`, let `e` be the mass of this kind and `g = ε₁/e`. The coefficients `t_{s+1}^{ab}` of the Miura operator of the
kind `k` have the zero modes

`(t_{s+1}^{ab})₍ₛ₎ w_f = ε₁ b_s (δ_{fb} w_a + (g/(s+1)) δ_{ab} w_f)`,

where `b_s = (-e)ˢ (1² - g²)(2² - g²) ⋯ (s² - g²)/s!`. -/
theorem IsLeftMultiplet.act_miuraField_same
    (h : IsLeftMultiplet ε₁ ε₂ (ε₃ : R) c (kindMass ε₂ ε₃ k) (kindData k (kindShift ε₁ ε₃ k)) w) :
    act (R := R) s (miuraField ε₁ ε₂ ε₃ hε c k (s + 1) a b) (w f) =
      (ε₁ * leftWeightCoeff ε₁ (kindMass ε₂ ε₃ k) true s) •
        (dl R f b • w a + (ε₁ * ((kindMass ε₂ ε₃ k)⁻¹ : Rˣ) * ratInv R (s + 1) * dl R a b) • w f) := by
  rw [mul_smul]
  cases k with
  | true => exact (act_miuraField_true hε s a b s (w f)).trans (congrArg _ (h.act_gen_first hε s a b f))
  | false =>
    have h1 := (isLeftMultiplet_exchange_iff (exchange_eps hε) exchange_level).mpr h
    rw [act_miuraField_false]
    let := exchangeModule (exchange_eps hε) (exchange_level (ε₂ := ε₂) (ε₃ := ε₃) (c := c)) (M := M)
    exact congrArg _ (h1.act_gen_first (exchange_eps hε) s a b f)

/-- **The Miura operator of the same kind on the vectors of `φ⁺`.** Let the `w_f` be the vectors of a field `φ⁺` of the
kind `k`, let `e` and `λ` be the mass and the exponent of this kind, and let `g` and `b_r` be as in
`IsLeftMultiplet.act_miuraField_same`. The coefficients `t_{s+1}^{ab}` of the Miura operator of the kind `k` have the
zero modes

`(t_{s+1}^{ab})₍ₛ₎ w_f`
`  = (-1)ˢ⁺¹ ε₁ ∑_{j+r=s} (-e)ʲ C(λ - r - 1, j) s(s-1)⋯(s-j+1) b_r (δ_{af} w_b + (g/(r+1)) δ_{ab} w_f)`. -/
theorem IsRightMultiplet.act_miuraField_same
    (h : IsRightMultiplet ε₁ ε₂ (ε₃ : R) c (kindMass ε₂ ε₃ k) (kindData k (kindShift ε₁ ε₃ k)) w) :
    act (R := R) s (miuraField ε₁ ε₂ ε₃ hε c k (s + 1) a b) (w f) = ((-1 : R) ^ (s + 1) * ε₁) •
      ∑ p ∈ antidiagonal s, ((-kindMass ε₂ ε₃ k : R) ^ p.1 *
        genChoose (kindExponent ε₁ ε₂ ε₃ c k - ((p.2 + 1 : ℕ) : R)) p.1 * (s.descFactorial p.1 : R) *
          leftWeightCoeff ε₁ (kindMass ε₂ ε₃ k) true p.2) •
            (dl R a f • w b + (ε₁ * ((kindMass ε₂ ε₃ k)⁻¹ : Rˣ) * ratInv R (p.2 + 1) * dl R a b) • w f) := by
  rw [mul_comm _ ε₁, mul_smul]
  cases k with
  | true =>
    rw [kindExponent_true]
    exact (act_miuraField_true hε s a b s (w f)).trans (congrArg _ (h.act_gen_first hε s a b f))
  | false =>
    have h1 := (isRightMultiplet_exchange_iff (exchange_eps hε) exchange_level).mpr h
    rw [act_miuraField_false]
    let := exchangeModule (exchange_eps hε) (exchange_level (ε₂ := ε₂) (ε₃ := ε₃) (c := c)) (M := M)
    exact congrArg _ (h1.act_gen_first (exchange_eps hε) s a b f)

include hε in
/-- The generators on the vectors of `φ⁻` of the second kind, multiplied by `ε₁`. -/
private theorem smul_act_gen_second
    (h : IsLeftMultiplet ε₁ ε₂ (ε₃ : R) c (kindMass ε₂ ε₃ false) (kindData false (kindShift ε₁ ε₃ false)) w) :
    ε₁ • act (R := R) s (gen ε₁ (ε₃ : R) c s a b) (w f) = if s = 0 then -(ε₁ * dl R f a) • w b else 0 := by
  cases s with
  | zero =>
    have h1 : act (R := R) ((0 : ℕ) : ℤ) (gen ε₁ (ε₃ : R) c 0 a b) (w f) = _ := h.charge_second a b f
    rw [h1, ite_eq_left rfl]
    module
  | succ s => rw [h.act_gen_second hε, smul_zero, ite_eq_right s.succ_ne_zero]

variable {k' : Bool} (hk : k ≠ k')
include hk

/-- **The Miura operator of the other kind on the vectors of `φ⁻`.** Let the `w_f` be the vectors of a field `φ⁻`, and
let `t_s^{ab}` be the coefficients of the Miura operator of the other kind `k`. Then `(t₁^{ab})₍₀₎ w_f = -ε₁ δ_fa w_b`,
and the zero modes of `t₂, t₃, …` annihilate the vectors. -/
theorem IsLeftMultiplet.act_miuraField_ne
    (h : IsLeftMultiplet ε₁ ε₂ (ε₃ : R) c (kindMass ε₂ ε₃ k') (kindData k' (kindShift ε₁ ε₃ k')) w) :
    act (R := R) s (miuraField ε₁ ε₂ ε₃ hε c k (s + 1) a b) (w f) = if s = 0 then -(ε₁ * dl R f a) • w b else 0 := by
  obtain rfl : k' = !k := Bool.eq_not_of_ne hk.symm
  cases k with
  | true => exact (act_miuraField_true hε s a b s (w f)).trans (smul_act_gen_second hε s a b f h)
  | false =>
    have h1 := (isLeftMultiplet_exchange_iff (exchange_eps hε) exchange_level).mpr h
    rw [act_miuraField_false]
    let := exchangeModule (exchange_eps hε) (exchange_level (ε₂ := ε₂) (ε₃ := ε₃) (c := c)) (M := M)
    exact smul_act_gen_second (exchange_eps hε) s a b f h1

/-- **The Miura operator of the other kind on the vectors of `φ⁺`.** Let the `w_f` be the vectors of a field `φ⁺`, and
let `t_s^{ab}` be the coefficients of the Miura operator of the other kind `k`, with the mass `e` and the exponent `λ`.
Then `(t_{s+1}^{ab})₍ₛ₎ w_f = ε₁ eˢ (λ-1)(λ-2)⋯(λ-s) δ_bf w_a`. -/
theorem IsRightMultiplet.act_miuraField_ne
    (h : IsRightMultiplet ε₁ ε₂ (ε₃ : R) c (kindMass ε₂ ε₃ k') (kindData k' (kindShift ε₁ ε₃ k')) w) :
    act (R := R) s (miuraField ε₁ ε₂ ε₃ hε c k (s + 1) a b) (w f) =
      (ε₁ * ((kindMass ε₂ ε₃ k : R) ^ s * descPoch (kindExponent ε₁ ε₂ ε₃ c k - 1) s * dl R b f)) • w a := by
  rw [mul_smul]
  obtain rfl : k' = !k := Bool.eq_not_of_ne hk.symm
  cases k with
  | true =>
    rw [kindExponent_true]
    exact (act_miuraField_true hε s a b s (w f)).trans (congrArg _ (h.act_gen_second hε s a b f))
  | false =>
    have h1 := (isRightMultiplet_exchange_iff (exchange_eps hε) exchange_level).mpr h
    rw [act_miuraField_false]
    let := exchangeModule (exchange_eps hε) (exchange_level (ε₂ := ε₂) (ε₃ := ε₃) (c := c)) (M := M)
    exact congrArg _ (h1.act_gen_second (exchange_eps hε) s a b f)

end Miura

/-! ### Four-point functions -/

section Coefficients

variable {lam : R} (h0 : ∀ m : ℕ, IsUnit (1 + lam - m))
include h0

/-- The coefficients of the two hypergeometric series: `A_{s+1} = (κ/(s+1)) B_{s+1}`. -/
private theorem coeff_directSeries_succ (κ : R) (s : ℕ) :
    (directSeries κ lam).coeff (s + 1) = κ * ratInv R (s + 1) * (exchangeSeries κ lam).coeff (s + 1) := by
  have h1 := coeff_directSeries (g := κ) h0 (s + 1)
  have h2 : ((s + 1 : ℕ) : R) * ratInv R (s + 1) = 1 := mul_ratInv R (Nat.succ_pos s)
  linear_combination ratInv R (s + 1) * h1 - (directSeries κ lam).coeff (s + 1) * h2

/-- The number `b_s` with the normalization of the fields of a pair: `ε₁ b_s/((-ε₃)ˢ⁺¹ [λ]ₛ₊₁) = (-1)ˢ⁺¹ B_{s+1}`, where
`[λ]ₖ = λ(λ-1)⋯(λ-k+1)`. -/
private theorem coeff_exchangeSeries_succ (s : ℕ) :
    Ring.inverse (descPoch lam (s + 1)) * (((-ε₃)⁻¹ : Rˣ) : R) ^ (s + 1) * ε₁ * leftWeightCoeff ε₁ ε₃ true s =
      (-1) ^ (s + 1) * (exchangeSeries (ε₁ * (ε₃⁻¹ : Rˣ)) lam).coeff (s + 1) := by
  have h1 := descPoch_mul_coeff_exchangeSeries (g := ε₁ * (ε₃⁻¹ : Rˣ)) h0 s
  have h2 := Ring.inverse_mul_cancel _ (isUnit_descPoch h0 (s + 1))
  have h3 := fact_mul_invFact (𝕜 := R) s
  have h4 : (((-ε₃)⁻¹ : Rˣ) : R) ^ s * (-ε₃ : R) ^ s = 1 := by
    rw [← mul_pow, ← Units.val_neg, Units.inv_mul, one_pow]
  have h5 : (((-ε₃)⁻¹ : Rˣ) : R) = -((ε₃⁻¹ : Rˣ) : R) := by rw [inv_neg, Units.val_neg]
  have h6 : (-1 : R) ^ s * (-1) ^ s = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  obtain ⟨P, hP⟩ : ∃ P, ∏ j ∈ Finset.range s, (((j : R) + 1) ^ 2 - (ε₁ * (ε₃⁻¹ : Rˣ)) ^ 2) = P := ⟨_, rfl⟩
  rw [hP] at h1
  rw [show leftWeightCoeff ε₁ ε₃ true s = (-ε₃ : R) ^ s * invFact R s * P from congrArg _ hP, pow_succ, pow_succ]
  let D := Ring.inverse (descPoch lam (s + 1))
  let F := invFact R s
  let B := (exchangeSeries (ε₁ * (ε₃⁻¹ : Rˣ)) lam).coeff (s + 1)
  linear_combination (D * (((-ε₃)⁻¹ : Rˣ) : R) * ε₁ * F * P) * h4 + (D * ε₁ * F * P) * h5 + ((-1) ^ s * D * F) * h1 +
    (D * F * (ε₁ * (ε₃⁻¹ : Rˣ)) * P) * h6 - ((-1) ^ s * B * s.factorial * F) * h2 - ((-1) ^ s * B) * h3

/-- The numbers in the zero modes for `φ⁺`, with the normalization of the fields of a pair: for `j + r = s`

`ε₁/((-ε₃)ˢ⁺¹ [λ]ₛ₊₁) (-1)ˢ⁺¹ (-ε₃)ʲ C(λ - r - 1, j) s(s-1)⋯(s-j+1) b_r = (-1)ʲ C(s, r) B_{r+1}`. -/
private theorem coeff_exchangeSeries_shift (j r : ℕ) :
    Ring.inverse (descPoch lam (j + r + 1)) * (((-ε₃)⁻¹ : Rˣ) : R) ^ (j + r + 1) * ε₁ * ((-1) ^ (j + r + 1) *
      ((-ε₃ : R) ^ j * genChoose (lam - ((r + 1 : ℕ) : R)) j * ((j + r).descFactorial j : R) *
        leftWeightCoeff ε₁ ε₃ true r)) =
      (-1) ^ j * (j + r).choose r * (exchangeSeries (ε₁ * (ε₃⁻¹ : Rˣ)) lam).coeff (r + 1) := by
  have h1 := coeff_exchangeSeries_succ (ε₁ := ε₁) (ε₃ := ε₃) h0 r
  have h2 := Ring.inverse_mul_cancel _ (isUnit_descPoch h0 (r + 1))
  have h3 := Ring.inverse_mul_cancel _ (isUnit_descPoch h0 (j + r + 1))
  have h4 : (((-ε₃)⁻¹ : Rˣ) : R) ^ j * (-ε₃ : R) ^ j = 1 := by
    rw [← mul_pow, ← Units.val_neg, Units.inv_mul, one_pow]
  have h5 : descPoch lam (j + r + 1) = descPoch lam (r + 1) * descPoch (lam - ((r + 1 : ℕ) : R)) j := by
    rw [show j + r + 1 = r + 1 + j by omega, descPoch_add_nat]
  have h6 : (-1 : R) ^ r * (-1) ^ r = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have h7 := fact_mul_invFact (𝕜 := R) j
  have h8 : Ring.inverse (descPoch lam (j + r + 1)) * descPoch (lam - ((r + 1 : ℕ) : R)) j =
      Ring.inverse (descPoch lam (r + 1)) := by
    rw [h5] at h3 ⊢
    linear_combination Ring.inverse (descPoch lam (r + 1)) * h3 - Ring.inverse (descPoch lam (r + 1) *
      descPoch (lam - ((r + 1 : ℕ) : R)) j) * descPoch (lam - ((r + 1 : ℕ) : R)) j * h2
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.choose_symm_add, ← invFact_mul_descPoch,
    show j + r + 1 = j + (r + 1) by omega, pow_add _ j, pow_add (-1 : R) j, Nat.cast_mul,
    show j + (r + 1) = j + r + 1 by omega]
  obtain ⟨Q, hQ⟩ : ∃ Q, descPoch (lam - ((r + 1 : ℕ) : R)) j = Q := ⟨_, rfl⟩
  rw [hQ] at h8 ⊢
  let D := Ring.inverse (descPoch lam (j + r + 1))
  let u : R := ((-ε₃)⁻¹ : Rˣ)
  let b := leftWeightCoeff ε₁ ε₃ true r
  let C : R := (j + r).choose r
  linear_combination ((-1) ^ j * (-1) ^ (r + 1) * D * u ^ (r + 1) * ε₁ * b * C * Q * j.factorial * invFact R j) * h4 +
    ((-1) ^ j * (-1) ^ (r + 1) * D * u ^ (r + 1) * ε₁ * b * C * Q) * h7 +
    ((-1) ^ j * (-1) ^ (r + 1) * u ^ (r + 1) * ε₁ * b * C) * h8 + ((-1) ^ j * (-1) ^ (r + 1) * C) * h1 +
    ((-1) ^ j * C * (exchangeSeries (ε₁ * (ε₃⁻¹ : Rˣ)) lam).coeff (r + 1)) * h6

end Coefficients

section FirstKind

/-- The field `W_{s+1}^{ab}` of a pair of the first kind, in terms of the generators. -/
private def firstField (ε₁ : R) (ε₃ : Rˣ) (c : R) (s : ℕ) (a b : I) : MatW1Inf I R ε₁ (ε₃ : R) c :=
  (Ring.inverse (descPoch (ε₁ * c) (s + 1)) * (((-ε₃)⁻¹ : Rˣ) : R) ^ (s + 1)) • ε₁ • gen ε₁ (ε₃ : R) c s a b

omit [Algebra ℚ R] in
/-- If `ε₁c` is a unit, then `(ε₁c)⁻¹ (-ε₃)⁻¹ ε₁ = -(ε₃c)⁻¹`. -/
private theorem inverse_level (h0 : IsUnit (ε₁ * c)) :
    Ring.inverse (ε₁ * c) * (((-ε₃)⁻¹ : Rˣ) : R) * ε₁ = -Ring.inverse (ε₃ * c) := by
  have h1 := Ring.inverse_mul_cancel _ h0
  have h2 := Ring.inverse_mul_cancel _ (ε₃.isUnit.mul (IsUnit.mul_iff.mp h0).2)
  have h3 := ε₃.inv_mul
  rw [inv_neg, Units.val_neg]
  linear_combination (Ring.inverse (ε₁ * c) * (ε₃⁻¹ : Rˣ) * ε₁) * h2 -
    (Ring.inverse (ε₁ * c) * ε₁ * c * Ring.inverse (ε₃ * c)) * h3 - Ring.inverse (ε₃ * c) * h1

variable (h0 : ∀ m : ℕ, IsUnit (1 + ε₁ * c - m)) (s : ℕ) (a b f : I)
include hε h0

/-- A pair of the first kind on the vectors of `φ⁻` of the first kind. -/
private theorem act_firstField_left_first
    (h : IsLeftMultiplet ε₁ ε₂ (ε₃ : R) c (kindMass ε₂ ε₃ true) (kindData true (kindShift ε₁ ε₃ true)) w) :
    act (R := R) s (firstField ε₁ ε₃ c s a b) (w f) = (-1 : R) ^ (s + 1) •
      (((directSeries (ε₁ * (ε₃⁻¹ : Rˣ)) (ε₁ * c)).coeff (s + 1) * dl R a b) • w f +
        ((exchangeSeries (ε₁ * (ε₃⁻¹ : Rˣ)) (ε₁ * c)).coeff (s + 1) * dl R f b) • w a) := by
  rw [firstField, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, h.act_gen_first hε,
    coeff_directSeries_succ h0]
  have h1 := coeff_exchangeSeries_succ (ε₁ := ε₁) (ε₃ := ε₃) h0 s
  linear_combination (norm := module) (dl R f b * h1) • w a +
    (ε₁ * (ε₃⁻¹ : Rˣ) * ratInv R (s + 1) * dl R a b * h1) • w f

/-- A pair of the first kind on the vectors of `φ⁺` of the first kind. -/
private theorem act_firstField_right_first
    (h : IsRightMultiplet ε₁ ε₂ (ε₃ : R) c (kindMass ε₂ ε₃ true) (kindData true (kindShift ε₁ ε₃ true)) w) :
    act (R := R) s (firstField ε₁ ε₃ c s a b) (w f) = ∑ m ∈ Finset.range (s + 1),
      ((-1 : R) ^ (s - m) * s.choose m) •
        (((directSeries (ε₁ * (ε₃⁻¹ : Rˣ)) (ε₁ * c)).coeff (m + 1) * dl R a b) • w f +
          ((exchangeSeries (ε₁ * (ε₃⁻¹ : Rˣ)) (ε₁ * c)).coeff (m + 1) * dl R a f) • w b) := by
  rw [firstField, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, h.act_gen_first hε,
    ← Finset.Nat.sum_antidiagonal_swap, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.smul_sum,
    Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  obtain ⟨j, rfl⟩ : ∃ j, s = j + m := ⟨s - m, by have := Finset.mem_range.mp hm; omega⟩
  have h1 := coeff_exchangeSeries_shift (ε₁ := ε₁) (ε₃ := ε₃) h0 j m
  rw [coeff_directSeries_succ h0, Prod.fst_swap, Prod.snd_swap, Nat.add_sub_cancel]
  linear_combination (norm := module) (dl R a f * h1) • w b +
    (ε₁ * (ε₃⁻¹ : Rˣ) * ratInv R (m + 1) * dl R a b * h1) • w f

/-- A pair of the first kind on the vectors of `φ⁻` of the second kind. -/
private theorem act_firstField_left_second
    (h : IsLeftMultiplet ε₁ ε₂ (ε₃ : R) c (kindMass ε₂ ε₃ false) (kindData false (kindShift ε₁ ε₃ false)) w) :
    act (R := R) s (firstField ε₁ ε₃ c s a b) (w f) =
      if s = 0 then (Ring.inverse (ε₃ * c) * dl R f a) • w b else 0 := by
  rw [firstField, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply]
  cases s with
  | zero =>
    have h1 := inverse_level (ε₁ := ε₁) (ε₃ := ε₃) (c := c) (by simpa using h0 1)
    have h2 : act (R := R) ((0 : ℕ) : ℤ) (gen ε₁ (ε₃ : R) c 0 a b) (w f) = _ := h.charge_second a b f
    rw [h2, ite_eq_left rfl, zero_add, descPoch_one, pow_one]
    linear_combination (norm := module) (-dl R f a * h1) • w b
  | succ s => rw [h.act_gen_second hε, smul_zero, smul_zero, ite_eq_right s.succ_ne_zero]

/-- A pair of the first kind on the vectors of `φ⁺` of the second kind. -/
private theorem act_firstField_right_second
    (h : IsRightMultiplet ε₁ ε₂ (ε₃ : R) c (kindMass ε₂ ε₃ false) (kindData false (kindShift ε₁ ε₃ false)) w) :
    act (R := R) s (firstField ε₁ ε₃ c s a b) (w f) =
      ((-1 : R) ^ (s + 1) * Ring.inverse (ε₃ * c) * dl R b f) • w a := by
  have hu : IsUnit (ε₁ * c) := by simpa using h0 1
  have h1 := inverse_level (ε₁ := ε₁) (ε₃ := ε₃) hu
  have h2 : Ring.inverse (descPoch (ε₁ * c) (s + 1)) * descPoch (ε₁ * c - 1) s = Ring.inverse (ε₁ * c) := by
    have h3 := Ring.inverse_mul_cancel _ (isUnit_descPoch h0 (s + 1))
    have h4 := Ring.inverse_mul_cancel _ hu
    rw [descPoch_succ_left] at h3 ⊢
    linear_combination Ring.inverse (ε₁ * c) * h3 -
      Ring.inverse (ε₁ * c * descPoch (ε₁ * c - 1) s) * descPoch (ε₁ * c - 1) s * h4
  have h3 : (((-ε₃)⁻¹ : Rˣ) : R) ^ s * (ε₃ : R) ^ s = (-1) ^ s := by
    rw [← mul_pow, inv_neg, Units.val_neg, neg_mul, Units.inv_mul]
  rw [firstField, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, h.act_gen_second hε, pow_succ,
    pow_succ]
  let D := Ring.inverse (descPoch (ε₁ * c) (s + 1))
  let u : R := ((-ε₃)⁻¹ : Rˣ)
  linear_combination (norm := module) (dl R b f * (D * descPoch (ε₁ * c - 1) s * u * ε₁ * h3 +
    (-1) ^ s * u * ε₁ * h2 + (-1) ^ s * h1)) • w a

end FirstKind

section Pairs

/-- The fields of a pair of the first kind are multiples of the generators. -/
private theorem pairField_true (s : ℕ) (a b : I) :
    pairField ε₁ ε₂ ε₃ hε c true (s + 1) a b = firstField ε₁ ε₃ c s a b := by
  rw [pairField, kindExponent_true]
  rfl

/-- The fields of a pair of the second kind act as the fields of a pair of the first kind of the algebra in which the
two kinds are exchanged. -/
private theorem act_pairField_false (s : ℕ) (a b : I) (n : ℤ) (x : M) :
    act (R := R) n (pairField ε₁ ε₂ ε₃ hε c false (s + 1) a b) x =
      letI := exchangeModule (exchange_eps hε) (exchange_level (ε₂ := ε₂) (ε₃ := ε₃) (c := c)) (M := M)
      act (R := R) n (firstField (I := I) ε₁ ε₂ ((ε₂⁻¹ : Rˣ) * (ε₃ * c)) s a b) x := by
  rw [firstField, map_smul, pairField, map_smul]
  rfl

variable {k' : Bool} (h0 : ∀ m : ℕ, IsUnit (1 + kindExponent ε₁ ε₂ ε₃ c k - m)) (s : ℕ) (a b f : I)
include h0

/-- **The four-point function with `φ⁻(0)` of the same kind.** Let the `w_f` be the vectors of a field `φ⁻` of the kind
`k`, and let `W_d` be the fields in the operator product of a pair of degenerate fields of the same kind. Let all
numbers `1 + λ_k - m`, `m = 0, 1, 2, …`, be units, and let `A(η) = ₂F₁(g, -g; -λ_k; η)` and
`B(η) = (g/λ_k) η ₂F₁(1+g, 1-g; 1-λ_k; η)`, where `g` is `ε₁` divided by the mass. Then for `d = s + 1 ≥ 1`

`(W_d^{ab})₍d₋₁₎ w_f = (-1)ᵈ (A_d δ_ab w_f + B_d δ_fb w_a)`.

So the four-point function, without the power of `x' - x`, is `A(-t) δ_ab w_f + B(-t) δ_fb w_a`, `t = (x' - x)/x`. -/
theorem IsLeftMultiplet.act_pairField_same
    (h : IsLeftMultiplet ε₁ ε₂ (ε₃ : R) c (kindMass ε₂ ε₃ k) (kindData k (kindShift ε₁ ε₃ k)) w) :
    act (R := R) s (pairField ε₁ ε₂ ε₃ hε c k (s + 1) a b) (w f) = (-1 : R) ^ (s + 1) •
      (((directSeries (ε₁ * ((kindMass ε₂ ε₃ k)⁻¹ : Rˣ)) (kindExponent ε₁ ε₂ ε₃ c k)).coeff (s + 1) * dl R a b) • w f +
        ((exchangeSeries (ε₁ * ((kindMass ε₂ ε₃ k)⁻¹ : Rˣ)) (kindExponent ε₁ ε₂ ε₃ c k)).coeff (s + 1) *
          dl R f b) • w a) := by
  cases k with
  | true =>
    rw [kindExponent_true] at h0 ⊢
    rw [pairField_true]
    exact act_firstField_left_first hε h0 s a b f h
  | false =>
    have h1 := (isLeftMultiplet_exchange_iff (exchange_eps hε) exchange_level).mpr h
    rw [act_pairField_false]
    let := exchangeModule (exchange_eps hε) (exchange_level (ε₂ := ε₂) (ε₃ := ε₃) (c := c)) (M := M)
    exact act_firstField_left_first (c := (ε₂⁻¹ : Rˣ) * (ε₃ * c)) (exchange_eps hε) h0 s a b f h1

/-- **The four-point function with `φ⁺(0)` of the same kind.** Let the `w_f` be the vectors of a field `φ⁺` of the kind
`k`, and let `W_d` be the fields in the operator product of a pair of degenerate fields of the same kind. Let all
numbers `1 + λ_k - m`, `m = 0, 1, 2, …`, be units. With the series `A` and `B` of `IsLeftMultiplet.act_pairField_same`,
for `d = s + 1 ≥ 1`,

`(W_d^{ab})₍d₋₁₎ w_f = ∑_{m ≤ s} (-1)^{s-m} C(s, m) (A_{m+1} δ_ab w_f + B_{m+1} δ_af w_b)`.

These are the coefficients of `tᵈ` in `A(t') δ_ab w_f + B(t') δ_af w_b`, `t' = t/(1 + t)`. So this is the four-point
function, without the power of `x' - x`, for `t = (x' - x)/x` and `t' = (x' - x)/x'`. -/
theorem IsRightMultiplet.act_pairField_same
    (h : IsRightMultiplet ε₁ ε₂ (ε₃ : R) c (kindMass ε₂ ε₃ k) (kindData k (kindShift ε₁ ε₃ k)) w) :
    act (R := R) s (pairField ε₁ ε₂ ε₃ hε c k (s + 1) a b) (w f) = ∑ m ∈ Finset.range (s + 1),
      ((-1 : R) ^ (s - m) * s.choose m) •
        (((directSeries (ε₁ * ((kindMass ε₂ ε₃ k)⁻¹ : Rˣ)) (kindExponent ε₁ ε₂ ε₃ c k)).coeff (m + 1) * dl R a b) •
          w f + ((exchangeSeries (ε₁ * ((kindMass ε₂ ε₃ k)⁻¹ : Rˣ)) (kindExponent ε₁ ε₂ ε₃ c k)).coeff (m + 1) *
            dl R a f) • w b) := by
  cases k with
  | true =>
    rw [kindExponent_true] at h0 ⊢
    rw [pairField_true]
    exact act_firstField_right_first hε h0 s a b f h
  | false =>
    have h1 := (isRightMultiplet_exchange_iff (exchange_eps hε) exchange_level).mpr h
    rw [act_pairField_false]
    let := exchangeModule (exchange_eps hε) (exchange_level (ε₂ := ε₂) (ε₃ := ε₃) (c := c)) (M := M)
    exact act_firstField_right_first (c := (ε₂⁻¹ : Rˣ) * (ε₃ * c)) (exchange_eps hε) h0 s a b f h1

variable (hk : k ≠ k')
include hk

/-- **The four-point function with `φ⁻(0)` of the other kind.** Let the `w_f` be the vectors of a field `φ⁻`, and let
`W_d` be the fields in the operator product of a pair of degenerate fields of the other kind `k`. Let all numbers
`1 + λ_k - m`, `m = 0, 1, 2, …`, be units. Then `(W_1^{ab})₍₀₎ w_f = δ_fa w_b/(ε₃c)`, and the zero modes of
`W_2, W_3, …` vanish on the `w_f`. So the four-point function, without the power of `x' - x`, is
`δ_ab w_f + (t/(ε₃c)) δ_fa w_b`, `t = (x' - x)/x`. -/
theorem IsLeftMultiplet.act_pairField_ne
    (h : IsLeftMultiplet ε₁ ε₂ (ε₃ : R) c (kindMass ε₂ ε₃ k') (kindData k' (kindShift ε₁ ε₃ k')) w) :
    act (R := R) s (pairField ε₁ ε₂ ε₃ hε c k (s + 1) a b) (w f) =
      if s = 0 then (Ring.inverse (ε₃ * c) * dl R f a) • w b else 0 := by
  obtain rfl : k' = !k := Bool.eq_not_of_ne hk.symm
  cases k with
  | true =>
    rw [kindExponent_true] at h0
    rw [pairField_true]
    exact act_firstField_left_second hε h0 s a b f h
  | false =>
    have h1 := (isLeftMultiplet_exchange_iff (exchange_eps hε) exchange_level).mpr h
    rw [act_pairField_false]
    let := exchangeModule (exchange_eps hε) (exchange_level (ε₂ := ε₂) (ε₃ := ε₃) (c := c)) (M := M)
    refine (act_firstField_left_second (c := (ε₂⁻¹ : Rˣ) * (ε₃ * c)) (exchange_eps hε) h0 s a b f h1).trans ?_
    rw [exchange_level]

/-- **The four-point function with `φ⁺(0)` of the other kind.** Let the `w_f` be the vectors of a field `φ⁺`, and let
`W_d` be the fields in the operator product of a pair of degenerate fields of the other kind `k`. Let all numbers
`1 + λ_k - m`, `m = 0, 1, 2, …`, be units. Then `(W_d^{ab})₍d₋₁₎ w_f = (-1)ᵈ δ_bf w_a/(ε₃c)` for `d = s + 1 ≥ 1`. So the
four-point function, without the power of `x' - x`, is `δ_ab w_f - (t'/(ε₃c)) δ_bf w_a`, `t' = (x' - x)/x'`. -/
theorem IsRightMultiplet.act_pairField_ne
    (h : IsRightMultiplet ε₁ ε₂ (ε₃ : R) c (kindMass ε₂ ε₃ k') (kindData k' (kindShift ε₁ ε₃ k')) w) :
    act (R := R) s (pairField ε₁ ε₂ ε₃ hε c k (s + 1) a b) (w f) =
      ((-1 : R) ^ (s + 1) * Ring.inverse (ε₃ * c) * dl R b f) • w a := by
  obtain rfl : k' = !k := Bool.eq_not_of_ne hk.symm
  cases k with
  | true =>
    rw [kindExponent_true] at h0
    rw [pairField_true]
    exact act_firstField_right_second hε h0 s a b f h
  | false =>
    have h1 := (isRightMultiplet_exchange_iff (exchange_eps hε) exchange_level).mpr h
    rw [act_pairField_false]
    let := exchangeModule (exchange_eps hε) (exchange_level (ε₂ := ε₂) (ε₃ := ε₃) (c := c)) (M := M)
    refine (act_firstField_right_second (c := (ε₂⁻¹ : Rˣ) * (ε₃ * c)) (exchange_eps hε) h0 s a b f h1).trans ?_
    rw [exchange_level]

end Pairs

end RectangularW
