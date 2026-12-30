module

public import W1Infinity.BRST.CompositeFour
public import W1Infinity.BRST.LineCalculus

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# One even index: the reduced fields

For one even index the free fields are a current `h` and a pair `y`, `x` of symplectic bosons. Consider the fields

    T' = ∂y x - y ∂x + y²x²/2,
    W₀ = (∂²y x - 4 ∂y ∂x + y ∂²x)/2 + (3/2) (∂y y x² - y² ∂x x) + y³x³/3.

* `T'` is a Virasoro field of central charge `-2`, and `W₀` is primary of weight three (`redT_redT`, `redT_redW`).
* `W₀` has the products `W₀₍₅₎W₀ = -|0⟩`, `W₀₍₄₎W₀ = 0`, `W₀₍₃₎W₀ = 3T'`, `W₀₍₁₎W₀ = 4 T'T' - (3/4) ∂²T'` (`redW_redW`).
  So the field of weight four is composite. Up to scaling `W₀` this is `W₃` at `c = -2`: Wang, arXiv:q-alg/9708008.
* A relation of weight six: `8 T' ∂W₀ - 12 ∂T' W₀ = ∂³W₀` (`red_relation`; see Wang, arXiv:q-alg/9708016, Lemma 2.1).
* `T'` and `W₀` commute with `J` (`lineJ_red`). The explicit fields `T` and `V` are combinations of `T'`, `W₀` and the
  powers of `J`, where `e = 1/(ε₂ε₃)` is the level of `J` (`lineT_even`, `lineV_even`):

      T = T' + JJ/(2e),        V = (ε₃ - ε₂) W₀ + (2/e) J T' + JJJ/(3e²).

*Proof.* All these statements are identities between composite fields, and they are proved by the calculus for operator
products (`W1Infinity.BRST.LineCalculus`). The formulas `tF`, `wF` for `2T'` and `6W₀` have integer coefficients. The
fields `T'` and `W₀` commute with `b = y x`. With the bilinear fields

    u = ∂y x - y ∂x,        v = ∂²y x - 4 ∂y ∂x + y ∂²x

one has `2T' = u + bb` and `12 W₀ = v + 12 b T' - 2 bbb`. So for every field `c` that commutes with `b` the products
with `n ≥ 0` are `2T'₍ₙ₎c = u₍ₙ₎c` and `12 W₀₍ₙ₎c = v₍ₙ₎c + 12 ∑_j b₍₋₁₋ⱼ₎(T'₍ₙ₊ⱼ₎c)` (`tF_prod`, `wF_prod`). In this
way only products with the bilinear fields `b`, `u`, `v` have to be computed.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Line

open VertexAlgebraTools VertexSuperAlgebra LinearOPE W1Inf IndexCalculus IndexCalculus.Poly

/-! ### Computations -/

section Formulas

local infixr:75 " ⊙ " => Expr.mul (-1)
local prefix:max "∂" => Expr.der
local notation "h" => Expr.gen 1 0 0
local notation "y" => Expr.gen 2 0 0
local notation "x" => Expr.gen 3 0 0
local notation "S" => lineSig Parity.even

/-- The formula for `2T' = 2 ∂y x - 2 y ∂x + y²x²`. -/
def tF : Expr := (2 : Poly) • (∂y ⊙ x - y ⊙ ∂x) + y ⊙ y ⊙ x ⊙ x

/-- The formula for `6W₀ = 3 (∂²y x - 4 ∂y ∂x + y ∂²x) + 9 (∂y y x² - y² ∂x x) + 2 y³x³`. -/
def wF : Expr := (3 : Poly) • (∂(∂y) ⊙ x - (4 : Poly) • ∂y ⊙ ∂x + y ⊙ ∂(∂x)) +
  (9 : Poly) • (∂y ⊙ y ⊙ x ⊙ x - y ⊙ y ⊙ ∂x ⊙ x) + (2 : Poly) • y ⊙ y ⊙ y ⊙ x ⊙ x ⊙ x

/-- The formula for `b = y x`. -/
private def bF : Expr := y ⊙ x

/-- The formula for `u = ∂y x - y ∂x`. -/
private def uF : Expr := ∂y ⊙ x - y ⊙ ∂x

/-- The formula for `v = ∂²y x - 4 ∂y ∂x + y ∂²x`. -/
private def vF : Expr := ∂(∂y) ⊙ x - (4 : Poly) • ∂y ⊙ ∂x + y ⊙ ∂(∂x)

private theorem tF_eq : (tF - (uF + bF ⊙ bF)).isZero S [] = true := by decide +kernel

private theorem wF_eq :
    ((2 : Poly) • wF - (vF + (6 : Poly) • bF ⊙ tF - (2 : Poly) • bF ⊙ bF ⊙ bF)).isZero S [] = true := by decide +kernel

private theorem bF_bF : ∀ n < 2, n ∉ [1] → (Expr.mul (n : ℕ) bF bF).isZero S [] = true := by decide +kernel

private theorem bF_one_bF : (Expr.mul 1 bF bF - Poly.const (-1) • .vac).isZero S [] = true := by decide +kernel

private theorem bF_tF : ∀ n < 3, n ∉ [] → (Expr.mul (n : ℕ) bF tF).isZero S [] = true := by decide +kernel

private theorem bF_wF : ∀ n < 4, n ∉ [] → (Expr.mul (n : ℕ) bF wF).isZero S [] = true := by decide +kernel

private theorem jF_tF : ∀ n < 3, n ∉ [] → (Expr.mul (n : ℕ) jF tF).isZero S [] = true := by decide +kernel

private theorem jF_wF : ∀ n < 4, n ∉ [] → (Expr.mul (n : ℕ) jF wF).isZero S [] = true := by decide +kernel

private theorem uF_tF : ∀ n < 4, n ∉ [0, 1, 3] → (Expr.mul (n : ℕ) uF tF).isZero S [] = true := by decide +kernel

private theorem uF_wF : ∀ n < 5, n ∉ [0, 1] → (Expr.mul (n : ℕ) uF wF).isZero S [] = true := by decide +kernel

private theorem vF_wF : ∀ n < 6, n ∉ [0, 1, 2, 3, 5] → (Expr.mul (n : ℕ) vF wF).isZero S [] = true := by decide +kernel

private theorem uF_zero_tF : (Expr.mul 0 uF tF - (2 : Poly) • ∂tF).isZero S [] = true := by decide +kernel

private theorem uF_one_tF : (Expr.mul 1 uF tF - (4 : Poly) • tF).isZero S [] = true := by decide +kernel

private theorem uF_three_tF : (Expr.mul 3 uF tF - Poly.const (-4) • .vac).isZero S [] = true := by decide +kernel

private theorem uF_zero_wF : (Expr.mul 0 uF wF - (2 : Poly) • ∂wF).isZero S [] = true := by decide +kernel

private theorem uF_one_wF : (Expr.mul 1 uF wF - (6 : Poly) • wF).isZero S [] = true := by decide +kernel

private theorem vF_one_wF : (Expr.mul 1 vF wF + (36 : Poly) • bF ⊙ wF -
    ((72 : Poly) • (uF ⊙ tF + bF ⊙ bF ⊙ tF) - (27 : Poly) • ∂(∂tF))).isZero S [] = true := by decide +kernel

private theorem vF_three_wF : (Expr.mul 3 vF wF - (108 : Poly) • tF).isZero S [] = true := by decide +kernel

private theorem vF_five_wF : (Expr.mul 5 vF wF - Poly.const (-72) • .vac).isZero S [] = true := by decide +kernel

private theorem weight_six : ((4 : Poly) • ∂(uF ⊙ wF + bF ⊙ bF ⊙ wF) -
    (10 : Poly) • (Expr.mul (-2) uF wF + (2 : Poly) • Expr.mul (-2) bF (bF ⊙ wF)) - ∂(∂(∂wF))).isZero S [] = true := by
  decide +kernel

/-- The formula for `2ε₂ε₃ T`, and its expression by `2T'` and `J/e`. -/
private theorem lineTF : (h ⊙ h - (2 * p₂) • h ⊙ y ⊙ x + (p₂ * (p₂ + p₃)) • y ⊙ y ⊙ x ⊙ x +
    (p₂ * p₂ + 2 * p₂ * p₃) • (∂y ⊙ x - y ⊙ ∂x) - ((p₂ * p₃) • tF + jF ⊙ jF)).isZero S [] = true := by
  decide +kernel

/-- The formula for `6ε₂ε₃ V`, and its expression by `6W₀`, `2T'` and `J/e`. -/
private theorem lineVF : ((6 * p₂) • h ⊙ h ⊙ y ⊙ x - (2 : Poly) • h ⊙ h ⊙ h -
    (6 * p₂ * (p₂ + p₃)) • h ⊙ y ⊙ y ⊙ x ⊙ x - (6 * p₂ * (p₂ + 2 * p₃)) • (h ⊙ ∂y ⊙ x - h ⊙ y ⊙ ∂x) +
    (2 * p₂ * (p₂ + p₃) * (p₂ + p₃)) • y ⊙ y ⊙ y ⊙ x ⊙ x ⊙ x +
    (3 * p₂ * (p₂ + p₃) * (2 * p₂ + 3 * p₃)) • (∂y ⊙ y ⊙ x ⊙ x - y ⊙ y ⊙ ∂x ⊙ x) +
    (p₂ * p₂ * p₂ + 3 * p₂ * p₃ * (p₂ + p₃)) • (∂(∂y) ⊙ x - (4 : Poly) • ∂y ⊙ ∂x + y ⊙ ∂(∂x)) -
    ((p₂ * p₃ * (p₃ - p₂)) • wF + (6 * p₂ * p₃) • jF ⊙ tF + (2 : Poly) • jF ⊙ jF ⊙ jF)).isZero S [] = true := by
  decide +kernel

end Formulas

/-! ### Products with a field that commutes with `b` -/

section Commuting

variable {K V : Type*} [CommRing K] [Algebra ℚ K] [AddCommGroup V] [Module K V] [VertexAlgebra K V] {b c : V}
  (h : ∀ k : ℕ, prod (𝕜 := K) (k : ℤ) b c = 0)

include h

/-- If `b` commutes with `c`, then `(b₍₋₁₎a)₍ₙ₎c = ∑_j b₍₋₁₋ⱼ₎(a₍ₙ₊ⱼ₎c)`. -/
private theorem prod_normal_of_comm (a : V) (n : ℤ) : prod (𝕜 := K) n (prod (𝕜 := K) (-1) b a) c =
    finiteSum fun j => prod (𝕜 := K) (-1 - j) b (prod (𝕜 := K) (n + j) a c) :=
  (normal_formula b a c n).trans (finiteSum_congr fun j => by rw [h j, map_zero, add_zero])

/-- If `b` commutes with `c`, then `bb` commutes with `c`. -/
private theorem prod_sq_of_comm (n : ℕ) : prod (𝕜 := K) (n : ℤ) (prod (𝕜 := K) (-1) b b) c = 0 :=
  (prod_normal_of_comm h b n).trans (finiteSum_eq_zero fun j => by rw [← Nat.cast_add, h, map_zero])

end Commuting

/-! ### The reduced fields -/

section Reduced

variable {K V : Type*} [Field K] [Algebra ℚ K] [AddCommGroup V] [Module K V] [VertexAlgebra K V]
  {φ : Unit ⊕ (Unit ⊕ Unit) → V} {ε₂ ε₃ : K} (hφ : HasOPE (linesOPE (fun _ : Unit => Parity.even) (ε₂ * (ε₂ + ε₃))) φ)

/-- The field `T' = ∂y x - y ∂x + y²x²/2`. -/
def redT : V := (1 / 2 : K) • lineVal hφ tF

/-- The field `W₀ = (∂²y x - 4 ∂y ∂x + y ∂²x)/2 + (3/2)(∂y y x² - y² ∂x x) + y³x³/3`. -/
def redW : V := (1 / 6 : K) • lineVal hφ wF

/- the current `h` and the symplectic bosons `y`, `x` -/
local notation "𝔥" => φ (Sum.inl ())
local notation "𝔶" => φ (Sum.inr (Sum.inr ()))
local notation "𝔵" => φ (Sum.inr (Sum.inl ()))

include hφ

/-- `b` is a current of the level `-1`. -/
private theorem bF_isCurrent : IsCurrent (R := K) (lineVal hφ bF) (-1) := isCurrent_of_prod fun n => by
  split_ifs with hn
  · subst hn
    have h := lineVal_eq hφ bF_one_bF
    eval_line [ev_const] at h
    simpa using h
  · rw [zero_smul]
    exact prod_lineVal_eq_zero hφ _ 2 (by decide +kernel) bF_bF (by simpa using hn)

/-- `b` commutes with `T'`. -/
private theorem bF_comm_tF (n : ℕ) : prod (𝕜 := K) (n : ℤ) (lineVal hφ bF) (lineVal hφ tF) = 0 :=
  prod_lineVal_eq_zero hφ _ 3 (by decide +kernel) bF_tF List.not_mem_nil

/-- `b` commutes with `W₀`. -/
private theorem bF_comm_wF (n : ℕ) : prod (𝕜 := K) (n : ℤ) (lineVal hφ bF) (lineVal hφ wF) = 0 :=
  prod_lineVal_eq_zero hφ _ 4 (by decide +kernel) bF_wF List.not_mem_nil

/-- If `c` commutes with `b`, then `2T'₍ₙ₎c = u₍ₙ₎c` for `n ≥ 0`. -/
private theorem tF_prod {c : V} (hc : ∀ k : ℕ, prod (𝕜 := K) (k : ℤ) (lineVal hφ bF) c = 0) (n : ℕ) :
    prod (𝕜 := K) (n : ℤ) (lineVal hφ tF) c = prod (𝕜 := K) (n : ℤ) (lineVal hφ uF) c := by
  have h := lineVal_eq hφ tF_eq
  eval_line [] at h
  rw [h, map_add, LinearMap.add_apply, prod_sq_of_comm hc, add_zero]

/-- If `c` commutes with `b`, then `2T'₍₋₁₎c = u₍₋₁₎c + b₍₋₁₎b₍₋₁₎c` and `2T'₍₋₂₎c = u₍₋₂₎c + 2 b₍₋₂₎b₍₋₁₎c`. -/
private theorem tF_prod_neg {c : V} (hc : ∀ k : ℕ, prod (𝕜 := K) (k : ℤ) (lineVal hφ bF) c = 0) :
    prod (𝕜 := K) (-1) (lineVal hφ tF) c = prod (𝕜 := K) (-1) (lineVal hφ uF) c +
      prod (𝕜 := K) (-1) (lineVal hφ bF) (prod (𝕜 := K) (-1) (lineVal hφ bF) c) ∧
    prod (𝕜 := K) (-2) (lineVal hφ tF) c = prod (𝕜 := K) (-2) (lineVal hφ uF) c +
      (2 : K) • prod (𝕜 := K) (-2) (lineVal hφ bF) (prod (𝕜 := K) (-1) (lineVal hφ bF) c) := by
  have h := lineVal_eq hφ tF_eq
  eval_line [] at h
  rw [h, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, prod_normal_of_comm hc, prod_normal_of_comm hc]
  constructor
  · rw [finiteSum_eq_single 0 fun j hj => ?_]
    · simp
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
      rw [Nat.cast_succ, neg_add_cancel_comm_assoc, hc, map_zero]
  · rw [finiteSum_eq_sum_range (N := 2) fun j hj => ?_, Finset.sum_range_succ, Finset.sum_range_one]
    · have h1 := (bF_isCurrent hφ).comm_int_ne (m := -1) (n := -2) (by decide) c
      norm_num [h1, two_smul]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
      rw [show (-2 + (j + 2 : ℕ) : ℤ) = (j : ℤ) by push_cast; ring, hc, map_zero]

/-- If `c` commutes with `b`, then `12 W₀₍ₙ₎c = v₍ₙ₎c + 12 ∑_j b₍₋₁₋ⱼ₎(T'₍ₙ₊ⱼ₎c)` for `n ≥ 0`. -/
private theorem wF_prod {c : V} (hc : ∀ k : ℕ, prod (𝕜 := K) (k : ℤ) (lineVal hφ bF) c = 0) (n : ℕ) :
    (2 : K) • prod (𝕜 := K) (n : ℤ) (lineVal hφ wF) c = prod (𝕜 := K) (n : ℤ) (lineVal hφ vF) c +
      (6 : K) • finiteSum fun j => prod (𝕜 := K) (-1 - j) (lineVal hφ bF)
        (prod (𝕜 := K) (n + j) (lineVal hφ tF) c) := by
  have h := congrArg (fun a => prod (𝕜 := K) (n : ℤ) a c) (lineVal_eq hφ wF_eq)
  eval_line [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply] at h
  rw [h, prod_normal_of_comm hc, prod_normal_of_comm hc,
    finiteSum_eq_zero (f := fun j => prod (𝕜 := K) (-1 - j) (lineVal hφ bF) (prod (𝕜 := K) (n + j)
      (prod (𝕜 := K) (-1) (lineVal hφ bF) (lineVal hφ bF)) c)) fun j => by
        rw [← Nat.cast_add, prod_sq_of_comm hc, map_zero], smul_zero, sub_zero]

/-- **`T'` is a Virasoro field** of central charge `-2`: `T'₍₀₎T' = ∂T'`, `T'₍₁₎T' = 2T'`, `T'₍₃₎T' = -|0⟩`, and the
other products `T'₍ₙ₎T'`, `n ≥ 0`, vanish. -/
theorem redT_redT : prod (𝕜 := K) 0 (redT hφ) (redT hφ) = T (𝕜 := K) (redT hφ) ∧
    prod (𝕜 := K) 1 (redT hφ) (redT hφ) = (2 : K) • redT hφ ∧
    prod (𝕜 := K) 3 (redT hφ) (redT hφ) = -vac (𝕜 := K) ∧
    ∀ n : ℕ, n ∉ [0, 1, 3] → prod (𝕜 := K) (n : ℤ) (redT hφ) (redT hφ) = 0 := by
  have _ : CharZero K := algebraRat.charZero K
  have key := tF_prod hφ (bF_comm_tF hφ)
  have h0 := lineVal_eq hφ uF_zero_tF
  have h1 := lineVal_eq hφ uF_one_tF
  have h3 := lineVal_eq hφ uF_three_tF
  have h := fun n (hn : n ∉ [0, 1, 3]) => prod_lineVal_eq_zero hφ _ 4 (by decide +kernel) uF_tF hn
  eval_line [ev_const] at h0 h1 h3
  simp only [redT, map_smul, LinearMap.smul_apply]
  refine ⟨?_, ?_, ?_, fun n hn => by rw [key, h n hn, smul_zero, smul_zero]⟩
  · rw [show prod (𝕜 := K) 0 (lineVal hφ tF) (lineVal hφ tF) = _ from key 0, Nat.cast_zero, h0]
    module
  · rw [show prod (𝕜 := K) 1 (lineVal hφ tF) (lineVal hφ tF) = _ from key 1, Nat.cast_one, h1]
    module
  · rw [show prod (𝕜 := K) 3 (lineVal hφ tF) (lineVal hφ tF) = _ from key 3, Nat.cast_ofNat, h3]
    push_cast
    module

/-- The products `2T'₍ₙ₎(6W₀)` for `n ≥ 0`. -/
private theorem tF_wF : prod (𝕜 := K) 0 (lineVal hφ tF) (lineVal hφ wF) = (2 : K) • T (𝕜 := K) (lineVal hφ wF) ∧
    prod (𝕜 := K) 1 (lineVal hφ tF) (lineVal hφ wF) = (6 : K) • lineVal hφ wF ∧
    ∀ n : ℕ, n ∉ [0, 1] → prod (𝕜 := K) (n : ℤ) (lineVal hφ tF) (lineVal hφ wF) = 0 := by
  have key := tF_prod hφ (bF_comm_wF hφ)
  have h0 := lineVal_eq hφ uF_zero_wF
  have h1 := lineVal_eq hφ uF_one_wF
  eval_line [] at h0 h1
  exact ⟨(key 0).trans h0, (key 1).trans h1, fun n hn =>
    (key n).trans (prod_lineVal_eq_zero hφ _ 5 (by decide +kernel) uF_wF hn)⟩

/-- **`W₀` is primary of weight three**: `T'₍₀₎W₀ = ∂W₀`, `T'₍₁₎W₀ = 3W₀`, and the products with `n ≥ 2` vanish. -/
theorem redT_redW : prod (𝕜 := K) 0 (redT hφ) (redW hφ) = T (𝕜 := K) (redW hφ) ∧
    prod (𝕜 := K) 1 (redT hφ) (redW hφ) = (3 : K) • redW hφ ∧
    ∀ n : ℕ, n ∉ [0, 1] → prod (𝕜 := K) (n : ℤ) (redT hφ) (redW hφ) = 0 := by
  have _ : CharZero K := algebraRat.charZero K
  obtain ⟨h0, h1, h⟩ := tF_wF hφ
  simp only [redT, redW, map_smul, LinearMap.smul_apply, h0, h1]
  exact ⟨by module, by module, fun n hn => by rw [h n hn, smul_zero, smul_zero]⟩

/-- **The products of `W₀` with itself**: `W₀₍₁₎W₀ = 4 T'T' - (3/4) ∂²T'`, `W₀₍₃₎W₀ = 3T'`, `W₀₍₅₎W₀ = -|0⟩`, and the
products with `n = 4` and `n ≥ 6` vanish. So the field of weight four is composite. -/
theorem redW_redW : prod (𝕜 := K) 1 (redW hφ) (redW hφ) =
      (4 : K) • prod (𝕜 := K) (-1) (redT hφ) (redT hφ) - (3 / 4 : K) • T (𝕜 := K) (T (𝕜 := K) (redT hφ)) ∧
    prod (𝕜 := K) 3 (redW hφ) (redW hφ) = (3 : K) • redT hφ ∧
    prod (𝕜 := K) 5 (redW hφ) (redW hφ) = -vac (𝕜 := K) ∧
    ∀ n : ℕ, n ∉ [0, 1, 2, 3, 5] → prod (𝕜 := K) (n : ℤ) (redW hφ) (redW hφ) = 0 := by
  have _ : CharZero K := algebraRat.charZero K
  obtain ⟨-, t1, t⟩ := tF_wF hφ
  -- the products with `n ≥ 2` are those of the bilinear field `v`
  have key : ∀ n : ℕ, 2 ≤ n → (2 : K) • prod (𝕜 := K) (n : ℤ) (lineVal hφ wF) (lineVal hφ wF) =
      prod (𝕜 := K) (n : ℤ) (lineVal hφ vF) (lineVal hφ wF) := fun n hn => by
    rw [wF_prod hφ (bF_comm_wF hφ), finiteSum_eq_zero fun j => ?_, smul_zero, add_zero]
    rw [← Nat.cast_add, t _ (by simp; omega), map_zero]
  have key1 : (2 : K) • prod (𝕜 := K) 1 (lineVal hφ wF) (lineVal hφ wF) =
      prod (𝕜 := K) 1 (lineVal hφ vF) (lineVal hφ wF) +
        (36 : K) • prod (𝕜 := K) (-1) (lineVal hφ bF) (lineVal hφ wF) := by
    have h := wF_prod hφ (bF_comm_wF hφ) 1
    rw [finiteSum_eq_single 0 fun j hj => by rw [← Nat.cast_add, t _ (by simp; omega), map_zero]] at h
    simp only [Nat.cast_one, Nat.cast_zero, sub_zero, add_zero, t1, map_smul, smul_smul] at h
    rw [h]
    norm_num
  have h1 := lineVal_eq hφ vF_one_wF
  have h3 := lineVal_eq hφ vF_three_wF
  have h5 := lineVal_eq hφ vF_five_wF
  have h := fun n (hn : n ∉ [0, 1, 2, 3, 5]) => prod_lineVal_eq_zero hφ _ 6 (by decide +kernel) vF_wF hn
  eval_line [ev_const] at h1 h3 h5
  have k3 := (key 3 (by omega)).trans h3
  have k5 := (key 5 (by omega)).trans h5
  rw [Nat.cast_ofNat] at k3 k5
  simp only [redT, redW, map_smul, LinearMap.smul_apply]
  refine ⟨?_, ?_, ?_, fun n hn => ?_⟩
  · rw [← (tF_prod_neg hφ (bF_comm_tF hφ)).1] at h1
    linear_combination (norm := module) (1 / 72 : K) • (key1.trans h1)
  · linear_combination (norm := module) (1 / 72 : K) • k3
  · push_cast at k5
    linear_combination (norm := module) (1 / 72 : K) • k5
  · have h2 := (key n (by simp at hn; omega)).trans (h n hn)
    linear_combination (norm := module) (1 / 72 : K) • h2

/-- **The relation of weight six**: `8 T' ∂W₀ - 12 ∂T' W₀ = ∂³W₀`. -/
theorem red_relation : (8 : K) • prod (𝕜 := K) (-1) (redT hφ) (T (𝕜 := K) (redW hφ)) -
    (12 : K) • prod (𝕜 := K) (-1) (T (𝕜 := K) (redT hφ)) (redW hφ) =
      T (𝕜 := K) (T (𝕜 := K) (T (𝕜 := K) (redW hφ))) := by
  have _ : CharZero K := algebraRat.charZero K
  obtain ⟨h1, h2⟩ := tF_prod_neg hφ (bF_comm_wF hφ)
  have h := lineVal_eq hφ weight_six
  eval_line [] at h
  rw [← h1, ← h2, T_prod, prod_T_left, Int.cast_neg, Int.cast_one, neg_neg, one_smul,
    show (-1 - 1 : ℤ) = -2 from rfl] at h
  simp only [redT, redW, map_smul, LinearMap.smul_apply]
  rw [prod_T_left, Int.cast_neg, Int.cast_one, neg_neg, one_smul, show (-1 - 1 : ℤ) = -2 from rfl]
  linear_combination (norm := module) (1 / 6 : K) • h

/-- `J` commutes with `T'` and `W₀`. -/
theorem lineJ_red (e : K) (n : ℕ) :
    prod (𝕜 := K) (n : ℤ) (lineJ ε₂ e (φ (.inl ())) (φ (.inr (.inr ()))) (φ (.inr (.inl ())))) (redT hφ) = 0 ∧
    prod (𝕜 := K) (n : ℤ) (lineJ ε₂ e (φ (.inl ())) (φ (.inr (.inr ()))) (φ (.inr (.inl ())))) (redW hφ) = 0 := by
  have h1 := prod_lineVal_eq_zero hφ (n := n) _ 3 (by decide +kernel) jF_tF (List.not_mem_nil)
  have h2 := prod_lineVal_eq_zero hφ (n := n) _ 4 (by decide +kernel) jF_wF (List.not_mem_nil)
  simp only [lineJ_eq hφ, redT, redW, map_smul, LinearMap.smul_apply, h1, h2, smul_zero, and_self]

variable {e : K} (he : e * (ε₂ * ε₃) = 1)
include he

/-- **`T = T' + JJ/(2e)`** for one even index, `e = 1/(ε₂ε₃)`. -/
theorem lineT_even : lineT .even (-ε₂ - ε₃) ε₂ e 𝔥 𝔶 𝔵 =
    redT hφ + (ratHalf K * e⁻¹) • prod (𝕜 := K) (-1) (lineJ ε₂ e 𝔥 𝔶 𝔵) (lineJ ε₂ e 𝔥 𝔶 𝔵) := by
  have _ : CharZero K := algebraRat.charZero K
  obtain ⟨h2, h3⟩ := mul_ne_zero_iff.mp (right_ne_zero_of_mul_eq_one he)
  obtain rfl := eq_inv_of_mul_eq_one_left he
  have h := lineVal_eq hφ lineTF
  eval_line [] at h
  have c1 : ratHalf K = 1 / 2 := by simp [ratHalf]
  rw [lineT, lineJ_eq hφ, sgn_even, redT, c1]
  simp only [map_smul, LinearMap.smul_apply]
  linear_combination (norm := skip) (1 / 2 * (ε₂ * ε₃)⁻¹) • h
  match_scalars <;> field_simp <;> ring

/-- **`V = (ε₃ - ε₂) W₀ + (2/e) J T' + JJJ/(3e²)`** for one even index, `e = 1/(ε₂ε₃)`. -/
theorem lineV_even : lineV .even (-ε₂ - ε₃) ε₂ e 𝔥 𝔶 𝔵 = (ε₃ - ε₂) • redW hφ +
      (2 * e⁻¹) • prod (𝕜 := K) (-1) (lineJ ε₂ e 𝔥 𝔶 𝔵) (redT hφ) +
      (ratThird K * e⁻¹ ^ 2) • prod (𝕜 := K) (-1) (lineJ ε₂ e 𝔥 𝔶 𝔵)
        (prod (𝕜 := K) (-1) (lineJ ε₂ e 𝔥 𝔶 𝔵) (lineJ ε₂ e 𝔥 𝔶 𝔵)) := by
  have _ : CharZero K := algebraRat.charZero K
  obtain ⟨h2, h3⟩ := mul_ne_zero_iff.mp (right_ne_zero_of_mul_eq_one he)
  obtain rfl := eq_inv_of_mul_eq_one_left he
  have h := lineVal_eq hφ lineVF
  eval_line [] at h
  have c1 : ratHalf K = 1 / 2 := by simp [ratHalf]
  have c2 : algebraMap ℚ K (1 / 6) = 1 / 6 := by simp
  have c3 : ratThird K = 1 / 3 := by simp [ratThird]
  rw [lineV, lineJ_eq hφ, sgn_even, redT, redW, c1, c2, c3]
  simp only [map_smul, LinearMap.smul_apply]
  linear_combination (norm := skip) (1 / 6 * (ε₂ * ε₃)⁻¹) • h
  match_scalars <;> field_simp <;> ring

end Reduced

end W1Infinity.BRST.Line
