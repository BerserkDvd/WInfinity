module

public import W1Infinity.VertexAlgebra.WInfinityOPE

import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The operator products of `W_∞` from its spin content

Let `T` be a conformal vector of central charge `c` and `W` a primary vector of spin three. Suppose
that the fields that can occur in the operator products of low spin are the expected ones
(`SpinContent`):

* `W₍₃₎W` is a multiple of `T`, and `W₍ₙ₎W = 0` for `n = 4` and `n ≥ 6`; for `W⁴ = W₍₁₎W`, the product `W₍₃₎W⁴` is a
  combination of `W` and `∂T`, `W₍₆₎W⁴` is a multiple of the vacuum, and `W₍ₙ₎W⁴ = 0` for `n = 5` and `n ≥ 7`;
* `W₍₀₎W⁴` is a combination of `∂W⁵`, `T∂W`, `∂T W` and `∂³W`, where `W⁵ = W₍₁₎W⁴`. So no new field of spin six
  occurs in the operator product of `W` and `W⁴`.

If `W⁵`, `TW`, `∂²W` are linearly independent, then the Jacobi identities determine all coefficients in
terms of two numbers `μ`, `ρ`: the operator products are those of `W_∞` (`SpinContent.exists_ope`).

The conditions of the first item hold if the algebra has no field of negative spin, only the identity in spin zero,
nothing in spin one, only `T` in spin two and only `W`, `∂T` in spin three (`SpinContent.of_weights`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.VOA VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V]
  [VertexAlgebra R V]

variable (R) in
/-- `τ` is a conformal vector of central charge `c`, and `w` is primary of spin three. -/
structure PrimaryThree (c : R) (τ w : V) : Prop where
  T_zero : ∀ x : V, prod (𝕜 := R) 0 τ x = T (𝕜 := R) x
  TT_one : prod (𝕜 := R) 1 τ τ = (2 : R) • τ
  TT_two : prod (𝕜 := R) 2 τ τ = 0
  TT_three : prod (𝕜 := R) 3 τ τ = (ratInv R 2 * c) • vac (𝕜 := R)
  TT_ge : ∀ n : ℕ, 4 ≤ n → prod (𝕜 := R) (n : ℤ) τ τ = 0
  TW_one : prod (𝕜 := R) 1 τ w = (3 : R) • w
  TW_ge : ∀ n : ℕ, 2 ≤ n → prod (𝕜 := R) (n : ℤ) τ w = 0

variable (R) in
/-- Only the expected fields occur in the operator products of low spin. -/
structure SpinContent (c : R) (τ w : V) : Prop extends PrimaryThree R c τ w where
  WW_three : ∃ a : R, prod (𝕜 := R) 3 w w = a • τ
  WW_four : prod (𝕜 := R) 4 w w = 0
  WW_ge : ∀ n : ℕ, 6 ≤ n → prod (𝕜 := R) (n : ℤ) w w = 0
  WW₄_three : ∃ a b : R, prod (𝕜 := R) 3 w (prod (𝕜 := R) 1 w w) = a • w + b • T (𝕜 := R) τ
  WW₄_five : prod (𝕜 := R) 5 w (prod (𝕜 := R) 1 w w) = 0
  WW₄_six : ∃ a : R, prod (𝕜 := R) 6 w (prod (𝕜 := R) 1 w w) = a • vac (𝕜 := R)
  WW₄_ge : ∀ n : ℕ, 7 ≤ n → prod (𝕜 := R) (n : ℤ) w (prod (𝕜 := R) 1 w w) = 0
  WW₄_zero : ∃ a b d e : R, prod (𝕜 := R) 0 w (prod (𝕜 := R) 1 w w) =
    a • T (𝕜 := R) (prod (𝕜 := R) 1 w (prod (𝕜 := R) 1 w w)) +
      b • prod (𝕜 := R) (-1) τ (T (𝕜 := R) w) + d • prod (𝕜 := R) (-1) (T (𝕜 := R) τ) w +
      e • T (𝕜 := R) (T (𝕜 := R) (T (𝕜 := R) w))

/-- A finite form of skew-symmetry. -/
theorem skew_sum (a b : V) (n : ℤ) (N : ℕ) (h : ∀ s : ℕ, N ≤ s → prod (𝕜 := R) (n + s) b a = 0) :
    prod (𝕜 := R) n a b = ∑ s ∈ Finset.range N, (intSign R (n + 1 + s) * invFact R s) •
      ((T (𝕜 := R))^[s]) (prod (𝕜 := R) (n + s) b a) := by
  rw [skew_formula, finiteSum_eq_sum_range fun s hs => by
    rw [h s hs, SpinFamily.iter_T_zero, smul_zero]]

theorem invFact_two : invFact R 2 = ratInv R 2 := by
  unfold invFact ratInv; norm_num [Nat.factorial]

theorem invFact_three : invFact R 3 = ratInv R 2 * ratInv R 3 := by
  unfold invFact ratInv; rw [← map_mul]; norm_num [Nat.factorial]

theorem invFact_one : invFact R 1 = 1 := by unfold invFact; simp

omit [Algebra ℚ R] in
theorem intSign_eq_one {n : ℤ} (h : Even n) : intSign R n = 1 := by
  rw [Int.even_iff] at h; simp [intSign, h]

omit [Algebra ℚ R] in
theorem intSign_eq_neg_one {n : ℤ} (h : ¬ Even n) : intSign R n = -1 := by
  rw [Int.even_iff] at h; simp [intSign, h]

omit [VertexAlgebra R V] in
theorem eq_of_natCast_smul {n : ℕ} (hn : n ≠ 0) {x y : V} (h : (n : R) • x = (n : R) • y) : x = y := by
  rw [← sub_eq_zero]
  refine eq_zero_of_natCast_smul (R := R) hn ?_
  rw [smul_sub, h, sub_self]

/-- Skew-symmetry for even modes, if the poles are of low order. -/
theorem skew_even (a b : V) {k : ℕ} (hk : Even k)
    (h : ∀ s : ℕ, 4 ≤ s → ((T (𝕜 := R))^[s]) (prod (𝕜 := R) ((k + s : ℕ) : ℤ) b a) = 0) :
    prod (𝕜 := R) (k : ℤ) a b = -prod (𝕜 := R) (k : ℤ) b a +
      T (𝕜 := R) (prod (𝕜 := R) ((k + 1 : ℕ) : ℤ) b a) -
      ratInv R 2 • T (𝕜 := R) (T (𝕜 := R) (prod (𝕜 := R) ((k + 2 : ℕ) : ℤ) b a)) +
      (ratInv R 2 * ratInv R 3) •
        T (𝕜 := R) (T (𝕜 := R) (T (𝕜 := R) (prod (𝕜 := R) ((k + 3 : ℕ) : ℤ) b a))) := by
  obtain ⟨j, hj⟩ := hk
  rw [skew_formula, finiteSum_eq_sum_range (N := 4) fun s hs => by
    have e : (k : ℤ) + s = ((k + s : ℕ) : ℤ) := by push_cast; rfl
    rw [e, h s hs, smul_zero], Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  have s0 : intSign R ((k : ℤ) + 1 + ((0 : ℕ) : ℤ)) = -1 :=
    intSign_eq_neg_one (by rintro ⟨i, hi⟩; push_cast at hi; omega)
  have s1 : intSign R ((k : ℤ) + 1 + ((1 : ℕ) : ℤ)) = 1 :=
    intSign_eq_one ⟨j + 1, by push_cast; omega⟩
  have s2 : intSign R ((k : ℤ) + 1 + ((2 : ℕ) : ℤ)) = -1 :=
    intSign_eq_neg_one (by rintro ⟨i, hi⟩; push_cast at hi; omega)
  have s3 : intSign R ((k : ℤ) + 1 + ((3 : ℕ) : ℤ)) = 1 :=
    intSign_eq_one ⟨j + 2, by push_cast; omega⟩
  have e0 : prod (𝕜 := R) ((k : ℤ) + ((0 : ℕ) : ℤ)) b a = prod (𝕜 := R) (k : ℤ) b a := by
    rw [Nat.cast_zero, add_zero]
  rw [s0, s1, s2, s3, invFact_zero, invFact_one, invFact_two, invFact_three, e0]
  change _ + _ • T (𝕜 := R) (prod (𝕜 := R) ((k + 1 : ℕ) : ℤ) b a) + _ • T (𝕜 := R) (T (𝕜 := R)
    (prod (𝕜 := R) ((k + 2 : ℕ) : ℤ) b a)) + _ • T (𝕜 := R) (T (𝕜 := R) (T (𝕜 := R)
    (prod (𝕜 := R) ((k + 3 : ℕ) : ℤ) b a))) = _
  rw [Function.iterate_zero_apply]
  module

namespace PrimaryThree

variable {c : R} {τ w : V} (h : PrimaryThree R c τ w)
include h

/-- `[T₍ₘ₎, W₍ₖ₎] = (2m - k) W₍ₘ₊ₖ₋₁₎`. -/
theorem mode (m : ℕ) (k : ℤ) (x : V) : prod (𝕜 := R) (m : ℤ) τ (prod (𝕜 := R) k w x) =
    prod (𝕜 := R) k w (prod (𝕜 := R) (m : ℤ) τ x) +
      (2 * (m : R) - k) • prod (𝕜 := R) (m + k - 1) w x := by
  rw [comm_formula_nat]
  congr 1
  have b0 : prod (𝕜 := R) (m + k - ((0 : ℕ) : ℤ)) (prod (𝕜 := R) ((0 : ℕ) : ℤ) τ w) x =
      (-((m : R) + k)) • prod (𝕜 := R) (m + k - 1) w x := by
    have e : prod (𝕜 := R) ((0 : ℕ) : ℤ) τ w = T (𝕜 := R) w := h.T_zero w
    rw [e, Nat.cast_zero, sub_zero, prod_T_left]
    congr 1; push_cast; ring
  have b1 : prod (𝕜 := R) (m + k - ((0 + 1 : ℕ) : ℤ)) (prod (𝕜 := R) ((0 + 1 : ℕ) : ℤ) τ w) x =
      (3 : R) • prod (𝕜 := R) (m + k - 1) w x := by
    have e : prod (𝕜 := R) ((0 + 1 : ℕ) : ℤ) τ w = (3 : R) • w := h.TW_one
    rw [e, map_smul, LinearMap.smul_apply]; rfl
  rcases m with _ | m
  · rw [Finset.sum_range_one, b0, Nat.choose_self, Nat.cast_one, one_smul]
    congr 1; push_cast; ring
  · rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_eq_zero fun r _ => by
      rw [h.TW_ge (r + 1 + 1) (by omega), map_zero, LinearMap.zero_apply, smul_zero], zero_add, b0, b1,
      Nat.choose_zero_right, zero_add, Nat.choose_one_right, Nat.cast_one, one_smul, smul_smul,
      ← add_smul]
    congr 1; push_cast; ring

omit h in
/-- `T₍ₘ₎(∂x) = ∂(T₍ₘ₎x) + m T₍ₘ₋₁₎x`. -/
theorem mode_T (m : ℤ) (x : V) : prod (𝕜 := R) m τ (T (𝕜 := R) x) =
    T (𝕜 := R) (prod (𝕜 := R) m τ x) + (m : R) • prod (𝕜 := R) (m - 1) τ x := prod_T_right _ _ _

theorem two_w : prod (𝕜 := R) 2 τ w = 0 := h.TW_ge 2 le_rfl

theorem three_w : prod (𝕜 := R) 3 τ w = 0 := h.TW_ge 3 (by omega)

theorem one_Tw : prod (𝕜 := R) 1 τ (T (𝕜 := R) w) = (4 : R) • T (𝕜 := R) w := by
  rw [mode_T, h.TW_one, sub_self, h.T_zero, map_smul]; push_cast; module

theorem two_Tw : prod (𝕜 := R) 2 τ (T (𝕜 := R) w) = (6 : R) • w := by
  have e : (2 : ℤ) - 1 = 1 := by norm_num
  rw [mode_T, h.two_w, e, h.TW_one, map_zero]; push_cast; module

theorem three_Tw : prod (𝕜 := R) 3 τ (T (𝕜 := R) w) = 0 := by
  have e : (3 : ℤ) - 1 = 2 := by norm_num
  rw [mode_T, h.three_w, e, h.two_w, map_zero, smul_zero, add_zero]

theorem one_TTw : prod (𝕜 := R) 1 τ (T (𝕜 := R) (T (𝕜 := R) w)) =
    (5 : R) • T (𝕜 := R) (T (𝕜 := R) w) := by
  rw [mode_T, h.one_Tw, sub_self, h.T_zero, map_smul]; push_cast; module

theorem two_TTw : prod (𝕜 := R) 2 τ (T (𝕜 := R) (T (𝕜 := R) w)) = (14 : R) • T (𝕜 := R) w := by
  have e : (2 : ℤ) - 1 = 1 := by norm_num
  rw [mode_T, h.two_Tw, e, h.one_Tw, map_smul]; push_cast; module

theorem three_TTw : prod (𝕜 := R) 3 τ (T (𝕜 := R) (T (𝕜 := R) w)) = (18 : R) • w := by
  have e : (3 : ℤ) - 1 = 2 := by norm_num
  rw [mode_T, h.three_Tw, e, h.two_Tw, map_zero]; push_cast; module

theorem two_TTTw : prod (𝕜 := R) 2 τ (T (𝕜 := R) (T (𝕜 := R) (T (𝕜 := R) w))) =
    (24 : R) • T (𝕜 := R) (T (𝕜 := R) w) := by
  have e : (2 : ℤ) - 1 = 1 := by norm_num
  rw [mode_T, h.two_TTw, e, h.one_TTw, map_smul]; push_cast; module

theorem three_TTTw : prod (𝕜 := R) 3 τ (T (𝕜 := R) (T (𝕜 := R) (T (𝕜 := R) w))) =
    (60 : R) • T (𝕜 := R) w := by
  have e : (3 : ℤ) - 1 = 2 := by norm_num
  rw [mode_T, h.three_TTw, e, h.two_TTw, map_smul]; push_cast; module

theorem two_Tτ : prod (𝕜 := R) 2 τ (T (𝕜 := R) τ) = (4 : R) • τ := by
  have e : (2 : ℤ) - 1 = 1 := by norm_num
  rw [mode_T, h.TT_two, e, h.TT_one, map_zero]; push_cast; module

/-- `T₍₂₎(T₍ₙ₎x)` for `n < 0`. -/
theorem two_mode_τ (n : ℤ) (x : V) : prod (𝕜 := R) 2 τ (prod (𝕜 := R) n τ x) =
    prod (𝕜 := R) n τ (prod (𝕜 := R) 2 τ x) + (2 - (n : R)) • prod (𝕜 := R) (n + 1) τ x := by
  have e := stress_two_mode (R := R) (h.T_zero τ) h.TT_one n x
  rw [e, h.TT_two, map_zero, LinearMap.zero_apply, add_zero]
  congr 2; ring

/-- `T₍₃₎(T₍ₙ₎x)`, `n < 0`. -/
theorem three_mode_τ (n : ℤ) (x : V) : prod (𝕜 := R) 3 τ (prod (𝕜 := R) n τ x) =
    prod (𝕜 := R) n τ (prod (𝕜 := R) 3 τ x) + (3 - (n : R)) • prod (𝕜 := R) (n + 2) τ x +
      (ratInv R 2 * c) • prod (𝕜 := R) n (vac (𝕜 := R)) x := by
  have e := comm_formula_nat (R := R) τ τ x 3 n
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at e
  have k1 : Nat.choose 3 1 = 3 := rfl
  have e1 : (3 : ℤ) + n - 1 = n + 2 := by ring
  have e3 : (3 : ℤ) + n - 3 = n := by ring
  simp only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, Nat.choose_zero_right, Nat.choose_self, k1,
    one_smul, sub_zero, h.T_zero τ, h.TT_one, h.TT_two, h.TT_three, prod_T_left, map_zero,
    LinearMap.zero_apply, smul_zero, add_zero, map_smul, LinearMap.smul_apply, e1, e3] at e
  rw [e]
  push_cast
  module

/-! #### The products `W₍ₙ₎T` -/

theorem w_ge {n : ℕ} (hn : 2 ≤ n) : prod (𝕜 := R) (n : ℤ) w τ = 0 := by
  rw [skew_sum (R := R) w τ n 0 fun s _ => ?_, Finset.sum_range_zero]
  have e : (n : ℤ) + s = ((n + s : ℕ) : ℤ) := by push_cast; rfl
  rw [e, h.TW_ge _ (by omega)]

theorem w_one : prod (𝕜 := R) 1 w τ = (3 : R) • w := by
  rw [skew_sum (R := R) w τ 1 1 fun s hs => ?_, Finset.sum_range_one]
  · rw [Nat.cast_zero, add_zero, add_zero, invFact_zero, mul_one, Function.iterate_zero_apply,
      h.TW_one, intSign_eq_one (by decide), one_smul]
  · have e : (1 : ℤ) + s = ((1 + s : ℕ) : ℤ) := by push_cast; rfl
    rw [e, h.TW_ge _ (by omega)]

theorem w_zero : prod (𝕜 := R) 0 w τ = (2 : R) • T (𝕜 := R) w := by
  rw [skew_sum (R := R) w τ 0 2 fun s hs => ?_, Finset.sum_range_succ, Finset.sum_range_one]
  · have e1 : prod (𝕜 := R) (0 + ((1 : ℕ) : ℤ)) τ w = (3 : R) • w := h.TW_one
    have e0 : prod (𝕜 := R) (0 + ((0 : ℕ) : ℤ)) τ w = T (𝕜 := R) w := h.T_zero w
    rw [e0, e1, invFact_zero, invFact_one, Function.iterate_zero_apply, Function.iterate_one,
      intSign_eq_neg_one (by decide), intSign_eq_one (by decide), map_smul]
    module
  · have e : (0 : ℤ) + s = (s : ℤ) := by ring
    rw [e, h.TW_ge _ hs]

theorem w_zero_Tτ : prod (𝕜 := R) 0 w (T (𝕜 := R) τ) = (2 : R) • T (𝕜 := R) (T (𝕜 := R) w) := by
  rw [prod_T_right, h.w_zero, map_smul, Int.cast_zero, zero_smul, add_zero]

theorem w_one_Tτ : prod (𝕜 := R) 1 w (T (𝕜 := R) τ) = (5 : R) • T (𝕜 := R) w := by
  rw [prod_T_right, h.w_one, sub_self, h.w_zero, map_smul]; push_cast; module

theorem w_three_Tτ : prod (𝕜 := R) 3 w (T (𝕜 := R) τ) = 0 := by
  have e3 : prod (𝕜 := R) 3 w τ = 0 := h.w_ge (n := 3) (by omega)
  have e2 : prod (𝕜 := R) 2 w τ = 0 := h.w_ge (n := 2) (by omega)
  have e : (3 : ℤ) - 1 = 2 := by norm_num
  rw [prod_T_right, e3, e, e2, map_zero, smul_zero, add_zero]

end PrimaryThree

namespace SpinContent

variable {c : R} {τ w : V} (h : SpinContent R c τ w)
include h

/-- **The spin content determines the operator products.** -/
theorem exists_ope
    (hind : ∀ a b d : R, a • prod (𝕜 := R) 1 w (prod (𝕜 := R) 1 w w) + b • prod (𝕜 := R) (-1) τ w +
      d • T (𝕜 := R) (T (𝕜 := R) w) = 0 → a = 0 ∧ b = 0 ∧ d = 0)
    (hind' : ∀ a : R, a • T (𝕜 := R) w = 0 → a = 0) :
    ∃ μ ρ : R, WInfinityOPE R c μ ρ τ w := by
  have h0 := h.toPrimaryThree
  obtain ⟨m, hm⟩ := h.WW_three
  obtain ⟨ν, b', hν⟩ := h.WW₄_three
  obtain ⟨z, hz⟩ := h.WW₄_six
  obtain ⟨a, b, d, e, habde⟩ := h.WW₄_zero
  have r2 := mul_ratInv R (n := 2) (by omega)
  have r3 := mul_ratInv R (n := 3) (by omega)
  have r5 := mul_ratInv R (n := 5) (by omega)
  have r15 := mul_ratInv R (n := 15) (by omega)
  push_cast at r2 r3 r5 r15
  obtain ⟨μ, hμ⟩ : ∃ μ, m = 2 * μ := ⟨ratInv R 2 * m, by linear_combination (-m) * r2⟩
  subst hμ
  set W4 := prod (𝕜 := R) 1 w w with hW4
  set W5 := prod (𝕜 := R) 1 w W4 with hW5
  -- `W₍₅₎W`
  have w5 : prod (𝕜 := R) 5 w w = (ratInv R 3 * (μ * c)) • vac (𝕜 := R) := by
    have e1 := h0.mode 3 3 w
    have e2 : ((3 : ℕ) : ℤ) + 3 - 1 = 5 := by norm_num
    rw [e2, hm, Nat.cast_ofNat, h0.three_w, map_zero, zero_add, map_smul, h0.TT_three, smul_smul] at e1
    refine eq_of_natCast_smul (R := R) (n := 3) (by omega) ?_
    push_cast at e1 ⊢
    rw [smul_smul]
    have e3 : (3 : R) * (ratInv R 3 * (μ * c)) = 2 * μ * (ratInv R 2 * c) := by
      linear_combination (μ * c) * r3 - (μ * c) * r2
    rw [e3, e1]
    congr 1
    ring
  have vT : ∀ k : ℕ, ((T (𝕜 := R))^[k + 1]) (vac (𝕜 := R) : V) = 0 := fun k => by
    rw [Function.iterate_succ_apply, T_vac, SpinFamily.iter_T_zero]
  have vT' : ∀ (k : ℕ) (x : R), ((T (𝕜 := R))^[k + 1]) (x • (vac (𝕜 := R) : V)) = 0 := fun k x => by
    rw [Function.iterate_succ_apply, map_smul, T_vac, smul_zero, SpinFamily.iter_T_zero]
  -- `W₍₂₎W = μ ∂T`
  have w2 : prod (𝕜 := R) 2 w w = μ • T (𝕜 := R) τ := by
    have e1 := skew_even (R := R) w w (k := 2) (by decide) fun s hs => by
      rw [h.WW_ge _ (by omega), SpinFamily.iter_T_zero]
    have f1 : prod (𝕜 := R) ((2 + 1 : ℕ) : ℤ) w w = (2 * μ) • τ := hm
    have f2 : prod (𝕜 := R) ((2 + 2 : ℕ) : ℤ) w w = 0 := h.WW_four
    have f3 : prod (𝕜 := R) ((2 + 3 : ℕ) : ℤ) w w = (ratInv R 3 * (μ * c)) • vac (𝕜 := R) := w5
    rw [f1, f2, f3] at e1
    simp only [map_smul, map_zero, T_vac, smul_zero, sub_zero, add_zero] at e1
    refine eq_of_natCast_smul (R := R) (n := 2) (by omega) ?_
    push_cast at e1 ⊢
    linear_combination (norm := module) e1
  -- `W₍₀₎W = ∂W⁴/2 - (μ/12) ∂³T`
  have w0 : (2 : R) • prod (𝕜 := R) 0 w w = T (𝕜 := R) W4 -
      (ratInv R 2 * ratInv R 3 * μ) • T (𝕜 := R) (T (𝕜 := R) (T (𝕜 := R) τ)) := by
    have e1 := skew_even (R := R) w w (k := 0) (by decide) fun s hs => by
      obtain ⟨s, rfl⟩ : ∃ s', s = s' + 4 := ⟨s - 4, by omega⟩
      rcases s with _ | _ | s
      · have f : prod (𝕜 := R) ((0 + (0 + 4) : ℕ) : ℤ) w w = 0 := h.WW_four
        rw [f, SpinFamily.iter_T_zero]
      · have f : prod (𝕜 := R) ((0 + (0 + 1 + 4) : ℕ) : ℤ) w w =
            (ratInv R 3 * (μ * c)) • vac (𝕜 := R) := w5
        rw [f]; exact vT' 4 _
      · rw [h.WW_ge _ (by omega), SpinFamily.iter_T_zero]
    have f1 : prod (𝕜 := R) ((0 + 1 : ℕ) : ℤ) w w = W4 := rfl
    have f2 : prod (𝕜 := R) ((0 + 2 : ℕ) : ℤ) w w = μ • T (𝕜 := R) τ := w2
    have f3 : prod (𝕜 := R) ((0 + 3 : ℕ) : ℤ) w w = (2 * μ) • τ := hm
    rw [f1, f2, f3] at e1
    simp only [map_smul] at e1
    push_cast at e1
    linear_combination (norm := (match_scalars <;> try ring1)) e1
    linear_combination (ratInv R 2 * μ) * r3
  -- the action of `T` on `W⁴`
  have t1 : prod (𝕜 := R) 1 τ W4 = (4 : R) • W4 := by
    have e1 := h0.mode 1 1 w
    rw [Nat.cast_one, h0.TW_one, map_smul] at e1
    have e2 : (1 : ℤ) + 1 - 1 = 1 := by norm_num
    rw [e2] at e1
    rw [hW4, e1]; push_cast; module
  have t2 : prod (𝕜 := R) 2 τ W4 = (3 * μ) • T (𝕜 := R) τ := by
    have e1 := h0.mode 2 1 w
    have e2 : ((2 : ℕ) : ℤ) + 1 - 1 = 2 := by norm_num
    rw [e2, Nat.cast_ofNat, h0.two_w, map_zero, zero_add, w2, smul_smul] at e1
    rw [hW4, e1]; congr 1; push_cast; ring
  have t3 : prod (𝕜 := R) 3 τ W4 = (10 * μ) • τ := by
    have e1 := h0.mode 3 1 w
    have e2 : ((3 : ℕ) : ℤ) + 1 - 1 = 3 := by norm_num
    rw [e2, Nat.cast_ofNat, h0.three_w, map_zero, zero_add, hm, smul_smul] at e1
    rw [hW4, e1]; congr 1; push_cast; ring
  -- products of the singular part with `W`
  have p0 : ∀ n : ℤ, (2 : R) • prod (𝕜 := R) n (prod (𝕜 := R) 0 w w) w =
      (-(n : R)) • prod (𝕜 := R) (n - 1) W4 w +
        (ratInv R 2 * ratInv R 3 * μ * (n * (n - 1) * (n - 2))) • prod (𝕜 := R) (n - 3) τ w := by
    intro n
    have e1 := congrArg (fun x => prod (𝕜 := R) n x w) w0
    simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, prod_T_left] at e1
    have e2 : n - 1 - 1 - 1 = n - 3 := by ring
    rw [e2] at e1
    rw [e1]
    push_cast
    module
  -- `W₍₄₎W⁴ = 0`
  have x4 : prod (𝕜 := R) 4 w W4 = 0 := by
    have e1 := comm_formula_nat (R := R) w w w 4 1
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one] at e1
    have k1 : Nat.choose 4 1 = 4 := rfl
    have k2 : Nat.choose 4 2 = 6 := rfl
    have k3 : Nat.choose 4 3 = 4 := rfl
    have q0 : (4 : ℤ) + 1 - 0 = 5 := by norm_num
    have q1 : (4 : ℤ) + 1 - 1 = 4 := by norm_num
    have q2 : (4 : ℤ) + 1 - 2 = 3 := by norm_num
    have q3 : (4 : ℤ) + 1 - 3 = 2 := by norm_num
    have q4 : (3 : ℤ) - 1 = 2 := by norm_num
    simp only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, Nat.choose_zero_right, Nat.choose_self,
      k1, k2, k3, q0, q1, q2, q3, h.WW_four, hm, w2, map_zero, LinearMap.zero_apply, smul_zero,
      add_zero, zero_add, map_smul, LinearMap.smul_apply, prod_T_left, q4, h0.two_w, one_smul,
      ← hW4] at e1
    have e2 := p0 5
    have q5 : (5 : ℤ) - 1 = 4 := by norm_num
    have q6 : (5 : ℤ) - 3 = 2 := by norm_num
    rw [q5, q6, h0.two_w, smul_zero, add_zero] at e2
    have e3 := skew_even (R := R) W4 w (k := 4) (by decide) fun s hs => by
      rw [h.WW₄_ge _ (by omega), SpinFamily.iter_T_zero]
    have f0 : prod (𝕜 := R) ((4 : ℕ) : ℤ) w W4 = prod (𝕜 := R) 4 w W4 := rfl
    have f0' : prod (𝕜 := R) ((4 : ℕ) : ℤ) W4 w = prod (𝕜 := R) 4 W4 w := rfl
    have f1 : prod (𝕜 := R) ((4 + 1 : ℕ) : ℤ) w W4 = 0 := h.WW₄_five
    have f2 : prod (𝕜 := R) ((4 + 2 : ℕ) : ℤ) w W4 = z • vac (𝕜 := R) := hz
    have f3 : prod (𝕜 := R) ((4 + 3 : ℕ) : ℤ) w W4 = 0 := h.WW₄_ge _ (by omega)
    rw [f0, f0', f1, f2, f3] at e3
    simp only [map_smul, map_zero, T_vac, smul_zero, sub_zero, add_zero] at e3
    refine eq_zero_of_natCast_smul (R := R) (n := 5) (by omega) ?_
    push_cast at e1 e2 e3 ⊢
    linear_combination (norm := module) (2 : R) • e1 + e2 + (3 : R) • e3
  -- `W₍₆₎W⁴ = 0`
  have x6 : prod (𝕜 := R) 6 w W4 = 0 := by
    have e1 := h0.mode 3 4 W4
    have e2 : ((3 : ℕ) : ℤ) + 4 - 1 = 6 := by norm_num
    have e3 : prod (𝕜 := R) 4 w τ = 0 := h0.w_ge (n := 4) (by omega)
    rw [e2, Nat.cast_ofNat, x4, map_zero, t3, map_smul, e3, smul_zero, zero_add] at e1
    refine eq_zero_of_natCast_smul (R := R) (n := 2) (by omega) ?_
    push_cast at e1 ⊢
    linear_combination (norm := module) -e1
  -- `W₍₃₎W⁴ = ν W`
  have x3 : prod (𝕜 := R) 3 w W4 = ν • w := by
    have e1 := h0.mode 2 3 W4
    have e2 : ((2 : ℕ) : ℤ) + 3 - 1 = 4 := by norm_num
    rw [e2, Nat.cast_ofNat, x4, smul_zero, add_zero, t2, map_smul, h0.w_three_Tτ, smul_zero, hν,
      map_add, map_smul, map_smul, h0.two_w, h0.two_Tτ, smul_zero, zero_add, smul_smul] at e1
    have e3 : b' • τ = 0 := by
      refine eq_zero_of_natCast_smul (R := R) (n := 4) (by omega) ?_
      push_cast
      rw [smul_smul, mul_comm]; exact e1
    rw [hν, ← map_smul, e3, map_zero, add_zero]
  -- `W₍₂₎W⁴ = (3μ + ν/3) ∂W`
  have x2 : (3 : R) • prod (𝕜 := R) 2 w W4 = (9 * μ + ν) • T (𝕜 := R) w := by
    have e1 := comm_formula_nat (R := R) w w w 2 1
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at e1
    have k1 : Nat.choose 2 1 = 2 := rfl
    have q0 : (2 : ℤ) + 1 - 0 = 3 := by norm_num
    have q1 : (2 : ℤ) + 1 - 1 = 2 := by norm_num
    have q2 : (2 : ℤ) + 1 - 2 = 1 := by norm_num
    simp only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, Nat.choose_zero_right, Nat.choose_self,
      k1, q0, q1, q2, w2, map_smul, LinearMap.smul_apply, prod_T_left, sub_self, h0.T_zero w,
      one_smul, ← hW4, h0.w_one_Tτ] at e1
    have e2 := p0 3
    have q5 : (3 : ℤ) - 1 = 2 := by norm_num
    rw [q5, sub_self, h0.T_zero w] at e2
    have e3 := skew_even (R := R) W4 w (k := 2) (by decide) fun s hs => by
      rcases Nat.lt_or_ge s 5 with h5 | h5
      · obtain rfl : s = 4 := by omega
        have f : prod (𝕜 := R) ((2 + 4 : ℕ) : ℤ) w W4 = 0 := x6
        rw [f, SpinFamily.iter_T_zero]
      · rw [h.WW₄_ge _ (by omega), SpinFamily.iter_T_zero]
    have f0 : prod (𝕜 := R) ((2 : ℕ) : ℤ) w W4 = prod (𝕜 := R) 2 w W4 := rfl
    have f0' : prod (𝕜 := R) ((2 : ℕ) : ℤ) W4 w = prod (𝕜 := R) 2 W4 w := rfl
    have f1 : prod (𝕜 := R) ((2 + 1 : ℕ) : ℤ) w W4 = ν • w := x3
    have f2 : prod (𝕜 := R) ((2 + 2 : ℕ) : ℤ) w W4 = 0 := x4
    have f3 : prod (𝕜 := R) ((2 + 3 : ℕ) : ℤ) w W4 = 0 := h.WW₄_five
    rw [f0, f0', f1, f2, f3] at e3
    simp only [map_smul, map_zero, smul_zero, sub_zero, add_zero] at e3
    push_cast at e1 e2 e3
    linear_combination (norm := (match_scalars <;> try ring1)) (2 : R) • e1 + e2 + e3
    linear_combination (3 * μ * ratInv R 3) * r2 + μ * r3
  -- the action of `T` on `W⁵`
  have u1 : prod (𝕜 := R) 1 τ W5 = (5 : R) • W5 := by
    have e1 := h0.mode 1 1 W4
    have e2 : ((1 : ℕ) : ℤ) + 1 - 1 = 1 := by norm_num
    rw [e2, Nat.cast_one, t1, map_smul] at e1
    rw [hW5, e1]; push_cast; module
  have u2 : prod (𝕜 := R) 2 τ W5 = (24 * μ + ν) • T (𝕜 := R) w := by
    have e1 := h0.mode 2 1 W4
    have e2 : ((2 : ℕ) : ℤ) + 1 - 1 = 2 := by norm_num
    rw [e2, Nat.cast_ofNat, t2, map_smul, h0.w_one_Tτ] at e1
    rw [hW5, e1]
    push_cast
    linear_combination (norm := module) x2
  have u3 : prod (𝕜 := R) 3 τ W5 = (30 * μ + 5 * ν) • w := by
    have e1 := h0.mode 3 1 W4
    have e2 : ((3 : ℕ) : ℤ) + 1 - 1 = 3 := by norm_num
    rw [e2, Nat.cast_ofNat, t3, map_smul, h0.w_one, x3] at e1
    rw [hW5, e1]
    push_cast
    module
  -- apply `T₍₂₎` to `W₍₀₎W⁴`
  have m1 : prod (𝕜 := R) (-1) (T (𝕜 := R) τ) w = prod (𝕜 := R) (-2) τ w := by
    have q : (-1 : ℤ) - 1 = -2 := by norm_num
    rw [prod_T_left, q]; push_cast; module
  rw [m1] at habde
  have E2 : (4 : R) • W5 + (6 * μ) • T (𝕜 := R) (T (𝕜 := R) w) =
      a • ((24 * μ + ν) • T (𝕜 := R) (T (𝕜 := R) w) + (10 : R) • W5) +
        b • ((6 : R) • prod (𝕜 := R) (-1) τ w + (3 : R) • T (𝕜 := R) (T (𝕜 := R) w)) +
        d • ((4 : R) • prod (𝕜 := R) (-1) τ w) + e • ((24 : R) • T (𝕜 := R) (T (𝕜 := R) w)) := by
    have e1 := h0.mode 2 0 W4
    have q0 : ((2 : ℕ) : ℤ) + 0 - 1 = 1 := by norm_num
    have q1 : (2 : ℤ) - 1 = 1 := by norm_num
    have q2 : (-1 : ℤ) + 1 = 0 := by norm_num
    have q3 : (-2 : ℤ) + 1 = -1 := by norm_num
    rw [q0, Nat.cast_ofNat, t2, map_smul, h0.w_zero_Tτ, habde] at e1
    simp only [map_add, map_smul, PrimaryThree.mode_T (R := R) (τ := τ) 2 W5, u2, u1, h0.two_mode_τ,
      h0.two_Tw, h0.two_w, h0.two_TTTw, q1, q2, q3, h0.T_zero, map_zero] at e1
    push_cast at e1
    linear_combination (norm := module) -e1
  obtain ⟨i1, i2, i3⟩ := hind (10 * a - 4) (6 * b + 4 * d)
    (a * (24 * μ + ν) + 3 * b + 24 * e - 6 * μ) (by
      linear_combination (norm := module) -E2)
  -- apply `T₍₃₎` to `W₍₀₎W⁴`
  have E3 : (20 * μ) • T (𝕜 := R) w + (2 * (9 * μ + ν)) • T (𝕜 := R) w =
      a • ((30 * μ + 5 * ν) • T (𝕜 := R) w + (3 * (24 * μ + ν)) • T (𝕜 := R) w) +
        b • ((16 : R) • T (𝕜 := R) w + (ratInv R 2 * c) • T (𝕜 := R) w) +
        d • ((5 : R) • T (𝕜 := R) w) + e • ((60 : R) • T (𝕜 := R) w) := by
    have e1 := h0.mode 3 0 W4
    have q0 : ((3 : ℕ) : ℤ) + 0 - 1 = 2 := by norm_num
    have q1 : (3 : ℤ) - 1 = 2 := by norm_num
    have q2 : (-1 : ℤ) + 2 = 1 := by norm_num
    have q3 : (-2 : ℤ) + 2 = 0 := by norm_num
    have q4 : prod (𝕜 := R) (-2) (vac (𝕜 := R)) w = 0 := vac_prod_ne _ _ (by norm_num)
    rw [q0, Nat.cast_ofNat, t3, map_smul, h0.w_zero, habde] at e1
    simp only [map_add, map_smul, PrimaryThree.mode_T (R := R) (τ := τ) 3 W5, u3, u2, h0.three_mode_τ, h0.three_Tw,
      h0.three_w, h0.one_Tw, h0.three_TTTw, q1, q2, q3, q4, h0.T_zero w, vac_neg_one, map_zero,
      smul_zero, zero_add, add_zero] at e1
    push_cast at e1
    linear_combination (norm := module) -e1 - (2 : R) • x2
  have i4 := hind' (20 * μ + 2 * (9 * μ + ν) - (a * ((30 * μ + 5 * ν) + 3 * (24 * μ + ν)) +
    b * (16 + ratInv R 2 * c) + 5 * d + 60 * e)) (by
      linear_combination (norm := module) E3)
  -- the coefficients
  obtain ⟨ρ, rfl⟩ : ∃ ρ, b = 32 * ratInv R 5 * ρ := by
    refine ⟨5 * ratInv R 32 * b, ?_⟩
    have r32 := mul_ratInv R (n := 32) (by omega)
    push_cast at r32
    linear_combination (-(5 * ratInv R 5) * b) * r32 - b * r5
  have ca : a = 2 * ratInv R 5 := by
    linear_combination (ratInv R 2 * ratInv R 5) * i1 - (a * (5 * ratInv R 5) - 2 * ratInv R 5) * r2 -
      a * r5
  subst ca
  have cd : d = -(48 * ratInv R 5 * ρ) := by
    linear_combination (ratInv R 2 * ratInv R 2) * i2 -
      (2 * ratInv R 2 * d + d + 48 * ratInv R 5 * ρ * (2 * ratInv R 2 + 1)) * r2
  subst cd
  have cν : ν = 31 * μ - 16 * ρ * (c + 2) := by
    refine sub_eq_zero.mp (eq_zero_of_natCast_smul (R := R) (n := 2) (by omega) ?_)
    rw [smul_eq_mul]
    push_cast
    linear_combination (-25 : R) * i3 - 10 * i4 -
      (22 * ν + 168 * μ + 64 * ρ + 64 * ρ * c * ratInv R 2) * r5 - (32 * ρ * c) * r2
  subst cν
  have ce : e = 2 * ratInv R 15 * (2 * ρ * (c - 1) - 5 * μ) := by
    refine sub_eq_zero.mp (eq_zero_of_natCast_smul (R := R) (n := 24) (by omega) ?_)
    rw [smul_eq_mul]
    push_cast
    linear_combination i3 + (16 * μ - 32 * ratInv R 5 * ρ * (c - 1)) * r15 +
      (96 * ratInv R 15 * ρ * (c - 1) - 22 * μ) * r5
  subst ce
  refine ⟨μ, ρ, ?_⟩
  exact
    { T_zero := h.T_zero
      TT_one := h.TT_one
      TT_two := h.TT_two
      TT_three := h.TT_three
      TT_ge := h.TT_ge
      TW_one := h.TW_one
      TW_ge := h.TW_ge
      WW_three := hm
      WW_four := h.WW_four
      WW_five := w5
      WW_ge := h.WW_ge
      WW₄_three := x3
      WW₄_ge := fun n hn => by
        rcases Nat.lt_or_ge n 7 with h7 | h7
        · have hc : n = 4 ∨ n = 5 ∨ n = 6 := by omega
          rcases hc with rfl | rfl | rfl
          · exact x4
          · exact h.WW₄_five
          · exact x6
        · exact h.WW₄_ge n h7
      WW₄_zero := by
        change prod (𝕜 := R) 0 w W4 = _
        rw [habde, m1]
        module }

omit h in
/-- **Spin content from weights.** Let `τ`, `w` be as above, and suppose that the algebra contains no
field of negative weight, only the identity in weight zero, nothing in weight one, only `T` in weight
two, and only `W`, `∂T` in weight three. If no new field of spin six appears in `W₍₀₎W⁴`, the spin
content is that of `W_∞`. -/
theorem of_weights (h0 : PrimaryThree R c τ w)
    (hneg : ∀ (d : ℕ) (x : V), prod (𝕜 := R) 1 τ x = (-((d : R) + 1)) • x → x = 0)
    (hzero : ∀ x : V, prod (𝕜 := R) 1 τ x = 0 → ∃ a : R, x = a • vac (𝕜 := R))
    (hone : ∀ x : V, prod (𝕜 := R) 1 τ x = x → x = 0)
    (htwo : ∀ x : V, prod (𝕜 := R) 1 τ x = (2 : R) • x → ∃ a : R, x = a • τ)
    (hthree : ∀ x : V, prod (𝕜 := R) 1 τ x = (3 : R) • x →
      ∃ a b : R, x = a • w + b • T (𝕜 := R) τ)
    (hsix : ∃ a b d e : R, prod (𝕜 := R) 0 w (prod (𝕜 := R) 1 w w) =
      a • T (𝕜 := R) (prod (𝕜 := R) 1 w (prod (𝕜 := R) 1 w w)) +
        b • prod (𝕜 := R) (-1) τ (T (𝕜 := R) w) + d • prod (𝕜 := R) (-1) (T (𝕜 := R) τ) w +
        e • T (𝕜 := R) (T (𝕜 := R) (T (𝕜 := R) w))) : SpinContent R c τ w := by
  -- the weights of the products
  have wt1 : ∀ n : ℤ, prod (𝕜 := R) 1 τ (prod (𝕜 := R) n w w) =
      (5 - (n : R)) • prod (𝕜 := R) n w w := by
    intro n
    have e1 := h0.mode 1 n w
    have e2 : ((1 : ℕ) : ℤ) + n - 1 = n := by push_cast; ring
    rw [e2, Nat.cast_one, h0.TW_one, map_smul] at e1
    rw [e1]; push_cast; module
  have wt2 : ∀ n : ℤ, prod (𝕜 := R) 1 τ (prod (𝕜 := R) n w (prod (𝕜 := R) 1 w w)) =
      (6 - (n : R)) • prod (𝕜 := R) n w (prod (𝕜 := R) 1 w w) := by
    intro n
    have e1 := h0.mode 1 n (prod (𝕜 := R) 1 w w)
    have e2 : ((1 : ℕ) : ℤ) + n - 1 = n := by push_cast; ring
    rw [e2, Nat.cast_one, wt1, map_smul] at e1
    rw [e1]; push_cast; module
  refine { toPrimaryThree := h0, WW_three := ?_, WW_four := ?_, WW_ge := ?_, WW₄_three := ?_,
           WW₄_five := ?_, WW₄_six := ?_, WW₄_ge := ?_, WW₄_zero := hsix }
  · exact htwo _ (by rw [wt1]; congr 1; push_cast; ring)
  · refine hone _ ?_
    have e : (5 - ((4 : ℤ) : R)) = 1 := by push_cast; ring
    rw [wt1, e, one_smul]
  · intro n hn
    refine hneg (n - 6) _ ?_
    rw [wt1]
    congr 1
    push_cast [Nat.cast_sub hn]; ring
  · exact hthree _ (by rw [wt2]; congr 1; push_cast; ring)
  · refine hone _ ?_
    have e : (6 - ((5 : ℤ) : R)) = 1 := by push_cast; ring
    rw [wt2, e, one_smul]
  · refine hzero _ ?_
    have e : (6 - ((6 : ℤ) : R)) = 0 := by push_cast; ring
    rw [wt2, e, zero_smul]
  · intro n hn
    refine hneg (n - 7) _ ?_
    rw [wt2]
    congr 1
    push_cast [Nat.cast_sub hn]; ring

end SpinContent

end W1Infinity
