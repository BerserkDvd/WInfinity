module

public import W1Infinity.Boxes.Modules.DegenerateModules

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import W1Infinity.Boxes.Counting.Slices

/-!
# The functions of the legs for one index

Let `ε₁`, `ε₂` be linearly independent over `ℚ`, and let `Λ = (∅, l, mᵗ)` for Young diagrams `l` and `m`. A box `b`
belongs to `legs Λ` if `(b₃, b₁)` is a cell `(row, column)` of `l` or `(b₂, b₁)` is a cell of `m`. This file describes
the set `legs Λ` and its function if `l` and `m` are labels of representations of `𝔤𝔩(1|0)` or `𝔤𝔩(0|1)`, that is, if
both have at most one row or both have at most one column. The set is an intersection of two or three sets `avoiding a`
(all boxes except those `≥ a`). The function depends on the level `ψ`. At the level of a box `N` one has `σ₃ψ = -h_N`.

* `hasBoxDivisor_two`, `hasBoxDivisor_three`: the zeros and poles of the function of such an intersection.
* `legs_row`: **one row** `l = (k)` and `m = ∅`, the case of one free boson: the legs are the boxes that are neither
  `≥ (0,0,1)` nor `≥ (k,0,0)`. At the level of the box `(0,0,1)` the function is `(u - kε₁ - ε₃)/(u - kε₁)`.
* `legs_columns`: **two columns** `l = (1^k)`, `m = (1^j)`: the legs are the boxes that are neither `≥ (1,0,0)` nor
  `≥ (0,j,k)`. At the level of the box `(1,0,0)` the function is `(u - h - ε₁)/(u - h)` with `h = jε₂ + kε₃`.
* `legs_rows`, `legs_rows'`: **two rows** `l = (k)`, `m = (j)`: the legs are the boxes that are not `≥ (0,1,1)` and, for
  `j ≤ k`, not `≥ (j,0,1)` and not `≥ (k,0,0)`, and for `k ≤ j` not `≥ (k,1,0)` and not `≥ (j,0,0)`. At the level of the
  box `(0,1,1)` the function is a product of two factors, each with one zero and one pole.
* `hasZerosPoles_legs_two`, `hasZerosPoles_legs_three`: the functions as products of such factors.
* `RationalModules.HasZerosPoles.of_one`, `RationalModules.HasZerosPoles.of_two`: the first coefficients of a function
  with one or two such factors.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools GeneratingFunctions W1Infinity.W1Inf BoxSet
open PowerSeries (C X)

/-! ### Intersections of sets without the boxes above a given box -/

section Divisors

variable {N c d : Box}

/-- The function of the set of the boxes that are neither `≥ N` nor `≥ c`, without the factor `u + σ₃ψ`, has poles at
the weights of `N` and `c` and a zero at the weight of `max(N, c)`. The maximum is taken for every coordinate. -/
theorem hasBoxDivisor_two (N c : Box) : (avoiding N ⊓ avoiding c).HasBoxDivisor {N ⊔ c} {N, c} := by
  refine ⟨rfl, fun b => ?_⟩
  have h := pole_inf_add_pole_sup (avoiding N) (avoiding c) b
  rw [avoiding_sup_avoiding, pole_avoiding, pole_avoiding, pole_avoiding] at h
  rw [Multiset.insert_eq_cons, Multiset.countP_cons, ← Multiset.cons_zero c, Multiset.countP_cons,
    ← Multiset.cons_zero (N ⊔ c), Multiset.countP_cons, Multiset.countP_zero]
  push_cast
  linear_combination h

/-- Suppose that `max(c, d) ≤ max(N, d)`. The function of the set of the boxes that are not `≥ N`, `≥ c`, `≥ d`, without
the factor `u + σ₃ψ`, has poles at the weights of `N`, `c`, `d` and zeros at the weights of `max(N, c)` and
`max(c, d)`. -/
theorem hasBoxDivisor_three (h : c ⊔ d ≤ N ⊔ d) :
    (avoiding N ⊓ avoiding c ⊓ avoiding d).HasBoxDivisor {N ⊔ c, c ⊔ d} {N, c, d} := by
  refine ⟨rfl, fun b => ?_⟩
  have h1 := pole_inf_add_pole_sup (avoiding N) (avoiding c) b
  have h2 := pole_inf_add_pole_sup (avoiding N ⊓ avoiding c) (avoiding d) b
  have h3 : (avoiding N ⊓ avoiding c) ⊔ avoiding d = avoiding (c ⊔ d) := by
    refine BoxSet.ext (Set.ext fun b => ?_)
    change (¬N ≤ b ∧ ¬c ≤ b) ∨ ¬d ≤ b ↔ ¬c ⊔ d ≤ b
    have h4 : N ⊔ d ≤ b → c ⊔ d ≤ b := h.trans
    simp only [sup_le_iff] at h4 ⊢
    tauto
  rw [avoiding_sup_avoiding, pole_avoiding, pole_avoiding, pole_avoiding] at h1
  rw [h3, pole_avoiding, pole_avoiding] at h2
  rw [Multiset.insert_eq_cons, Multiset.countP_cons, Multiset.insert_eq_cons, Multiset.countP_cons,
    ← Multiset.cons_zero d, Multiset.countP_cons, Multiset.insert_eq_cons, Multiset.countP_cons,
    ← Multiset.cons_zero (c ⊔ d), Multiset.countP_cons, Multiset.countP_zero]
  push_cast
  linear_combination h2 + h1

variable {K : Type*} [Field K] [Algebra ℚ K] {ε₁ ε₂ : K} (hε : LinearIndependent ℚ ![ε₁, ε₂])
  {Λ : Fin 3 → YoungDiagram} {ψ : K} (hN : sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ N = 0)

include hε hN

/-- **The function of the legs with one pole.** Let `ε₁`, `ε₂` be linearly independent over `ℚ`. If the legs are the
boxes that are neither `≥ N` nor `≥ c`, then for `σ₃ψ = -h_N` their function is `(u - h_{max(N,c)})/(u - h_c)`. -/
theorem hasZerosPoles_legs_two (hS : legs Λ = avoiding N ⊓ avoiding c) :
    RationalModules.HasZerosPoles (sigma₃ ε₁ ε₂) (legsSeq ε₁ ε₂ ψ Λ)
      [(boxWeight ε₁ ε₂ (N ⊔ c), boxWeight ε₁ ε₂ c)] := by
  have h := hasZerosPoles_divisorSeq (sigma₃_ne_zero_of_independent hε) ψ
    [(boxWeight ε₁ ε₂ (N ⊔ c), boxWeight ε₁ ε₂ c)]
  rw [neg_eq_of_add_eq_zero_right hN] at h
  rwa [legsSeq_eq hε (hS ▸ (hasBoxDivisor_two N c).hasDivisor hε)]

/-- **The function of the legs with two poles.** Let `ε₁`, `ε₂` be linearly independent over `ℚ`. If the legs consist of
the boxes that are not `≥ N`, `≥ c`, `≥ d`, and if `max(c, d) ≤ max(N, d)`, then at the level with `σ₃ψ = -h_N` the
function of the legs is `(u - h_{max(N,c)})/(u - h_c) · (u - h_{max(c,d)})/(u - h_d)`. -/
theorem hasZerosPoles_legs_three (h : c ⊔ d ≤ N ⊔ d) (hS : legs Λ = avoiding N ⊓ avoiding c ⊓ avoiding d) :
    RationalModules.HasZerosPoles (sigma₃ ε₁ ε₂) (legsSeq ε₁ ε₂ ψ Λ)
      [(boxWeight ε₁ ε₂ (N ⊔ c), boxWeight ε₁ ε₂ c), (boxWeight ε₁ ε₂ (c ⊔ d), boxWeight ε₁ ε₂ d)] := by
  have h1 := hasZerosPoles_divisorSeq (sigma₃_ne_zero_of_independent hε) ψ
    [(boxWeight ε₁ ε₂ (N ⊔ c), boxWeight ε₁ ε₂ c), (boxWeight ε₁ ε₂ (c ⊔ d), boxWeight ε₁ ε₂ d)]
  rw [neg_eq_of_add_eq_zero_right hN] at h1
  rwa [legsSeq_eq hε (hS ▸ (hasBoxDivisor_three h).hasDivisor hε)]

end Divisors

/-! ### The first coefficients -/

namespace W1Inf.RationalModules

variable {R : Type*} [CommRing R] {c : R} {p : ℕ → R}

/-- The coefficients of the product of a series with `1 - aX`. -/
private theorem coeff_one_sub_mul (a : R) (F : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff (n + 1) ((1 - C a * X) * F) = PowerSeries.coeff (n + 1) F - a * PowerSeries.coeff n F := by
  rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]

/-- The coefficients of `1 - aX`. -/
private theorem coeff_one_sub (a : R) : PowerSeries.coeff 1 (1 - C a * X) = -a ∧
    ∀ n, PowerSeries.coeff (n + 2) (1 - C a * X) = 0 := by
  refine ⟨?_, fun n => ?_⟩
  · have h := coeff_one_sub_mul a 1 0
    rw [mul_one] at h
    rw [h]
    simp [PowerSeries.coeff_one]
  · have h := coeff_one_sub_mul a 1 (n + 1)
    rw [mul_one] at h
    rw [h]
    simp [PowerSeries.coeff_one]

/-- **A function with one pole**: if `1 + c ∑ p_n u^{-n-1} = (u - a)/(u - x)`, then `c p₀ = x - a`, `c p₁ = x c p₀` and
`c p₂ = x c p₁`. -/
theorem HasZerosPoles.of_one {a x : R} (h : HasZerosPoles c p [(a, x)]) :
    c * p 0 = x - a ∧ c * p 1 = x * (c * p 0) ∧ c * p 2 = x * (c * p 1) := by
  have e0 : PowerSeries.coeff 0 (GeneratingFunctions.psiSeries c p) = 1 :=
    (PowerSeries.coeff_zero_eq_constantCoeff_apply _).trans (GeneratingFunctions.constantCoeff_psiSeries c p)
  have e := GeneratingFunctions.coeff_succ_psiSeries c p
  obtain ⟨f1, f⟩ := coeff_one_sub a
  rw [HasZerosPoles, List.map_singleton, List.map_singleton, List.prod_singleton,
    List.prod_singleton] at h
  have h0 := congrArg (PowerSeries.coeff 1) h
  have h1 := congrArg (PowerSeries.coeff 2) h
  have h2 := congrArg (PowerSeries.coeff 3) h
  rw [f1, coeff_one_sub_mul, e0, e] at h0
  rw [f 0, coeff_one_sub_mul, e, e] at h1
  rw [f 1, coeff_one_sub_mul, e, e] at h2
  exact ⟨by linear_combination h0, by linear_combination h1, by linear_combination h2⟩

/-- **A function with two poles**: if `1 + c ∑ p_n u^{-n-1} = (u - a)(u - b)/((u - x)(u - y))`, then
`c p₁ = c p₀(x + y) - xy + ab`, `c p₂ = c p₁(x + y) - c p₀xy` and `c p₃ = c p₂(x + y) - c p₁xy`. -/
theorem HasZerosPoles.of_two {a b x y : R} (h : HasZerosPoles c p [(a, x), (b, y)]) :
    c * p 1 = c * p 0 * (x + y) - x * y + a * b ∧ c * p 2 = c * p 1 * (x + y) - c * p 0 * (x * y) ∧
      c * p 3 = c * p 2 * (x + y) - c * p 1 * (x * y) := by
  have e0 : PowerSeries.coeff 0 (GeneratingFunctions.psiSeries c p) = 1 :=
    (PowerSeries.coeff_zero_eq_constantCoeff_apply _).trans (GeneratingFunctions.constantCoeff_psiSeries c p)
  have e := GeneratingFunctions.coeff_succ_psiSeries c p
  obtain ⟨f1, f⟩ := coeff_one_sub b
  rw [HasZerosPoles, List.map_cons, List.map_singleton, List.map_cons, List.map_singleton,
    List.prod_cons, List.prod_singleton, List.prod_cons, List.prod_singleton, mul_assoc] at h
  have h1 := congrArg (PowerSeries.coeff 2) h
  have h2 := congrArg (PowerSeries.coeff 3) h
  have h3 := congrArg (PowerSeries.coeff 4) h
  rw [coeff_one_sub_mul, coeff_one_sub_mul, coeff_one_sub_mul, coeff_one_sub_mul, e0, e, e, f1, f 0] at h1
  rw [coeff_one_sub_mul, coeff_one_sub_mul, coeff_one_sub_mul, coeff_one_sub_mul, e, e, e, f 0, f 1] at h2
  rw [coeff_one_sub_mul, coeff_one_sub_mul, coeff_one_sub_mul, coeff_one_sub_mul, e, e, e, f 1, f 2] at h3
  exact ⟨by linear_combination h1, by linear_combination h2, by linear_combination h3⟩

end W1Inf.RationalModules

/-! ### The legs -/

section Legs

variable {l m : YoungDiagram}

/-- The cells of a Young diagram with at most one row. -/
theorem mem_of_one_row (hl : (1, 0) ∉ l) {r s : ℕ} : (r, s) ∈ l ↔ r = 0 ∧ s < l.rowLen 0 := by
  constructor
  · intro h
    have hr : r = 0 := by
      by_contra hr
      exact hl (l.up_left_mem (Nat.one_le_iff_ne_zero.mpr hr) (Nat.zero_le s) h)
    subst hr
    exact ⟨rfl, YoungDiagram.mem_iff_lt_rowLen.mp h⟩
  · rintro ⟨rfl, h⟩
    exact YoungDiagram.mem_iff_lt_rowLen.mpr h

/-- The cells of a Young diagram with at most one column. -/
private theorem mem_of_one_col (hl : (0, 1) ∉ l) {r s : ℕ} : (r, s) ∈ l ↔ s = 0 ∧ r < l.colLen 0 := by
  constructor
  · intro h
    have hs : s = 0 := by
      by_contra hs
      exact hl (l.up_left_mem (Nat.zero_le r) (Nat.one_le_iff_ne_zero.mpr hs) h)
    subst hs
    exact ⟨rfl, YoungDiagram.mem_iff_lt_colLen.mp h⟩
  · rintro ⟨rfl, h⟩
    exact YoungDiagram.mem_iff_lt_colLen.mpr h

/-- The box `(x, y, z)` is smaller than or equal to `b` if and only if `x ≤ b₁`, `y ≤ b₂` and `z ≤ b₃`. -/
theorem vec_le_iff {x y z : ℕ} {b : Box} : (![x, y, z] : Box) ≤ b ↔ x ≤ b 0 ∧ y ≤ b 1 ∧ z ≤ b 2 := by
  rw [Pi.le_def, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
  rfl

/-- **The legs for one row.** Let `l` have at most one row, with `k` cells, and let `m = ∅`. The legs are the boxes that
are neither `≥ (0, 0, 1)` nor `≥ (k, 0, 0)`. -/
theorem legs_row (hl : (1, 0) ∉ l) (hm : m = ⊥) :
    legs ![⊥, l, m.transpose] = avoiding ![0, 0, 1] ⊓ avoiding ![l.rowLen 0, 0, 0] := by
  subst hm
  refine BoxSet.ext (Set.ext fun b => mem_legs_bot_iff.trans ?_)
  change _ ↔ ¬_ ≤ b ∧ ¬_ ≤ b
  rw [vec_le_iff, vec_le_iff, mem_of_one_row hl, or_iff_left (YoungDiagram.notMem_bot (b 1, b 0))]
  omega

/-- **The legs for two columns.** Let `l` have at most one column, with `k` cells, and let `m` have at most one column,
with `j` cells. The legs are the boxes that are neither `≥ (1, 0, 0)` nor `≥ (0, j, k)`. -/
theorem legs_columns (hl : (0, 1) ∉ l) (hm : (0, 1) ∉ m) :
    legs ![⊥, l, m.transpose] = avoiding ![1, 0, 0] ⊓ avoiding ![0, m.colLen 0, l.colLen 0] := by
  refine BoxSet.ext (Set.ext fun b => mem_legs_bot_iff.trans ?_)
  change _ ↔ ¬_ ≤ b ∧ ¬_ ≤ b
  rw [vec_le_iff, vec_le_iff, mem_of_one_col hl, mem_of_one_col hm]
  omega

/-- **The legs for two rows, the first case.** Let `l` have at most one row, with `k` cells, and let `m` have at most
one row, with `j ≤ k` cells. The legs are the boxes that are neither `≥ (0, 1, 1)` nor `≥ (j, 0, 1)` nor
`≥ (k, 0, 0)`. -/
theorem legs_rows (hl : (1, 0) ∉ l) (hm : (1, 0) ∉ m) (h : m.rowLen 0 ≤ l.rowLen 0) :
    legs ![⊥, l, m.transpose] =
      avoiding ![0, 1, 1] ⊓ avoiding ![m.rowLen 0, 0, 1] ⊓ avoiding ![l.rowLen 0, 0, 0] := by
  refine BoxSet.ext (Set.ext fun b => mem_legs_bot_iff.trans ?_)
  change _ ↔ (¬_ ≤ b ∧ ¬_ ≤ b) ∧ ¬_ ≤ b
  rw [vec_le_iff, vec_le_iff, vec_le_iff, mem_of_one_row hl, mem_of_one_row hm]
  omega

/-- **The legs for two rows, the second case.** Let `l` have at most one row, with `k` cells, and let `m` have at most
one row, with `j ≥ k` cells. The legs are the boxes that are neither `≥ (0, 1, 1)` nor `≥ (k, 1, 0)` nor
`≥ (j, 0, 0)`. -/
theorem legs_rows' (hl : (1, 0) ∉ l) (hm : (1, 0) ∉ m) (h : l.rowLen 0 ≤ m.rowLen 0) :
    legs ![⊥, l, m.transpose] =
      avoiding ![0, 1, 1] ⊓ avoiding ![l.rowLen 0, 1, 0] ⊓ avoiding ![m.rowLen 0, 0, 0] := by
  refine BoxSet.ext (Set.ext fun b => mem_legs_bot_iff.trans ?_)
  change _ ↔ (¬_ ≤ b ∧ ¬_ ≤ b) ∧ ¬_ ≤ b
  rw [vec_le_iff, vec_le_iff, vec_le_iff, mem_of_one_row hl, mem_of_one_row hm]
  omega

end Legs

end W1Infinity
