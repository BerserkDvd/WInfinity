module

public import W1Infinity.BRST.Hook.Basic

import Mathlib.Tactic.Ring

/-!
# The supertrace of the adjoint action on the nilpotent subalgebra

Let `𝔪` be the span of the matrix units `E_rs` of positive degree `col s - col r` in `𝔤𝔩(M+n|L)`. The number
`posStr K p q x` is the supertrace of the operator `y ↦ [x, y]₊` on `𝔪`, where `[x, y]₊` is the part of positive degree.
It enters the triple pole of the hatted current `Ê_x` with the conformal vector of the ghosts of `𝔪`.

* `posStr_eq`: the supertrace is zero for the matrix units `E_rs` with `r ≠ s`. For `E_rr` it is `(-1)^{|r|}` times the
  difference of the superdimensions of the spaces of the rows after and before the column of `r` (`sideDim`).
* `sum_after`, `sideDim_eq`: the values of these superdimensions. For the column `q` of the rows of `I` the difference
  is `n - 1 - 2q`. They are integers (`exists_int_sideDim`).

*Proof.* The matrix unit `E_tu` is an eigenvector of `ad E_rr` with the eigenvalue `δ_rt - δ_ru`. So only the matrix
units `E_ru` and `E_tr` in `𝔪` contribute.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open VertexAlgebraTools VertexSuperAlgebra LinearOPE
open GeneralLinear (gl)

variable {K : Type*} [Field K] {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} (p : I → Parity) (q : Fin n)

omit [DecidableEq I] in
/-- A sum over the matrix units of positive degree as a sum over all matrix units. -/
theorem sum_ite_pos {M : Type*} [AddCommMonoid M] (f : Row n I × Row n I → M) :
    ∑ i : Pos I q, f i.1 = ∑ x, if 0 < deg q x then f x else 0 := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (fun x => by simp) f).symm

variable (K) in
/-- The supertrace of `ad x` on the span `𝔪` of the matrix units of positive degree. -/
def posStr (x : Row n I × Row n I) : K :=
  (gl K (rowParity (n := n) p)).s x * ∑ i : Pos I q, (gl K (rowParity (n := n) p)).f x i.1 i.1 * (posLie K p q).s i

variable (K) in
/-- The superdimension of the space of the rows in the columns after the column `i`, minus the superdimension of the
space of the rows in the columns before the column `i`. -/
def sideDim (i : Fin n) : K := ∑ t : Row n I,
  ((if i < col q t then sgn K (rowParity p t) else 0) - if col q t < i then sgn K (rowParity p t) else 0)

/-- The supertrace of `ad E_rs` on `𝔪` is zero for `r ≠ s`, and `(-1)^{|r|}` times the number `sideDim` of the column of
`r` for `r = s`. -/
theorem posStr_eq (r s : Row n I) :
    posStr K p q (r, s) = if r = s then sgn K (rowParity p r) * sideDim K p q (col q r) else 0 := by
  have h1 : ∀ t u : Row n I, (gl K (rowParity (n := n) p)).f (r, s) (t, u) (t, u) =
      (if s = t ∧ r = t then 1 else 0) - (gl K (rowParity (n := n) p)).ε (r, s) (t, u) *
        (if u = r ∧ s = u then 1 else 0) := fun t u => by
    change GeneralLinear.matrixUnitMul K _ _ _ - glSign K _ _ _ * GeneralLinear.matrixUnitMul K _ _ _ = _
    simp only [GeneralLinear.matrixUnitMul, and_true, true_and]
    rfl
  by_cases h : r = s
  · subst h
    have h3 : ∀ t u : Row n I, (gl K (rowParity (n := n) p)).s (t, u) = sgn K (rowParity p t) * sgn K (rowParity p u) :=
      fun t u => (sgn_eq _).symm.trans (sgn_add _ _)
    have h4 : ∀ t u : Row n I, (if 0 < deg q (t, u) then (gl K (rowParity (n := n) p)).f (r, r) (t, u) (t, u) *
        (gl K (rowParity (n := n) p)).s (t, u) else 0) =
        (if t = r then sgn K (rowParity p r) * (if col q r < col q u then sgn K (rowParity p u) else 0) else 0) -
          if u = r then sgn K (rowParity p r) * (if col q t < col q r then sgn K (rowParity p t) else 0) else 0 :=
      fun t u => by
        have h5 : (0 < deg q (t, u)) ↔ col q t < col q u := by
          unfold deg; rw [Fin.lt_def]; dsimp only; omega
        rw [h1, h3, if_congr h5 rfl rfl, show (gl K (rowParity (n := n) p)).ε (r, r) (t, u) = 1 from
          glSign_of_eq _ rfl _]
        by_cases h6 : t = r <;> by_cases h7 : u = r
        · subst h6; subst h7; simp
        · subst h6; simp [h7, Ne.symm h7]
        · subst h7
          simp only [h6, Ne.symm h6, and_self, ite_true, ite_false]
          split_ifs <;> ring
        · simp [h6, h7, Ne.symm h6]
    rw [ite_eq_left rfl]
    refine (congrArg (_ * ·) (sum_ite_pos q fun l : Row n I × Row n I =>
      (gl K (rowParity (n := n) p)).f (r, r) l l * (gl K (rowParity (n := n) p)).s l)).trans ?_
    rw [Fintype.sum_prod_type]
    simp only [h4, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f := fun t u : Row n I => if u = r then _ else _)]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      ← Finset.mul_sum, ← mul_sub, sideDim, Finset.sum_sub_distrib]
    rw [h3, sgn_mul_self, one_mul]
  · rw [ite_eq_right h]
    refine (congrArg (_ * ·) (Finset.sum_eq_zero fun i _ => ?_)).trans (mul_zero _)
    rw [show i.1 = (i.1.1, i.1.2) from rfl, h1, ite_eq_right fun e => h (e.2.trans e.1.symm),
      ite_eq_right fun e => h (e.1.symm.trans e.2.symm), mul_zero, sub_zero, zero_mul]

omit [DecidableEq I] in
/-- The superdimension of the space of the rows in the columns after the column `i`. -/
theorem sum_after (i : Fin n) : (∑ t : Row n I, if i < col q t then sgn K (rowParity p t) else 0) =
    n - 1 - (i : ℕ) + if i < q then sdim K p else 0 := by
  rw [Fintype.sum_sum_type]
  congr 1
  · have h : (∑ t : Fin n, if i < t then (1 : K) else 0) = ((n - 1 - i : ℕ) : K) := by
      rw [Finset.sum_boole, ← Fin.card_Ioi i]
      congr 2
      ext t; simp
    refine Eq.trans ?_ (h.trans ?_)
    · rfl
    · have := i.2
      rw [Nat.sub_sub, Nat.cast_sub (by omega)]
      push_cast
      ring
  · change (∑ a : I, if i < q then sgn K (p a) else 0) = _
    split_ifs
    · rfl
    · exact Finset.sum_const_zero

omit [DecidableEq I] in
/-- The superdimension of the space of the rows in the columns before the column `i`. -/
private theorem sum_before (i : Fin n) : (∑ t : Row n I, if col q t < i then sgn K (rowParity p t) else 0) =
    (i : ℕ) + if q < i then sdim K p else 0 := by
  rw [Fintype.sum_sum_type]
  congr 1
  · have h : (∑ t : Fin n, if t < i then (1 : K) else 0) = ((i : ℕ) : K) := by
      rw [Finset.sum_boole, ← Fin.card_Iio i]
      congr 2
      ext t; simp
    exact h
  · change (∑ a : I, if q < i then sgn K (p a) else 0) = _
    split_ifs
    · rfl
    · exact Finset.sum_const_zero

omit [DecidableEq I] in
/-- The number `sideDim` of the column `i` is `n - 1 - 2i`, plus `M - L` for `i < q`, and minus `M - L` for `i > q`. -/
theorem sideDim_eq (i : Fin n) : sideDim K p q i =
    n - 1 - 2 * (i : ℕ) + sdim K p * ((if i < q then 1 else 0) - if q < i then 1 else 0) := by
  rw [sideDim, Finset.sum_sub_distrib, sum_after, sum_before]
  split_ifs <;> ring

omit [DecidableEq I] in
/-- The numbers `sideDim` are integers. -/
theorem exists_int_sideDim (i : Fin n) : ∃ s : ℤ, sideDim K p q i = s := by
  have h : ∀ r : Parity, ∃ s : ℤ, sgn K r = s := by
    rintro (_ | _)
    · exact ⟨1, by rw [sgn_even, Int.cast_one]⟩
    · exact ⟨-1, by rw [sgn_odd, Int.cast_neg, Int.cast_one]⟩
  choose s hs using h
  refine ⟨∑ t : Row n I, ((if i < col q t then s (rowParity p t) else 0) -
    if col q t < i then s (rowParity p t) else 0), ?_⟩
  rw [sideDim]
  push_cast
  simp only [hs]

end W1Infinity.BRST.Hook
