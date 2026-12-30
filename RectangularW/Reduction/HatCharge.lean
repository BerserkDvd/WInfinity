module

public import RectangularW.Reduction.Hat

import RectangularW.Reduction.GhostEnergy
import VertexAlgebraTools.BRST.DrinfeldSokolovCharge
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The BRST operator on the hatted currents and on the ghosts `c`

For two rows `r`, `s` let `c^{rs}` be the ghost of the matrix unit `E_rs` if its degree is positive, and zero otherwise
(`ghostC`). Let `Ê_rs` be the hatted current if the degree of `E_rs` is `≤ 0`, and zero otherwise (`hatC`). All products
are normal ordered products `x₍₋₁₎y` with the ghost on the left. Let `d` be the superdimension of `I`.

* `Q_hat`: for a matrix unit `E_rs` of degree `≤ 0`

      Q Ê_rs = ∑_t c^{tr} Ê_ts - ∑_u (-1)^{|su||rs|} c^{su} Ê_ru + (-1)^{|s|} (Ψ - N) ∂c^{sr}
                 + (-1)^{|s|} ( c^{s,r+1} - c^{s-1,r} ).

  Here `N = (col r - col s + 1) d` is the superdimension of the space of the rows in the columns from `col s` to
  `col r`. For `r = (i,a)` we write `r + 1` for the row `(i+1,a)` in the next column, and for `s = (j,b)` we write
  `s - 1` for the row `(j-1,b)` in the preceding column. The last two terms come from the constants in the currents
  `E_x + character x` of `𝔪`. The first of them is present only if `r` is not in the last column, and the second one
  only if `s` is not in the first column. In Lean they are written as sums with the values of the character
  (`sum_character_sub`).
* `Q_ghostC`: `Q c^{ru} = -∑_t (-1)^{|rt|(|tu|+1)} c^{rt} c^{tu}`.
* `Q_blockE`: the first formula for even `I`, as an equation for `K × K` matrices, where `K` is the number of elements
  of `I`. Let `E^{ni}`, `i ≤ n`, be the matrix with the entries `E^{ni}_{ab} = Ê_{(n,a),(i,b)}`, and `c^{in}`, `i < n`,
  the matrix with the entries `c^{in}_{ab} = c^{(i,b),(n,a)}`. Then

      Q E^{ni} = ∑_{i ≤ k < n} c^{kn} E^{ki} - ∑_{i < k ≤ n} ⟨E^{nk} c^{ik}⟩
                   + (Ψ - (n - i + 1) K) ∂c^{in} + c^{i,n+1} - c^{i-1,n},

  where `⟨E c⟩_{ab} = ∑_e c_{eb} E_{ae}`.

So the hatted currents of `𝔭` and the ghosts `c` generate a subalgebra of the complex that is stable under `Q`. Here `𝕜`
is a field that contains `ℚ`, and `Ψ` is arbitrary.

*Proof.* The first formula is the general formula for hatted currents in
`VertexAlgebraTools.BRST.DrinfeldSokolovCharge`, with the structure constants of the general linear superalgebra and
with the form `hatForm_pos`. For the second one both sides have the ghost number two, and it is enough to compare their
images under the modes `b_e₍ₘ₎`, `m ≥ 0` (`GhostFields.detect`). For the left side they are given by the Cartan relation
(`MatterCurrents.b_Q_c`).
-/

@[expose] public section

noncomputable section

namespace RectangularW.Reduction

open VertexAlgebraTools VertexSuperAlgebra LinearOPE
open GeneralLinear (gl sum_bracket)

variable {I : Type*} [Fintype I] [DecidableEq I] {𝕜 : Type*} [Field 𝕜] [Algebra ℚ 𝕜] (p : I → Parity) (L : ℕ) (Ψ : 𝕜)

local infixr:75 " ⊙ " => prod (𝕜 := 𝕜) (V := RectComplex _ L Ψ) (-1)

/-! ### The hatted currents -/

omit [Algebra ℚ 𝕜] in
/-- The character of `𝔪` on the bracket of a matrix unit with `E_rs`. -/
private theorem sum_character (a : Row L I × Row L I) (r s : Row L I) :
    ∑ l : Pos L I, (gl 𝕜 (rowParity p L)).f a (r, s) l.1 * character 𝕜 p l.1 =
      (if a.2 = r then character 𝕜 p (a.1, s) else 0) -
        sgn 𝕜 (p r.2 + p s.2) * (if s = a.1 then character 𝕜 p (r, a.2) else 0) := by
  rw [sum_pos (fun l => (gl 𝕜 (rowParity p L)).f a (r, s) l * character 𝕜 p l) fun x hx => by
    rw [character_eq_zero p (by omega), mul_zero]]
  refine (sum_bracket 𝕜 (rowParity p L) a (r, s) (character 𝕜 p)).trans (congrArg _ ?_)
  obtain ⟨t, u⟩ := a
  by_cases hs : s = t
  · subst hs
    rw [ite_eq_left rfl, smul_eq_mul]
    rcases character_par (𝕜 := 𝕜) p (r, u) with h | h
    · rw [h, mul_zero, mul_zero]
    · -- the rows `r` and `u` have the same parity
      congr 1
      change Parity.koszulSign 𝕜 (p s.2 + p u.2) (p r.2 + p s.2) = _
      revert h
      cases p r.2 <;> cases p s.2 <;> cases p u.2 <;> simp [sgn]
  · rw [ite_eq_right hs, smul_zero, mul_zero]

omit [DecidableEq I] in
/-- A sum over the matrix units is a double sum over the rows. -/
private theorem sum_units {M : Type*} [AddCommMonoid M] (f : Row L I × Row L I → M) :
    ∑ x, f x = ∑ t, ∑ u, f (t, u) := Fintype.sum_prod_type f

/-- **The BRST operator on the hatted currents of `𝔭`.** In the first sum `t` runs over the rows with
`col s ≤ col t < col r`, and in the second one `u` over the rows with `col s < col u ≤ col r`. The coefficient of the
derivative of the ghost contains the superdimension `(col r - col s + 1) d` of the space of the rows in the columns from
`col s` to `col r`. The last two sums have at most one term each, and it comes from the constants in the currents of
`𝔪`. Their values are given by `sum_character_sub`. -/
theorem Q_hat {r s : Row L I} (h : deg (r, s) ≤ 0) : (rectMatter p L Ψ).Q (hat p L Ψ (r, s)) =
    ∑ t, ghostC p L Ψ t r ⊙ hatC p L Ψ t s -
      ∑ u, Parity.koszulSign 𝕜 (p s.2 + p u.2) (p r.2 + p s.2) • ghostC p L Ψ s u ⊙ hatC p L Ψ r u +
      (sgn 𝕜 (p s.2) * (Ψ - ((r.1 : ℕ) - (s.1 : ℕ) + 1) * sdim 𝕜 p)) • T (𝕜 := 𝕜) (ghostC p L Ψ s r) +
      sgn 𝕜 (p r.2 + p s.2) • ∑ t, character 𝕜 p (r, t) • ghostC p L Ψ s t -
      ∑ t, character 𝕜 p (t, s) • ghostC p L Ψ t r := by
  -- the formula of the general theory
  refine ((rectData p L Ψ).Q_hat (rectMatter p L Ψ) (χ := character 𝕜 p) (rectGhosts_positive p L Ψ) (fun _ => rfl)
    h).trans ?_
  have h1 : ∑ a : Pos L I, ∑ l, (gl 𝕜 (rowParity p L)).f a.1 (r, s) l •
      (rectGhosts p L Ψ).c a ⊙ (rectData p L Ψ).low l = ∑ t, ghostC p L Ψ t r ⊙ hatC p L Ψ t s -
        ∑ u, Parity.koszulSign 𝕜 (p s.2 + p u.2) (p r.2 + p s.2) • ghostC p L Ψ s u ⊙ hatC p L Ψ r u := by
    rw [sum_ghostC p L Ψ (fun x w => ∑ l, (gl 𝕜 (rowParity p L)).f x (r, s) l • w ⊙ (rectData p L Ψ).low l)
      fun x => by simp]
    rw [Finset.sum_congr rfl fun x _ => sum_bracket 𝕜 (rowParity p L) x (r, s) fun l =>
      ghostC p L Ψ x.1 x.2 ⊙ (rectData p L Ψ).low l, Finset.sum_sub_distrib, sum_units, sum_units]
    simp only [smul_ite, smul_zero, Finset.sum_ite_eq', Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    rfl
  have h2 : ∀ z : 𝕜, ∑ a : Pos L I, (if a.1 = (s, r) then z else 0) • T (𝕜 := 𝕜) ((rectGhosts p L Ψ).c a) =
      z • T (𝕜 := 𝕜) (ghostC p L Ψ s r) := fun z => by
    rw [sum_ghostC p L Ψ (fun x w => (if x = (s, r) then z else 0) • T (𝕜 := 𝕜) w)
      fun x => by rw [map_zero, smul_zero]]
    simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h3 : ∑ a : Pos L I, (∑ l : Pos L I, (gl 𝕜 (rowParity p L)).f a.1 (r, s) l.1 * character 𝕜 p l.1) •
      (rectGhosts p L Ψ).c a = ∑ t, character 𝕜 p (t, s) • ghostC p L Ψ t r -
        sgn 𝕜 (p r.2 + p s.2) • ∑ t, character 𝕜 p (r, t) • ghostC p L Ψ s t := by
    rw [sum_ghostC p L Ψ (fun x w =>
      (∑ l : Pos L I, (gl 𝕜 (rowParity p L)).f x (r, s) l.1 * character 𝕜 p l.1) • w) fun x => smul_zero _]
    simp only [sum_character, sub_smul, Finset.sum_sub_distrib, sum_units]
    simp only [ite_smul, zero_smul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_smul, Finset.smul_sum]
  have h4 := (Finset.sum_congr rfl fun a _ => congrArg (· • T (𝕜 := 𝕜) ((rectGhosts p L Ψ).c a))
    ((glForm_add_posTrace p L Ψ a.1 (r, s)).trans (hatForm_pos p L Ψ h a))).trans (h2 _)
  refine (congrArg₂ _ (congrArg₂ _ h1 h4) h3).trans ?_
  abel

/-! ### The ghosts `c` -/

/-- The ghosts `c` have the ghost number one. -/
private theorem num_ghostC (r s : Row L I) : (rectGhosts p L Ψ).num (ghostC p L Ψ r s) = ghostC p L Ψ r s := by
  rw [ghostC]
  split_ifs
  · exact (rectGhosts p L Ψ).num_c _
  · exact map_zero _

/-- The product of a mode `b_e₍ₘ₎`, `m ≥ 0`, with a ghost `c`. -/
private theorem b_ghostC (e : Pos L I) (r s : Row L I) (m : ℕ) :
    prod (𝕜 := 𝕜) (m : ℤ) ((rectGhosts p L Ψ).b e) (ghostC p L Ψ r s) =
      if e.1 = (r, s) ∧ m = 0 then (posLie 𝕜 p L).s e • vac (𝕜 := 𝕜) else 0 := by
  by_cases h : 0 < deg (r, s)
  · rw [ghostC, dite_eq_left h, (rectGhosts p L Ψ).bc]
    by_cases h1 : e = ⟨(r, s), h⟩
    · subst h1
      simp only [true_and]
    · rw [ite_eq_right fun h2 => h1 h2.1, ite_eq_right fun h2 => h1 (Subtype.ext h2.1)]
  · rw [ghostC_eq_zero p L Ψ h, map_zero, ite_eq_right fun h2 : e.1 = (r, s) ∧ m = 0 => h (h2.1 ▸ e.2)]

/-- The product of a mode `b_e₍ₘ₎`, `m ≥ 0`, with two ghosts `c`. -/
private theorem b_ghostC_ghostC (e : Pos L I) (r t u : Row L I) (m : ℕ) :
    prod (𝕜 := 𝕜) (m : ℤ) ((rectGhosts p L Ψ).b e) (ghostC p L Ψ r t ⊙ ghostC p L Ψ t u) =
      if m = 0 then (if e.1.1 = t then (if e.1.2 = u then
          (Parity.koszulSign 𝕜 ((posLie 𝕜 p L).ghostPar e) (p r.2 + p t.2 + Parity.odd) *
            (posLie 𝕜 p L).s e) • ghostC p L Ψ r t else 0) else 0) +
        (if e.1.2 = t then (if e.1.1 = r then (posLie 𝕜 p L).s e • ghostC p L Ψ t u else 0) else 0) else 0 := by
  have h1 : (e.1 = (t, u)) = (e.1.1 = t ∧ e.1.2 = u) := propext Prod.ext_iff
  have h2 : (e.1 = (r, t)) = (e.1.2 = t ∧ e.1.1 = r) := propext (Prod.ext_iff.trans and_comm)
  have h3 : prod (𝕜 := 𝕜) (m : ℤ) ((rectGhosts p L Ψ).b e) (ghostC p L Ψ r t ⊙ ghostC p L Ψ t u) =
      Parity.koszulSign 𝕜 ((posLie 𝕜 p L).ghostPar e) (p r.2 + p t.2 + Parity.odd) •
          ghostC p L Ψ r t ⊙ prod (𝕜 := 𝕜) (m : ℤ) ((rectGhosts p L Ψ).b e) (ghostC p L Ψ t u) +
        if e.1 = (r, t) ∧ m = 0 then (posLie 𝕜 p L).s e • ghostC p L Ψ t u else 0 := by
    by_cases h : 0 < deg (r, t)
    · have h4 : (e.1 = (r, t)) = (e = ⟨(r, t), h⟩) := propext ⟨fun h5 => Subtype.ext h5, congrArg Subtype.val⟩
      rw [show ghostC p L Ψ r t = (rectGhosts p L Ψ).c ⟨(r, t), h⟩ from dite_eq_left h]
      simp only [h4]
      exact (rectGhosts p L Ψ).b_c_normal e ⟨(r, t), h⟩ m _
    · rw [ghostC_eq_zero p L Ψ h, map_zero, LinearMap.zero_apply, LinearMap.zero_apply, map_zero, smul_zero, zero_add,
        ite_eq_right fun h2 : e.1 = (r, t) ∧ m = 0 => h (h2.1 ▸ e.2)]
  rw [h3, b_ghostC]
  by_cases hm : m = 0
  · simp only [hm, and_true, ite_true, h1, h2, ite_and]
    congr 1
    split_ifs
    · rw [map_smul, prod_vac_neg_one, smul_smul]
    · rw [map_zero, smul_zero]
    · rw [map_zero, smul_zero]
  · simp [hm]

omit [Algebra ℚ 𝕜] in
/-- The signs of the ghost `c^{ku}` in the images of the two sides of `Q_ghostC` under `b_e`, `e = E_rk`, agree. -/
private theorem sign_one (a b c : Parity) : Parity.koszulSign 𝕜 (a + b) (a + b) *
    Parity.koszulSign 𝕜 (a + b) (a + c) = Parity.koszulSign 𝕜 (a + b) (b + c + Parity.odd) *
      Parity.koszulSign 𝕜 (a + b) (a + b) := by
  cases a <;> cases b <;> cases c <;> simp

omit [Algebra ℚ 𝕜] in
/-- The signs of the ghost `c^{rj}` in the images of the two sides of `Q_ghostC` under `b_e`, `e = E_ju`, agree. -/
private theorem sign_two (a b c : Parity) : Parity.koszulSign 𝕜 (a + b) (a + b) *
      Parity.koszulSign 𝕜 (a + b) (c + b) * Parity.koszulSign 𝕜 (a + b) (c + a) +
    Parity.koszulSign 𝕜 (c + a) (a + b + Parity.odd) * (Parity.koszulSign 𝕜 (a + b + Parity.odd) (c + a + Parity.odd) *
      Parity.koszulSign 𝕜 (a + b) (a + b)) = 0 := by
  cases a <;> cases b <;> cases c <;> simp

/-- **The BRST operator on the ghosts `c`**: the dual of the bracket of `𝔪`. In the sum `t` runs over the rows with
`col r < col t < col u`. -/
theorem Q_ghostC (r u : Row L I) : (rectMatter p L Ψ).Q (ghostC p L Ψ r u) =
    -∑ t, Parity.koszulSign 𝕜 (p r.2 + p t.2) (p t.2 + p u.2 + .odd) • ghostC p L Ψ r t ⊙ ghostC p L Ψ t u := by
  by_cases h : 0 < deg (r, u)
  · -- both sides have the ghost number two, and their images under the modes `b_e₍ₘ₎`, `m ≥ 0`, agree
    refine sub_eq_zero.mp ((rectGhosts p L Ψ).detect (rectGhosts_positive p L Ψ) (d := 1) ?_ fun e m => ?_)
    · simp only [map_sub, map_neg, map_sum, map_smul, (rectMatter p L Ψ).num_Q, (rectGhosts p L Ψ).num_prod, num_ghostC,
        ← two_smul 𝕜, smul_comm _ (2 : 𝕜), ← Finset.smul_sum]
      push_cast
      rw [smul_sub, smul_neg]
    · rw [map_sub, show ghostC p L Ψ r u = (rectGhosts p L Ψ).c ⟨(r, u), h⟩ from dite_eq_left h,
        (rectMatter p L Ψ).b_Q_c]
      change (if m = 0 then _ • ∑ i : Pos L I, (gl 𝕜 (rowParity p L)).f e.1 i.1 (r, u) • (rectGhosts p L Ψ).c i
        else 0) - _ = 0
      rw [sum_bracket_ghostC]
      simp only [map_neg, map_sum, map_smul, b_ghostC_ghostC]
      by_cases hm : m = 0
      · obtain ⟨⟨j, k⟩, he⟩ := e
        simp only [hm, ite_true, smul_add, smul_ite, smul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq,
          Finset.mem_univ, sub_neg_eq_add, smul_smul, smul_sub]
        have h1 : j = r → (posLie 𝕜 p L).s ⟨(j, k), he⟩ * (posLie 𝕜 p L).ε ⟨(j, k), he⟩ ⟨(r, u), h⟩ =
            Parity.koszulSign 𝕜 (p r.2 + p k.2) (p k.2 + p u.2 + Parity.odd) * (posLie 𝕜 p L).s ⟨(j, k), he⟩ := by
          rintro rfl
          exact sign_one _ _ _
        have h2 : k = u → (posLie 𝕜 p L).s ⟨(j, k), he⟩ * (posLie 𝕜 p L).ε ⟨(j, k), he⟩ ⟨(r, u), h⟩ *
              Parity.koszulSign 𝕜 (p j.2 + p k.2) (p r.2 + p j.2) +
            Parity.koszulSign 𝕜 (p r.2 + p j.2) (p j.2 + p u.2 + Parity.odd) *
              (Parity.koszulSign 𝕜 ((posLie 𝕜 p L).ghostPar ⟨(j, k), he⟩) (p r.2 + p j.2 + Parity.odd) *
                (posLie 𝕜 p L).s ⟨(j, k), he⟩) = 0 := by
          rintro rfl
          exact sign_two _ _ _
        by_cases h3 : j = r <;> by_cases h4 : k = u
        · simp only [ite_eq_left h3, ite_eq_left h4]
          linear_combination (norm := module) -(h1 h3 • ghostC p L Ψ k u) + h2 h4 • ghostC p L Ψ r j
        · simp only [ite_eq_left h3, ite_eq_right h4]
          linear_combination (norm := module) -(h1 h3 • ghostC p L Ψ k u)
        · simp only [ite_eq_right h3, ite_eq_left h4]
          linear_combination (norm := module) h2 h4 • ghostC p L Ψ r j
        · simp only [ite_eq_right h3, ite_eq_right h4, sub_zero, add_zero]
      · simp [hm]
  · -- there is no row between the columns of `r` and `u`
    rw [ghostC_eq_zero p L Ψ h, map_zero, eq_comm, neg_eq_zero]
    refine Finset.sum_eq_zero fun t _ => ?_
    by_cases h1 : 0 < deg (r, t)
    · have h2 : ¬ 0 < deg (t, u) := fun h2 => h (by unfold deg at h1 h2 ⊢; dsimp only at h1 h2 ⊢; omega)
      rw [ghostC_eq_zero p L Ψ h2, map_zero, smul_zero]
    · rw [ghostC_eq_zero p L Ψ h1, map_zero, LinearMap.zero_apply, smul_zero]

/-! ### Blocks of even matrices -/

omit [DecidableEq I] in
variable {L} in
/-- A sum over the rows as a sum over the columns `k < N`, if the terms of the other columns vanish. -/
private theorem sum_rows {M : Type*} [AddCommMonoid M] {N : ℕ} (hN : N ≤ L) (f : ℕ → I → M)
    (hf : ∀ k e, N ≤ k → f k e = 0) : ∑ t : Row L I, f t.1 t.2 = ∑ k ∈ Finset.range N, ∑ e, f k e := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_eq_sum_range (fun k => ∑ e, f k e) L]
  refine (Finset.sum_subset (Finset.range_subset_range.mpr hN) fun k _ hk => ?_).symm
  exact Finset.sum_eq_zero fun e _ => hf k e (not_lt.mp fun h => hk (Finset.mem_range.mpr h))

/-- **The BRST operator on the blocks of the hatted currents**, if all elements of `I` are even. Let `K` be the number
of elements of `I`. For the `K × K` matrices `E^{ni}`, `i ≤ n < L`, of the hatted currents and `c^{in}` of the ghosts

    Q E^{ni} = ∑_{i ≤ k < n} c^{kn} E^{ki} - ∑_{i < k ≤ n} ⟨E^{nk} c^{ik}⟩
                 + (Ψ - (n - i + 1) K) ∂c^{in} + c^{i,n+1} - c^{i-1,n},

where `⟨E c⟩_{ab} = ∑_e c_{eb} E_{ae}` is the matrix product with the ghost on the left in the normal ordered products.
The term `c^{i,n+1}` is zero for `n = L - 1`, and the last term is missing for `i = 0`. -/
theorem Q_blockE {n i : ℕ} (hi : i ≤ n) (hn : n < L) (a b : I) :
    (rectMatter (fun _ : I => .even) L Ψ).Q (toComplex _ L Ψ (blockE _ L Ψ n i a b)) =
      ∑ k ∈ Finset.range n, ∑ e, blockC _ L Ψ k n a e ⊙ toComplex _ L Ψ (blockE _ L Ψ k i e b) -
        ∑ k ∈ Finset.range (n + 1), ∑ e, blockC _ L Ψ i k e b ⊙ toComplex _ L Ψ (blockE _ L Ψ n k a e) +
        (Ψ - (n - i + 1) * Fintype.card I) • T (𝕜 := 𝕜) (blockC _ L Ψ i n a b) +
        blockC _ L Ψ i (n + 1) a b - if 0 < i then blockC _ L Ψ (i - 1) n a b else 0 := by
  have hiL : i < L := hi.trans_lt hn
  have h : deg ((⟨n, hn⟩, a), (⟨i, hiL⟩, b)) ≤ 0 := by unfold deg; dsimp only; omega
  have h1 : ∑ k ∈ Finset.range n, ∑ e, blockC _ L Ψ k n a e ⊙ toComplex _ L Ψ (blockE _ L Ψ k i e b) =
      ∑ t, ghostC (fun _ => .even) L Ψ t (⟨n, hn⟩, a) ⊙ hatC _ L Ψ t (⟨i, hiL⟩, b) := by
    rw [← sum_rows hn.le (fun k e => _ ⊙ _) fun k e hk => by
      rw [blockC_eq_zero _ L Ψ (Or.inl hk), map_zero, LinearMap.zero_apply]]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [blockC_eq _ L Ψ t.1.2 hn, blockE_eq _ L Ψ t.1.2 hiL, toComplex_negE]
  have h2 : ∑ k ∈ Finset.range (n + 1), ∑ e, blockC _ L Ψ i k e b ⊙ toComplex _ L Ψ (blockE _ L Ψ n k a e) =
      ∑ u, ghostC (fun _ => .even) L Ψ (⟨i, hiL⟩, b) u ⊙ hatC _ L Ψ (⟨n, hn⟩, a) u := by
    rw [← sum_rows hn (fun k e => _ ⊙ _) fun k e hk => by
      rw [blockE_eq_zero _ L Ψ (Or.inl hk), map_zero, map_zero]]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [blockC_eq _ L Ψ hiL t.1.2, blockE_eq _ L Ψ hn t.1.2, toComplex_negE]
  -- the ghosts in the next column
  have h3 : (if h : n + 1 < L then ghostC (fun _ => .even) L Ψ (⟨i, hiL⟩, b) (⟨n + 1, h⟩, a) else 0) =
      blockC _ L Ψ i (n + 1) a b := by
    split_ifs with h
    · exact (blockC_eq _ L Ψ hiL h a b).symm
    · exact (blockC_eq_zero _ L Ψ (Or.inr (not_lt.mp h)) a b).symm
  rw [h1, h2, ← h3, blockC_eq _ L Ψ hiL hn, blockC_eq _ L Ψ (Nat.sub_lt_of_lt hiL) hn, blockE_eq _ L Ψ hn hiL,
    toComplex_negE, hatC, ite_eq_left h, Q_hat _ L Ψ h, add_sub_assoc,
    sum_character_sub (fun _ => .even) (ghostC _ L Ψ) (⟨n, hn⟩, a) (⟨i, hiL⟩, b), sdim_even (I := I), add_sub_assoc]
  simp only [Parity.koszulSign_even_left, Parity.even_add, sgn_even, one_smul, one_mul]

end RectangularW.Reduction
