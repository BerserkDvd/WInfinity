module

public import W1Infinity.BRST.Hook.Hat

import W1Infinity.BRST.Hook.GhostEnergy
import W1Infinity.BRST.Hook.HattedCharge
import W1Infinity.BRST.Hook.TraceForm
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The BRST operator on the hatted currents and on the ghosts `c`

For two rows `r`, `s` let `c^{rs}` be the ghost of the matrix unit `E_rs` if its degree is positive, and zero
otherwise (`ghostC`). Let `Ê_rs` be the hatted current if the degree of `E_rs` is `≤ 0`, and zero otherwise (`hatC`).
All products are normal ordered products `x₍₋₁₎y` with the ghost on the left.

* `Q_hat`: for a matrix unit `E_rs` of degree `≤ 0`

      Q Ê_rs = ∑_t c^{tr} Ê_ts - ∑_u (-1)^{|su||rs|} c^{su} Ê_ru + (-1)^s (Ψ - N) ∂c^{sr}
                 + (-1)^{|rs|} c^{s,r+1} - c^{s-1,r}.

  Here `N` is the superdimension of the space of the rows in the columns from `col s` to `col r`. The last two terms
  come from the constants in the currents `E_{i,i+1} + 1` of `𝔪`. The first of them is present only if `r` is a row of
  the block and not the last one, and the second one only if `s` is a row of the block and not the first one.
* `Q_ghostC`: `Q c^{ru} = -∑_t (-1)^{|rt|(|tu|+1)} c^{rt} c^{tu}`.

So the hatted currents of `𝔭` and the ghosts `c` generate a subalgebra of the complex that is stable under `Q`. The
hatted currents `Ê_ab` with `a, b ∈ I` are closed.

*Proof.* The first formula is the general formula `Hatted.HatData.Q_hat` with the structure constants of the general
linear superalgebra and with the form `hatForm_pos`. For the second one both sides have the ghost number two, and it
is enough to compare their images under the modes `b_e₍ₘ₎`, `m ≥ 0` (`GhostFields.detect`). For the left side they are
given by the Cartan relation (`MatterCurrents.b_Q_c`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra W1Infinity.VOA.CosetInvariants LinearOPE
open Cohomology.GlSuper (gl sum_bracket)

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} (p : I → Parity)
  (q : Fin n) (Ψ : K)

/-! ### The ghosts and the hatted currents with two rows as indices -/

/-- The ghost `c^{rs}` for a matrix unit of positive degree, and zero otherwise. -/
def ghostC (r s : Row n I) : HookComplex p q Ψ :=
  if h : 0 < deg q (r, s) then (hookGhosts p q Ψ).c ⟨(r, s), h⟩ else 0

/-- The hatted current `Ê_rs` in the complex for a matrix unit of degree `≤ 0`, and zero otherwise. -/
def hatC (r s : Row n I) : HookComplex p q Ψ := if deg q (r, s) ≤ 0 then hat p q Ψ (r, s) else 0

local infixr:75 " ⊙ " => prod (𝕜 := K) (V := HookComplex p q Ψ) (-1)

/-- The ghost `c^a` for `a = E_rs` is `ghostC r s`. -/
theorem ghostC_eq (a : Pos I q) : ghostC p q Ψ a.1.1 a.1.2 = (hookGhosts p q Ψ).c a := dite_eq_left a.2

/-- A sum over the ghosts `c^a` as a sum over all matrix units. -/
private theorem sum_ghostC {M : Type*} [AddCommMonoid M] (u : Row n I × Row n I → HookComplex p q Ψ → M)
    (hu : ∀ x, u x 0 = 0) :
    ∑ a : Pos I q, u a.1 ((hookGhosts p q Ψ).c a) = ∑ x, u x (ghostC p q Ψ x.1 x.2) := by
  refine (Finset.sum_congr rfl fun a _ => by rw [← ghostC_eq p q Ψ a]).trans
    (sum_pos q (fun x => u x (ghostC p q Ψ x.1 x.2)) fun x hx => ?_)
  rw [ghostC, dite_eq_right hx, hu]

omit [Algebra ℚ K] in
/-- The character of `𝔪` on the bracket of a matrix unit with `E_rs`. -/
private theorem sum_character (a : Row n I × Row n I) (r s : Row n I) :
    ∑ l : Pos I q, (gl K (rowParity (n := n) p)).f a (r, s) l.1 * character K l.1 =
      (if a.2 = r then character K (a.1, s) else 0) -
        sgn K (rowParity p r + rowParity p s) * (if s = a.1 then character K (r, a.2) else 0) := by
  rw [sum_pos q (fun l => (gl K (rowParity (n := n) p)).f a (r, s) l * character K l) fun x hx => by
    rw [character_eq_zero q (by omega), mul_zero]]
  refine (sum_bracket K (rowParity (n := n) p) a (r, s) (character K)).trans (congrArg _ ?_)
  obtain ⟨t, u⟩ := a
  by_cases hs : s = t
  · subst hs
    rw [ite_eq_left rfl, smul_eq_mul]
    rcases character_par (K := K) p (r, u) with h | h
    · rw [h, mul_zero, mul_zero]
    · -- the rows `r` and `u` have the same parity
      congr 1
      change Parity.koszulSign K (rowParity p s + rowParity p u) (rowParity p r + rowParity p s) = _
      revert h
      cases rowParity p r <;> cases rowParity p s <;> cases rowParity p u <;> simp [sgn]
  · rw [ite_eq_right hs, smul_zero, mul_zero]

/-- **The BRST operator on the hatted currents of `𝔭`.** In the first sum `t` runs over the rows with
`col s ≤ col t < col r`, and in the second one `u` over the rows with `col s < col u ≤ col r`. The coefficient of the
derivative of the ghost contains the superdimension of the space of the rows in the columns from `col s` to `col r`. The
last two sums have at most one term each, and it comes from the constants in the currents of `𝔪`. -/
theorem Q_hat {r s : Row n I} (h : deg q (r, s) ≤ 0) : (hookMatter p q Ψ).Q (hat p q Ψ (r, s)) =
    ∑ t, ghostC p q Ψ t r ⊙ hatC p q Ψ t s -
      ∑ u, Parity.koszulSign K (rowParity p s + rowParity p u) (rowParity p r + rowParity p s) •
        ghostC p q Ψ s u ⊙ hatC p q Ψ r u +
      (sgn K (rowParity p s) * (Ψ - ∑ t, if deg q (r, t) ≤ 0 ∧ deg q (t, s) ≤ 0 then sgn K (rowParity p t) else 0)) •
        T (𝕜 := K) (ghostC p q Ψ s r) +
      sgn K (rowParity p r + rowParity p s) • ∑ t, character K (r, t) • ghostC p q Ψ s t -
      ∑ t, character K (t, s) • ghostC p q Ψ t r := by
  -- the formula of the general theory
  refine ((hookData p q Ψ).Q_hat (hookMatter p q Ψ) (χ := character K) (hookGhosts_positive p q Ψ) (fun _ => rfl)
    h).trans ?_
  have h1 : ∑ a : Pos I q, ∑ l, (gl K (rowParity (n := n) p)).f a.1 (r, s) l •
      (hookGhosts p q Ψ).c a ⊙ (hookData p q Ψ).low l = ∑ t, ghostC p q Ψ t r ⊙ hatC p q Ψ t s -
        ∑ u, Parity.koszulSign K (rowParity p s + rowParity p u) (rowParity p r + rowParity p s) •
          ghostC p q Ψ s u ⊙ hatC p q Ψ r u := by
    rw [sum_ghostC p q Ψ (fun x w => ∑ l, (gl K (rowParity (n := n) p)).f x (r, s) l • w ⊙ (hookData p q Ψ).low l)
      fun x => by simp]
    rw [Finset.sum_congr rfl fun x _ => sum_bracket K (rowParity p) x (r, s) fun l =>
      ghostC p q Ψ x.1 x.2 ⊙ (hookData p q Ψ).low l, Finset.sum_sub_distrib, Fintype.sum_prod_type,
      Fintype.sum_prod_type]
    simp only [smul_ite, smul_zero, Finset.sum_ite_eq', Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    rfl
  have h2 : ∀ z : K, ∑ a : Pos I q, (if a.1 = (s, r) then z else 0) • T (𝕜 := K) ((hookGhosts p q Ψ).c a) =
      z • T (𝕜 := K) (ghostC p q Ψ s r) := fun z => by
    rw [sum_ghostC p q Ψ (fun x w => (if x = (s, r) then z else 0) • T (𝕜 := K) w)
      fun x => by rw [map_zero, smul_zero]]
    simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h3 : ∑ a : Pos I q, (∑ l : Pos I q, (gl K (rowParity (n := n) p)).f a.1 (r, s) l.1 * character K l.1) •
      (hookGhosts p q Ψ).c a = ∑ t, character K (t, s) • ghostC p q Ψ t r -
        sgn K (rowParity p r + rowParity p s) • ∑ t, character K (r, t) • ghostC p q Ψ s t := by
    rw [sum_ghostC p q Ψ (fun x w =>
      (∑ l : Pos I q, (gl K (rowParity (n := n) p)).f x (r, s) l.1 * character K l.1) • w) fun x => smul_zero _]
    simp only [sum_character, sub_smul, Finset.sum_sub_distrib, Fintype.sum_prod_type]
    simp only [ite_smul, zero_smul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_smul, Finset.smul_sum]
  have h4 := (Finset.sum_congr rfl fun a _ => congrArg (· • T (𝕜 := K) ((hookGhosts p q Ψ).c a))
    (hatForm_pos p q Ψ h a)).trans (h2 _)
  refine (congrArg₂ _ (congrArg₂ _ h1 h4) h3).trans ?_
  abel

/-! ### The ghosts `c` -/

/-- The ghosts `c` have the ghost number one. -/
private theorem num_ghostC (r s : Row n I) : (hookGhosts p q Ψ).num (ghostC p q Ψ r s) = ghostC p q Ψ r s := by
  rw [ghostC]
  split_ifs
  · exact (hookGhosts p q Ψ).num_c _
  · exact map_zero _

/-- The product of a mode `b_e₍ₘ₎`, `m ≥ 0`, with a ghost `c`. -/
private theorem b_ghostC (e : Pos I q) (r s : Row n I) (m : ℕ) :
    prod (𝕜 := K) (m : ℤ) ((hookGhosts p q Ψ).b e) (ghostC p q Ψ r s) =
      if e.1 = (r, s) ∧ m = 0 then (posLie K p q).s e • vac (𝕜 := K) else 0 := by
  by_cases h : 0 < deg q (r, s)
  · rw [ghostC, dite_eq_left h, (hookGhosts p q Ψ).bc]
    by_cases h1 : e = ⟨(r, s), h⟩
    · subst h1
      simp only [true_and]
    · rw [ite_eq_right fun h2 => h1 h2.1, ite_eq_right fun h2 => h1 (Subtype.ext h2.1)]
  · rw [ghostC, dite_eq_right h, map_zero, ite_eq_right fun h2 : e.1 = (r, s) ∧ m = 0 => h (h2.1 ▸ e.2)]

/-- The product of a mode `b_e₍ₘ₎`, `m ≥ 0`, with two ghosts `c`. -/
private theorem b_ghostC_ghostC (e : Pos I q) (r t u : Row n I) (m : ℕ) :
    prod (𝕜 := K) (m : ℤ) ((hookGhosts p q Ψ).b e) (ghostC p q Ψ r t ⊙ ghostC p q Ψ t u) =
      if m = 0 then (if e.1.1 = t then (if e.1.2 = u then
          (Parity.koszulSign K ((posLie K p q).ghostPar e) (rowParity p r + rowParity p t + Parity.odd) *
            (posLie K p q).s e) • ghostC p q Ψ r t else 0) else 0) +
        (if e.1.2 = t then (if e.1.1 = r then (posLie K p q).s e • ghostC p q Ψ t u else 0) else 0) else 0 := by
  have h1 : (e.1 = (t, u)) = (e.1.1 = t ∧ e.1.2 = u) := propext Prod.ext_iff
  have h2 : (e.1 = (r, t)) = (e.1.2 = t ∧ e.1.1 = r) := propext (Prod.ext_iff.trans and_comm)
  have h3 : prod (𝕜 := K) (m : ℤ) ((hookGhosts p q Ψ).b e) (ghostC p q Ψ r t ⊙ ghostC p q Ψ t u) =
      Parity.koszulSign K ((posLie K p q).ghostPar e) (rowParity p r + rowParity p t + Parity.odd) •
          ghostC p q Ψ r t ⊙ prod (𝕜 := K) (m : ℤ) ((hookGhosts p q Ψ).b e) (ghostC p q Ψ t u) +
        if e.1 = (r, t) ∧ m = 0 then (posLie K p q).s e • ghostC p q Ψ t u else 0 := by
    by_cases h : 0 < deg q (r, t)
    · have h4 : (e.1 = (r, t)) = (e = ⟨(r, t), h⟩) := propext ⟨fun h5 => Subtype.ext h5, congrArg Subtype.val⟩
      rw [show ghostC p q Ψ r t = (hookGhosts p q Ψ).c ⟨(r, t), h⟩ from dite_eq_left h]
      simp only [h4]
      exact (hookGhosts p q Ψ).b_c_normal e ⟨(r, t), h⟩ m _
    · rw [show ghostC p q Ψ r t = 0 from dite_eq_right h, map_zero, LinearMap.zero_apply, LinearMap.zero_apply,
        map_zero, smul_zero, zero_add, ite_eq_right fun h2 : e.1 = (r, t) ∧ m = 0 => h (h2.1 ▸ e.2)]
  rw [h3, b_ghostC]
  by_cases hm : m = 0
  · simp only [hm, and_true, ite_true, h1, h2, ite_and]
    congr 1
    split_ifs
    · rw [map_smul, prod_vac_neg_one, smul_smul]
    · rw [map_zero, smul_zero]
    · rw [map_zero, smul_zero]
  · simp [hm]

/-- The sum of the ghosts `c^i` with the coefficients of `E_ru` in the brackets `[E_e, E_i]`. -/
private theorem sum_f_ghostC (e : Row n I × Row n I) (r u : Row n I) :
    ∑ i : Pos I q, (gl K (rowParity (n := n) p)).f e i.1 (r, u) • (hookGhosts p q Ψ).c i =
      (if e.1 = r then ghostC p q Ψ e.2 u else 0) - (if e.2 = u then
        Parity.koszulSign K (rowParity p e.1 + rowParity p e.2) (rowParity p r + rowParity p e.1) • ghostC p q Ψ r e.1
          else 0) := by
  obtain ⟨j, k⟩ := e
  have h1 : ∑ x : Row n I × Row n I, Cohomology.GlSuper.m K (j, k) x (r, u) • ghostC p q Ψ x.1 x.2 =
      if j = r then ghostC p q Ψ k u else 0 := by
    rw [Finset.sum_eq_single (k, u)]
    · by_cases h : j = r <;> simp [Cohomology.GlSuper.m, h]
    · intro x _ hx
      rw [Cohomology.GlSuper.m, ite_eq_right fun h => hx (Prod.ext h.1.symm h.2.2), zero_smul]
    · exact fun h => absurd (Finset.mem_univ _) h
  have h2 : ∑ x : Row n I × Row n I, (glSign K (rowParity p) (j, k) x *
      Cohomology.GlSuper.m K x (j, k) (r, u)) • ghostC p q Ψ x.1 x.2 = if k = u then
        Parity.koszulSign K (rowParity p j + rowParity p k) (rowParity p r + rowParity p j) • ghostC p q Ψ r j
          else 0 := by
    rw [Finset.sum_eq_single (r, j)]
    · by_cases h : k = u
      · subst h
        simp only [Cohomology.GlSuper.m, and_self, ite_true, mul_one]
        rfl
      · simp [Cohomology.GlSuper.m, h]
    · intro x _ hx
      rw [Cohomology.GlSuper.m, ite_eq_right fun h => hx (Prod.ext h.2.1 h.1), mul_zero, zero_smul]
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [sum_ghostC p q Ψ (fun x w => (gl K (rowParity (n := n) p)).f (j, k) x (r, u) • w) fun x => smul_zero _,
    ← h1, ← h2, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ => sub_smul _ _ _

omit [Algebra ℚ K] in
private theorem sign_one (a b c : Parity) : Parity.koszulSign K (a + b) (a + b) *
    Parity.koszulSign K (a + b) (a + c) = Parity.koszulSign K (a + b) (b + c + Parity.odd) *
      Parity.koszulSign K (a + b) (a + b) := by
  cases a <;> cases b <;> cases c <;> simp

omit [Algebra ℚ K] in
private theorem sign_two (a b c : Parity) : Parity.koszulSign K (a + b) (a + b) *
      Parity.koszulSign K (a + b) (c + b) * Parity.koszulSign K (a + b) (c + a) +
    Parity.koszulSign K (c + a) (a + b + Parity.odd) * (Parity.koszulSign K (a + b + Parity.odd) (c + a + Parity.odd) *
      Parity.koszulSign K (a + b) (a + b)) = 0 := by
  cases a <;> cases b <;> cases c <;> simp

/-- **The BRST operator on the ghosts `c`**: the dual of the bracket of `𝔪`. In the sum `t` runs over the rows with
`col r < col t < col u`. -/
theorem Q_ghostC (r u : Row n I) : (hookMatter p q Ψ).Q (ghostC p q Ψ r u) =
    -∑ t, Parity.koszulSign K (rowParity p r + rowParity p t) (rowParity p t + rowParity p u + .odd) •
      ghostC p q Ψ r t ⊙ ghostC p q Ψ t u := by
  by_cases h : 0 < deg q (r, u)
  · -- both sides have the ghost number two, and their images under the modes `b_e₍ₘ₎`, `m ≥ 0`, agree
    refine sub_eq_zero.mp ((hookGhosts p q Ψ).detect (hookGhosts_positive p q Ψ) (d := 1) ?_ fun e m => ?_)
    · simp only [map_sub, map_neg, map_sum, map_smul, (hookMatter p q Ψ).num_Q, (hookGhosts p q Ψ).num_prod, num_ghostC,
        ← two_smul K, smul_comm _ (2 : K), ← Finset.smul_sum]
      push_cast
      rw [smul_sub, smul_neg]
    · rw [map_sub, show ghostC p q Ψ r u = (hookGhosts p q Ψ).c ⟨(r, u), h⟩ from dite_eq_left h,
        (hookMatter p q Ψ).b_Q_c]
      change (if m = 0 then _ • ∑ i : Pos I q, (gl K (rowParity (n := n) p)).f e.1 i.1 (r, u) • (hookGhosts p q Ψ).c i
        else 0) - _ = 0
      rw [sum_f_ghostC]
      simp only [map_neg, map_sum, map_smul, b_ghostC_ghostC]
      by_cases hm : m = 0
      · obtain ⟨⟨j, k⟩, he⟩ := e
        simp only [hm, ite_true, smul_add, smul_ite, smul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq,
          Finset.mem_univ, sub_neg_eq_add, smul_smul, smul_sub]
        have h1 : j = r → (posLie K p q).s ⟨(j, k), he⟩ * (posLie K p q).ε ⟨(j, k), he⟩ ⟨(r, u), h⟩ =
            Parity.koszulSign K (rowParity p r + rowParity p k) (rowParity p k + rowParity p u + Parity.odd) *
              (posLie K p q).s ⟨(j, k), he⟩ := by
          rintro rfl
          exact sign_one _ _ _
        have h2 : k = u → (posLie K p q).s ⟨(j, k), he⟩ * (posLie K p q).ε ⟨(j, k), he⟩ ⟨(r, u), h⟩ *
              Parity.koszulSign K (rowParity p j + rowParity p k) (rowParity p r + rowParity p j) +
            Parity.koszulSign K (rowParity p r + rowParity p j) (rowParity p j + rowParity p u + Parity.odd) *
              (Parity.koszulSign K ((posLie K p q).ghostPar ⟨(j, k), he⟩) (rowParity p r + rowParity p j + Parity.odd) *
                (posLie K p q).s ⟨(j, k), he⟩) = 0 := by
          rintro rfl
          exact sign_two _ _ _
        by_cases h3 : j = r <;> by_cases h4 : k = u
        · simp only [ite_eq_left h3, ite_eq_left h4]
          linear_combination (norm := module) -(h1 h3 • ghostC p q Ψ k u) + h2 h4 • ghostC p q Ψ r j
        · simp only [ite_eq_left h3, ite_eq_right h4]
          linear_combination (norm := module) -(h1 h3 • ghostC p q Ψ k u)
        · simp only [ite_eq_right h3, ite_eq_left h4]
          linear_combination (norm := module) h2 h4 • ghostC p q Ψ r j
        · simp only [ite_eq_right h3, ite_eq_right h4, sub_zero, add_zero]
      · simp [hm]
  · -- there is no row between the columns of `r` and `u`
    rw [show ghostC p q Ψ r u = 0 from dite_eq_right h, map_zero, eq_comm, neg_eq_zero]
    refine Finset.sum_eq_zero fun t _ => ?_
    by_cases h1 : 0 < deg q (r, t)
    · have h2 : ¬ 0 < deg q (t, u) := fun h2 => h (by unfold deg at h1 h2 ⊢; dsimp only at h1 h2 ⊢; omega)
      rw [show ghostC p q Ψ t u = 0 from dite_eq_right h2, map_zero, smul_zero]
    · rw [show ghostC p q Ψ r t = 0 from dite_eq_right h1, map_zero, LinearMap.zero_apply, smul_zero]

end W1Infinity.BRST.Hook
