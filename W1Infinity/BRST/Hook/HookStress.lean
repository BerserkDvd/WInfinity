module

public import W1Infinity.BRST.Hook.HatCharge
public import W1Infinity.BRST.Hook.PositiveTrace
public import W1Infinity.BRST.MatterStress

import W1Infinity.BRST.Hook.GhostEnergy
import W1Infinity.BRST.Hook.HattedCharge
import W1Infinity.BRST.Cohomology.ShiftedStress
import W1Infinity.BRST.Hook.TraceForm
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The conformal vector of the Drinfeld–Sokolov complex

Let `HookComplex p q Ψ = V^Ψ(𝔤𝔩(M+n|L)) ⊗ ghosts(𝔪)` be the BRST complex of the Drinfeld–Sokolov reduction. The rows of
the block are numbered `0, …, n-1`. Let `x₀` be the diagonal matrix with the entries `(n-1)/2 - i` in the rows of the
block and zero in the rows of `I` (`dynkin`). It defines the Dynkin grading of the nilpotent element `f = ∑ E_{i+1,i}`:
`[x₀, f] = -f`. For `Ψ ≠ 0` the conformal vector of the complex is (`hookStress`)

    ω = 1/(2Ψ) ∑ (-1)^{|s|} E_rs E_sr - ∑_a b_a ∂c^a + ∂ ∑_i ((n-1)/2 - i) Ê_ii.

This is the sum of the Sugawara vector of the currents, of the conformal vector of the ghosts for the weights one of `b`
and zero of `c`, and of the derivative of a current. The hatted current `Ê_rs` is the sum of `E_rs` and of a bilinear in
the ghosts (`hat`). This file contains the products of the hatted currents and of the ghosts `b` with `ω`, and two
consequences. That `ω` is a conformal vector is proved in `HookVirasoro`.

* `hat_hookStress`, `b_hookStress`: the products `Ê_x₍ₘ₎ω` and `b_a₍ₘ₎ω`, `m ≥ 0`. If `x₀` has the entries `x₀(r)`, then
  the weight of `Ê_rs` is `1 - x₀(r) + x₀(s)`, and `b_a` has the same weight as `E_a`.
* `Q_hookStress`: `Qω = 0`. So `ω` defines an element of the reduction.
* `inner_hookStress`: the currents `Ê_ab`, `a, b ∈ I`, of `𝔤𝔩(M|L)` are primary fields of the weight one for `ω`.

*The choice of the shift.* In `Reduction` the conformal weights are defined with the columns, such that `Ê_rs` has the
weight `1 + col r - col s` (`hookWeight`). This corresponds to the diagonal matrix with the entries `(n-1)/2 - col r`,
which differs from `x₀` by the constant `(n-1)/2 - q` on the rows of `I`. So the two gradings agree on the fields that
have the charge zero for `∑_a E_aa` (`StressWeight`). For `ω` one needs `x₀`: if one adds a constant to the entries on
the rows of `I`, then `ω` remains closed, but for `Ψ ≠ 1` the currents of `𝔤𝔩(M|L)` are no longer primary. The double
pole of `Ê_aa` with the current of `x₀` has to cancel the contribution of the ghosts to the triple pole of `Ê_aa` with
`ω`. This contribution is given by the supertrace of `ad E_aa` on `𝔪` (`posStr`), which is equal to
`(-1)^{|a|} (n - 1 - 2q)`. The double pole of `Ê_aa` with `Ê_qq` is `(-1)^{|a|}`, so the entry `(n-1)/2 - q` of `x₀` in
the row `q` of the block is the right one.

*Proof of `Qω = 0`.* The vector `Qω` has the ghost number one, so it is enough to show that the modes `b_a₍ₘ₎`, `m ≥ 0`,
annihilate it (`GhostFields.detect`). By the Cartan relation this means that `Q(b_a₍ₘ₎ω) = J_a₍ₘ₎ω` for the total
currents `J_a = Qb_a = Ê_a + χ_a`. By the formulas for the products both sides are the same multiple of `∂J_a` for
`m = 0` and of `J_a` for `m = 1`, and they vanish for `m ≥ 2`. The constant `χ_a` is different from zero only for the
matrix units `E_{i,i+1}`. They have the weight zero, so the constant does not contribute.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE
open W1Infinity.VOA.CosetInvariants (tensorInlHom tensorInrHom)
open Cohomology (GhostFields matrixCurrent_Ω)
open Cohomology.GlSuper (gl)

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} (p : I → Parity)
  (q : Fin n) (Ψ : K)

/-! ### The definition -/

variable (K) in
/-- **The diagonal matrix `x₀`** of the Dynkin grading: it has the entries `(n-1)/2, (n-3)/2, …, -(n-1)/2` in the rows
of the block and zero in the rows of `I`. -/
def dynkin : Row n I → K := Sum.elim (fun i => ((n : K) - 1) / 2 - (i : ℕ)) fun _ => 0

/-- **The hatted current of the matrix `x₀`**, that is `∑_i ((n-1)/2 - i) Ê_ii`. -/
def gradingCurrent : HookComplex p q Ψ := ∑ r : Row n I, dynkin K r • hat p q Ψ (r, r)

/-- **The conformal vector of the Drinfeld–Sokolov complex**, for `Ψ ≠ 0`: the sum of the Sugawara vector of
`V^Ψ(𝔤𝔩(M+n|L))`, of the conformal vector `-∑ b_a ∂c^a` of the ghosts, and of the derivative of the current
`∑_i ((n-1)/2 - i) Ê_ii`. -/
def hookStress : HookComplex p q Ψ :=
  tensorInlHom (𝕜 := K) (glStress (rowParity (n := n) p) Ψ) + (hookGhosts p q Ψ).Ω + T (𝕜 := K) (gradingCurrent p q Ψ)

/-! ### The products of the hatted currents with the conformal vector -/

/-- The conformal vector of the ghosts in the complex is the image of the conformal vector of the algebra of the
ghosts. -/
theorem hookGhosts_Ω : (hookGhosts p q Ψ).Ω = tensorInrHom (𝕜 := K) (Cohomology.ghostFields (posLie K p q)).Ω := by
  simp only [GhostFields.Ω, map_neg, map_sum, VertexAlgHom.map_prod, VertexAlgHom.map_T]
  rfl

/-- The products of the hatted currents with the current of `x₀`. -/
theorem hat_gradingCurrent (x : Row n I × Row n I) (m : ℕ) :
    prod (𝕜 := K) (m : ℤ) (hat p q Ψ x) (gradingCurrent p q Ψ) =
      if m = 0 then (dynkin K x.2 - dynkin K x.1) • hat p q Ψ x else if m = 1 then
        (∑ r, dynkin K r * hatForm p q Ψ x (r, r)) • vac (𝕜 := K) else 0 := by
  have hd : ∀ r : Row n I, deg q (r, r) ≤ 0 := fun r => (sub_self _).le
  rw [gradingCurrent, map_sum]
  simp only [map_smul]
  rcases m with _ | m
  · have h1 : ∀ r : Row n I, prod (𝕜 := K) 0 (hat p q Ψ x) (hat p q Ψ (r, r)) =
        (if x.2 = r then hat p q Ψ x else 0) - if r = x.1 then hat p q Ψ x else 0 := fun r => by
      -- the operator `ad E_rr` maps `𝔪` to itself
      have h2 : Hatted.lowerMatrix (gl K (rowParity (n := n) p)) (deg q) x (r, r) = fun _ _ => 0 :=
        funext fun k => funext fun l => Finset.sum_eq_zero fun i _ => by
          split_ifs with h
          · have h3 : (gl K (rowParity (n := n) p)).f (r, r) k.1 i = 0 := by
              by_contra h4
              have h5 := deg_of_ne_zero p q h4
              have h6 := k.2
              rw [show deg q ((r, r) : Row n I × Row n I) = 0 from sub_self _] at h5
              omega
            rw [h3, zero_mul]
          · rfl
      have h3 : (hookGhosts p q Ψ).matrixCurrent ((gl K (rowParity (n := n) p)).par x +
          (gl K (rowParity (n := n) p)).par (r, r)) (fun _ _ => 0) = 0 := by simp [GhostFields.matrixCurrent]
      have h4 := (hookData p q Ψ).hat_zero_general x (y := (r, r)) (hd r)
      rw [h2] at h4
      refine h4.trans ?_
      rw [show (hookData p q Ψ).F.matrixCurrent _ _ = 0 from h3, sub_zero,
        Cohomology.GlSuper.sum_bracket K (rowParity (n := n) p) x (r, r) (hookData p q Ψ).hat,
        glSign_comm, glSign_of_eq _ rfl, one_smul]
      refine congrArg₂ _ ?_ ?_
      · by_cases h : x.2 = r
        · subst h; rfl
        · rw [ite_eq_right h, ite_eq_right h]
      · by_cases h : r = x.1
        · subst h; rfl
        · rw [ite_eq_right h, ite_eq_right h]
    rw [Nat.cast_zero, ite_eq_left rfl]
    simp only [h1, smul_sub, smul_ite, smul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, sub_smul]
  · rw [ite_eq_right (Nat.succ_ne_zero m)]
    refine (Finset.sum_congr rfl fun r _ => congrArg _
      ((hookData p q Ψ).hat_pos x (r, r) (m + 1) (Nat.le_add_left 1 m))).trans ?_
    by_cases hm : m + 1 = 1
    · simp only [hm, ite_true, smul_smul, ← Finset.sum_smul]
      rfl
    · simp only [hm, ite_false, smul_zero, Finset.sum_const_zero]

variable {Ψ} (h0 : Ψ ≠ 0)

include h0 in
/-- The products of the hatted currents with the sum `ω'` of the Sugawara vector and of the conformal vector of the
ghosts: `Ê_x₍₁₎ω' = Ê_x` and `Ê_x₍₂₎ω' = -str_𝔪(ad x)|0⟩`, and `Ê_x₍ₘ₎ω' = 0` for all other `m ≥ 0`. -/
theorem hat_unshifted (x : Row n I × Row n I) (m : ℕ) : prod (𝕜 := K) (m : ℤ) (hat p q Ψ x)
    (tensorInlHom (𝕜 := K) (glStress (rowParity (n := n) p) Ψ) + (hookGhosts p q Ψ).Ω) =
      if m = 1 then hat p q Ψ x else if m = 2 then -posStr K p q x • vac (𝕜 := K) else 0 := by
  have h1 : prod (𝕜 := K) (m : ℤ) (hookCurr p q Ψ x) (tensorInlHom (𝕜 := K) (glStress (rowParity (n := n) p) Ψ)) =
      if m = 1 then hookCurr p q Ψ x else 0 := by
    have h := (vglCurrents (rowParity (n := n) p) Ψ).X_Ω (levelInverse _ h0)
        (Cohomology.GlSuper.isShift_glForm _ _ Ψ) x m
    rw [← glStress_eq _ h0] at h
    rw [hookCurr, ← VertexAlgHom.map_prod]
    refine (congrArg _ h).trans ?_
    split_ifs
    · rfl
    · exact map_zero _
  have h2 : prod (𝕜 := K) (m : ℤ) (hookCurr p q Ψ x) (hookGhosts p q Ψ).Ω = 0 := by
    rw [hookGhosts_Ω]
    exact W1Infinity.VOA.CosetInvariants.tensor_prod_left_right_nonneg (Int.natCast_nonneg m) _ _
  have h3 : prod (𝕜 := K) (m : ℤ) ((hookGhosts p q Ψ).matrixCurrent ((gl K (rowParity (n := n) p)).par x)
      (Hatted.posMatrix (gl K (rowParity p)) (deg q) x))
        (tensorInlHom (𝕜 := K) (glStress (rowParity (n := n) p) Ψ)) = 0 :=
    (hookGhosts p q Ψ).matrixCurrent_eq_zero _ _
      (fun a k => Cohomology.prod_inr_inl ((Cohomology.ghostFields (posLie K p q)).b_par a) _ k)
      (fun a k => Cohomology.prod_inr_inl ((Cohomology.ghostFields (posLie K p q)).c_par a) _ k) m
  rw [show hat p q Ψ x = hookCurr p q Ψ x + (hookGhosts p q Ψ).matrixCurrent ((gl K (rowParity (n := n) p)).par x)
    (Hatted.posMatrix (gl K (rowParity p)) (deg q) x) from rfl, map_add, map_add, LinearMap.add_apply,
    LinearMap.add_apply, h1, h2, h3, matrixCurrent_Ω, add_zero, zero_add]
  by_cases h5 : m = 1
  · simp only [h5, ite_true]
  · simp only [h5, ite_false, zero_add]
    rfl

include h0 in
/-- **The products of the hatted currents with the conformal vector.** The weight of `Ê_rs` is `1 - x₀(r) + x₀(s)`. In
general there is a triple pole. -/
theorem hat_hookStress (x : Row n I × Row n I) (m : ℕ) : prod (𝕜 := K) (m : ℤ) (hat p q Ψ x) (hookStress p q Ψ) =
    if m = 0 then (dynkin K x.2 - dynkin K x.1) • T (𝕜 := K) (hat p q Ψ x) else if m = 1 then
      (1 + dynkin K x.2 - dynkin K x.1) • hat p q Ψ x else if m = 2 then
        (2 * ∑ r, dynkin K r * hatForm p q Ψ x (r, r) - posStr K p q x) • vac (𝕜 := K) else 0 := by
  rw [hookStress, map_add, hat_unshifted p q h0, Cohomology.prod_T_right, hat_gradingCurrent]
  rcases m with _ | m
  · simp
  rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by push_cast; ring, hat_gradingCurrent, ite_eq_right (Nat.succ_ne_zero m)]
  rcases m with _ | _ | m
  · simp only [zero_add, ite_true, zero_ne_one, ite_false, map_smul, T_vac, smul_zero, one_ne_zero, Nat.cast_one,
      Int.cast_one]
    module
  · simp
    module
  · simp

/-! ### The products of the ghosts with the conformal vector -/

/-- **The products of the ghosts `b` with the conformal vector.** The weight of `b_a` is the weight
`1 - x₀(r) + x₀(s)` of the matrix unit `a = E_rs`. -/
theorem b_hookStress (a : Pos I q) (m : ℕ) :
    prod (𝕜 := K) (m : ℤ) ((hookGhosts p q Ψ).b a) (hookStress p q Ψ) =
      if m = 0 then (dynkin K a.1.2 - dynkin K a.1.1) • T (𝕜 := K) ((hookGhosts p q Ψ).b a) else if m = 1 then
        (1 + dynkin K a.1.2 - dynkin K a.1.1) • (hookGhosts p q Ψ).b a else 0 := by
  have h1 : ∀ m : ℕ, prod (𝕜 := K) (m : ℤ) ((hookGhosts p q Ψ).b a) (gradingCurrent p q Ψ) =
      if m = 0 then (dynkin K a.1.2 - dynkin K a.1.1) • (hookGhosts p q Ψ).b a else 0 := fun m => by
    have h2 : ∀ r : Row n I, prod (𝕜 := K) (m : ℤ) ((hookGhosts p q Ψ).b a) (hat p q Ψ (r, r)) = if m = 0 then
        ((if a.1.2 = r then 1 else 0) - (if r = a.1.1 then 1 else 0) : K) • (hookGhosts p q Ψ).b a else 0 := fun r => by
      have h3 : ∀ l : Row n I × Row n I, (gl K (rowParity (n := n) p)).f a.1 (r, r) l =
          (if a.1.2 = r ∧ a.1.1 = l.1 ∧ r = l.2 then 1 else 0) - (if r = a.1.1 ∧ r = l.1 ∧ a.1.2 = l.2 then 1 else 0) :=
        fun l => by
          change Cohomology.GlSuper.m K _ _ _ - glSign K _ _ _ * Cohomology.GlSuper.m K _ _ _ = _
          rw [glSign_comm, glSign_of_eq _ rfl, one_mul]
          rfl
      refine ((hookData p q Ψ).b_hat (r, r) a m).trans (if_congr Iff.rfl ?_ rfl)
      rw [Finset.sum_eq_single a (fun l _ hl => ?_) fun h => absurd (Finset.mem_univ a) h, h3]
      · exact congrArg (· • (hookGhosts p q Ψ).b a) (congrArg₂ (· - ·)
          (if_congr ⟨fun h => h.1, fun h => ⟨h, rfl, h.symm⟩⟩ rfl rfl)
          (if_congr ⟨fun h => h.1, fun h => ⟨h, h, rfl⟩⟩ rfl rfl))
      · rw [h3, ite_eq_right fun h => hl (Subtype.ext (Prod.ext h.2.1.symm (h.1.trans h.2.2).symm)),
          ite_eq_right fun h => hl (Subtype.ext (Prod.ext (h.1.symm.trans h.2.1).symm h.2.2.symm)), sub_zero, zero_smul]
    rw [gradingCurrent, map_sum]
    simp only [map_smul, h2]
    by_cases hm : m = 0
    · simp only [hm, ite_true, smul_smul, ← Finset.sum_smul, mul_sub, mul_ite, mul_one, mul_zero,
        Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ]
    · simp [hm]
  have h2 : prod (𝕜 := K) (m : ℤ) ((hookGhosts p q Ψ).b a)
      (tensorInlHom (𝕜 := K) (glStress (rowParity (n := n) p) Ψ)) = 0 :=
    Cohomology.prod_inr_inl ((Cohomology.ghostFields (posLie K p q)).b_par a) _ m
  rw [hookStress, map_add, map_add, h2, (hookGhosts p q Ψ).b_Ω, Cohomology.prod_T_right, h1]
  rcases m with _ | m
  · simp
  rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by push_cast; ring, h1]
  rcases m with _ | m
  · simp
    module
  · simp

variable (Ψ) in
/-- The conformal vector has the ghost number zero. -/
theorem num_hookStress : (hookGhosts p q Ψ).num (hookStress p q Ψ) = 0 := by
  have hT : ∀ x : HookComplex p q Ψ, (hookGhosts p q Ψ).num x = 0 → (hookGhosts p q Ψ).num (T (𝕜 := K) x) = 0 :=
    fun x hx => by
      rw [← prod_neg_two_vac, GhostFields.num_prod, hx, map_zero, LinearMap.zero_apply, zero_add,
        (hookGhosts p q Ψ).num_eq_zero (fun _ m => prod_vac_nonneg _ _ (Int.natCast_nonneg m))
          fun _ m => prod_vac_nonneg _ _ (Int.natCast_nonneg m), map_zero]
  have h1 : (hookGhosts p q Ψ).num (hookGhosts p q Ψ).Ω = 0 := by
    rw [GhostFields.Ω, map_neg, map_sum, Finset.sum_eq_zero fun a _ => ?_, neg_zero]
    rw [GhostFields.num_prod, GhostFields.num_b, GhostFields.num_T_c, map_neg, LinearMap.neg_apply, neg_add_cancel]
  have h2 : (hookGhosts p q Ψ).num (gradingCurrent p q Ψ) = 0 := by
    rw [gradingCurrent, map_sum]
    exact Finset.sum_eq_zero fun r _ => by
      rw [map_smul]; exact (congrArg _ ((hookData p q Ψ).num_hat (r, r))).trans (smul_zero _)
  rw [hookStress, map_add, map_add, h1, hT _ h2, add_zero, add_zero]
  exact (hookGhosts p q Ψ).num_eq_zero
    (fun a m => Cohomology.prod_inr_inl ((Cohomology.ghostFields (posLie K p q)).b_par a) _ m)
    fun a m => Cohomology.prod_inr_inl ((Cohomology.ghostFields (posLie K p q)).c_par a) _ m

/-! ### The conformal vector is closed -/

omit [Fintype I] [DecidableEq I] [Algebra ℚ K] in
/-- The matrix units on which the character of `𝔪` is not zero have the weight zero. -/
private theorem weight_mul_character (x : Row n I × Row n I) :
    (1 + dynkin K x.2 - dynkin K x.1) * character K x = 0 := by
  obtain ⟨i | a, j | b⟩ := x
  · by_cases h : (i : ℕ) + 1 = j
    · refine mul_eq_zero_of_left ?_ _
      simp only [dynkin, Sum.elim_inl, ← h]
      push_cast
      ring
    · exact mul_eq_zero_of_right _ (ite_eq_right h)
  · exact mul_zero _
  · exact mul_zero _
  · exact mul_zero _

omit [Algebra ℚ K] in
/-- For the matrix units of positive degree there is no triple pole. -/
private theorem triple_pos (a : Pos I q) :
    2 * ∑ r, dynkin K r * hatForm p q Ψ a.1 (r, r) - posStr K p q a.1 = 0 := by
  have h : a.1.1 ≠ a.1.2 := fun h => by
    have := a.2
    unfold deg at this
    rw [h, sub_self] at this
    exact lt_irrefl _ this
  rw [show a.1 = (a.1.1, a.1.2) from rfl, posStr_eq, ite_eq_right h, sub_zero, Finset.sum_eq_zero fun r _ => ?_,
    mul_zero]
  rw [hatForm_pos p q Ψ (sub_self _).le a, ite_eq_right fun e => h (by rw [e]), mul_zero]

include h0 in
/-- **The conformal vector is closed**: the BRST operator of the Drinfeld–Sokolov reduction annihilates it. -/
theorem Q_hookStress : (hookMatter p q Ψ).Q (hookStress p q Ψ) = 0 := by
  refine (hookGhosts p q Ψ).detect (hookGhosts_positive p q Ψ) (d := 0) ?_ fun a m => ?_
  · rw [(hookMatter p q Ψ).num_Q, num_hookStress, map_zero, zero_add]; simp
  have ht : (hookMatter p q Ψ).tot a = hat p q Ψ a.1 + character K a.1 • vac (𝕜 := K) :=
    (hookData p q Ψ).tot_eq (hookMatter p q Ψ) (fun _ => rfl) a
  have hQT : ∀ x, (hookMatter p q Ψ).Q (T (𝕜 := K) x) = T (𝕜 := K) ((hookMatter p q Ψ).Q x) := fun x => by
    rw [Cohomology.MatterCurrents.Q, Cohomology.prod_T_right, Int.cast_zero, zero_smul, add_zero]
  rw [(hookMatter p q Ψ).cartan, b_hookStress, ht, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
    vac_prod_ne _ _ (by omega), smul_zero, add_zero, hat_hookStress p q h0, triple_pos, neg_add_eq_zero]
  congr 1
  rcases m with _ | _ | m
  · simp only [ite_true, map_smul, hQT, (hookMatter p q Ψ).Q_b, ht, map_add, T_vac, smul_zero, add_zero]
  · simp only [zero_add, one_ne_zero, ite_false, ite_true, map_smul, (hookMatter p q Ψ).Q_b, ht, smul_add, smul_smul,
      weight_mul_character, zero_smul, add_zero]
  · simp

/-! ### The currents of `𝔤𝔩(M|L)` -/

omit [Algebra ℚ K] in
/-- The double pole of the hatted current of a matrix unit of degree zero with the hatted current `Ê_rr`. -/
theorem hatForm_diag (r x y : Row n I) (h : deg q (x, y) = 0) : hatForm p q Ψ (x, y) (r, r) =
    if col q x = col q r then (Ψ - columnDim p q (col q x)) * strForm (rowParity (n := n) p) (x, y) (r, r) +
      strace (rowParity (n := n) p) (x, y) * strace (rowParity (n := n) p) (r, r) else 0 := by
  rw [hatForm_eq_columnForm p q Ψ h.le (sub_self _).le, columnForm]
  exact if_congr ⟨fun h => h.2.2, fun h' => ⟨h, sub_self _, h'⟩⟩ rfl rfl

include h0 in
/-- **The currents of `𝔤𝔩(M|L)` are primary fields of the weight one** for the conformal vector `ω` of the complex:
`Ê_ab₍₁₎ω = Ê_ab`, and `Ê_ab₍ₘ₎ω = 0` for all other `m ≥ 0`. -/
theorem inner_hookStress (a b : I) (m : ℕ) :
    prod (𝕜 := K) (m : ℤ) (hat p q Ψ (.inr a, .inr b)) (hookStress p q Ψ) =
      if m = 1 then hat p q Ψ (.inr a, .inr b) else 0 := by
  have : CharZero K := algebraRat.charZero K
  -- the double pole with the current of `x₀` cancels the supertrace
  have h1 : 2 * ∑ r, dynkin K r * hatForm p q Ψ (.inr a, .inr b) (r, r) - posStr K p q (.inr a, .inr b) = 0 := by
    have h2 : ∀ i : Fin n, hatForm p q Ψ (.inr a, .inr b) (.inl i, .inl i) =
        if q = i then (strace p (a, b) : K) else 0 := fun i => by
      rw [hatForm_diag p q (.inl i) (.inr a) (.inr b) (sub_self _)]
      refine if_congr Iff.rfl ?_ rfl
      simp [strForm, strace, rowParity, sgn]
    rw [Fintype.sum_sum_type]
    simp only [dynkin, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero, h2, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [posStr_eq, sideDim_eq, strace]
    simp only [Sum.inr.injEq]
    by_cases h : a = b
    · simp only [h, ite_true, col, rowParity, Sum.elim_inr, lt_irrefl, ite_false, sub_self, mul_zero, add_zero]
      field_simp
      ring
    · simp [h]
  rw [hat_hookStress p q h0, h1]
  rcases m with _ | _ | m <;> simp [dynkin]

end W1Infinity.BRST.Hook
