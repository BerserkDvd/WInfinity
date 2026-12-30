module

public import RectangularW.Reduction.Basic

import RectangularW.Reduction.GhostEnergy
import RectangularW.Reduction.Hat
import VertexAlgebraTools.AffineAlgebras.ShiftedConformalVectors
import VertexAlgebraTools.BRST.DrinfeldSokolovCharge
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The conformal vector of the Drinfeld–Sokolov complex

Let `RectComplex p L Ψ = V^Ψ(𝔤) ⊗ ghosts(𝔪)` be the BRST complex of the Drinfeld–Sokolov reduction for the nilpotent
matrix `f = ∑ E_{(i+1,a),(i,a)}`. Let `x₀` be the diagonal matrix with the entry `(L-1)/2 - i` in the row `(i, a)`
(`dynkin`). Then `[x₀, E_rs] = deg(E_rs) E_rs` with `deg E_rs = col s - col r`. In particular `[x₀, f] = -f`. Let
`𝕜` be a field that contains `ℚ`. For `Ψ ≠ 0` let (`rectStress`)

    ω = 1/(2Ψ) ∑_{r,s} (-1)^{|s|} E_rs E_sr - ∑_{a ∈ 𝔪} b_a ∂c^a + ∂ ∑_r x₀(r) Ê_rr.

This is the sum of the Sugawara vector of the currents, of the conformal vector of the ghosts for the weights one of
`b` and zero of `c`, and of the derivative of the hatted current of `x₀`. Since `Ê_{x₀} = x₀ + ∑_a deg(a) b_a c^a`, it
is also the sum of the Sugawara vector, of `∂x₀`, and of the conformal vector of the ghosts for which `b_a` has the
weight `1 - deg a` and `c^a` the weight `deg a`. In this form it is defined for simple Lie superalgebras in Kac, Roan
and Wakimoto, arXiv:math-ph/0302015, (2.5).

* `num_rectStress`: `ω` has the ghost number zero.
* `Q_rectStress`: `Qω = 0`. So `ω` defines an element `[ω]` of the reduction.

It is not proved here that `ω` is a conformal vector of the complex. If all elements of `I` are even, then `[ω]` is a
conformal vector of the reduction. This is proved in the file `RectangularW.Reduction.StressRepresentative`. For `I`
with odd elements this library does not prove it.

*Proof of `Qω = 0`.* The vector `Qω` has the ghost number one, so it is enough to show that the modes `b_a₍ₘ₎`, `m ≥ 0`,
annihilate it (`GhostFields.detect`). By the Cartan relation this means that `Q(b_a₍ₘ₎ω) = J_a₍ₘ₎ω` for the total
currents `J_a = Qb_a = Ê_a + χ_a`, where `χ` is the character of `𝔪`. The ghost `b_a` and the hatted current `Ê_a` have
the same conformal weight `1 - deg a`:

    b_a₍₀₎ω = -deg(a) ∂b_a,      b_a₍₁₎ω = (1 - deg a) b_a,      b_a₍ₘ₎ω = 0   for m ≥ 2,

and the same formulas hold for `Ê_a`. For `m = 0` both sides of the equation are equal to `-deg(a) ∂Ê_a`. For `m = 1`
the left side is `(1 - deg a)(Ê_a + χ_a)` and the right side is `(1 - deg a) Ê_a`. They agree, because `χ_a` is
different from zero only if `deg a = 1`. For `m ≥ 2` both sides vanish.
-/

@[expose] public section

noncomputable section

namespace RectangularW.Reduction

open VertexAlgebraTools VertexSuperAlgebra LinearOPE
open GeneralLinear (gl glForm glCurrents glInverse isSugawaraForm_glForm diagWt f_diag)

variable {I : Type*} [Fintype I] [DecidableEq I] {𝕜 : Type*} [Field 𝕜] [Algebra ℚ 𝕜] (p : I → Parity) (L : ℕ) (Ψ : 𝕜)

/-! ### The definition -/

variable (𝕜) {L} in
/-- **The diagonal matrix `x₀`** that defines the grading: it has the entry `(L-1)/2 - i` in the row `(i, a)`. -/
def dynkin (r : Row L I) : 𝕜 := ((L : 𝕜) - 1) / 2 - (r.1 : ℕ)

/-- **The hatted current of the matrix `x₀`**, that is `∑_{i,a} ((L-1)/2 - i) Ê_{(i,a),(i,a)}`. -/
def gradingCurrent : RectComplex p L Ψ := ∑ r : Row L I, dynkin 𝕜 r • hat p L Ψ (r, r)

/-- **The conformal vector `ω` of the Drinfeld–Sokolov complex**, for `Ψ ≠ 0`: the sum of the Sugawara vector
`1/(2Ψ) ∑_{r,s} (-1)^{|s|} E_rs E_sr` of the currents, of the conformal vector `-∑ b_a ∂c^a` of the ghosts, and of the
derivative of the current `∑_{i,a} ((L-1)/2 - i) Ê_{(i,a),(i,a)}`. -/
def rectStress : RectComplex p L Ψ :=
  (2 * Ψ)⁻¹ • ∑ r : Row L I, ∑ s : Row L I,
      sgn 𝕜 (p s.2) • prod (𝕜 := 𝕜) (-1) (rectCurr p L Ψ (r, s)) (rectCurr p L Ψ (s, r)) +
    (rectGhosts p L Ψ).Ω + T (𝕜 := 𝕜) (gradingCurrent p L Ψ)

/-! ### The products with the current of `x₀` -/

/-- Let `x₍₁₎ω = x` and `x₍₀₎h = -k x`, and let the other products `x₍ₘ₎ω` and `x₍ₘ₎h`, `m ≥ 0`, vanish. Then `x` has
the conformal weight `1 - k` for the vector `ω + ∂h`. -/
private theorem prod_shift {x ω h : RectComplex p L Ψ} {k : 𝕜}
    (h1 : ∀ m : ℕ, prod (𝕜 := 𝕜) (m : ℤ) x ω = if m = 1 then x else 0)
    (h2 : ∀ m : ℕ, prod (𝕜 := 𝕜) (m : ℤ) x h = if m = 0 then -(k • x) else 0) (m : ℕ) :
    prod (𝕜 := 𝕜) (m : ℤ) x (ω + T (𝕜 := 𝕜) h) =
      if m = 0 then -(k • T (𝕜 := 𝕜) x) else if m = 1 then (1 - k) • x else 0 := by
  rw [map_add, h1, VertexAlgebraTools.prod_T_right, h2]
  rcases m with _ | m
  · simp
  rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by push_cast; ring, h2]
  rcases m with _ | m
  · simp
    module
  · simp

omit [Algebra ℚ 𝕜] in
/-- The coefficients of the bracket `[E_a, x₀] = -deg(a) E_a`. -/
private theorem sum_dynkin_bracket (a l : Row L I × Row L I) :
    ∑ r, dynkin 𝕜 r * (gl 𝕜 (rowParity p L)).f a (r, r) l = if a = l then -(deg a : 𝕜) else 0 := by
  have h : ∀ r : Row L I, (gl 𝕜 (rowParity p L)).f a (r, r) l = if a = l then -(diagWt r a : 𝕜) else 0 := fun r => by
    rw [(gl 𝕜 (rowParity p L)).skew, f_diag, show (gl 𝕜 (rowParity p L)).par (r, r) = Parity.even from
      Parity.add_self _, Parity.koszulSign_even_right]
    split_ifs <;> simp
  simp only [h]
  by_cases hl : a = l
  · simp only [hl, ite_true, diagWt, mul_neg, Finset.sum_neg_distrib, dynkin, deg]
    push_cast
    simp only [mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    ring
  · simp only [hl, ite_false, mul_zero, Finset.sum_const_zero]

/-- The products of the ghosts `b` with the current of `x₀`. -/
private theorem b_gradingCurrent (a : Pos L I) (m : ℕ) :
    prod (𝕜 := 𝕜) (m : ℤ) ((rectGhosts p L Ψ).b a) (gradingCurrent p L Ψ) =
      if m = 0 then -((deg a.1 : 𝕜) • (rectGhosts p L Ψ).b a) else 0 := by
  have h : ∀ r : Row L I, prod (𝕜 := 𝕜) (m : ℤ) ((rectGhosts p L Ψ).b a) (hat p L Ψ (r, r)) = if m = 0 then
      ∑ l : Pos L I, (gl 𝕜 (rowParity p L)).f a.1 (r, r) l.1 • (rectGhosts p L Ψ).b l else 0 := fun r =>
    (rectData p L Ψ).b_hat (r, r) a m
  rw [gradingCurrent, map_sum]
  simp only [map_smul, h]
  by_cases hm : m = 0
  · simp only [hm, ite_true, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, sum_dynkin_bracket, Subtype.val_inj, ite_smul, zero_smul, neg_smul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  · simp [hm]

/-- The products of the hatted currents `Ê_a`, `a ∈ 𝔪`, with the current of `x₀`. -/
private theorem hat_gradingCurrent (a : Pos L I) (m : ℕ) :
    prod (𝕜 := 𝕜) (m : ℤ) (hat p L Ψ a.1) (gradingCurrent p L Ψ) =
      if m = 0 then -((deg a.1 : 𝕜) • hat p L Ψ a.1) else 0 := by
  have hd : ∀ r : Row L I, deg (r, r) ≤ 0 := fun r => (sub_self _).le
  rw [gradingCurrent, map_sum]
  simp only [map_smul]
  rcases m with _ | m
  · have h : ∀ r : Row L I, prod (𝕜 := 𝕜) 0 (hat p L Ψ a.1) (hat p L Ψ (r, r)) =
        ∑ l, (gl 𝕜 (rowParity p L)).f a.1 (r, r) l • hat p L Ψ l := fun r => by
      -- the operator `ad E_rr` maps `𝔪` to itself
      have h1 : DrinfeldSokolov.lowerMatrix (gl 𝕜 (rowParity p L)) deg a.1 (r, r) = fun _ _ => 0 :=
        funext fun k => funext fun l => Finset.sum_eq_zero fun i _ => by
          rw [f_diag]
          split_ifs with h2 h3
          · exact absurd k.2 (not_lt.mpr (h3 ▸ h2))
          · rw [zero_mul]
          · rfl
      refine ((rectData p L Ψ).hat_zero_general a.1 (hd r)).trans ?_
      rw [h1]
      simp only [GhostFields.matrixCurrent, zero_smul, Finset.sum_const_zero, smul_zero, sub_zero]
      rfl
    simp only [Nat.cast_zero, h, ite_true, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, sum_dynkin_bracket, ite_smul, zero_smul, neg_smul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  · -- there are no double poles, because `a` is not a diagonal matrix unit
    rw [ite_eq_right (Nat.succ_ne_zero m)]
    refine Finset.sum_eq_zero fun r _ => ?_
    have h : a.1 ≠ (r, r) := fun h => absurd a.2 (not_lt.mpr (h ▸ hd r))
    refine (congrArg _ ((rectData p L Ψ).hat_pos a.1 (r, r) (m + 1) (Nat.le_add_left 1 m))).trans ?_
    rw [glForm_add_posTrace, hatForm_pos p L Ψ (hd r), ite_eq_right h, zero_smul, ite_self, smul_zero]

/-! ### The products with the conformal vector -/

variable {Ψ} (h0 : Ψ ≠ 0)

/-- The inverse of the form `2Ψ str(xy)`, which defines the Sugawara vector. -/
private abbrev levelInverse : VertexAlgebraTools.InverseForm (glForm 𝕜 (rowParity p L) (2 * Ψ) 0) :=
  glInverse 𝕜 (rowParity p L) (c' := (2 * Ψ)⁻¹) <|
    have : CharZero 𝕜 := algebraRat.charZero 𝕜
    inv_mul_cancel₀ (mul_ne_zero two_ne_zero h0)

/-- The first term of `ω` is the Sugawara vector of the currents. -/
private theorem rectStress_eq : rectStress p L Ψ =
    (glCurrents (rectCurr_hasOPE p L Ψ)).Ω (levelInverse p L h0) + (rectGhosts p L Ψ).Ω +
      T (𝕜 := 𝕜) (gradingCurrent p L Ψ) := by
  rw [rectStress]
  refine congrArg (· + _ + _) (Eq.trans ?_ (Fintype.sum_prod_type _).symm)
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single (s, r), smul_smul]
  · simp only [glInverse, strForm, and_self, ite_true]
    rfl
  · intro x _ hx
    simp only [glInverse, strForm]
    rw [ite_eq_right fun h => hx (Prod.ext h.2 h.1), mul_zero, zero_smul]
  · exact fun h => absurd (Finset.mem_univ _) h

include h0

/-- The ghost `b_a` has the conformal weight `1 - deg a`. -/
private theorem b_rectStress (a : Pos L I) (m : ℕ) :
    prod (𝕜 := 𝕜) (m : ℤ) ((rectGhosts p L Ψ).b a) (rectStress p L Ψ) =
      if m = 0 then -((deg a.1 : 𝕜) • T (𝕜 := 𝕜) ((rectGhosts p L Ψ).b a)) else if m = 1 then
        (1 - deg a.1 : 𝕜) • (rectGhosts p L Ψ).b a else 0 := by
  rw [rectStress_eq p L h0]
  refine prod_shift p L Ψ (fun m => ?_) (b_gradingCurrent p L Ψ a) m
  rw [map_add, (rectGhosts p L Ψ).b_Ω, AffineCurrents.Ω_regular _ _ ((rectGhosts p L Ψ).b_par a)
    fun x n => b_rectCurr p L Ψ a x n, zero_add]

/-- The hatted current `Ê_a`, `a ∈ 𝔪`, has the conformal weight `1 - deg a`. -/
private theorem hat_rectStress (a : Pos L I) (m : ℕ) :
    prod (𝕜 := 𝕜) (m : ℤ) (hat p L Ψ a.1) (rectStress p L Ψ) =
      if m = 0 then -((deg a.1 : 𝕜) • T (𝕜 := 𝕜) (hat p L Ψ a.1)) else if m = 1 then
        (1 - deg a.1 : 𝕜) • hat p L Ψ a.1 else 0 := by
  rw [rectStress_eq p L h0]
  refine prod_shift p L Ψ (fun m => ?_) (hat_gradingCurrent p L Ψ a) m
  have hX := (rectCurr_hasOPE p L Ψ).homog a.1
  set F := rectGhosts p L Ψ
  set X := glCurrents (rectCurr_hasOPE p L Ψ)
  -- the products of the current `E_a`
  have h1 : prod (𝕜 := 𝕜) (m : ℤ) (rectCurr p L Ψ a.1) (X.Ω (levelInverse p L h0)) =
      if m = 1 then rectCurr p L Ψ a.1 else 0 :=
    X.X_Ω (levelInverse p L h0) (isSugawaraForm_glForm 𝕜 (rowParity p L) Ψ) a.1 m
  have h2 : prod (𝕜 := 𝕜) (m : ℤ) (rectCurr p L Ψ a.1) F.Ω = 0 := by
    rw [GhostFields.Ω, map_neg, map_sum, Finset.sum_eq_zero fun i _ => ?_, neg_zero]
    rw [super_modes_comm hX (F.b_par i) (super_prod_nonneg_symm (F.b_par i) hX (b_rectCurr p L Ψ i a.1)),
      VertexAlgebraTools.prod_T_right_of_killed (super_prod_nonneg_symm (F.c_par i) hX (c_rectCurr p L Ψ i a.1)),
        map_zero, smul_zero]
  -- the products of the second term of `Ê_a`, a ghost current; the matrix of `ad E_a` on `𝔪` has the trace zero
  have h3 : prod (𝕜 := 𝕜) (m : ℤ) (F.J a) (X.Ω (levelInverse p L h0)) = 0 :=
    X.Ω_regular _ (F.J_par a) (fun x n => F.J_eq_zero (fun e => b_rectCurr p L Ψ e x) (fun e => c_rectCurr p L Ψ e x)
      a n) m
  have h4 : prod (𝕜 := 𝕜) (m : ℤ) (F.J a) F.Ω = if m = 1 then F.J a else 0 := by
    have h : ∀ i : Pos L I, (posLie 𝕜 p L).f a i i = 0 := fun i => by
      by_contra h
      have := deg_of_ne_zero p h
      have := a.2
      omega
    refine (F.matrixCurrent_Ω _ _ m).trans ?_
    simp only [h, zero_mul, Finset.sum_const_zero, mul_zero, neg_zero, zero_smul, ite_self]
    rfl
  rw [show hat p L Ψ a.1 = rectCurr p L Ψ a.1 + F.J a from rfl, map_add, map_add, LinearMap.add_apply,
    LinearMap.add_apply, h1, h2, h3, h4]
  split_ifs <;> simp

/-! ### The conformal vector is closed -/

/-- The conformal vector has the ghost number zero. -/
theorem num_rectStress : (rectGhosts p L Ψ).num (rectStress p L Ψ) = 0 := by
  set F := rectGhosts p L Ψ
  have h1 : F.num F.Ω = 0 := by
    rw [GhostFields.Ω, map_neg, map_sum, Finset.sum_eq_zero fun a _ => ?_, neg_zero]
    rw [F.num_prod, F.num_b, F.num_T_c, map_neg, LinearMap.neg_apply, neg_add_cancel]
  have h2 : F.num (gradingCurrent p L Ψ) = 0 := by
    rw [gradingCurrent, map_sum]
    exact Finset.sum_eq_zero fun r _ => by
      rw [map_smul]; exact (congrArg _ ((rectData p L Ψ).num_hat (r, r))).trans (smul_zero _)
  rw [rectStress_eq p L h0, map_add, map_add, h1, ← prod_neg_two_vac, F.num_prod, h2, F.num_vac, map_zero, map_zero,
    LinearMap.zero_apply, add_zero, add_zero, add_zero]
  exact F.num_eq_zero (fun a => AffineCurrents.Ω_regular _ _ (F.b_par a) (b_rectCurr p L Ψ a))
    fun a => AffineCurrents.Ω_regular _ _ (F.c_par a) (c_rectCurr p L Ψ a)

/-- **The conformal vector is closed**: the BRST operator of the Drinfeld–Sokolov reduction annihilates it. -/
theorem Q_rectStress : (rectMatter p L Ψ).Q (rectStress p L Ψ) = 0 := by
  refine (rectGhosts p L Ψ).detect (rectGhosts_positive p L Ψ) (d := 0) ?_ fun a m => ?_
  · rw [(rectMatter p L Ψ).num_Q, num_rectStress p L h0, map_zero, zero_add]; simp
  have ht : (rectMatter p L Ψ).tot a = hat p L Ψ a.1 + character 𝕜 p a.1 • vac (𝕜 := 𝕜) :=
    (rectData p L Ψ).tot_eq (rectMatter p L Ψ) (fun _ => rfl) a
  have hQT : ∀ x, (rectMatter p L Ψ).Q (T (𝕜 := 𝕜) x) = T (𝕜 := 𝕜) ((rectMatter p L Ψ).Q x) := fun x => by
    rw [MatterCurrents.Q, VertexAlgebraTools.prod_T_right, Int.cast_zero, zero_smul, add_zero]
  rw [(rectMatter p L Ψ).cartan, b_rectStress p L h0, ht, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
    vac_prod_ne _ _ (by omega), smul_zero, add_zero, hat_rectStress p L h0, neg_add_eq_zero]
  congr 1
  rcases m with _ | _ | m
  · simp only [ite_true, map_neg, map_smul, hQT, (rectMatter p L Ψ).Q_b, ht, map_add, T_vac, smul_zero, add_zero]
  · -- the character vanishes on the matrix units whose degree is not one
    have h : (1 - deg a.1 : 𝕜) * character 𝕜 p a.1 = 0 := by
      by_cases h : deg a.1 = 1
      · rw [h, Int.cast_one, sub_self, zero_mul]
      · rw [character_eq_zero p h, mul_zero]
    simp only [zero_add, one_ne_zero, ite_false, ite_true, map_smul, (rectMatter p L Ψ).Q_b, ht, smul_add, smul_smul, h,
      zero_smul, add_zero]
  · simp

end RectangularW.Reduction
