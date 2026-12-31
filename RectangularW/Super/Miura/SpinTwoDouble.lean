module

public import RectangularW.Super.Miura.Operator

import RectangularW.PoleSums
import RectangularW.Super.Miura.CurrentProducts
import RectangularW.Super.Miura.SpinTwo
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The first modes of the fields of weight two for even and odd indices

Let `Uₛ = miura p α L s` be the coefficients of the matrix Miura operator with `L` factors, for the parities `p` of the
matrix indices, and let `σ(a,b,c) = (-1)^{|a||b| + |b||c| + |c||a|}` (`triSign`). The first modes `U₂₍₁₎` are the poles
of second order in the operator products of `U₂`. For all `L`, `n` and all matrix indices (`miura_two_prod_one`)

`U₂^{ab}₍₁₎ Uₙ^{cd} = ∑_{j+r=n, j≥1} (-α)ʲ⁻¹ [L - r]ⱼ (U₁^{ab}₍₋ⱼ₎U_r^{cd} + α σ(b,c,d) U₁^{ad}₍₋ⱼ₎U_r^{cb})`
`  - α σ(a,b,c) (δ_{cb} Uₙ^{ad} + (n - 1) δ_{ad} Uₙ^{cb}) - (n - 1) δ_{ab} Uₙ^{cd} - δ_{cd} Uₙ^{ab}`

with `[x]ⱼ = x(x-1)⋯(x-j+1)`. The coefficients are those for even indices (`RectangularW.Miura.SpinTwoDouble`), and the
numbers of even and odd indices do not occur. The two signs are those in the formula for `U₂₍₀₎`
(`RectangularW.Super.Miura.SpinTwo`): `σ(b,c,d)` stands in front of the products in which the column indices `b` and `d`
are exchanged, and `σ(a,b,c)` in front of the linear terms with `δ_{cb}` or `δ_{ad}`.

*Proof.* The induction on `L` is the same as for even indices. The sum on the right side is the sum `poleSum` of
`RectangularW.PoleSums` with `β = α σ(b,c,d)`, so its recursion is known. Only the signs in the sums over the
inner index `e` in products of matrices are new. Let `J` be the matrix of the currents of the additional factor.

* In `∑ₑ J^{ce}₍₋₁₎Uₙ^{ed}` the operator `U₂^{ab}₍₁₎` passes the current `J^{ce}`. The sign for this exchange changes
  `σ(a,b,e)` to `σ(a,b,c)`. It also changes `σ(b,e,d)` to the product of `σ(b,c,d)` with the sign for the exchange of
  `U₁^{ad}` and `J^{ce}`.
* In the first mode of `∑ₑ J^{ae}₍₋₁₎U₁^{eb}` the modes `J^{ae}₍₀₎` and `J^{ae}₍₁₎` act before those of `U₁^{eb}`. The
  sign for the exchange of the two factors and the signs in their products with a field `Uₙ^{cd}` combine to `σ(a,b,c)`
  in the terms with `δ_{ce}`, and to the sign for the exchange of the entries `(a, b)` and `(c, e)` in the terms with
  the current `J^{ce}`.

*Source.* For `n = 2` the product is the double pole of the operator product of two fields of weight two in Rapčák,
arXiv:1910.00031, §4, equation (4.6). The formula here differs from it: there is no sign `(-1)^{bc}` in front of
`δ_{cd} ∂U_{1,ab}`.
-/

@[expose] public section

noncomputable section

namespace RectangularW.Super

open VertexAlgebraTools VertexSuperAlgebra

/-! ### Signs -/

section Signs

variable {R I M : Type*} [CommRing R] {p : I → Parity} [AddCommGroup M] [Module R M]

/-- The sign for the exchange of the entries `(a, b)` and `(c, e)` of two matrices changes `σ(a,b,e)` to `σ(a,b,c)`. -/
private theorem koszulSign_smul_triSign_smul (a b c e : I) (x : M) :
    Parity.koszulSign R (p a + p b) (p c + p e) • triSign R p a b e • x = triSign R p a b c • x := by
  rw [smul_smul, koszulSign_mul_triSign]

/-- The diagonal entries of a matrix are even. -/
private theorem koszulSign_smul_dl_smul [DecidableEq I] (a b : I) (q : Parity) (x : M) :
    Parity.koszulSign R (p a + p b) q • dl R a b • x = dl R a b • x := by
  rw [smul_smul, mul_comm, dl_mul_koszulSign]

end Signs

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I] [Fintype I] (p : I → Parity) (α : R)
  (L : ℕ)

/-! ### Products with the currents of the last factor -/

/-- The product `J_L Uₛ` of matrices: its entry `(c, d)` is `∑ₑ J_L^{ce}₍₋₁₎Uₛ^{ed}`. -/
private def curMiura (s : ℕ) (c d : I) : AffineCopies p α :=
  ∑ e, prod (𝕜 := R) (-1) (cur p α L c e) (miura p α L s e d)

/-- The modes of the fields for `L` factors act on the matrices `J_L Uₛ` through the second factor, with the sign for
the exchange with the first one. -/
private theorem miura_curMiura (t s : ℕ) (n : ℤ) (a b c d : I) :
    prod (𝕜 := R) n (miura p α L t a b) (curMiura p α L s c d) =
      ∑ e, Parity.koszulSign R (p a + p b) (p c + p e) •
        prod (𝕜 := R) (-1) (cur p α L c e) (prod (𝕜 := R) n (miura p α L t a b) (miura p α L s e d)) := by
  simp only [curMiura, map_sum, miura_cur_comm p α le_rfl]

/-- The zero modes of `U₁` on the matrices `J_L Uₛ`. -/
private theorem miura_one_curMiura (s : ℕ) (a b c d : I) :
    prod (𝕜 := R) 0 (miura p α L 1 a b) (curMiura p α L s c d) = triSign R p a b c •
      (prod (𝕜 := R) (-1) (cur p α L c b) (miura p α L s a d) - dl R a d • curMiura p α L s c b) := by
  simp only [miura_curMiura, miura_one_prod_zero, map_smul, map_sub, koszulSign_smul_triSign_smul,
    ← Finset.smul_sum, Finset.sum_sub_distrib, sum_dl_smul']
  rfl

/-- The first modes of the matrix `J_L U₁` on the fields for `L + 1` factors. -/
private theorem curMiura_one_prod_one (s : ℕ) (a b c d : I) :
    prod (𝕜 := R) 1 (∑ e, prod (𝕜 := R) (-1) (cur p α L a e) (miura p α L 1 e b)) (miura p α (L + 1) (s + 1) c d) =
      poleSum α (α * triSign R p b c d) (L + 1) (cur p α L) (miura p α (L + 1)) (s + 1) a b c d -
        (α * triSign R p a b c * dl R c b) • curMiura p α L s a d - dl R a b • curMiura p α L s c d -
        dl R c d • curMiura p α L s a b +
        Parity.koszulSign R (p a + p b) (p c + p d) • prod (𝕜 := R) (-1) (cur p α L c d) (miura p α L s a b) +
        (α * triSign R p a b c) • prod (𝕜 := R) (-1) (miura p α L 1 c b) (miura p α L s a d) +
        prod (𝕜 := R) (-1) (miura p α L 1 a b) (miura p α L s c d) := by
  -- the products of the currents with the field `Uₛ₊₁^{cd}` for `L + 1` factors
  have h : ∀ a b c d, prod (𝕜 := R) 0 (cur p α L a b) (miura p α L s c d) = 0 := fun a b c d =>
    cur_miura p α le_rfl s a b c d 0
  have h0 : ∀ a b, prod (𝕜 := R) 0 (cur p α L a b) (miura p α (L + 1) (s + 1) c d) = triSign R p a b c •
      (dl R c b • curMiura p α L s a d - prod (𝕜 := R) (-1) (cur p α L c b) (miura p α L s a d)) := fun a b => by
    simpa [curMiura] using cur_miura_succ p α L s 0 a b c d
  have h1 : ∀ a b, prod (𝕜 := R) 1 (cur p α L a b) (miura p α (L + 1) (s + 1) c d) =
      (α * (triSign R p a b c * dl R c b)) • miura p α L s a d + dl R a b • miura p α L s c d := fun a b => by
    simpa [h] using cur_miura_succ p α L s 1 a b c d
  have h2 : ∀ j : ℕ, 2 ≤ j → ∀ a b, prod (𝕜 := R) (j : ℤ) (cur p α L a b) (miura p α (L + 1) (s + 1) c d) = 0 :=
    fun j hj a b => by
      rw [cur_miura_succ, ite_eq_right (by omega), show (j : ℤ) - 1 = ((j - 1 : ℕ) : ℤ) by omega]
      simp [cur_miura p α le_rfl]
  -- the signs in the sums over the inner index `e`
  have t1 : ∀ e (x : AffineCopies p α), Parity.koszulSign R (p a + p e) (p e + p b) • triSign R p a e c • dl R c e • x =
      dl R c e • triSign R p a b c • x := fun e x => by
    by_cases h : c = e
    · rw [h, Parity.add_comm (p e), koszulSign_smul_triSign_smul, triSign_right_comm, smul_comm]
    · rw [dl_ne h, zero_smul, zero_smul, smul_zero, smul_zero]
  have t2 : ∀ e (x : AffineCopies p α), Parity.koszulSign R (p a + p e) (p e + p b) • triSign R p a e c •
      Parity.koszulSign R (p e + p b) (p c + p e) • triSign R p e b a • x =
        Parity.koszulSign R (p a + p b) (p c + p e) • x := fun e x => by
    simp only [triSign, smul_smul]; cases p a <;> cases p b <;> cases p c <;> cases p e <;> simp
  have t3 : ∀ e (x : AffineCopies p α), triSign R p e b c • dl R c b • x = triSign R p a b c • dl R c b • x :=
    fun e x => by
      by_cases h : c = b
      · rw [h, triSign_self_right, triSign_self_right]
      · rw [dl_ne h, zero_smul, smul_zero, smul_zero]
  have t4 : triSign R p a b c * triSign R p c b a = 1 := by
    rw [triSign_rotate a b c, triSign_left_comm b c a, triSign_mul_self]
  rw [sum_normal_prod_one α (α * triSign R p b c d) (L + 1) (fun e => cur_homog p α L a e)
    (fun e => miura_homog p α L 1 e b) (fun r j e => ?_)
    (fun hj e => by rw [← miura_one_succ_apply, miura_one_prod_of_lt p α (L + 1) hj]) h2]
  · simp only [h0, h1, map_add, map_sub, map_smul, miura_cur_comm p α le_rfl 1, miura_one_prod_zero, smul_add, smul_sub,
      mul_smul, smul_comm _ α, t1, t2, t3, koszulSign_smul_dl_smul, smul_comm (Parity.koszulSign R _ _) (dl R _ d),
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum, sum_dl_smul', sum_dl_smul, miura_one_curMiura]
    linear_combination (norm := (simp only [curMiura]; module)) t4 •
      (prod (𝕜 := R) (-1) (cur p α L a b) (miura p α L s c d) - dl R c d • curMiura p α L s a b)
  · rw [← miura_one_succ_apply, miura_one_prod_succ, ← mul_assoc]
    by_cases h : e = d
    · rw [h, triSign_rotate]
    · rw [dl_ne h, mul_zero, mul_zero]

/-- The sums `poleSum` with the field `U₁` and the matrices `J_L Uₛ`. -/
private theorem poleSum_curMiura (n : ℕ) (a b c d : I) :
    poleSum α (α * triSign R p b c d) L (miura p α L 1) (curMiura p α L) n a b c d =
      ∑ e, Parity.koszulSign R (p a + p b) (p c + p e) • prod (𝕜 := R) (-1) (cur p α L c e)
        (poleSum α (α * triSign R p b e d) L (miura p α L 1) (miura p α L) n a b e d) := by
  have h : ∀ e, Parity.koszulSign R (p a + p b) (p c + p e) * triSign R p b e d =
      triSign R p b c d * Parity.koszulSign R (p a + p d) (p c + p e) := fun e => by
    simp only [triSign]; cases p a <;> cases p b <;> cases p c <;> cases p d <;> cases p e <;> simp
  simp only [poleSum, miura_curMiura, map_sum, map_smul, map_add, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  linear_combination (norm := module) -((if q.1 = 0 then 0 else (-α) ^ (q.1 - 1)) * descPoch ((L : R) - q.2) q.1 * α) •
    h e • prod (𝕜 := R) (-1) (cur p α L c e)
      (prod (𝕜 := R) (-(q.1 : ℤ)) (miura p α L 1 a d) (miura p α L q.2 e b))

/-- **The first mode of the field of weight two** on all fields `Uₙ`, that is, the poles of second order in the operator
products of `U₂` with the `Uₙ`. The products with exchanged column indices have the sign `σ(b,c,d)`, and the linear
terms with `δ_{cb}` or `δ_{ad}` have the sign `σ(a,b,c)`. For `n = 0` both sides are zero. -/
theorem miura_two_prod_one (n : ℕ) (a b c d : I) :
    prod (𝕜 := R) 1 (miura p α L 2 a b) (miura p α L n c d) =
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n,
          ((if q.1 = 0 then 0 else (-α) ^ (q.1 - 1)) * descPoch ((L : R) - q.2) q.1) •
            (prod (𝕜 := R) (-(q.1 : ℤ)) (miura p α L 1 a b) (miura p α L q.2 c d) +
              (α * triSign R p b c d) • prod (𝕜 := R) (-(q.1 : ℤ)) (miura p α L 1 a d) (miura p α L q.2 c b)) -
        triSign R p a b c • ((α * dl R c b) • miura p α L n a d + (α * (n - 1) * dl R a d) • miura p α L n c b) -
        ((n - 1) * dl R a b) • miura p α L n c d - dl R c d • miura p α L n a b := by
  change _ = poleSum α (α * triSign R p b c d) L (miura p α L 1) (miura p α L) n a b c d - _ - _ - _
  induction L generalizing n c d with
  | zero =>
    rcases n with _ | n
    · rw [poleSum_zero, miura_zero, miura_zero, miura_zero, miura_zero, map_smul, prod_vac_nonneg _ _ zero_le_one]
      push_cast
      module
    · have h : poleSum α (α * triSign R p b c d) 0 (miura p α 0 1) (miura p α 0) (n + 1) a b c d = 0 := by
        simp [poleSum]
      simp only [h, miura_zero_succ, map_zero, smul_zero, sub_zero, add_zero]
  | succ L ih =>
    rcases n with _ | n
    · rw [poleSum_zero, miura_zero, miura_zero, miura_zero, miura_zero, map_smul, prod_vac_nonneg _ _ zero_le_one]
      push_cast
      module
    · have h0 : miura p α (L + 1) 0 = miura p α L 0 := by
        funext c d
        rw [miura_zero, miura_zero]
      have hy : ∀ c d : I, miura p α (L + 1) (n + 1) c d =
          miura p α L (n + 1) c d + curMiura p α L n c d - α • T (𝕜 := R) (miura p α L n c d) := miura_succ p α L n
      -- the first mode of `U₂` for `L` factors on the matrix `J_L Uₙ`
      have hJ : prod (𝕜 := R) 1 (miura p α L 2 a b) (curMiura p α L n c d) =
          poleSum α (α * triSign R p b c d) L (miura p α L 1) (curMiura p α L) n a b c d -
            triSign R p a b c • (α • prod (𝕜 := R) (-1) (cur p α L c b) (miura p α L n a d) +
              (α * (n - 1) * dl R a d) • curMiura p α L n c b) -
            ((n - 1) * dl R a b) • curMiura p α L n c d -
            Parity.koszulSign R (p a + p b) (p c + p d) • prod (𝕜 := R) (-1) (cur p α L c d) (miura p α L n a b) := by
        rw [miura_curMiura, poleSum_curMiura]
        simp only [ih, map_sub, map_add, map_smul, smul_sub, koszulSign_smul_triSign_smul, mul_smul,
          smul_comm (Parity.koszulSign R _ _) ((n : R) - 1), koszulSign_smul_dl_smul,
          smul_comm (Parity.koszulSign R _ _) (dl R _ d), Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.smul_sum, sum_dl_smul', curMiura]
      rw [show miura p α (L + 1) 2 a b = miura p α L 2 a b +
          ∑ e, prod (𝕜 := R) (-1) (cur p α L a e) (miura p α L 1 e b) - α • T (𝕜 := R) (miura p α L 1 a b) from
          miura_succ p α L 1 a b, map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.smul_apply, prod_T_left, curMiura_one_prod_one, miura_one_succ, poleSum_add_left,
        poleSum_succ α _ L (miura p α L 1) (z := curMiura p α L) h0 (miura_succ p α L)]
      simp only [hy, map_sub, map_add, map_smul, prod_T_right, ih, hJ, miura_two_prod_zero, miura_one_prod_zero,
        miura_one_curMiura, rowSum_pow, sub_self, Int.cast_zero, Int.cast_one]
      push_cast
      module

end RectangularW.Super
