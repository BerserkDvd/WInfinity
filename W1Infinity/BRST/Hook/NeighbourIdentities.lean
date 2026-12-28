module

public import W1Infinity.BRST.Hook.ColumnTriples
public import W1Infinity.BRST.Hook.NeighbourRealization
public import W1Infinity.BRST.OneFields

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Two neighbouring columns: the action of the ghost on `T` and `V`

Let `F`, `h`, `C` be the fields of two neighbouring columns (`NeighbourFields`). The two columns have the fields `J`,
`T`, `V` that are given by the coproduct formula from the fields `J`, `T`, `V` of the single columns; the right column
is the first factor (`pairTriple`). Let `g = C_none` be the ghost for the two rows that belong to the block of the
nilpotent element. This file computes the images of `T` and `V` under the zero mode `g₍₀₎`, which is the part of the
BRST operator that belongs to the two columns. For the column with the rows `none` and `a ∈ I` on the left let

    θ = g (F_oo - h) + ∑_a C_a F_ao + (Ψ - 2 - d) ∂g,

where `o = none` and `d = M - L`; if it is on the right, there is a similar formula (`theta`). Then, for `Ψ ≠ 0, 1`,

    Ψ g₍₀₎T = θ,        Ψ g₍₀₎V = -θ (F_oo + h) + (d/2) ∂θ - B,

(`ghost_pairTriple_one`, `ghost_pairTriple_two`), where every term of `B` contains a ghost and a current `F_ao` or
`F_oa` with `a ∈ I` (`blockTerm`). In the reduction these images are cancelled by those of the terms of `T` and `V` with
currents of negative degree.

*Proof.* The fields `2Ψ(Ψ-1)T` and `12Ψ(Ψ-1)V` are given by formulas with polynomial coefficients (`pairTFormula`,
`pairVFormula`). The two identities are statements about composite fields of `F`, `h`, `C`, and the calculus for
operator products reduces them to a computation (`ghost_T_eq_zero`, `ghost_V_eq_zero`), which is the same for all `M`
and `L`.

For `I = ∅` both columns have one row, and the triple of the first column is that of a free boson
(`blockTriple_empty`). So the identities contain the case of two columns with one row.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook.Neighbour

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE Calc Calc.Poly OneCalc LevelLimit

/-! ### The formulas in the calculus -/

section Formulas

local infixr:75 " ⊙ " => Expr.mul (-1)
local infixr:73 " ± " => Expr.sign
local prefix:max "∂" => Expr.der
local notation "u" => Expr.gen 1 0 0
local notation "P" => fun a : ℕ => Expr.gen 2 a 0
local notation "Q" => fun a : ℕ => Expr.gen 3 0 a
local notation "A" => fun a b : ℕ => Expr.gen 4 a b
local notation "h" => Expr.gen 5 0 0
local notation "g" => Expr.gen 6 0 0
local notation "c" => fun a : ℕ => Expr.gen 7 a 0
local notation "J'" => oneJFormula A u
local notation "T'" => oneTFormula A P Q u
local notation "V'" => oneVFormula A P Q u

/-- The formula for `2Ψ(Ψ-1) T`, where `T` belongs to the two columns. -/
private def pairTFormula : Bool → Expr
  | false => T' + (pΨ - 1) • (h ⊙ h) - (pΨ - 1) • ∂J' + ((pΨ - 1) * (pd - pΨ + 1)) • ∂h
  | true => T' + (pΨ - 1) • (h ⊙ h) + (pΨ - 1) • ∂J' - ((pΨ - 1) * (pd - pΨ + 1)) • ∂h

/-- The formula for `12Ψ(Ψ-1) V`, where `V` belongs to the two columns. -/
private def pairVFormula : Bool → Expr
  | false => V' - (4 * (pΨ - 1)) • (h ⊙ h ⊙ h) - (3 * (pΨ - 1)) • ∂T' -
      (3 * (pΨ - 1) * (pd - pΨ + 1)) • ∂(h ⊙ h) + (pd * (pΨ - 1)) • ∂(∂J') -
      (pd * (pd - pΨ + 1) * (pΨ - 1)) • ∂(∂h) + (6 * (pΨ - 1)) • (h ⊙ ∂J' - ∂h ⊙ J')
  | true => V' - (4 * (pΨ - 1)) • (h ⊙ h ⊙ h) + (3 * (pΨ - 1)) • ∂T' +
      (3 * (pΨ - 1) * (pd - pΨ + 1)) • ∂(h ⊙ h) + (pd * (pΨ - 1)) • ∂(∂J') -
      (pd * (pd - pΨ + 1) * (pΨ - 1)) • ∂(∂h) + (6 * (pΨ - 1)) • (J' ⊙ ∂h - ∂J' ⊙ h)

/-- The formula for `theta`. The pairs `(1, 10)` in the signs come from the odd parity of the ghosts. -/
private def thetaFormula : Bool → Expr
  | false => g ⊙ (u - h) + sum1 ([(10, 10), (1, 10)] ± c 10 ⊙ P 10) + (pΨ - 2 - pd) • ∂g
  | true => g ⊙ (h - u) - sum1 ([(10, 10), (1, 10)] ± c 10 ⊙ Q 10) + (pΨ - 2 - pd) • ∂g

/-- The formula for `blockTerm`. -/
private def blockFormula : Bool → Expr
  | false => sum1 ([(10, 10)] ± (g ⊙ Q 10 + .sum 11 1 ([(11, 11), (1, 11)] ± c 11 ⊙ A 11 10) - [(1, 10)] ± c 10 ⊙ h +
      (pΨ - 2 - pd) • [(1, 10)] ± ∂(c 10)) ⊙ P 10)
  | true => sum1 (Q 10 ⊙ (c 10 ⊙ h - [(10, 10), (1, 10)] ± g ⊙ P 10 -
      .sum 11 1 ([(10, 10), (11, 11), (1, 10), (1, 11), (10, 11)] ± c 11 ⊙ A 10 11) + (pΨ - 2 - pd) • ∂(c 10)))

/- The next two theorems are computations. -/

private theorem ghost_T_eq_zero : ∀ b,
    (Expr.mul 0 g (pairTFormula b) - (2 * (pΨ - 1)) • thetaFormula b).isZero (neighbourSig b) [] = true := by
  decide +kernel

private theorem ghost_V_eq_zero : ∀ b, (Expr.mul 0 g (pairVFormula b) +
    (12 * (pΨ - 1)) • (thetaFormula b ⊙ (u + h)) - (6 * pd * (pΨ - 1)) • ∂(thetaFormula b) +
      (12 * (pΨ - 1)) • blockFormula b).isZero (neighbourSig b) [] = true := by
  decide +kernel

end Formulas

/-! ### The fields -/

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] {W : Type*} [AddCommGroup W] [Module K W]
  [VertexSuperAlgebra K W]

local infixr:75 " ⊙ " => prod (𝕜 := K) (V := W) (-1)
local notation "∂" => T (𝕜 := K) (V := W)

section Definitions

/-- The level `1/Ψ - d/(Ψ(Ψ-1))` of the triple of the column with the rows of `I`. -/
def blockLevel (p : I → Parity) (Ψ : K) : K := Ψ⁻¹ - sdim K p / (Ψ * (Ψ - 1))

/-- The fields `J`, `T`, `V` of the two columns together. The right column is the first factor of the coproduct. -/
def pairTriple (b : Bool) (p : I → Parity) (Ψ : K) (F : Option I × Option I → W) (h : W) : Fin 3 → W :=
  match b with
  | false => join (-(Ψ * (Ψ - 1))) Ψ⁻¹ (blockLevel p Ψ) (boson Ψ (-Ψ⁻¹ • h)) (blockTriple p Ψ F)
  | true => join (-(Ψ * (Ψ - 1))) (blockLevel p Ψ) Ψ⁻¹ (blockTriple p Ψ F) (boson Ψ (-Ψ⁻¹ • h))

/-- The image of `ΨT` under the zero mode of the ghost that connects the two columns. -/
def theta (b : Bool) (p : I → Parity) (Ψ : K) (F : Option I × Option I → W) (h : W) (C : Option I → W) : W :=
  match b with
  | false => C none ⊙ (F (none, none) - h) + ∑ a, C (some a) ⊙ F (some a, none) + (Ψ - 2 - sdim K p) • ∂ (C none)
  | true => C none ⊙ (h - F (none, none)) - ∑ a, C (some a) ⊙ F (none, some a) + (Ψ - 2 - sdim K p) • ∂ (C none)

/-- The sum `B` in the image `-θ (F_oo + h) + (d/2) ∂θ - B` of `ΨV` under the zero mode of the ghost. -/
def blockTerm (b : Bool) (p : I → Parity) (Ψ : K) (F : Option I × Option I → W) (h : W) (C : Option I → W) : W :=
  match b with
  | false => ∑ a, sg K p a a • (C none ⊙ F (none, some a) + ∑ e, C (some e) ⊙ F (some e, some a) -
      sg K p a a • C (some a) ⊙ h + (Ψ - 2 - sdim K p) • sg K p a a • ∂ (C (some a))) ⊙ F (some a, none)
  | true => ∑ a, F (none, some a) ⊙ (C (some a) ⊙ h - C none ⊙ F (some a, none) -
      ∑ e, sg K p a e • C (some e) ⊙ F (some a, some e) + (Ψ - 2 - sdim K p) • ∂ (C (some a)))

end Definitions

section Values

variable [DecidableEq I] {b : Bool} {p : I → Parity} {Ψ : K} {F : Option I × Option I → W} {h : W} {C : Option I → W}
  (H : NeighbourFields b p Ψ F h C)

/-- the values of the labels, if there are no free labels -/
private def env : ℕ → Ix I := args .none .none .none .none

private theorem fits_env : Fits (neighbourReal H).so [] env := ⟨rfl, rfl, by simp⟩

private theorem represents_gen :
    Represents (neighbourReal H) (.gen 4) (.gen 2 · 0) (.gen 3 0) (.gen 1 0 0) F where
  A _ _ _ _ _ _ _ _ := rfl
  P φ a h0 _ _ := congrArg (fun x => F (opt (φ a), opt x)) h0
  Q φ a h0 _ _ := congrArg (fun x => F (opt x, opt (φ a))) h0
  u _ h0 := congrArg (fun x => F (opt x, opt x)) h0

private theorem val_J : (oneJFormula (.gen 4) (.gen 1 0 0)).val (neighbourReal H) env = oneJ' K Ψ F :=
  val_oneJFormula (represents_gen H) rfl rfl rfl

private theorem val_T : (oneTFormula (.gen 4) (.gen 2 · 0) (.gen 3 0) (.gen 1 0 0)).val (neighbourReal H) env =
    oneT' K p Ψ F := val_oneTFormula (represents_gen H) rfl rfl rfl rfl

private theorem val_V : (oneVFormula (.gen 4) (.gen 2 · 0) (.gen 3 0) (.gen 1 0 0)).val (neighbourReal H) env =
    oneV' K p Ψ F := val_oneVFormula (represents_gen H) rfl rfl rfl rfl

omit [Algebra ℚ K] [Fintype I] [DecidableEq I] in
/-- the sign for the odd unit and an index -/
private theorem sg_unit (p : I → Parity) (i : I) :
    (if (Ix.par (pab p) .unit && Ix.par (pab p) (.idx i)) = true then -1 else 1) = sg K p i i := by
  rw [← sg_ite p i i, Bool.and_self]; rfl

omit [Algebra ℚ K] [Fintype I] [DecidableEq I] in
/-- the square of a sign -/
private theorem sg_sq (p : I → Parity) (i : I) : sg K p i i * sg K p i i = 1 := Parity.koszulSign_mul_self K _ _

omit [Algebra ℚ K] [Fintype I] [DecidableEq I] in
/-- the signs for the odd parity of the ghosts cancel -/
private theorem sg_cancel (p : I → Parity) (i j : I) :
    sg K p i i * (sg K p j j * (sg K p i i * (sg K p j j * sg K p i j))) = sg K p i j := by
  linear_combination sg K p i j * sg K p i i * sg K p i i * sg_sq (K := K) p j + sg K p i j * sg_sq (K := K) p i

private theorem val_theta : (thetaFormula b).val (neighbourReal H) env = theta b p Ψ F h C := by
  have e1 : (neighbourReal H).so = fun _ => 1 := rfl
  have e2 : (neighbourReal H).val = vals Ψ (sdim K p) := rfl
  have e3 : (neighbourReal H).g = field F h C := rfl
  have e4 : (neighbourReal H).pa = pab p := rfl
  cases b <;> eval_formula [thetaFormula, theta, e1, e2, e3, e4, env, field, args, opt, sg_unit, sg_sq, one_smul]

private theorem val_block : (blockFormula b).val (neighbourReal H) env = blockTerm b p Ψ F h C := by
  have e1 : (neighbourReal H).so = fun _ => 1 := rfl
  have e2 : (neighbourReal H).val = vals Ψ (sdim K p) := rfl
  have e3 : (neighbourReal H).g = field F h C := rfl
  have e4 : (neighbourReal H).pa = pab p := rfl
  cases b <;> eval_formula [blockFormula, blockTerm, e1, e2, e3, e4, env, field, args, opt, sg_unit, sg_sq, sg_cancel,
    one_smul]

/-! ### The action of the ghost -/

private theorem scalars [CharZero K] :
    oneHalf K = 1 / 2 ∧ algebraMap ℚ K (1 / 3) = 1 / 3 ∧ algebraMap ℚ K (1 / 12) = 1 / 12 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [oneHalf]

private theorem val_pairT (h0 : Ψ ≠ 0) (h1 : Ψ ≠ 1) :
    (pairTFormula b).val (neighbourReal H) env = (2 * (Ψ * (Ψ - 1))) • pairTriple b p Ψ F h 1 := by
  have h2 : Ψ - 1 ≠ 0 := sub_ne_zero.mpr h1
  have _ : CharZero K := algebraRat.charZero K
  have e2 : (neighbourReal H).val = vals Ψ (sdim K p) := rfl
  have e5 : (neighbourReal H).g 5 (env 0) (env 0) = h := rfl
  cases b <;> simp only [pairTFormula, Expr.val_add, Expr.val_sub, Expr.val_smul, Expr.val, val_T H, val_J H, e2, e5,
    ev_hSub, ev_hAdd, ev_hMul, ev_pΨ, ev_one, ev_pd, pairTriple, join, blockTriple, boson, blockLevel, Matrix.cons_val,
    map_smul, LinearMap.smul_apply, scalars (K := K)] <;>
    match_scalars <;> field_simp <;> ring

private theorem val_pairV (h0 : Ψ ≠ 0) (h1 : Ψ ≠ 1) :
    (pairVFormula b).val (neighbourReal H) env = (12 * (Ψ * (Ψ - 1))) • pairTriple b p Ψ F h 2 := by
  have h2 : Ψ - 1 ≠ 0 := sub_ne_zero.mpr h1
  have _ : CharZero K := algebraRat.charZero K
  have e2 : (neighbourReal H).val = vals Ψ (sdim K p) := rfl
  have e5 : (neighbourReal H).g 5 (env 0) (env 0) = h := rfl
  cases b <;> simp only [pairVFormula, Expr.val_add, Expr.val_sub, Expr.val_smul, Expr.val, val_V H, val_T H, val_J H,
    e2, e5, ev_hSub, ev_hAdd, ev_hMul, ev_ofNat, ev_pΨ, ev_one, ev_pd, pairTriple, join, blockTriple, boson, blockLevel,
    Matrix.cons_val, map_smul, LinearMap.smul_apply, scalars (K := K)] <;>
    match_scalars <;> field_simp <;> ring

include H

/-- **The ghost and the conformal vector of two columns**: `Ψ g₍₀₎T = θ` for `Ψ ≠ 0, 1`, where `g = C_none`. -/
theorem ghost_pairTriple_one (h0 : Ψ ≠ 0) (h1 : Ψ ≠ 1) :
    Ψ • prod (𝕜 := K) 0 (C none) (pairTriple b p Ψ F h 1) = theta b p Ψ F h C := by
  have h2 : (2 : K) * (Ψ - 1) ≠ 0 := by
    have _ : CharZero K := algebraRat.charZero K
    exact mul_ne_zero two_ne_zero (sub_ne_zero.mpr h1)
  have e2 : (neighbourReal H).val = vals Ψ (sdim K p) := rfl
  have e6 : (neighbourReal H).g 6 (env 0) (env 0) = C none := rfl
  have e := Expr.val_eq_zero (neighbourReal H) (neighbourSig_wf b) (fits_env H) (ghost_T_eq_zero b)
  simp only [Expr.val_sub, Expr.val_smul, Expr.val, val_pairT H h0 h1, val_theta H, e2, e6, ev_hSub, ev_hMul, ev_ofNat,
    ev_pΨ, ev_one, map_smul] at e
  refine smul_right_injective W h2 (sub_eq_zero.mp (Eq.trans ?_ e))
  module

/-- **The ghost and the field of spin three of two columns**: `Ψ g₍₀₎V = -θ (F_oo + h) + (d/2) ∂θ - B` for `Ψ ≠ 0, 1`,
where `g = C_none`, and `B` is the sum `blockTerm`. -/
theorem ghost_pairTriple_two (h0 : Ψ ≠ 0) (h1 : Ψ ≠ 1) :
    Ψ • prod (𝕜 := K) 0 (C none) (pairTriple b p Ψ F h 2) =
      -(theta b p Ψ F h C) ⊙ (F (none, none) + h) + (sdim K p / 2) • ∂ (theta b p Ψ F h C) -
        blockTerm b p Ψ F h C := by
  have _ : CharZero K := algebraRat.charZero K
  have h2 : (12 : K) * (Ψ - 1) ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr h1)
  have e2 : (neighbourReal H).val = vals Ψ (sdim K p) := rfl
  have e1 : (neighbourReal H).g 1 (env 0) (env 0) = F (none, none) := rfl
  have e5 : (neighbourReal H).g 5 (env 0) (env 0) = h := rfl
  have e6 : (neighbourReal H).g 6 (env 0) (env 0) = C none := rfl
  have e := Expr.val_eq_zero (neighbourReal H) (neighbourSig_wf b) (fits_env H) (ghost_V_eq_zero b)
  simp only [Expr.val_sub, Expr.val_smul, Expr.val, val_pairV H h0 h1, val_theta H, val_block H, e1, e2, e5,
    e6, ev_hSub, ev_hMul, ev_ofNat, ev_pΨ, ev_pd, ev_one, map_smul] at e
  refine smul_right_injective W h2 (sub_eq_zero.mp (Eq.trans ?_ e))
  module

end Values

/-! ### Two columns with one row -/

section Empty

variable {J : Type*} [Fintype J] [IsEmpty J] {Ψ : K} (h0 : Ψ ≠ 0) (h1 : Ψ ≠ 1) (p : J → Parity) (u : W)

include h0 h1

/-- For `Ψ ≠ 0, 1` a column with one row has the fields of one free boson. -/
theorem blockTriple_empty : blockTriple p Ψ (fun _ => u) = boson Ψ (-Ψ⁻¹ • u) := by
  have h2 : Ψ - 1 ≠ 0 := sub_ne_zero.mpr h1
  have _ : CharZero K := algebraRat.charZero K
  funext i
  fin_cases i
  · simp only [blockTriple, boson, oneJ', Finset.univ_eq_empty, Finset.sum_empty, Fin.zero_eta, Matrix.cons_val]
    match_scalars; field_simp
  · simp only [blockTriple, boson, oneT', sdim, Finset.univ_eq_empty, Finset.sum_empty, Fin.mk_one, Matrix.cons_val,
      map_smul, LinearMap.smul_apply, scalars (K := K), zero_mul, zero_smul]
    match_scalars; field_simp
  · simp only [blockTriple, boson, oneV', sdim, Finset.univ_eq_empty, Finset.sum_empty, Fin.reduceFinMk,
      Matrix.cons_val, map_smul, LinearMap.smul_apply, scalars (K := K), zero_mul, mul_zero, zero_smul]
    match_scalars; field_simp; ring

end Empty

end W1Infinity.BRST.Hook.Neighbour
