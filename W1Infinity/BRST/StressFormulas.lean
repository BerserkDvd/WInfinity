module

public import VertexAlgebraTools.IndexCalculus.ZeroCriterion
public import W1Infinity.BRST.MatterFields
public import W1Infinity.BRST.OneFields

/-!
# Calculations for the conformal vectors of the cosets

This file contains the identities between normal ordered products on which `W1Infinity.BRST.MatterStress` and
`W1Infinity.BRST.CosetStress` are based. They hold in every vertex superalgebra, for all fields with the given operator
products. The normal ordered Casimir element of currents `X_ab` of `𝔤𝔩(N|L)` is the vector

    C(X) = ∑ (-1)^{|b|} X_ab X_ba      (`casimirVector`).

*The case `N = M`.* Let `A_ab` be currents of `𝔤𝔩(N|L)` of the level `Ψ`, let `y_a`, `x_a` be the pairs of symplectic
bosons and fermions, and let `S = C(A) + Ψ ∑ (∂y_a x_a - y_a ∂x_a)` (`matterStress'`). This is `2Ψω` for the conformal
vector `ω` of the matter algebra.

* `matterT'_eq`: `2Ψ(Ψ-1) T = (Ψ-1) S - Ψ C(D)`, where `D_ab = A_ab + y_a x_b` are the total currents.
* `matterStress'_gen`: the products `S₍ₙ₎A_ab`, `S₍ₙ₎y_a`, `S₍ₙ₎x_a` for `n = 0, 1`.
* `matterStress'_one`, `matterStress'_two`, `matterStress'_three`: the products `S₍ₙ₎S` for `n = 1, 2, 3`.

*The case `N = M + 1`.* Let `F_ij` be currents of `𝔤𝔩(M+1|L)` of the level `Ψ`, and let `A_ab` be the currents of
`𝔤𝔩(M|L)` among them.

* `oneT'_eq`: `2Ψ(Ψ-1) T = (Ψ-1) C(F) - Ψ C(A)`.

*Proof.* The identities are checked with the calculus for operator products
(`VertexAlgebraTools.IndexCalculus.ZeroCriterion`). Both
sides are written as formulas of the calculus, with sums over the indices, and the normal form of their difference is
zero. The coefficients are polynomials in `Ψ` and in the superdimension `d`. So one calculation is sufficient for all
`N` and `L`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open VertexAlgebraTools VertexSuperAlgebra LinearOPE IndexCalculus W1Infinity.Calc IndexCalculus.Poly

/-! ### The vectors -/

section Vectors

variable (K : Type*) {W I : Type*} [CommRing K] [Algebra ℚ K] [AddCommGroup W] [Module K W] [VertexSuperAlgebra K W]
  [Fintype I]

local infixr:75 " ⊙ " => prod (𝕜 := K) (V := W) (-1)
local notation "∂" => T (𝕜 := K) (V := W)

/-- **The normal ordered Casimir element** `∑ (-1)^{|b|} X_ab X_ba` of currents `X_ab` of `𝔤𝔩(N|L)`. -/
def casimirVector (p : I → Parity) (X : I × I → W) : W := ∑ a, ∑ b, sg K p b b • X (a, b) ⊙ X (b, a)

/-- The vector `∑ (-1)^{|b|} A_ab A_ba + Ψ ∑ (∂y_a x_a - y_a ∂x_a)` for currents `A_ab` of `𝔤𝔩(N|L)` and pairs `y_a`,
`x_a`. If the level of the currents is `Ψ`, this is `2Ψω` for the conformal vector `ω` of the matter algebra for
`N = M`. -/
def matterStress' (p : I → Parity) (Ψ : K) (A : I × I → W) (ψ : I ⊕ I → W) : W :=
  casimirVector K p A + Ψ • ∑ a, (∂ (ψ (.inr a)) ⊙ ψ (.inl a) - ψ (.inr a) ⊙ ∂ (ψ (.inl a)))

end Vectors

namespace StressFormulas

open OneCalc MatterFields

/-! ### The formulas and the calculations -/

section Formulas

local infixr:75 " ⊙ " => Expr.mul (-1)
local infixr:73 " ± " => Expr.sign
local prefix:max "∂" => Expr.der

/-- The formula for `casimirVector`. -/
private def casimirF (X : ℕ → ℕ → Expr) : Expr := sum2 ([(11, 11)] ± X 10 11 ⊙ X 11 10)

/-! In the case `N = M` the currents `A_ab` have the type `1`, and the pairs `y_a`, `x_a` have the types `2` and `3`
(`matterSig`). -/

local notation "A" => Expr.gen 1
local notation "y" => fun a => Expr.gen 2 a 0
local notation "x" => fun a => Expr.gen 3 0 a

/-- The formula for `S = matterStress'`. -/
private def matterSF : Expr := casimirF A + pΨ • sum1 (∂ (y 10) ⊙ x 10 - y 10 ⊙ ∂ (x 10))

private theorem check_T : (matterTFormula (.gen 1 2 3 1) pd -
    ((pΨ - 1) • matterSF - pΨ • casimirF fun a b => A a b + y a ⊙ x b)).isZero matterSig [] = true := by
  decide +kernel

/-- The fields `A_ab`, `y_a`, `x_a` with twice their weights. The values of `a` and `b` are given by the labels `2` and
`3`. -/
private def gens : List (Expr × ℕ) := [(A 2 3, 2), (y 2, 1), (x 2, 1)]

private theorem check_gens : (gens.all fun e =>
    (Expr.mul 0 matterSF e.1 - (2 * pΨ) • ∂ e.1).isZero matterSig [(2, 1), (3, 1)] &&
      (Expr.mul 1 matterSF e.1 - (Poly.const e.2 * pΨ) • e.1).isZero matterSig [(2, 1), (3, 1)]) = true := by
  decide +kernel

private theorem check_one : (Expr.mul 1 matterSF matterSF - (4 * pΨ) • matterSF).isZero matterSig [] = true := by
  decide +kernel

private theorem check_two : (Expr.mul 2 matterSF matterSF).isZero matterSig [] = true := by decide +kernel

private theorem check_three : (Expr.mul 3 matterSF matterSF -
    (2 * pΨ * (pΨ * pd * (pd - 1) - pd * (pd * pd - 1))) • Expr.vac).isZero matterSig [] = true := by
  decide +kernel

/-! In the case `N = M + 1` the currents `F_oo`, `F_ao`, `F_oa`, `F_ab` have the types `1`, `2`, `3`, `4`, where `o` is
the additional index. -/

/-- The formula for `casimirVector` of the currents of `𝔤𝔩(M+1|L)`. -/
private def oneSF : Expr :=
  .gen 1 0 0 ⊙ .gen 1 0 0 + sum1 (.gen 2 10 0 ⊙ .gen 3 0 10) +
    (sum1 ([(10, 10)] ± .gen 3 0 10 ⊙ .gen 2 10 0) + casimirF (.gen 4))

private theorem check_oneT : (oneTFormula (.gen 4) (.gen 2 · 0) (.gen 3 0) (.gen 1 0 0) -
    ((pΨ - 1) • oneSF - pΨ • casimirF (.gen 4))).isZero oneSig [] = true := by
  decide +kernel

end Formulas

/-! ### The identities for `N = M` -/

section Values

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {W : Type*} [AddCommGroup W]
  [Module K W] [VertexSuperAlgebra K W] {p : I → Parity} {Ψ : K}

local infixr:75 " ⊙ " => prod (𝕜 := K) (V := W) (-1)
local notation "∂" => T (𝕜 := K) (V := W)

section Matter

variable {A : I × I → W} {ψ : I ⊕ I → W} (h : HasOPE (matterOPE p Ψ) (Sum.elim A ψ))

private theorem real_curr (a b : I) : (matterReal h).g 1 (.idx a) (.idx b) = A (a, b) :=
  (isMatter_matterReal h).curr a b

private theorem real_y (a : I) : (matterReal h).g 2 (.idx a) .none = ψ (.inr a) := (isMatter_matterReal h).y a

private theorem real_x (a : I) : (matterReal h).g 3 .none (.idx a) = ψ (.inl a) := (isMatter_matterReal h).x a

private theorem real_so : (matterReal h).so = fun _ => 1 := rfl

private theorem real_val : (matterReal h).val = vals Ψ (sdim K p) := rfl

private theorem real_pa : (matterReal h).pa = pab p := rfl

/-- The values `a`, `b` of the labels `2` and `3`. -/
private def env (a b : Ix I) : ℕ → Ix I := args a b .none .none

omit [Fintype I] [DecidableEq I] in
private theorem env_zero (a b : Ix I) : env a b 0 = .none := rfl

private theorem val_matterSF (a b : Ix I) : matterSF.val (matterReal h) (env a b) = matterStress' K p Ψ A ψ := by
  eval_formula [matterSF, matterStress', casimirF, casimirVector, real_so, real_val, real_pa, env_zero, real_curr,
    real_y, real_x]

/-- The value of a formula without free labels is zero, if its normal form is zero. -/
private theorem val_eq_zero {e : Expr} (hz : e.isZero matterSig [] = true) :
    e.val (matterReal h) (env .none .none) = 0 :=
  Expr.val_eq_zero (matterReal h) matterSig_wf ⟨rfl, rfl, by simp⟩ hz

include h

/-- **The element `T` for `N = M`**: `2Ψ(Ψ-1) T = (Ψ-1) S - Ψ C(D)`, where `S` is the vector `matterStress'`, and `C(D)`
is the normal ordered Casimir element of the total currents `D_ab = A_ab + y_a x_b`. -/
theorem matterT'_eq : matterT' K p Ψ A ψ = (Ψ - 1) • matterStress' K p Ψ A ψ -
    Ψ • casimirVector K p fun x => A x + ψ (.inr x.1) ⊙ ψ (.inl x.2) := by
  have e := val_eq_zero h check_T
  rw [Expr.val_sub, (isMatter_matterReal h).represents.val_T (ev_pΨ _ _) rfl (ev_pd _ _), Expr.val_sub,
    Expr.val_smul, val_matterSF, sub_eq_zero] at e
  refine e.trans ?_
  eval_formula [casimirF, casimirVector, real_so, real_val, real_pa, env_zero, real_curr, real_y, real_x]

/-- The products of the vector `S = matterStress'` with the currents and with the pairs: `S₍₀₎φ = 2Ψ ∂φ` for
`φ = A_ab, y_a, x_a`, and `S₍₁₎A_ab = 2Ψ A_ab`, `S₍₁₎y_a = Ψ y_a`, `S₍₁₎x_a = Ψ x_a`. -/
theorem matterStress'_gen (i : (I × I) ⊕ (I ⊕ I)) :
    prod (𝕜 := K) 0 (matterStress' K p Ψ A ψ) (Sum.elim A ψ i) = (2 * Ψ) • ∂ (Sum.elim A ψ i) ∧
      prod (𝕜 := K) 1 (matterStress' K p Ψ A ψ) (Sum.elim A ψ i) =
        (((matterWeight p Ψ).wt i : K) * Ψ) • Sum.elim A ψ i := by
  -- the statement for the value `v` of a formula in the list `gens`
  have key : ∀ e ∈ gens, ∀ a b v, e.1.val (matterReal h) (env (.idx a) (.idx b)) = v →
      prod (𝕜 := K) 0 (matterStress' K p Ψ A ψ) v = (2 * Ψ) • ∂ v ∧
        prod (𝕜 := K) 1 (matterStress' K p Ψ A ψ) v = ((e.2 : K) * Ψ) • v := by
    rintro e he a b _ rfl
    obtain ⟨z0, z1⟩ := Bool.and_eq_true _ _ ▸ List.all_eq_true.mp check_gens e he
    have e0 := Expr.val_eq_zero (matterReal h) matterSig_wf (ρ := env (.idx a) (.idx b)) (fits_two a b) z0
    have e1 := Expr.val_eq_zero (matterReal h) matterSig_wf (ρ := env (.idx a) (.idx b)) (fits_two a b) z1
    rw [Expr.val_sub, Expr.val_smul, sub_eq_zero, Expr.val, Expr.val, val_matterSF, ev_hMul, ev_ofNat, real_val,
      ev_pΨ] at e0
    rw [Expr.val_sub, Expr.val_smul, sub_eq_zero, Expr.val, val_matterSF, ev_hMul, ev_const, Int.cast_natCast, real_val,
      ev_pΨ] at e1
    exact ⟨e0, e1⟩
  rcases i with ⟨a, b⟩ | a | a
  · exact key (.gen 1 2 3, 2) (by simp [gens]) a b _ (real_curr h a b)
  · exact key (.gen 3 0 2, 1) (by simp [gens]) a a _ (real_x h a)
  · exact key (.gen 2 2 0, 1) (by simp [gens]) a a _ (real_y h a)

/-- `S₍₁₎S = 4Ψ S` for the vector `S = matterStress'`. -/
theorem matterStress'_one : prod (𝕜 := K) 1 (matterStress' K p Ψ A ψ) (matterStress' K p Ψ A ψ) =
    (4 * Ψ) • matterStress' K p Ψ A ψ := by
  have e := val_eq_zero h check_one
  rwa [Expr.val_sub, Expr.val_smul, sub_eq_zero, Expr.val, val_matterSF, ev_hMul, ev_ofNat, real_val, ev_pΨ] at e

/-- `S₍₂₎S = 0` for the vector `S = matterStress'`. -/
theorem matterStress'_two : prod (𝕜 := K) 2 (matterStress' K p Ψ A ψ) (matterStress' K p Ψ A ψ) = 0 := by
  have e := val_eq_zero h check_two
  rwa [Expr.val, val_matterSF] at e

/-- `S₍₃₎S = 2Ψ(Ψ d(d - 1) - d(d² - 1))` for the vector `S = matterStress'`, where `d` is the superdimension. -/
theorem matterStress'_three : prod (𝕜 := K) 3 (matterStress' K p Ψ A ψ) (matterStress' K p Ψ A ψ) =
    (2 * Ψ * (Ψ * sdim K p * (sdim K p - 1) - sdim K p * (sdim K p * sdim K p - 1))) • vac (𝕜 := K) := by
  have e := val_eq_zero h check_three
  rw [Expr.val_sub, Expr.val_smul, sub_eq_zero, Expr.val, Expr.val, val_matterSF, real_val] at e
  simpa only [ev_hMul, ev_hSub, ev_ofNat, Poly.ev_one, ev_pΨ, ev_pd] using e

end Matter

/-! ### The identity for `N = M + 1` -/

/-- **The element `T` for `N = M + 1`**: `2Ψ(Ψ-1) T = (Ψ-1) C(F) - Ψ C(A)`, where `C(F)` and `C(A)` are the normal
ordered Casimir elements of the currents `F` of `𝔤𝔩(M+1|L)` and of the currents `A` of `𝔤𝔩(M|L)`. -/
theorem oneT'_eq {F : Option I × Option I → W}
    (h : HasOPE (glOPE (oneParity p) (Ψ - sdim K (oneParity p)) 1) F) : oneT' K p Ψ F =
      (Ψ - 1) • casimirVector K (oneParity p) F - Ψ • casimirVector K p fun x => F (some x.1, some x.2) := by
  have e := Expr.val_eq_zero (oneReal h) oneSig_wf (ρ := env .none .none) ⟨rfl, rfl, by simp⟩ check_oneT
  rw [Expr.val_sub, val_oneTFormula (represents_gen h) rfl rfl rfl rfl, sub_eq_zero] at e
  rw [e]
  -- the sums over the indices of `𝔤𝔩(M+1|L)` are divided into the additional index and the other ones
  eval_formula [oneSF, casimirF, casimirVector, show (oneReal h).so = fun _ => 1 from rfl,
    show (oneReal h).val = vals Ψ (sdim K p) from rfl, show (oneReal h).pa = pab p from rfl,
    show (oneReal h).g = fun _ a b => F (opt a, opt b) from rfl, env_zero, Fintype.sum_option, Finset.sum_add_distrib,
    show sg K (oneParity p) none none = 1 from rfl, one_smul]
  rfl

end Values

end StressFormulas

end W1Infinity.BRST
