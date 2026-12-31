module

public import W1Infinity.BRST.OneSignature

import VertexAlgebraTools.IndexCalculus.Weights

/-!
# The fields of low spin in the coset of `𝔤𝔩(M|L)` in `𝔤𝔩(M+1|L)`

The elements `oneJ`, `oneT`, `oneV` of `V^Ψ(𝔤𝔩(M+1|L))` are given by explicit formulas in the currents (see
`W1Infinity.BRST.Fields`). This file shows that they lie in the coset, that is, they commute with the currents `A_ab` of
`𝔤𝔩(M|L)`.

* `oneJ_mem`, `oneT_mem`, `oneV_mem`: the elements lie in `oneCoset p Ψ`.
* `oneJ_wt`, `oneT_wt`, `oneV_wt`: they have the conformal weights `1`, `2`, `3`. (Weights are counted in units of
  `1/2`.)

*Proof.* The elements are written as formulas of the calculus for operator products (`oneJFormula`, `oneTFormula`,
`oneVFormula`); that the values agree is proved in `val_oneJFormula`, `val_oneTFormula`, `val_oneVFormula`. The calculus
shows by a computation that the products `A_ab₍ₙ₎v`, `n ≥ 0`, vanish for the three elements `v`. The computation is the
same for all `M` and `L` and all levels.

The formulas of this file are stated for arbitrary fields `A`, `P`, `Q`, `u`, because the file
`W1Infinity.BRST.Embedding` uses them once more for the images of the currents under a free field map.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open VertexAlgebraTools VertexSuperAlgebra LinearOPE IndexCalculus W1Infinity.Calc IndexCalculus.Poly

namespace OneCalc

/-! ### Formulas -/

section Formulas

local infixr:75 " ⊙ " => Expr.mul (-1)
local infixr:73 " ± " => Expr.sign
local prefix:max "∂" => Expr.der

variable (A : ℕ → ℕ → Expr) (P Q : ℕ → Expr) (u : Expr)

/-- The formula for `oneJ'`, that is for `Ψ(Ψ-1) J`. -/
def oneJFormula : Expr := sum1 (A 10 10) - (pΨ - 1) • u

/-- The formula for `oneT'`, that is for `2Ψ(Ψ-1) T`. -/
def oneTFormula : Expr :=
  (pΨ - 1) • (u ⊙ u) + (2 * (pΨ - 1)) • sum1 (P 10 ⊙ Q 10) - sum2 ([(11, 11)] ± A 10 11 ⊙ A 11 10) +
    (pd * (pΨ - 1)) • ∂ u - (pΨ - 1) • sum1 (∂ (A 10 10))

/-- The formula for `oneV'`, that is for `12Ψ(Ψ-1) V`. -/
def oneVFormula : Expr :=
  (4 : Poly) • sum3 ([(11, 11), (12, 12)] ± A 10 11 ⊙ A 11 12 ⊙ A 12 10) +
    (2 : Poly) • sum2 (∂ (A 10 10) ⊙ A 11 11) +
    (6 * pΨ - 6 - 2 * pd) • sum2 ([(11, 11)] ± ∂ (A 10 11) ⊙ A 11 10) -
    (4 * (pΨ - 1)) • (u ⊙ u ⊙ u) - (12 * (pΨ - 1)) • sum1 (u ⊙ P 10 ⊙ Q 10) - (6 * pd * (pΨ - 1)) • (∂ u ⊙ u) +
    (6 * (pΨ - 1)) • sum1 (u ⊙ ∂ (A 10 10) - ∂ u ⊙ A 10 10) +
    (6 * (pΨ - 1) * (1 + pd - pΨ)) • sum1 (P 10 ⊙ ∂ (Q 10) - ∂ (P 10) ⊙ Q 10) +
    (pd * (pΨ - 1) * (1 - pd - pΨ)) • ∂ (∂ u) +
    ((pΨ - 1) * (pΨ - 1 + pd)) • sum1 (∂ (∂ (A 10 10))) -
    (12 * (pΨ - 1)) • sum2 ([(11, 11)] ± P 10 ⊙ Q 11 ⊙ A 11 10)

end Formulas

/-! ### Values of the formulas -/

section Values

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {W : Type*} [AddCommGroup W]
  [Module K W] [VertexSuperAlgebra K W]

/-- The formulas `A a b`, `P a`, `Q a`, `u` have the values `F_ab`, `F_ao`, `F_oa`, `F_oo` in the realization `R`. Here
`a`, `b` are labels `< 20` whose values are indices. -/
structure Represents {S : Sig} (R : IndexCalculus.Realization S K W I) (A : ℕ → ℕ → Expr) (P Q : ℕ → Expr) (u : Expr)
    (F : Option I × Option I → W) : Prop where
  A : ∀ (φ : ℕ → Ix I) (a b : ℕ), φ 0 = .none → a < 20 → b < 20 → isIdx (φ a) = true → isIdx (φ b) = true →
    (A a b).val R φ = F (opt (φ a), opt (φ b))
  P : ∀ (φ : ℕ → Ix I) (a : ℕ), φ 0 = .none → a < 20 → isIdx (φ a) = true → (P a).val R φ = F (opt (φ a), none)
  Q : ∀ (φ : ℕ → Ix I) (a : ℕ), φ 0 = .none → a < 20 → isIdx (φ a) = true → (Q a).val R φ = F (none, opt (φ a))
  u : ∀ φ : ℕ → Ix I, φ 0 = .none → u.val R φ = F (none, none)

variable {S : Sig} {R : IndexCalculus.Realization S K W I} {A : ℕ → ℕ → Expr} {P Q : ℕ → Expr} {u : Expr}
  {F : Option I × Option I → W} {p : I → Parity} {Ψ : K}

/-- The value of the formula for `oneJ'`. -/
theorem val_oneJFormula (h : Represents R A P Q u F) (hso : R.so = fun _ => 1) (hv : R.val = vals Ψ (sdim K p))
    {φ : ℕ → Ix I} (h0 : φ 0 = .none) : (oneJFormula A u).val R φ = oneJ' K Ψ F := by
  eval_formula [oneJFormula, oneJ', hso, hv, h0, h.u, h.A]

/-- The value of the formula for `oneT'`. -/
theorem val_oneTFormula (h : Represents R A P Q u F) (hso : R.so = fun _ => 1) (hv : R.val = vals Ψ (sdim K p))
    (hp : R.pa = pab p) {φ : ℕ → Ix I} (h0 : φ 0 = .none) : (oneTFormula A P Q u).val R φ = oneT' K p Ψ F := by
  eval_formula [oneTFormula, oneT', hso, hv, hp, h0, h.u, h.A, h.P, h.Q]

/-- The value of the formula for `oneV'`. -/
theorem val_oneVFormula (h : Represents R A P Q u F) (hso : R.so = fun _ => 1) (hv : R.val = vals Ψ (sdim K p))
    (hp : R.pa = pab p) {φ : ℕ → Ix I} (h0 : φ 0 = .none) : (oneVFormula A P Q u).val R φ = oneV' K p Ψ F := by
  eval_formula [oneVFormula, oneV', hso, hv, hp, h0, h.u, h.A, h.P, h.Q, ← mul_assoc, ratHalf_mul_two, one_mul]

end Values

/-! ### The products with the currents of `𝔤𝔩(M|L)` -/

section Computation

/- The next three theorems are computations: the calculus finds that a product `A_ab₍ₙ₎v` with `n ≥ 0` is zero. The
labels of `A_ab` are `2`, `3`. -/

private theorem regular_J :
    Expr.isRegular oneSig [(2, 1), (3, 1)] (.gen 4 2 3) (oneJFormula (.gen 4) (.gen 1 0 0)) = true := by
  decide +kernel

private theorem regular_T : Expr.isRegular oneSig [(2, 1), (3, 1)] (.gen 4 2 3)
    (oneTFormula (.gen 4) (.gen 2 · 0) (.gen 3 0) (.gen 1 0 0)) = true := by
  decide +kernel

private theorem regular_V : Expr.isRegular oneSig [(2, 1), (3, 1)] (.gen 4 2 3)
    (oneVFormula (.gen 4) (.gen 2 · 0) (.gen 3 0) (.gen 1 0 0)) = true := by
  decide +kernel

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {W : Type*} [AddCommGroup W]
  [Module K W] [VertexSuperAlgebra K W] {p : I → Parity} {Ψ : K} {F : Option I × Option I → W}
  (h : HasOPE (glOPE (oneParity p) (Ψ - sdim K (oneParity p)) 1) F)

/-- The generating fields of the types 4, 2, 3, 1 in the realization `oneReal h` are the currents `F_ab`, `F_ao`,
`F_oa`, `F_oo`. -/
theorem represents_gen : Represents (oneReal h) (.gen 4) (.gen 2 · 0) (.gen 3 0) (.gen 1 0 0) F where
  A _ _ _ _ _ _ _ _ := rfl
  P φ a h0 _ _ := congrArg (fun x => F (opt (φ a), opt x)) h0
  Q φ a h0 _ _ := congrArg (fun x => F (opt x, opt (φ a))) h0
  u _ h0 := congrArg (fun x => F (opt x, opt x)) h0

/-- if a formula passes the test, the current `A_ab` commutes with its value -/
private theorem prod_curr_eq_zero (a b : I) (n : ℕ) {e : Expr}
    (he : Expr.isRegular oneSig [(2, 1), (3, 1)] (.gen 4 2 3) e = true) :
    prod (𝕜 := K) (n : ℤ) (F (some a, some b)) (e.val (oneReal h) (args (.idx a) (.idx b) .none .none)) = 0 :=
  Expr.prod_eq_zero (oneReal h) oneSig_wf (fits_two a b) he n

include h

private theorem prod_oneJ' (a b : I) (n : ℕ) : prod (𝕜 := K) (n : ℤ) (F (some a, some b)) (oneJ' K Ψ F) = 0 := by
  have e := prod_curr_eq_zero h a b n regular_J
  rwa [val_oneJFormula (represents_gen h) rfl rfl rfl] at e

private theorem prod_oneT' (a b : I) (n : ℕ) : prod (𝕜 := K) (n : ℤ) (F (some a, some b)) (oneT' K p Ψ F) = 0 := by
  have e := prod_curr_eq_zero h a b n regular_T
  rwa [val_oneTFormula (represents_gen h) rfl rfl rfl rfl] at e

private theorem prod_oneV' (a b : I) (n : ℕ) : prod (𝕜 := K) (n : ℤ) (F (some a, some b)) (oneV' K p Ψ F) = 0 := by
  have e := prod_curr_eq_zero h a b n regular_V
  rwa [val_oneVFormula (represents_gen h) rfl rfl rfl rfl] at e

end Computation

end OneCalc

/-! ### The elements of the coset -/

section Coset

open OneCalc

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] (p : I → Parity)

/-- **The element `J` lies in the coset** of `𝔤𝔩(M|L)` in `V^Ψ(𝔤𝔩(M+1|L))`. -/
theorem oneJ_mem {Ψ : K} : oneJ p Ψ ∈ (oneCoset p Ψ).carrier :=
  Submodule.smul_mem _ _ (mem_commutant.mpr fun x n => prod_oneJ' (gen_hasOPE _) x.1 x.2 n)

/-- **The element `T` lies in the coset** of `𝔤𝔩(M|L)` in `V^Ψ(𝔤𝔩(M+1|L))`. -/
theorem oneT_mem {Ψ : K} : oneT p Ψ ∈ (oneCoset p Ψ).carrier :=
  Submodule.smul_mem _ _ (mem_commutant.mpr fun x n => prod_oneT' (gen_hasOPE _) x.1 x.2 n)

/-- **The element `V` lies in the coset** of `𝔤𝔩(M|L)` in `V^Ψ(𝔤𝔩(M+1|L))`. -/
theorem oneV_mem {Ψ : K} : oneV p Ψ ∈ (oneCoset p Ψ).carrier :=
  Submodule.smul_mem _ _ (mem_commutant.mpr fun x n => prod_oneV' (gen_hasOPE _) x.1 x.2 n)

variable (Ψ : K)

omit [Algebra ℚ K] in
private theorem curr_wt (x : Option I × Option I) : curr (oneParity p) (Ψ - sdim K (oneParity p)) 1 x ∈
    (glWeight (oneParity p) (Ψ - sdim K (oneParity p)) 1).wtSpace 2 :=
  (Weight.mem_wtSpace _).mpr (Weight.energy_gen _ x)

omit [Algebra ℚ K] in
/-- `J` has the conformal weight `1`. -/
theorem oneJ_wt : oneJ p Ψ ∈ (glWeight (oneParity p) (Ψ - sdim K (oneParity p)) 1).wtSpace 2 :=
  Submodule.smul_mem _ _ (sub_mem (sum_mem fun _ _ => curr_wt p Ψ _) (Submodule.smul_mem _ _ (curr_wt p Ψ _)))

/-- `T` has the conformal weight `2`. -/
theorem oneT_wt : oneT p Ψ ∈ (glWeight (oneParity p) (Ψ - sdim K (oneParity p)) 1).wtSpace 4 :=
  Submodule.smul_mem _ _ ((Weight.isWeightFamily _ rfl).oneT' p Ψ (curr_wt p Ψ))

/-- `V` has the conformal weight `3`. -/
theorem oneV_wt : oneV p Ψ ∈ (glWeight (oneParity p) (Ψ - sdim K (oneParity p)) 1).wtSpace 6 :=
  Submodule.smul_mem _ _ ((Weight.isWeightFamily _ rfl).oneV' p Ψ (curr_wt p Ψ))

end Coset

end W1Infinity.BRST
