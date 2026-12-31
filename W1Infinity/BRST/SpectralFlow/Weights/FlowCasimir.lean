module

public import VertexAlgebraTools.Modules.SpectralFlow
public import W1Infinity.BRST.StressFormulas

import VertexAlgebraTools.Modules.ShiftedModes
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The Casimir vector of currents and spectral flows

Let `S` and `S'` be two structures of a module over a vertex superalgebra `V` on the same space. The modes for `S` are
written `x₍ₙ₎`. Suppose that `V` contains currents `X_ab` of the general linear superalgebra of a finite set of indices
with the form `α str(xy) + str(x) str(y)`, and that they act for `S'` by

    X_ab₍ₙ₎ ↦ X_ab₍ₙ₊f(a)-f(b)₎ + δ_{n,0} δ_{ab} κ_a,        κ_a = (-1)^{|a|} (α f(a) + F),    F = ∑_c (-1)^{|c|} f(c),

with integers `f(a)`. So the currents act by the spectral flow with the current `h = ∑_a f(a) X_aa`. The number `κ_a` is
the coefficient of the double pole in the operator product of `X_aa` with `h` (`sum_form_diag` in `FlowOperators`). This
file determines the action of the Casimir vector `C = ∑ (-1)^{|b|} X_ab X_ba` for `S'`. If the level `α + d` is
different from zero, where `d` is the superdimension, then the Sugawara vector is the multiple `C/(2(α + d))` of `C`.

* `act_one_casimirVector`: **`C₍₁₎` acts for `S'` by** `C₍₁₎ + 2(α + d) h₍₀₎ + (α + d)(α ∑_a (-1)^{|a|} f(a)² + F²)`.
* `VertexSuperModule.act_one_normal_of_singular`: a general formula, `(x₍₋₁₎y)₍₁₎v = ± y₍₀₎x₍₀₎v`, if the positive modes
  of `x` and `y` annihilate `v`.

*Proof of the first statement.* Let `a ≠ b` and `k = f(a) - f(b)`. The modes of `X_ab` and `X_ba` are shifted by `k` and
`-k`. By the formula for products of shifted elements (`VertexSuperModule.act_prod_of_shifted`) the difference of the
two actions of `(X_ab X_ba)₍₁₎` is `k (X_ab₍₀₎X_ba)₍₀₎ + k(k-1)/2 (X_ab₍₁₎X_ba)₍₋₁₎`. Here `X_ab₍₀₎X_ba` is the
difference of `X_aa` and `(-1)^{|a|+|b|} X_bb`, and `X_ab₍₁₎X_ba` is the number `(-1)^{|a|} α`. For `a = b` there is no
shift, but a constant is added to the zero mode of `X_aa`. In this case the difference of the two actions of
`(X_aa X_aa)₍₁₎` is `2κ_a X_aa₍₀₎ + κ_a²`. In the sum over all `a` and `b` the operator `X_aa₍₀₎` has the coefficient
`2(d f(a) - F)` from the terms of the first kind and the coefficient `2(α f(a) + F)` from the terms of the second kind.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open VertexAlgebraTools VertexSuperAlgebra LinearOPE

variable {K : Type*} [Field K] [Algebra ℚ K] {V M : Type*} [AddCommGroup V] [Module K V] [VertexSuperAlgebra K V]
  [AddCommGroup M] [Module K M]

end W1Infinity.BRST

namespace VertexAlgebraTools.VertexSuperModule

open W1Infinity W1Infinity.BRST LinearOPE VertexSuperAlgebra

variable {K : Type*} [Field K] [Algebra ℚ K] {V M : Type*} [AddCommGroup V] [Module K V] [VertexSuperAlgebra K V]
  [AddCommGroup M] [Module K M]

variable {S S' : VertexSuperModule K V M} {x y : V}

/-- The mode with the index one of a normal ordered product of two shifted elements. Let `x` act for `S'` by the modes
`x₍ₙ₊ₖ₎` of `S`, and `y` by the modes `y₍ₙ₋ₖ₎`, and let `x₍ⱼ₎y = 0` for `j ≥ 2`. Then `(x₍₋₁₎y)₍₁₎` acts for `S'` by
`(x₍₋₁₎y)₍₁₎ + k (x₍₀₎y)₍₀₎ + k(k-1)/2 (x₍₁₎y)₍₋₁₎`. -/
private theorem act_one_normal_of_shifted {q r : Parity} (hx : proj (𝕜 := K) q x = x)
    (hy : proj (𝕜 := K) r y = y) {k : ℤ}
    (hx' : ∀ n v, S'.act n x v = S.act (n + k) x v) (hy' : ∀ n v, S'.act n y v = S.act (n + -k) y v)
    (h2 : ∀ j : ℕ, 2 ≤ j → prod (𝕜 := K) (j : ℤ) x y = 0) (v : M) :
    S'.act 1 (prod (𝕜 := K) (-1) x y) v = S.act 1 (prod (𝕜 := K) (-1) x y) v +
      (k : K) • S.act 0 (prod (𝕜 := K) 0 x y) v + ((k : K) * (k - 1) / 2) • S.act (-1) (prod (𝕜 := K) 1 x y) v := by
  have h3 : genChoose (k : K) 2 = (k : K) * (k - 1) / 2 := by
    rw [genChoose_two, ratHalf, map_div₀, map_one, map_ofNat]
    ring
  rw [act_prod_of_shifted hx hy hx' hy', finiteSum_eq_sum_range (N := 3) fun j hj => by
    rw [show (-1 : ℤ) + j = ((j - 1 : ℕ) : ℤ) by omega, h2 _ (by omega), map_zero, LinearMap.zero_apply, smul_zero]]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    genChoose_zero_right, genChoose_one_right, h3, one_smul, add_neg_cancel_right, sub_zero, add_zero, sub_self,
    neg_add_cancel, show (-1 : ℤ) + 2 = 1 by norm_num, show (1 : ℤ) - 2 = -1 by norm_num]

variable (S) in
/-- **A normal ordered product on a vector that is annihilated by the positive modes.** Let `x₍ₙ₎v = y₍ₙ₎v = 0` for all
`n ≥ 1`. Then `(x₍₋₁₎y)₍₁₎v = ± y₍₀₎x₍₀₎v`, where the sign is negative if `x` and `y` are odd. -/
theorem act_one_normal_of_singular {q r : Parity} (hx : proj (𝕜 := K) q x = x) (hy : proj (𝕜 := K) r y = y) {v : M}
    (h1 : ∀ k : ℕ, S.act ((k : ℤ) + 1) x v = 0) (h2 : ∀ k : ℕ, S.act ((k : ℤ) + 1) y v = 0) :
    S.act 1 (prod (𝕜 := K) (-1) x y) v = Parity.koszulSign K q r • S.act 0 y (S.act 0 x v) := by
  rw [S.normal_formula hx hy, finiteSum_eq_single 0 fun j hj => ?_]
  · rw [add_comm (1 : ℤ), h2, map_zero, zero_add, Nat.cast_zero, sub_self, sub_zero]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    rw [add_comm (1 : ℤ), h2, Nat.cast_succ, h1, map_zero, map_zero, smul_zero, add_zero]

end VertexAlgebraTools.VertexSuperModule

namespace W1Infinity.BRST

open VertexAlgebraTools LinearOPE VertexSuperAlgebra

variable {K : Type*} [Field K] [Algebra ℚ K] {V M : Type*} [AddCommGroup V] [Module K V] [VertexSuperAlgebra K V]
  [AddCommGroup M] [Module K M]

/-! ### The Casimir vector -/

section Casimir

variable {R : Type*} [Fintype R] [DecidableEq R] {p : R → Parity} {α : K} {X : R × R → V}
  (hX : HasOPE (glOPE p α 1) X) {S S' : VertexSuperModule K V M} (f : R → ℤ)

omit [Fintype R] in
include hX in
/-- The mode with the index one of a product `X_ab X_ba` for a module with a spectral flow. -/
private theorem act_one_currents (κ : R → K) (h : ∀ n x v, S'.act n (X x) v = S.act (n + (f x.1 - f x.2)) (X x) v +
      if n = 0 then (if x.1 = x.2 then κ x.1 • v else 0) else 0) (a b : R) (v : M) :
    S'.act 1 (prod (𝕜 := K) (-1) (X (a, b)) (X (b, a))) v = S.act 1 (prod (𝕜 := K) (-1) (X (a, b)) (X (b, a))) v +
      ((f a : K) - f b) • (S.act 0 (X (a, a)) v - (sgn K (p a) * sgn K (p b)) • S.act 0 (X (b, b)) v) +
        (α * sgn K (p a) * (((f a : K) - f b) * ((f a : K) - f b - 1) / 2)) • v +
          if a = b then (2 * κ a) • S.act 0 (X (a, a)) v + (κ a * κ a) • v else 0 := by
  have hpar : ∀ x, proj (𝕜 := K) (p x.1 + p x.2) (X x) = X x := hX.homog
  by_cases hab : a = b
  · subst hab
    have he : proj (𝕜 := K) .even (X (a, a)) = X (a, a) := by
      rw [← Parity.add_self (p a)]; exact hpar (a, a)
    have h1 : ∀ n v, S'.act n (X (a, a)) v = S.act (n + 0) (X (a, a)) v + if n = 0 then κ a • v else 0 := fun n v => by
      rw [h, sub_self, ite_eq_left rfl]
    -- without a shift only the zero modes of the two factors contribute
    rw [VertexSuperModule.act_normal_of_shifted he he (by simp) (by simp) h1 h1,
      finiteSum_eq_single 0 fun j hj => by
        obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
        rw [Int.cast_zero, genChoose_zero_succ, zero_smul], ite_eq_left rfl, ite_eq_left rfl]
    simp only [Int.cast_zero, genChoose_zero_right, one_smul, Nat.cast_zero, add_zero, sub_zero, sub_self]
    module
  · have h1 : ∀ n v, S'.act n (X (a, b)) v = S.act (n + (f a - f b)) (X (a, b)) v := fun n v => by
      rw [h, ite_eq_right hab, ite_self, add_zero]
    have h2 : ∀ n v, S'.act n (X (b, a)) v = S.act (n + -(f a - f b)) (X (b, a)) v := fun n v => by
      rw [h, ite_eq_right (Ne.symm hab), ite_self, add_zero, neg_sub]
    rw [VertexSuperModule.act_one_normal_of_shifted (hpar (a, b)) (hpar (b, a)) h1 h2
      fun j hj => hX.ge_two _ _ _ (by omega), hX.one, hX.zero, ite_eq_right hab, add_zero]
    have h3 : Finsupp.linearCombination K X ((glOPE p α 1).lin (a, b) (b, a)) =
        X (a, a) - (sgn K (p a) * sgn K (p b)) • X (b, b) := by
      refine (linComb_glBracket p (a, b) (b, a) X).trans ?_
      rw [ite_eq_left rfl, ite_eq_left rfl, Parity.add_comm (p b) (p a), ← sgn_eq, sgn_add]
    have h4 : (glOPE p α 1).double (a, b) (b, a) = α * sgn K (p a) := by
      change α * strForm p (a, b) (b, a) + 1 * (strace p (a, b) * strace p (b, a)) = _
      simp [strForm, strace, hab]
    rw [h3, h4, map_smul, LinearMap.smul_apply, S.vac_neg_one, show (glOPE p α 1).simple (a, b) (b, a) = 0 from rfl,
      zero_smul, add_zero, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply]
    push_cast
    module

include hX in
/-- **The Casimir vector and spectral flows.** Let `X_ab` be currents of the general linear superalgebra of a finite set
of indices with the form `α str(xy) + str(x) str(y)`, in a vertex superalgebra that acts on `M` by two module structures
`S` and `S'`. Let `f` be a function on the set of the indices with integral values, and suppose that the currents act
for `S'` by

    X_ab₍ₙ₎ ↦ X_ab₍ₙ₊f(a)-f(b)₎ + δ_{n,0} δ_{ab} (-1)^{|a|} (α f(a) + F),        F = ∑_c (-1)^{|c|} f(c).

So they act by the spectral flow with the current `h = ∑_a f(a) X_aa`. Let `d` be the superdimension, and let
`C = ∑ (-1)^{|b|} X_ab X_ba` be the Casimir vector. Then `C₍₁₎` acts for `S'` by

    C₍₁₎ + 2(α + d) h₍₀₎ + (α + d)(α ∑_a (-1)^{|a|} f(a)² + F²). -/
theorem act_one_casimirVector (h : ∀ n x v, S'.act n (X x) v = S.act (n + (f x.1 - f x.2)) (X x) v +
      if n = 0 then (if x.1 = x.2 then (sgn K (p x.1) * (α * f x.1 + ∑ c, sgn K (p c) * f c)) • v else 0) else 0)
    (v : M) :
    S'.act 1 (casimirVector K p X) v = S.act 1 (casimirVector K p X) v +
      (2 * (α + sdim K p)) • ∑ a, (f a : K) • S.act 0 (X (a, a)) v +
        ((α + sdim K p) * (α * ∑ a, sgn K (p a) * (f a : K) ^ 2 + (∑ a, sgn K (p a) * (f a : K)) ^ 2)) • v := by
  have : CharZero K := algebraRat.charZero K
  set F := ∑ c, sgn K (p c) * (f c : K) with hF
  have hs : ∀ a, sgn K (p a) * sgn K (p a) = 1 := fun a => sgn_mul_self _
  -- the coefficient of `X_aa₍₀₎` in the sum of the terms with the simple poles
  have h1 : ∀ a, ∑ b, sgn K (p b) * ((f a : K) - f b) = sdim K p * f a - F := fun a => by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sdim, hF]
  have h2 : ∑ a, ∑ b, sgn K (p b) • ((f a : K) - f b) •
      (S.act 0 (X (a, a)) v - (sgn K (p a) * sgn K (p b)) • S.act 0 (X (b, b)) v) =
        ∑ a, (2 * (sdim K p * f a - F)) • S.act 0 (X (a, a)) v := by
    have h3 : ∀ a b, sgn K (p b) • ((f a : K) - f b) •
        (S.act 0 (X (a, a)) v - (sgn K (p a) * sgn K (p b)) • S.act 0 (X (b, b)) v) =
          (sgn K (p b) * ((f a : K) - f b)) • S.act 0 (X (a, a)) v +
            (sgn K (p a) * ((f b : K) - f a)) • S.act 0 (X (b, b)) v := fun a b => by
      rw [smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul]
      congr 2
      linear_combination (-(sgn K (p a)) * ((f a : K) - f b)) * hs b
    simp only [h3, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun a b => (sgn K (p a) * ((f b : K) - f a)) • S.act 0 (X (b, b)) v)]
    simp only [← Finset.sum_smul, h1]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [← add_smul, two_mul]
  -- the constants from the double poles
  have h3 : ∑ a, ∑ b, sgn K (p b) * (α * sgn K (p a) * (((f a : K) - f b) * ((f a : K) - f b - 1) / 2)) =
      α * (sdim K p * ∑ a, sgn K (p a) * (f a : K) ^ 2 - F ^ 2) := by
    have h4 : ∀ a b, sgn K (p b) * (α * sgn K (p a) * (((f a : K) - f b) * ((f a : K) - f b - 1) / 2)) =
        α / 2 * (sgn K (p b) * (sgn K (p a) * (f a : K) ^ 2) + sgn K (p a) * (sgn K (p b) * (f b : K) ^ 2) -
          2 * ((sgn K (p a) * f a) * (sgn K (p b) * f b)) -
            (sgn K (p b) * (sgn K (p a) * f a) - sgn K (p a) * (sgn K (p b) * f b))) := fun a b => by ring
    simp only [h4, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [← hF, sdim]
    ring
  -- the constants from the zero modes
  have h5 : ∑ a, sgn K (p a) * ((sgn K (p a) * (α * f a + F)) * (sgn K (p a) * (α * f a + F))) =
      α ^ 2 * ∑ a, sgn K (p a) * (f a : K) ^ 2 + 2 * α * F ^ 2 + sdim K p * F ^ 2 := by
    have h6 : ∀ a, sgn K (p a) * ((sgn K (p a) * (α * f a + F)) * (sgn K (p a) * (α * f a + F))) =
        α ^ 2 * (sgn K (p a) * (f a : K) ^ 2) + 2 * α * F * (sgn K (p a) * f a) + sgn K (p a) * F ^ 2 := fun a => by
      linear_combination (sgn K (p a) * (α * f a + F) ^ 2) * hs a
    simp only [h6, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [← hF, sdim]
    ring
  have h6 : ∀ b, sg K p b b = sgn K (p b) := fun b => (sgn_eq _).symm
  simp only [casimirVector, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, h6]
  simp only [act_one_currents hX f (fun a => sgn K (p a) * (α * f a + F)) h, smul_add, Finset.sum_add_distrib, h2]
  have h7 : ∀ a b, sgn K (p b) • (if a = b then (2 * (sgn K (p a) * (α * f a + F))) • S.act 0 (X (a, a)) v +
      (sgn K (p a) * (α * f a + F) * (sgn K (p a) * (α * f a + F))) • v else 0) =
        if a = b then (2 * (α * f a + F)) • S.act 0 (X (a, a)) v +
          (sgn K (p a) * ((sgn K (p a) * (α * f a + F)) * (sgn K (p a) * (α * f a + F)))) • v else 0 := fun a b => by
    by_cases hab : a = b
    · subst hab
      rw [ite_eq_left rfl, ite_eq_left rfl, smul_add, smul_smul, smul_smul]
      congr 2
      linear_combination (2 * (α * f a + F)) * hs a
    · rw [ite_eq_right hab, ite_eq_right hab, smul_zero]
  simp only [h7, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_add_distrib, smul_smul]
  simp only [← Finset.sum_smul, h3, h5]
  have h8 : (2 * (α + sdim K p)) • ∑ a, (f a : K) • S.act 0 (X (a, a)) v =
      ∑ a, (2 * (sdim K p * f a - F)) • S.act 0 (X (a, a)) v + ∑ a, (2 * (α * f a + F)) • S.act 0 (X (a, a)) v := by
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [smul_smul, ← add_smul]; congr 1; ring
  rw [h8]
  module

end Casimir

end W1Infinity.BRST
