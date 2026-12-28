module

public import W1Infinity.BRST.Invariants.PairDegrees

import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Taylor's formula in the algebra of the free pairs

A vector of `Pairs K p` is a polynomial in the creation operators `y_a₍₋ₘ₋₁₎` and `x_a₍₋ₘ₋₁₎`, applied to the vacuum.
The annihilation operators `x_a₍ₘ₎` and `y_a₍ₘ₎` are the derivatives with respect to these variables, up to signs. Let
`v` have `s` letters `y`. For indices `b_i` and modes `m_i`, `i = 0, …, k-1`, let `Y_i = y_{b_i}₍₋ₘ₋₁₎` and
`D_i = x_{b_i}₍ₘ₎` with `m = m_i`. Then

    `∑ Y_{k-1} ⋯ Y_0 D_0 ⋯ D_{k-1} v = s(s-1)⋯(s-k+1) v`,

where the sum runs over all `b_i` and `m_i` (`taylor_y`). For `k = s` the right hand side is `s! v`, and
`D_0 ⋯ D_{s-1} v` contains no letter `y`. The formula for the letters `x` is `taylor_x`. Here a sign `-(-1)^{|a|}`
occurs for every derivative. The proofs are inductions on `k` with Euler's formula, which is the case `k = 1`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.PairOps

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE SignedTensors

variable {K : Type*} [CommRing K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {p : I → Parity}

/-- **Taylor's formula for the letters `y`.** The number of letters `y` in `v` is `z`, and all modes with an index `≥ M`
annihilate `v`. -/
theorem taylor_y {M : ℕ} {v : Pairs K p} {z : K} (hM : Voa.Bound (pairOPE K p) M v) (hv : numY K p v = z • v)
    (k : ℕ) : ∑ m : Fin k → Fin M, ∑ b : Fin k → I,
      desc (fun j => yCre K p (m j)) b (asc (fun j => xAnn K p (m j)) b v) = (∏ j ∈ Finset.range k, (z - j)) • v := by
  induction k with
  | zero => simp [desc, asc]
  | succ k ih =>
    rw [sum_cons, Finset.sum_comm, Finset.prod_range_succ, mul_comm, mul_smul, ← ih, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [sum_cons (α := I)]
    rw [Finset.sum_congr rfl fun m₀ _ => Finset.sum_comm, Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    -- the operators in the middle count the letters `y`
    have h1 : Voa.Bound (pairOPE K p) M (asc (fun j => xAnn K p (m j)) b v) :=
      asc_induction (P := Voa.Bound (pairOPE K p) M) (fun i e w hw => bound_op K p hw _ (Int.natCast_nonneg _)) b hM
    have h2 := asc_eigen (o := fun j => xAnn K p (m j)) (fun j e w => numY_xAnn (m j) e w) b hv
    rw [numY_eq_sum h1] at h2
    have h3 := congrArg (fun w => desc (fun j => yCre K p (m j)) b w) h2
    simp only [map_sum, map_smul] at h3
    refine Eq.trans ?_ (h3.trans ?_)
    · rfl
    · congr 1; ring

/-- **Taylor's formula for the letters `x`.** The number of letters `x` in `f` is `z`, and all modes with an index `≥ M`
annihilate `f`. -/
theorem taylor_x {M : ℕ} (k : ℕ) : ∀ {f : Pairs K p} {z : K}, Voa.Bound (pairOPE K p) M f → numX K p f = z • f →
    ∑ n : Fin k → Fin M, ∑ a : Fin k → I, (∏ i, -sgn K (p (a i))) •
      asc (fun j => xCre K p (n j)) a (desc (fun j => yAnn K p (n j)) a f) = (∏ j ∈ Finset.range k, (z - j)) • f := by
  induction k with
  | zero => intro f z _ _; simp [desc, asc]
  | succ k ih =>
    intro f z hM hf
    rw [sum_cons, Finset.prod_range_succ', Nat.cast_zero, sub_zero, mul_smul, ← hf, numX_eq_sum hM, Finset.smul_sum]
    refine Finset.sum_congr rfl fun n₀ _ => ?_
    simp only [sum_cons (α := I)]
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a₀ _ => ?_
    have h1 : numX K p (yAnn K p n₀ a₀ f) = (z - 1) • yAnn K p n₀ a₀ f := by
      rw [numX_yAnn, hf, map_smul]; module
    have h2 := congrArg (fun w => (-sgn K (p a₀)) • xCre K p n₀ a₀ w)
      (ih (bound_op K p hM _ (Int.natCast_nonneg _)) h1)
    simp only [map_sum, map_smul, Finset.smul_sum] at h2
    refine Eq.trans ?_ (h2.trans ?_)
    · refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun a _ => ?_
      rw [Fin.prod_univ_succ, smul_smul]
      rfl
    · rw [smul_comm]
      congr 1
      exact Finset.prod_congr rfl fun j _ => by push_cast; ring

end W1Infinity.BRST.PairOps
