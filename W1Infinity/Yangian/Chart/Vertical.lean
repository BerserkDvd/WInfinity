module

public import W1Infinity.Yangian.Chart.Cubic

/-!
# The vertical current relations

Boundary cases of the estimates in section 2.6 of the paper below. We recover the full current
bracket by lowering (A3), lowering (A4) twice and applying Jacobi. All the
quadratic terms are accounted for before they disappear under lowering.

This file is a step in the proof of the basis theorem (`W1Infinity.Yangian.Basis.Descent`). It follows sections 2 and
6 of D. Gaiotto, M. Rapčák and Y. Zhou, arXiv:2309.16929, where the relations (A0)–(A5) and the algebras `A`, `B`, `D`
for matrices of size `K` are defined.
-/

@[expose] public section
noncomputable section
namespace W1Infinity.DoubleCurrent.Satisfies
attribute [local instance 100] LieRing.ofAssociativeRing
variable {R : Type*} [CommRing R] [Algebra ℚ R] {K : ℕ}
  {B : Type*} [Ring B] [Algebra R B] {a b : R} {f : Modes R K B}
  (H : Satisfies a b f)
include H

/-- The matrix contraction is invariant under the indicated action. -/
theorem omega_fixed (m l : ℕ) (X Y : Mat R K) :
    ⁅f (none, 0, 2), omegaPair f m l X Y⁆ = 0 := by
  simp only [omegaPair, lie_sum, lie_prod, H.down_zero, zero_mul, mul_zero,
    add_zero, Finset.sum_const_zero]

/-- The correction term is invariant under the same action. -/
theorem correction_fixed (d : ℕ) :
    ⁅f (none, 0, 2), correction a b f d⁆ = 0 := by
  simp only [correction, lie_sub, lie_smul, H.down_zero, lie_sum, lie_add, H.omega_fixed,
    lie_prod, zero_mul, mul_zero, add_zero, smul_zero, Finset.sum_const_zero, sub_zero]

/-- Lowering identity for the mixed bracket. -/
theorem mixed_down (n : ℕ) (X Y : Mat R K) :
    ⁅f (none, 0, 2), mixed a b f n X Y⁆ = (-2 : R) • f (some (X*Y-Y*X), 0, n+1) := by
  simp only [mixed, lie_sub, lie_add, lie_smul, lie_sum, H.omega_fixed, H.down_zero, H.down _ 0 n,
    smul_zero, sub_zero, add_zero, Finset.sum_const_zero, Nat.cast_zero, zero_add, mul_one]

/-- The current relation at index one. -/
theorem current_one (X Y : Mat R K) (n : ℕ) :
    ⁅f (some X, 0, 1), f (some Y, 0, n)⁆ = f (some (X*Y-Y*X), 0, 1+n) := by
  have h := H (.matrix n X Y)
  simp only [defect, sub_eq_zero] at h
  have g := congrArg (fun z : B => ⁅f (none, 0, 2), z⁆) h
  rw [leibniz_lie, H.down_zero, lie_zero, add_zero, H.down (some X) 0 0, smul_lie,
    H.mixed_down] at g
  apply cancel_nat (R := R) (n := 2) (by decide)
  simpa [Nat.add_comm 1] using g

/-- The result of two successive lowering steps. -/
theorem lower_twice : ⁅f (none, 0, 2), ⁅f (none, 0, 2), f (none, 3, 0)⁆⁆ =
    (24 : R) • f (none, 1, 2) := by
  rw [H.down none 2 0, lie_smul, H.down none 1 1]
  norm_num [← mul_smul]

/-- Control the error after lowering a current relation. -/
theorem lower_error (s : Slot R K) (d : ℕ) :
    ⁅f (none, 0, 2), ⁅f (none, 0, 2), ⁅f (s, 1, 0), correction a b f d⁆⁆⁆ = 0 := by
  rw [leibniz_lie (f (none, 0, 2)) (f (s, 1, 0)), H.correction_fixed, lie_zero, add_zero,
    leibniz_lie, H.correction_fixed, lie_zero, add_zero, H.down s 0 0, lie_smul,
    H.down_zero, smul_zero, zero_lie]

/-- The vertical current relation in higher degree. -/
theorem vertical_high (s : Slot R K) (d : ℕ) :
    ⁅f (none, 1, 2), f (s, 0, d+2)⁆ = ((d : R)+2) • f (s, 0, d+3) := by
  have e := jacobi_of_zero (H.transfer_zero s 3) (f (none, 0, d+3))
  have hc := H (.cubic d)
  simp only [defect, sub_eq_zero] at hc
  rw [hc, lie_add, lie_smul, H.transfer s 2 (d+1), H.transfer s 0 (d+2), lie_smul] at e
  have g := congrArg (fun z : B => ⁅f (none, 0, 2), ⁅f (none, 0, 2), z⁆⁆) e
  rw [lie_add, lie_add, H.lower_error, add_zero, lie_smul, lie_smul, lie_smul, lie_smul, H.down s 1 (d+1),
      lie_smul, H.down s 0 (d+2), lie_smul, lie_smul,
      leibniz_lie (f (none, 0, 2)) (f (none, 3, 0)), H.down_zero, lie_zero, add_zero,
      leibniz_lie, H.down_zero, lie_zero, add_zero, H.lower_twice, smul_lie] at g
  apply cancel_nat (R := R) (n := (d+2+1)*24) (by omega)
  push_cast at g ⊢
  rw [mul_smul, ← g]
  module

/-- The vertical current relation in every degree. -/
theorem vertical (s : Slot R K) (n : ℕ) :
    ⁅f (none, 1, 2), f (s, 0, n)⁆ = (n : R) • f (s, 0, n+1) := by
  have h {x y : B} (he : x = y) := congrArg (fun z : B => ⁅f (none, 0, 2), ⁅f (none, 0, 2), z⁆⁆) he
  match n with
  | 0 =>
    have g := h (H.cubic_mode_zero s 0)
    rw [leibniz_lie (f (none, 0, 2)) (f (none, 3, 0)), H.down_zero, lie_zero, add_zero,
      leibniz_lie, H.down_zero, lie_zero, add_zero, H.lower_twice, smul_lie] at g
    apply cancel_nat (R := R) (n := 24) (by decide)
    simpa using g
  | 1 =>
    have g := h (H.cubic_mode_one s 0)
    rw [leibniz_lie (f (none, 0, 2)) (f (none, 3, 0)), H.down_zero, lie_zero, add_zero,
      leibniz_lie, H.down_zero, lie_zero, add_zero, H.lower_twice, smul_lie,
      lie_smul, H.down s 1 0, lie_smul, lie_smul, H.down s 0 1] at g
    apply cancel_nat (R := R) (n := 24) (by decide)
    norm_num at g ⊢
    rw [g]; module
  | d+2 => simpa only [Nat.cast_add, Nat.cast_ofNat] using H.vertical_high s d

/-- Propagate a bracket with a degree-zero and a degree-one initial value. -/
theorem propagate (s t : Slot R K) (C : ℕ → B)
    (hc : ∀ k, ⁅f (none, 1, 2), C k⁆ = (k : R) • C (k+1))
    (h0 : ∀ m, ⁅f (s, 0, 0), f (t, 0, m)⁆ = C (0+m))
    (h1 : ∀ m, ⁅f (s, 0, 1), f (t, 0, m)⁆ = C (1+m)) (n m : ℕ) :
    ⁅f (s, 0, n), f (t, 0, m)⁆ = C (n+m) := by
  cases n with
  | zero => exact h0 m
  | succ n =>
    induction n generalizing m with
    | zero => exact h1 m
    | succ n ih =>
      have h := lie_lie (f (none, 1, 2)) (f (s, 0, n+1)) (f (t, 0, m))
      rw [H.vertical, H.vertical, smul_lie, lie_smul, ih, ih, hc] at h
      apply cancel_nat (R := R) (n := n+1) (by omega)
      rw [h, show n+1+1+m = n+1+m+1 by omega, show n+1+(m+1) = n+1+m+1 by omega]
      push_cast
      module

/-- The current bracket propagated to arbitrary indices. -/
theorem current (X Y : Mat R K) (n m : ℕ) :
    ⁅f (some X, 0, n), f (some Y, 0, m)⁆ = f (some (X*Y-Y*X), 0, n+m) := by
  apply H.propagate (some X) (some Y) (fun k => f (some (X*Y-Y*X), 0, k))
    (H.vertical _) _ (H.current_one X Y)
  intro k
  simpa only [defect, sub_eq_zero, Nat.zero_add] using H (.act k X Y)

/-- The scalar vertical tower commutes with both sorts of vertical modes. -/
theorem scalar_current (s : Slot R K) (n m : ℕ) :
    ⁅f (none, 0, n), f (s, 0, m)⁆ = 0 := by
  apply H.propagate none s (fun _ => 0) (by simp) (H.central s 0) _ n m
  intro k
  simpa using H.low 0 1 (by decide) s 0 k

/-- The action of gl(K) on both indices follows from (A1) and (A2). -/
theorem gl_action (X Y : Mat R K) (n m : ℕ) :
    ⁅f (some X, 0, 0), f (some Y, n, m)⁆ = f (some (X*Y-Y*X), n, m) := by
  induction n generalizing m with
  | zero => simpa using H.current X Y 0 m
  | succ n ih =>
    have h := congrArg (fun z : B => ⁅f (none, 2, 0), z⁆) (ih (m+1))
    rw [jacobi_of_zero (H.up_zero _ _), H.up, lie_smul, H.up] at h
    apply cancel_nat (R := R) (n := 2*(m+1)) (by omega)
    push_cast
    exact h

/-- The scalar modes are invariant under `gl(K)`: `[T_{0,0}(X), t_{n,m}] = 0`. -/
theorem gl_invariant (X : Mat R K) (n m : ℕ) :
    ⁅f (some X, 0, 0), f (none, n, m)⁆ = 0 := by
  induction n generalizing m with
  | zero => rw [← lie_skew, H.scalar_current, neg_zero]
  | succ n ih =>
    have h := congrArg (fun z : B => ⁅f (none, 2, 0), z⁆) (ih (m+1))
    rw [jacobi_of_zero (H.up_zero _ _), H.up, lie_smul, lie_zero] at h
    apply cancel_nat (R := R) (n := 2*(m+1)) (by omega)
    push_cast
    rw [h, smul_zero]

end W1Infinity.DoubleCurrent.Satisfies
