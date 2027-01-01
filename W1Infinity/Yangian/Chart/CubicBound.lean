module

public import W1Infinity.Yangian.Chart.Filtration

/-!
# Error estimates for the cubic generator

The two factors of a quadratic correction each need their own scale c.
In the differentiated scalar product, ε₂ moves to the undifferentiated
factor. This keeps the entire error in the matrix filtration.

This file is a step in the proof of the basis theorem (`W1Infinity.Yangian.Basis.Descent`). It follows sections 2 and
6 of D. Gaiotto, M. Rapčák and Y. Zhou, arXiv:2309.16929, where the relations (A0)–(A5) and the algebras `A`, `B`, `D`
for matrices of size `K` are defined.
-/

@[expose] public section
noncomputable section
namespace W1Infinity.DoubleCurrent.Weights
attribute [local instance 100] LieRing.ofAssociativeRing
variable {R : Type*} [CommRing R] [Algebra ℚ R] {K : ℕ} {B : Type*} [Ring B] [Algebra R B]
  (W : Weights) (all : Prop) {a b r c : R} {f : Modes R K B} (H : Satisfies a b f)

omit [Algebra ℚ R] in
/-- Put a separate scale factor on each factor of a product. -/
theorem scaled_prod (ha : a = c*r) {x y : B} {i j : ℤ} (hx : c • x ∈ W.fil c f all i)
    (hy : c • y ∈ W.fil c f all j) : c • a • (x*y) ∈ W.fil c f all (i+j) := by
  rw [ha, mul_comm c r, mul_smul, smul_comm c r, ← smul_mul_assoc, ← mul_smul_comm]
  exact Submodule.smul_mem _ _ (W.mul c f all hx hy)

/-- Filtration bound for the scalar part of the cubic correction. -/
theorem scalar_correction (ha : a = c*r) (hs : allowed all (none : Slot R K)) (b : R) (d : ℕ) :
    c • correction a b f d ∈ W.fil c f all (W.v*d + 2*W.w) := by
  unfold correction
  rw [smul_sub, smul_comm c, mul_smul (rat R (3/2)) a, smul_comm c (rat R (3/2))]
  refine sub_mem (Submodule.smul_mem _ _ (W.widen c f all ?_ (W.basic c f all hs 0 d)))
    (Submodule.smul_mem _ _ ?_)
  · unfold wt; push_cast; linarith [W.hw]
  rw [Finset.smul_sum, Finset.smul_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  rw [smul_comm a, smul_comm c]
  refine Submodule.smul_mem _ _ ?_
  have e : W.wt 0 m + W.wt 0 (d-m) = W.v*d + 2*W.w := by
    unfold wt
    rw [Nat.cast_sub (Nat.le_of_lt_succ (Finset.mem_range.mp hm))]
    push_cast; ring
  rw [smul_add, smul_add, ← e, smul_comm a (a*b), smul_comm c (a*b)]
  exact add_mem (W.scaled_omega all ha _ _ _ _) (Submodule.smul_mem _ _
    (W.scaled_prod all ha (W.basic c f all hs 0 m) (W.basic c f all hs 0 (d-m))))

/-- The scalar cubic correction has two fewer indices than the bound
obtained by transferring the matrix action through (A4). -/
def gain : Slot R K → ℤ
  | none => W.u + W.v
  | some _ => 0

omit [CommRing R] [Algebra ℚ R] in
-- The gain uses only the distinction between slot types.
/-- The gain allowed in the filtration estimate is nonnegative. -/
theorem gain_nonneg (s : Slot R K) : 0 ≤ W.gain s := by
  cases s with
  | none => exact add_nonneg W.hu W.hv
  | some _ => exact le_rfl

include H

/-- `c` times the bracket of `T_{1,0}(X)` with `t_{0,m}` lies in the piece whose degree is that of `t_{0,m}` plus `u`.
-/
theorem transfer_bound (c : R) (X : Mat R K) (m : ℕ) :
    c • ⁅f (some X, 1, 0), f (none, 0, m)⁆ ∈ W.fil c f all (W.u + W.wt 0 m) := by
  cases m with
  | zero => rw [H.transfer_zero, smul_zero]; exact zero_mem _
  | succ m =>
    rw [H.transfer, smul_comm]
    refine Submodule.smul_mem _ _ (W.widen c f all ?_ (W.mat c f all X 0 m))
    unfold wt; push_cast; linarith [W.hu, W.hv]

/-- Filtration bound for the matrix part of the cubic correction. -/
theorem matrix_correction (ha : a = c*r) (X : Mat R K) (d : ℕ) :
    c • ⁅f (some X, 1, 0), correction a b f d⁆ ∈ W.fil c f all (W.u + W.v*d + 2*W.w) := by
  unfold correction
  rw [lie_sub, lie_smul, lie_smul, lie_sum, smul_sub, smul_comm c, mul_smul (rat R (3/2)) a, smul_comm c (rat R (3/2))]
  refine sub_mem (Submodule.smul_mem _ _ (W.widen c f all ?_ (W.transfer_bound all H c X d)))
    (Submodule.smul_mem _ _ ?_)
  · unfold wt; push_cast; linarith [W.hw]
  rw [Finset.smul_sum, Finset.smul_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  rw [lie_smul, smul_comm a, smul_comm c]
  refine Submodule.smul_mem _ _ ?_
  have e : W.u + (W.wt 0 m + W.wt 0 (d-m)) = W.u + W.v*d + 2*W.w := by
    unfold wt
    rw [Nat.cast_sub (Nat.le_of_lt_succ (Finset.mem_range.mp hm))]
    push_cast; ring
  rw [← e, lie_add, smul_add, smul_add]
  apply add_mem
  · rw [← lie_smul, ← lie_smul]
    exact W.matrix_one_acts all H ha X (W.scaled_omega all ha _ _ _ _)
  · rw [lie_smul, lie_prod, mul_smul, smul_add b, ← mul_smul_comm, ← smul_mul_assoc,
      ← H.identity_mode, ← H.identity_mode, smul_comm c a]
    simp only [smul_add]
    apply add_mem
    · rw [← add_assoc]
      exact Submodule.smul_mem _ _ (W.scaled_prod all ha
        (W.transfer_bound all H c X m) (W.mat c f all 1 0 (d-m)))
    · rw [add_left_comm]
      exact Submodule.smul_mem _ _ (W.scaled_prod all ha
        (W.mat c f all 1 0 m) (W.transfer_bound all H c X (d-m)))

/-- The cubic bracket on the axis has lower order error. -/
theorem cubic_axis_error (ha : a = c*r) (s : Slot R K) (hs : allowed all s) (m : ℕ) :
    c • (⁅f (none, 3, 0), f (s, 0, m+1)⁆ - (3*((m : R)+1)) • f (s, 2, m)) ∈
      W.fil c f all (W.u + W.v*(m-1 : ℤ) + 2*W.w - W.gain s) := by
  cases m with
  | zero => simp [H.cubic_mode_one]
  | succ d =>
    cases s with
    | none =>
      cases d with
      | zero => rw [H.cubic_two]; norm_num
      | succ d =>
        have h := H (.cubic d)
        simp only [defect, sub_eq_zero] at h
        rw [h, show ((d+1+1 : ℕ) : R) + 1 = d+3 by push_cast; ring, add_sub_cancel_left]
        refine W.widen c f all ?_ (W.scalar_correction all ha hs b d)
        rw [gain]; push_cast; exact le_of_eq (by ring)
    | some X =>
      have h := jacobi_of_zero (H.transfer_zero (some X) 3) (f (none, 0, d+3))
      have hc := H (.cubic d)
      simp only [defect, sub_eq_zero] at hc
      rw [hc, lie_add, lie_smul, H.transfer (some X) 0 (d+2), lie_smul,
        H.transfer (some X) 2 (d+1), smul_comm (3*((d : R)+3))] at h
      apply unscale _ (n := d+3) (by omega)
      rw [smul_comm _ c, smul_sub, show ((d+3 : ℕ) : R) = ((d+2 : ℕ) : R)+1 by push_cast; ring, ← h]
      have e : ∀ y : B, (((d+1 : ℕ) : R)+1) • (3*((d : R)+3)) • y =
          (((d+2 : ℕ) : R)+1) • (3*(((d+1 : ℕ) : R)+1)) • y := by
        intro y
        rw [← mul_smul, ← mul_smul]; congr 1; push_cast; ring
      rw [e, add_sub_cancel_left]
      refine W.widen c f all ?_ (W.matrix_correction all H ha X d)
      rw [gain]; push_cast; exact le_of_eq (by ring)

/-- The cubic bracket has the stated error in either chart filtration. -/
theorem cubic_error (ha : a = c*r) (s : Slot R K) (hs : allowed all s) (n m : ℕ) :
    c • (⁅f (none, 3, 0), f (s, n, m+1)⁆ - (3*((m : R)+1)) • f (s, n+2, m)) ∈
      W.fil c f all (W.u*(n+1 : ℤ) + W.v*(m-1 : ℤ) + 2*W.w - W.gain s) := by
  induction n generalizing m with
  | zero => simpa using W.cubic_axis_error all H ha s hs m
  | succ n ih =>
    have h := W.E_acts all H c (ih (m+1))
    rw [lie_smul, lie_sub, jacobi_of_zero (H.up_zero _ _), H.up, lie_smul, lie_smul, H.up] at h
    have e : ∀ y : B, (3*(((m+1 : ℕ) : R)+1)) • (2*((m : R)+1)) • y =
        (2*(((m+1 : ℕ) : R)+1)) • (3*((m : R)+1)) • y := by
      intro y
      rw [← mul_smul, ← mul_smul]; congr 1; ring
    rw [e, ← smul_sub, smul_comm c] at h
    apply unscale _ (n := 2*(m+1+1)) (by omega)
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_succ] at h ⊢
    refine W.widen c f all ?_ h
    exact le_of_eq (by ring)

/-- The adjoint action of the cubic generator shifts the filtration by its predicted degree. -/
theorem cubic_acts (ha : a = c*r) : W.acts c f all (f (none, 3, 0)) (2*W.u-W.v) := by
  apply W.acts_gen
  intro s hs n m
  cases m with
  | zero => rw [H.cubic_mode_zero, smul_zero]; exact zero_mem _
  | succ m =>
    have he := W.cubic_error all H ha s hs n m
    rw [smul_sub, smul_comm c] at he
    refine (Submodule.sub_mem_iff_left _ (Submodule.smul_mem _ _
      (W.widen c f all ?_ (W.basic c f all hs (n+2) m)))).mp (W.widen c f all ?_ he)
    all_goals unfold wt; push_cast; linarith [W.bound, W.gain_nonneg s]

end W1Infinity.DoubleCurrent.Weights
