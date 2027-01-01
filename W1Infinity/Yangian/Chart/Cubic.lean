module

public import W1Infinity.Yangian.Chart.Raising

/-!
# From (A4) to (A5), in arbitrary rank

A product whose factors have raising heights at most i and j has height at most
i+j. Thus the correction at degree d+3 disappears after d+1 applications of
ad(t₂₀). Raising the leading term in parallel proves the exact cubic brackets
with second indices 2, 1 and 0. The matrix calculation then uses (A3).

This file is a step in the proof of the basis theorem (`W1Infinity.Yangian.Basis.Descent`). It follows sections 2 and
6 of D. Gaiotto, M. Rapčák and Y. Zhou, arXiv:2309.16929, where the relations (A0)–(A5) and the algebras `A`, `B`, `D`
for matrices of size `K` are defined.
-/

@[expose] public section
noncomputable section
namespace W1Infinity.DoubleCurrent
attribute [local instance 100] LieRing.ofAssociativeRing
variable {B : Type*} [Ring B]

/-- The n-th iterate of ad(e) kills x. -/
def Killed (e : B) : ℕ → B → Prop
  | 0, x => x = 0
  | n+1, x => Killed e n ⁅e, x⁆

namespace Killed
variable {e x y : B} {n m : ℕ}
/-- Every iterated adjoint kills zero. -/
theorem zero (e : B) (n : ℕ) : Killed e n 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Killed, lie_zero]; exact ih

/-- A common vanishing bound survives addition. -/
theorem add (hx : Killed e n x) (hy : Killed e n y) : Killed e n (x+y) := by
  induction n generalizing x y with
  | zero => rw [Killed] at *; rw [hx, hy, add_zero]
  | succ n ih => rw [Killed, lie_add]; exact ih hx hy

/-- Scalar multiplication preserves a vanishing bound. -/
theorem smul {R : Type*} [CommRing R] [Algebra R B] (r : R)
    (hx : Killed e n x) : Killed e n (r • x) := by
  induction n generalizing x with
  | zero => rw [Killed] at *; rw [hx, smul_zero]
  | succ n ih => rw [Killed, lie_smul]; exact ih hx

/-- A common vanishing bound survives subtraction. -/
theorem sub (hx : Killed e n x) (hy : Killed e n y) : Killed e n (x-y) := by
  simpa [sub_eq_add_neg] using hx.add (hy.smul (-1 : ℤ))

/-- An iterated adjoint kills a finite sum if it kills every term. -/
theorem sum {ι : Type*} (s : Finset ι) (g : ι → B)
    (h : ∀ i ∈ s, Killed e n (g i)) : Killed e n (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero e n
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

/-- The raising height of a product is at most the sum of the heights. -/
theorem mul (hx : Killed e (n+1) x) (hy : Killed e (m+1) y) :
    Killed e (n+m+1) (x*y) := by
  induction n generalizing x m y with
  | zero =>
    rw [Nat.zero_add]
    have h : ⁅e, x⁆ = 0 := hx
    induction m generalizing y with
    | zero =>
      have h' : ⁅e, y⁆ = 0 := hy
      rw [Killed, lie_prod, h, h', zero_mul, mul_zero, add_zero]
      exact zero e 0
    | succ m ih =>
      rw [Killed, lie_prod, h, zero_mul, zero_add]
      exact ih hy
  | succ n ih =>
    induction m generalizing y with
    | zero =>
      have h : ⁅e, y⁆ = 0 := hy
      rw [Killed, lie_prod, h, mul_zero, add_zero]
      exact ih hx hy
    | succ m ih' =>
      rw [Killed, lie_prod]
      apply add
      · simpa only [Nat.succ_add] using ih hx hy
      · exact ih' hy

end Killed

variable {R : Type*} [CommRing R] [Algebra ℚ R] {K : ℕ} [Algebra R B]
  {a b : R} {f : Modes R K B}

namespace Satisfies
variable (H : Satisfies a b f)
include H

/-- The second index bounds the raising height of each mode. -/
theorem height (s : Slot R K) (n m : ℕ) :
    Killed (f (none, 2, 0)) (m+1) (f (s, n, m)) := by
  induction m generalizing n with
  | zero => exact H.up_zero s n
  | succ m ih => rw [Killed, H.up]; exact (ih (n+1)).smul _

/-- Repeated raising removes the quadratic correction. -/
theorem kill_correction (d : ℕ) :
    Killed (f (none, 2, 0)) (d+1) (correction a b f d) := by
  unfold correction
  refine ((H.height none 0 d).smul _).sub (.smul _ (.sum _ _ ?_))
  intro m hm
  have h : m ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
  have prod (s t : Slot R K) :
      Killed (f (none, 2, 0)) (d+1) (f (s, 0, m)*f (t, 0, d-m)) := by
    simpa only [Nat.add_sub_of_le h] using (H.height s 0 m).mul (H.height t 0 (d-m))
  refine .smul _ (.add ?_ ((prod none none).smul _))
  unfold omegaPair
  exact .sum _ _ fun i _ => .sum _ _ fun j _ => prod _ _

/-- Difference between the cubic bracket at index m+1 and its leading term. -/
def remainder (f : Modes R K B) (n m : ℕ) : B :=
  ⁅f (none, 3, 0), f (none, n, m+1)⁆ - (3*((m : R)+1)) • f (none, n+2, m)

/-- Raising carries the remainder to the next remainder with its numerical factor. -/
theorem up_remainder (n m : ℕ) :
    ⁅f (none, 2, 0), remainder f n (m+1)⁆ =
      (2*((m : R)+1+1)) • remainder f (n+1) m := by
  unfold remainder
  rw [lie_sub, jacobi_of_zero (H.up_zero none 3), H.up, lie_smul, lie_smul, H.up]
  push_cast
  module

/-- The remainder vanishes after sufficiently many raising steps. -/
theorem kill_remainder (n d : ℕ) :
    Killed (f (none, 2, 0)) (d+1) (remainder f n (d+2)) := by
  induction n generalizing d with
  | zero =>
    have h : remainder f 0 (d+2) = correction a b f d := by
      have h' := H (.cubic d)
      simp only [defect, sub_eq_zero] at h'
      unfold remainder
      rw [h']
      push_cast
      module
    rw [h]
    exact H.kill_correction d
  | succ n ih =>
    have h := ih (d+1)
    rw [Killed, H.up_remainder] at h
    let k := 2*(d+2+1+1)
    have h' : Killed (f (none, 2, 0)) (d+1) ((k : R) • remainder f (n+1) (d+2)) := by
      unfold k
      push_cast at h ⊢
      exact h
    have hh := h'.smul (rat R (k : ℚ)⁻¹)
    rw [← mul_smul, inv_nat R (show 0 < k by unfold k; omega), one_smul] at hh
    exact hh

/-- The cubic relation with second index two. -/
theorem cubic_two (n : ℕ) :
    ⁅f (none, 3, 0), f (none, n, 2)⁆ = (6 : R) • f (none, n+2, 1) := by
  cases n with
  | zero =>
    rw [← lie_skew, H.down none 2 0]
    norm_num
  | succ n =>
    have h : ⁅f (none, 2, 0), remainder f n 2⁆ = 0 := H.kill_remainder n 0
    rw [H.up_remainder n 1] at h
    have h' : remainder f (n+1) 1 = 0 := by
      apply cancel_nat (R := R) (n := 6) (by decide)
      norm_num at h ⊢
      exact h
    unfold remainder at h'
    norm_num at h'
    exact sub_eq_zero.mp h'

/-- The cubic relation with second index one. -/
theorem cubic_one (n : ℕ) :
    ⁅f (none, 3, 0), f (none, n, 1)⁆ = (3 : R) • f (none, n+2, 0) := by
  cases n with
  | zero =>
    rw [← lie_skew, H.low 0 1 (by decide) none 3 0]
    norm_num
  | succ n =>
    have h := congrArg (fun z : B => ⁅f (none, 2, 0), z⁆) (H.cubic_two n)
    rw [jacobi_of_zero (H.up_zero none 3), H.up none n 1, lie_smul,
      lie_smul, H.up none (n+2) 0] at h
    apply cancel_nat (R := R) (n := 4) (by decide)
    norm_num at h ⊢
    rw [h]
    module

/-- The cubic relation on the horizontal axis. -/
theorem cubic_zero (n : ℕ) :
    ⁅f (none, 3, 0), f (none, n, 0)⁆ = 0 := by
  cases n with
  | zero => rw [← lie_skew, H.central, neg_zero]
  | succ n =>
    have h := congrArg (fun z : B => ⁅f (none, 2, 0), z⁆) (H.cubic_one n)
    rw [jacobi_of_zero (H.up_zero none 3), H.up none n 0, lie_smul,
      lie_smul, H.up_zero] at h
    apply cancel_nat (R := R) (n := 2) (by decide)
    simpa using h

/-- The cubic identity at second index one for both kinds of label. -/
theorem cubic_mode_one (s : Slot R K) (n : ℕ) :
    ⁅f (none, 3, 0), f (s, n, 1)⁆ = (3 : R) • f (s, n+2, 0) := by
  have h := jacobi_of_zero (H.transfer_zero s 3) (f (none, n, 2))
  rw [H.cubic_two, lie_smul, H.transfer s (n+2) 0, H.transfer s n 1, lie_smul] at h
  apply cancel_nat (R := R) (n := 2) (by decide)
  norm_num at h ⊢
  rw [← h]
  module

/-- The horizontal cubic identity for both kinds of label. -/
theorem cubic_mode_zero (s : Slot R K) (n : ℕ) :
    ⁅f (none, 3, 0), f (s, n, 0)⁆ = 0 := by
  have h := jacobi_of_zero (H.transfer_zero s 3) (f (none, n, 1))
  rw [H.cubic_one, lie_smul, H.transfer_zero, H.transfer s n 0] at h
  simpa using h.symm

/-- The relation (A5), simultaneously for T(X) and t, including n = 0. -/
theorem tower (s : Slot R K) (n : ℕ) :
    ⁅f (s, n, 0), f (none, 2, 1)⁆ = (n : R) • f (s, n+1, 0) := by
  have h := jacobi_of_zero (H.cubic_mode_zero s n) (f (none, 0, 2))
  rw [H.cubic_two 0, lie_smul, ← lie_skew (f (s, n, 0)) (f (none, 0, 2))] at h
  apply cancel_nat (R := R) (n := 6) (by decide)
  cases n with
  | zero =>
    rw [H.down_zero, neg_zero, lie_zero] at h
    simpa using h.symm
  | succ n =>
    rw [H.down, neg_smul, neg_neg, lie_smul, H.cubic_mode_one] at h
    push_cast
    rw [← h]
    module

end Satisfies
end W1Infinity.DoubleCurrent
