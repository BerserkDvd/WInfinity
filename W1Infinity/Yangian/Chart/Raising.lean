module

public import W1Infinity.Yangian.Chart.Presentation

/-!
# Low commutators and the raising operator

Propagate the second half of (A3) off the vertical axis using
(A2). We only cancel positive integer coefficients, using the ℚ-algebra
structure on the base. Neither deformation parameter has to be a unit.

This file is a step in the proof of the basis theorem (`W1Infinity.Yangian.Basis.Descent`). It follows sections 2 and
6 of D. Gaiotto, M. Rapčák and Y. Zhou, arXiv:2309.16929, where the relations (A0)–(A5) and the algebras `A`, `B`, `D`
for matrices of size `K` are defined.
-/

@[expose] public section
noncomputable section
namespace W1Infinity.DoubleCurrent
attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type*} [CommRing R] [Algebra ℚ R] {K : ℕ}
  {B : Type*} [Ring B] [Algebra R B]

/-- Inverse of a positive integer in a `ℚ`-algebra. -/
theorem inv_nat (R : Type*) [CommRing R] [Algebra ℚ R] {n : ℕ} (hn : 0 < n) :
    rat R (n : ℚ)⁻¹ * (n : R) = 1 := by
  have h : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simpa only [map_mul, map_natCast, map_one, rat] using
    congrArg (algebraMap ℚ R) (inv_mul_cancel₀ h)

/-- Cancel a positive integer acting by scalar multiplication. -/
theorem cancel_nat {n : ℕ} (hn : 0 < n) {x y : B}
    (h : (n : R) • x = (n : R) • y) : x = y := by
  simpa only [← mul_smul, inv_nat R hn, one_smul] using
    congrArg (fun v : B => rat R (n : ℚ)⁻¹ • v) h

/-- Expand a commutator with a product. -/
theorem lie_prod (x y z : B) : ⁅x, y*z⁆ = ⁅x, y⁆*z + y*⁅x, z⁆ := by
  simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc]
  abel

/-- Jacobi identity when one of the brackets vanishes. -/
theorem jacobi_of_zero {e x : B} (h : ⁅e, x⁆ = 0) (z : B) :
    ⁅e, ⁅x, z⁆⁆ = ⁅x, ⁅e, z⁆⁆ := by rw [leibniz_lie, h, zero_lie, zero_add]

namespace Satisfies
variable {a b : R} {f : Modes R K B} (H : Satisfies a b f)
include H

/-- The commutator formula for a mode of total degree at most two. -/
theorem low (p q : ℕ) (hp : p+q ≤ 2) (s : Slot R K) (n m : ℕ) :
    ⁅f (none, p, q), f (s, n, m)⁆ =
      ((m : R)*p - (n : R)*q) • f (s, p+n-1, q+m-1) :=
  by simpa only [defect, sub_eq_zero] using H (.low p q hp s n m)

/-- The raising relation for positive second index. -/
theorem up (s : Slot R K) (n m : ℕ) :
    ⁅f (none, 2, 0), f (s, n, m+1)⁆ = (2*((m : R)+1)) • f (s, n+1, m) := by
  simpa [show 2+n-1 = n+1 by omega, mul_comm] using H.low 2 0 (by decide) s n (m+1)

/-- Raising vanishes on the horizontal axis. -/
theorem up_zero (s : Slot R K) (n : ℕ) :
    ⁅f (none, 2, 0), f (s, n, 0)⁆ = 0 := by simpa using H.low 2 0 (by decide) s n 0

/-- The lowering relation for positive first index. -/
theorem down (s : Slot R K) (n m : ℕ) :
    ⁅f (none, 0, 2), f (s, n+1, m)⁆ = -(2*((n : R)+1)) • f (s, n, m+1) := by
  simpa [show 2+m-1 = m+1 by omega, mul_comm] using H.low 0 2 (by decide) s (n+1) m

/-- Lowering vanishes on the vertical axis. -/
theorem down_zero (s : Slot R K) (m : ℕ) :
    ⁅f (none, 0, 2), f (s, 0, m)⁆ = 0 := by simpa using H.low 0 2 (by decide) s 0 m

/-- The diagonal generator measures the difference of the indices. -/
theorem weight (s : Slot R K) (n m : ℕ) :
    ⁅f (none, 1, 1), f (s, n, m)⁆ = ((m : R) - n) • f (s, n, m) := by
  simpa [Nat.add_comm 1] using H.low 1 1 (by decide) s n m

/-- The scalar mode at the origin is central. -/
theorem central (s : Slot R K) (n m : ℕ) :
    ⁅f (none, 0, 0), f (s, n, m)⁆ = 0 := by simpa using H.low 0 0 (by decide) s n m

/-- The second relation of (A3) for every first index: `[f(s,1,0), t_{n,m+1}] = (m+1) f(s,n,m)`. -/
theorem transfer (s : Slot R K) (n m : ℕ) :
    ⁅f (s, 1, 0), f (none, n, m+1)⁆ = ((m : R)+1) • f (s, n, m) := by
  induction n generalizing m with
  | zero =>
    cases s with
    | none => simpa using H.low 1 0 (by decide) none 0 (m+1)
    | some X =>
      simpa using (show ⁅f (some X, 1, 0), f (none, 0, m+1)⁆ =
        ((m+1 : ℕ) : R) • f (some X, 0, m+1-1) from sub_eq_zero.mp (H (.scalar (m+1) X)))
  | succ n ih =>
    have h := congrArg (fun z : B => ⁅f (none, 2, 0), z⁆) (ih (m+1))
    rw [jacobi_of_zero (H.up_zero s 1), lie_smul, H.up, H.up, lie_smul] at h
    apply cancel_nat (R := R) (n := 2*(m+1+1)) (by omega)
    push_cast at h ⊢
    rw [h]
    module

/-- `[f(s,1,0), t_{n,0}] = 0`. -/
theorem transfer_zero (s : Slot R K) (n : ℕ) :
    ⁅f (s, 1, 0), f (none, n, 0)⁆ = 0 := by
  cases n with
  | zero => rw [← lie_skew, H.central, neg_zero]
  | succ n =>
    have h := congrArg (fun z : B => ⁅f (none, 2, 0), z⁆) (H.transfer s n 0)
    rw [jacobi_of_zero (H.up_zero s 1), H.up, lie_smul, lie_smul, H.up_zero] at h
    apply cancel_nat (R := R) (n := 2) (by decide)
    simpa using h

end Satisfies
end W1Infinity.DoubleCurrent
