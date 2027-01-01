module

public import W1Infinity.Yangian.Chart.ModeBound

/-!
# Propagating the principal symbol in the scalar commutators

A congruence here is a bound on the difference after multiplication by c.
This permits working in the original and rescaled subalgebras at once.

This file is a step in the proof of the basis theorem (`W1Infinity.Yangian.Basis.Descent`). It follows sections 2 and
6 of D. Gaiotto, M. Rapčák and Y. Zhou, arXiv:2309.16929, where the relations (A0)–(A5) and the algebras `A`, `B`, `D`
for matrices of size `K` are defined.
-/

@[expose] public section
noncomputable section
namespace W1Infinity.DoubleCurrent.Weights
attribute [local instance 100] LieRing.ofAssociativeRing
variable {R : Type*} [CommRing R] {K : ℕ} {B : Type*} [Ring B] [Algebra R B]
  (W : Weights) (c : R) (f : Modes R K B) (all : Prop)

/-- Two expressions agree up to a scaled error in the indicated filtered piece. -/
def Near (x y : B) (k : ℤ) := c • (x - y) ∈ W.fil c f all k

namespace Near
variable {W c f all} {x y z x' y' : B} {k l : ℤ}

/-- Replace the representative and degree by equal ones. -/
theorem finish (h : W.Near c f all x y k) (e : k = l) (g : y = z) :
    W.Near c f all x z l := by rw [← g, ← e]; exact h

/-- Replace the bound by an equal integer. -/
theorem degree (h : W.Near c f all x y k) (e : k = l) : W.Near c f all x y l := e ▸ h

/-- Subtract two congruences with the same bound. -/
theorem sub (h : W.Near c f all x y k) (h' : W.Near c f all x' y' k) :
    W.Near c f all (x-x') (y-y') k := by
  unfold Near
  rw [show x-x'-(y-y') = x-y-(x'-y') by abel, smul_sub]
  exact sub_mem h h'

/-- Compose congruences in the same filtered piece. -/
theorem trans (h : W.Near c f all x y k) (h' : W.Near c f all y z k) :
    W.Near c f all x z k := by
  unfold Near
  rw [← sub_add_sub_cancel x y z, smul_add]
  exact add_mem h h'

/-- Multiply both representatives by a scalar. -/
theorem smul (h : W.Near c f all x y k) (d : R) :
    W.Near c f all (d • x) (d • y) k := by
  unfold Near
  rw [← smul_sub, smul_comm]
  exact Submodule.smul_mem _ _ h

/-- Transport a congruence by a filtered adjoint action. -/
theorem act (h : W.Near c f all x y k) (hz : W.acts c f all z l) :
    W.Near c f all ⁅z, x⁆ ⁅z, y⁆ (l+k) := by
  unfold Near
  rw [← lie_sub, ← lie_smul]
  exact hz h

/-- Cancel a common invertible scalar from a congruence. -/
theorem cancel [Algebra ℚ R] {n : ℕ} (hn : 0 < n)
    (h : W.Near c f all ((n : R) • x) ((n : R) • y) k) :
    W.Near c f all x y k := by
  unfold Near at *
  rw [← smul_sub, smul_comm] at h
  exact unscale _ hn h

end Near

variable {c f} [Algebra ℚ R] {a b r : R} (H : Satisfies a b f)
include H

/-- `[f(s,n+1,m), t_{0,2}] = 2(n+1) f(s,n,m+1)`. -/
theorem descend_eq (s : Slot R K) (n m : ℕ) :
    ⁅f (s, n+1, m), f (none, 0, 2)⁆ = ((↑(2*(n+1) : ℕ) : R)) • f (s, n, m+1) := by
  rw [← lie_skew, H.down, neg_smul, neg_neg]
  push_cast; rfl

/-- The scalar commutator formula for a given left mode. -/
def ScalarLead (c : R) (f : Modes R K B) (n m : ℕ) := ∀ s, allowed all s → ∀ p q : ℕ,
    W.Near c f all ⁅f (none, n, m), f (s, p, q)⁆
      (((n : R)*q-(m : R)*p) • f (s, n+p-1, m+q-1))
      (W.u*((n : ℤ)+p-2) + W.v*((m : ℤ)+q-2) + 2*W.w - W.gain s)

/-- The leading term for the left mode with the indices `n+1, m` gives the one for `n, m+1`, by the bracket with
`t_{0,2}`. -/
theorem scalar_descend {n m : ℕ} (ih : W.ScalarLead all c f (n+1) m) :
    W.ScalarLead all c f n (m+1) := by
  intro s hs p q
  apply Near.cancel (n := 2*(n+1)) (by omega)
  rw [← smul_lie, ← descend_eq H, lie_lie]
  have h := (ih s hs p q).act (W.F_acts all H c)
  rw [lie_smul, H.low 0 2 (by decide)] at h
  rw [H.low 0 2 (by decide) s p q, lie_smul]
  cases p with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, mul_zero, sub_zero, zero_smul, zero_sub] at h ⊢
    have g := h.smul (-1)
    rw [neg_one_smul] at g
    refine g.finish (by push_cast; ring) ?_
    by_cases hq : q = 0
    · simp [hq]
    rw [show 2+(m+q-1)-1 = m+1+q-1 by omega, Nat.add_zero, Nat.add_sub_cancel, Nat.zero_add,
      Nat.add_zero]
    push_cast; module
  | succ p =>
    have g := (ih s hs p (q+1)).smul (((q : R)*↑(0 : ℕ))-↑(p+1 : ℕ)*↑(2 : ℕ))
    rw [Nat.zero_add, Nat.add_sub_cancel, show 2+q-1 = q+1 by omega]
    have d := g.sub (h.degree (by push_cast; ring))
    refine d.finish (by push_cast; ring) ?_
    rw [show n+1+p-1 = n+p by omega, show m+(q+1)-1 = m+q by omega,
      show n+1+(p+1)-1 = n+p+1 by omega, Nat.zero_add, Nat.add_sub_cancel,
      show n+(p+1)-1 = n+p by omega, show m+1+q-1 = m+q by omega]
    by_cases hmq : m + q = 0
    · rw [show m = 0 by omega, show q = 0 by omega]; push_cast; module
    rw [show 2+(m+q-1)-1 = m+q by omega]
    push_cast; module

/-- The principal bracket for a low scalar mode. -/
theorem low_lead (c : R) (n m : ℕ) (h : n+m ≤ 2) : W.ScalarLead all c f n m := by
  intro s _ p q
  unfold Near
  rw [H.low n m h, mul_comm (q : R), mul_comm (p : R), sub_self, smul_zero]
  exact zero_mem _

/-- The principal bracket for the cubic mode. -/
theorem cubic_lead (ha : a = c*r) : W.ScalarLead all c f 3 0 := by
  intro s hs p q
  cases q with
  | zero => simp [Near, H.cubic_mode_zero]
  | succ q =>
    rw [show 3+p-1 = p+2 by omega, Nat.zero_add, Nat.add_sub_cancel, Nat.cast_zero, zero_mul, sub_zero,
      Nat.cast_succ q, Nat.cast_ofNat]
    exact Near.degree (W.cubic_error all H ha s hs p q) (by push_cast; ring)

/-- Propagate the leading bracket along the raising tower. -/
theorem tower_lead (ha : a = c*r) (s : Slot R K) (hs : allowed all s) (p q : ℕ) :
    W.Near c f all ⁅f (none, 2, 1), f (s, p, q)⁆
      ((2*(q : R)-p) • f (s, p+1, q))
      (W.u*p + W.v*((q : ℤ)-1) + 2*W.w - W.gain s) := by
  have h := W.scalar_descend all H (n := 2) (m := 0) (W.cubic_lead all H ha) s hs p q
  rw [show 2+p-1 = p+1 by omega, show 0+1+q-1 = q by omega] at h
  exact h.finish (by push_cast; ring) (by push_cast; rw [one_mul])

/-- The leading scalar bracket on a coordinate axis. -/
theorem scalar_axis (ha : a = c*r) (n : ℕ) : W.ScalarLead all c f n 0 := by
  cases n with
  | zero => exact W.low_lead all H c 0 0 (by decide)
  | succ n =>
    induction n with
    | zero => exact W.low_lead all H c 1 0 (by decide)
    | succ n ih =>
      intro s hs p q
      apply Near.cancel (n := n+1) (by omega)
      rw [← smul_lie, ← H.tower, lie_lie]
      have h₁ := (W.tower_lead all H ha s hs p q).act (W.scalar_acts all H ha (n+1) 0)
      rw [lie_smul] at h₁
      have g₁ := h₁.trans (((ih s hs (p+1) q).smul _).degree (by push_cast; ring))
      have h₂ := (ih s hs p q).act (W.tower_acts all H ha)
      rw [lie_smul] at h₂
      cases q with
      | zero =>
        simp only [Nat.cast_zero, mul_zero, zero_mul, sub_zero, zero_smul, smul_zero] at g₁ h₂ ⊢
        exact (g₁.sub (h₂.degree (by push_cast; ring))).finish (by push_cast; ring) (sub_zero _)
      | succ q =>
        rw [show n+1+p-1 = n+p by omega, Nat.zero_add, Nat.add_sub_cancel] at h₂
        have g₂ := h₂.trans (((W.tower_lead all H ha s hs (n+p) q).smul _).degree
          (by push_cast; ring))
        refine (g₁.sub (g₂.degree (by push_cast; ring))).finish (by push_cast; ring) ?_
        rw [show n+1+(p+1)-1 = n+p+1 by omega, show n+1+1+p-1 = n+p+1 by omega,
          Nat.zero_add, Nat.add_sub_cancel]
        push_cast; module

/-- The scalar bracket has the determinant as leading coefficient. -/
theorem scalar_lead (ha : a = c*r) (n m : ℕ) : W.ScalarLead all c f n m := by
  induction m generalizing n with
  | zero => exact W.scalar_axis all H ha n
  | succ m ih => exact W.scalar_descend all H (ih (n+1))

end W1Infinity.DoubleCurrent.Weights
