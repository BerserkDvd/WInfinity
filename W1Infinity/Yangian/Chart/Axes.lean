module

public import W1Infinity.Yangian.Chart.Leading

/-!
# The leading scalar bracket for the two coordinate filtrations

This file is a step in the proof of the basis theorem (`W1Infinity.Yangian.Basis.Descent`). It follows sections 2 and
6 of D. Gaiotto, M. Rapčák and Y. Zhou, arXiv:2309.16929, where the relations (A0)–(A5) and the algebras `A`, `B`, `D`
for matrices of size `K` are defined.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.DoubleCurrent.Weights
attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type*} [CommRing R] {K : ℕ} {B : Type*} [Ring B] [Algebra R B]
  {a b : R} {f : Modes R K B}

/-- Bounds for the two coordinate degrees of a bracket. -/
def Bounds (f : Modes R K B) (all : Prop) (x : B) (i i' j j' : ℤ) :=
  x ∈ vert.fil (1 : R) f all i ∧ x ∈ vertPlus.fil (1 : R) f all i' ∧
  x ∈ horiz.fil (1 : R) f all j ∧ x ∈ horizPlus.fil (1 : R) f all j'

/-- Convert a scaled congruence into membership of a filtered piece. -/
theorem Near.to_fil {W : Weights} {all : Prop} {x y : B} {d d' : ℤ}
    (h : W.Near (1 : R) f all x y d) (hd : d ≤ d') : x-y ∈ W.fil (1 : R) f all d' := by
  unfold Near at h
  rw [one_smul] at h
  exact W.widen _ _ _ hd h

variable [Algebra ℚ R] (H : Satisfies a b f)
include H

/-- The leading term of the bracket of two scalar modes, with error bounds in the vertical and the horizontal
filtration and in their shifted versions. -/
theorem scalar_bounds (n m p q : ℕ) :
    Bounds f True (⁅f (none, n, m), f (none, p, q)⁆ -
      ((n : R)*q-(m : R)*p) • f (none, n+p-1, m+q-1))
      ((n : ℤ)+p-2) (n+p-1) ((m : ℤ)+q-2) (m+q-1) := by
  have h (W : Weights) := W.scalar_lead True H (one_mul a).symm n m none (Or.inr trivial) p q
  refine ⟨(h vert).to_fil ?_, (h vertPlus).to_fil ?_, (h horiz).to_fil ?_, (h horizPlus).to_fil ?_⟩
  all_goals simp only [gain, vert, vertPlus, horiz, horizPlus]; omega

end W1Infinity.DoubleCurrent.Weights
