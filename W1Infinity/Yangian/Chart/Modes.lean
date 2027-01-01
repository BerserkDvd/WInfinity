module

public import W1Infinity.Yangian.Chart.Parameters
public import W1Infinity.Yangian.Chart.LoopShiftModified

/-!
# Indexing and lowering the Laurent modes

This file is a step in the proof of the basis theorem (`W1Infinity.Yangian.Basis.Descent`). It follows sections 2 and
6 of D. Gaiotto, M. Rapčák and Y. Zhou, arXiv:2309.16929, where the relations (A0)–(A5) and the algebras `A`, `B`, `D`
for matrices of size `K` are defined.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.DoubleCurrent.LoopShift
open Parameters Weights

export VertexAlgebraTools.Weighted (nonneg_cost)

/-- A mode label together with its nonnegative first and signed second index. -/
abbrev ModeIndex (R : Type*) [CommRing R] (K : ℕ) (all both : Prop) :=
  {i : Slot R K × ℕ × ℤ // allowed all i.1 ∧ (i.2.2 ≤ 0 ∨ both)}

attribute [local instance 100] LieRing.ofAssociativeRing

section
variable {R B : Type*} [CommRing R] [Algebra ℚ R] [Ring B] [Algebra R B]
  {K : ℕ} {a b : R} {f : Modes R K B} (H : Satisfies a b f)
include H

/-- Raising from the horizontal axis gives `-2n` times the modified mode with second index one, also for `n = 0`. -/
theorem first_raise (s : Slot R K) (n : ℕ) :
    ⁅f (none, 1, 2), f (s, n, 0)⁆ = (-(2*(n:R))) • modified f s n 1 := by
  cases n with
  | zero => simp only [H.vertical, Nat.cast_zero, mul_zero, neg_zero, zero_smul]
  | succ n =>
    have e := modified_raise f s (n+1) 0 (by omega)
    rwa [modified_axis, Nat.cast_zero, zero_sub] at e

/-- The bracket of the modified mode with the indices `n+1, 1` and `t_{0,1}`: `n` times the modified mode plus the
original mode, both with the indices `n, 1`. -/
theorem first_descent (s : Slot R K) (n : ℕ) :
    ⁅modified f s (n+1) 1, f (none, 0, 1)⁆ =
      (n:R) • modified f s n 1 + f (s, n, 1) := by
  have e := lie_lie (f (none, 1, 2)) (f (s, n+1, 0)) (f (none, 0, 1))
  rw [first_raise H, smul_lie, mode_descend H, H.vertical, lie_smul, first_raise H,
    Nat.cast_one, one_smul, ← lie_skew (f (s, n+1, 0)), H.down] at e
  apply cancel_nat (R := R) (n := 2*(n+1)) (by omega)
  push_cast at e ⊢
  rw [neg_smul, neg_eq_iff_eq_neg] at e
  rw [e]
  module

end
section
variable {R B : Type*} [CommRing R] [Ring B] [Algebra R B]

/-- The sign `(-1)ⁿ` is its own inverse. -/
theorem signed_twice (R : Type*) [CommRing R] [Algebra R B] (x : B) (n : ℕ) :
    (-1:R)^n • (-1:R)^n • x = x := by
  rw [← mul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]

end

section
variable {R : Type*} [CommRing R] [Algebra ℚ R] {K : ℕ} {a b : R}
  {B : Type*} [Ring B] [Algebra R B] {f : Modes R K B}
  (h : Satisfies a b f)
include h

/-- The bracket of a mode with both indices one and a scalar mode on the vertical axis:
`[f(s,1,1), t_{0,n}] = n f(s,0,n)`. -/
theorem weight (s : Slot R K) (n : ℕ) :
    ⁅f (s, 1, 1), f (none, 0, n)⁆ = (n:R) • f (s, 0, n) := by
  cases n with
  | zero => rw [← lie_skew, h.central, neg_zero, Nat.cast_zero, zero_smul]
  | succ n =>
    have u := lie_lie (f (s, 1, 0)) (f (none, 1, 2)) (f (none, 0, n+1))
    rw [h.transfer s 1 1, smul_lie, h.vertical, lie_smul, h.transfer s 0 (n+1),
      h.transfer s 0 n, lie_smul, h.vertical] at u
    apply cancel_nat (R := R) (n := 2) (by decide)
    norm_num at u ⊢
    rw [u]
    module

end
section
variable {R B I : Type*} [CommRing R] [Ring B] [Algebra R B]

/-- Every word lies in some filtered piece. -/
theorem exhaust_words (G : VertexAlgebraTools.Weighted I B) {x : B}
    (h : x ∈ Algebra.adjoin R (Set.range G.val)) : ∃ d, x ∈ G.piece R d := by
  induction h using Algebra.adjoin_induction with
  | mem _ h => obtain ⟨i, rfl⟩ := h; exact ⟨_, G.mem R i⟩
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact ⟨_, Submodule.smul_mem _ _ (G.word_mem R [])⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨d, hx⟩ := hx
    obtain ⟨e, hy⟩ := hy
    exact ⟨max d e, add_mem (G.mono R (le_max_left _ _) hx) (G.mono R (le_max_right _ _) hy)⟩
  | mul _ _ _ _ hx hy =>
    obtain ⟨d, hx⟩ := hx
    obtain ⟨e, hy⟩ := hy
    exact ⟨d+e, G.mul R hx hy⟩

end
end W1Infinity.DoubleCurrent.LoopShift
