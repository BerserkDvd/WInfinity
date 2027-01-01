module

public import W1Infinity.Yangian.Chart.CubicBound

/-!
# Bounds for the adjoint action of every mode

Use (A5) on the horizontal axis and then apply ad(t₀₂) to get all modes.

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
include H

/-- A cost bound for adjoint actions along a tower. -/
theorem tower_acts (ha : a = c*r) : W.acts c f all (f (none, 2, 1)) W.u := by
  intro d x hx
  have h := (W.family c f all).acts_lie R (W.cubic_acts all H ha) (W.F_acts all H c) hx
  rw [H.cubic_two 0, smul_lie, show 2*W.u-W.v+(W.v-W.u) = W.u by ring] at h
  apply unscale _ (n := 6) (by decide)
  simpa only [Nat.cast_ofNat] using h

/-- An allowed label acts with the claimed shift. -/
theorem slot_acts (ha : a = c*r) (s : Slot R K) (δ : ℤ)
    (h₀ : W.acts c f all (f (s, 0, 0)) (0-δ))
    (h₁ : W.acts c f all (f (s, 1, 0)) (W.u-δ)) (n m : ℕ) :
    W.acts c f all (f (s, n, m)) (W.u*n + W.v*m - δ) := by
  induction m generalizing n with
  | zero =>
    rw [Nat.cast_zero, mul_zero, add_zero]
    cases n with
    | zero => rw [Nat.cast_zero, mul_zero]; exact h₀
    | succ n =>
      induction n with
      | zero => rw [Nat.cast_one, mul_one]; exact h₁
      | succ n ih =>
        intro d x hx
        have h := (W.family c f all).acts_lie R ih (W.tower_acts all H ha) hx
        rw [H.tower, smul_lie] at h
        apply unscale _ (n := n+1) (by omega)
        refine W.widen c f all ?_ h
        push_cast; exact le_of_eq (by ring)
  | succ m ih =>
    intro d x hx
    have h := (W.family c f all).acts_lie R (W.F_acts all H c) (ih (n+1)) hx
    rw [H.down, neg_smul, neg_lie, smul_lie, neg_mem_iff] at h
    apply unscale _ (n := 2*(n+1)) (by omega)
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_succ] at h ⊢
    refine W.widen c f all ?_ h
    exact le_of_eq (by ring)

/-- Adjoint bound for the scalar label. -/
theorem scalar_acts (ha : a = c*r) (n m : ℕ) :
    W.acts c f all (f (none, n, m)) (W.u*n + W.v*m - (W.u+W.v)) := by
  refine W.slot_acts all H ha none (W.u+W.v) ?_ ?_ n m
  · intro d y hy
    simpa only [Nat.cast_zero, mul_zero, add_zero] using W.low_acts all H c 0 0 (by decide) hy
  · intro d y hy
    simpa only [Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, add_zero] using
      W.low_acts all H c 1 0 (by decide) hy

/-- Adjoint bound for a matrix label. -/
theorem matrix_acts (ha : a = c*r) (X : Mat R K) (n m : ℕ) :
    W.acts c f all (f (some X, n, m)) (W.u*n + W.v*m) := by
  rw [← sub_zero (W.u*n + W.v*m)]
  refine W.slot_acts all H ha (some X) 0 ?_ ?_ n m
  · apply W.acts_gen
    intro s _ i j
    rw [sub_zero, zero_add]
    cases s with
    | none => rw [H.gl_invariant, smul_zero]; exact zero_mem _
    | some Y => rw [H.gl_action]; exact W.mat c f all _ _ _
  · rw [sub_zero]; exact W.matrix_one_acts all H ha X

/-- The commutator of two modes has the required cost bound. -/
theorem commutator (ha : a = c*r) (s t : Slot R K) (ht : allowed all t) (n m p q : ℕ) :
    ⁅c • f (s, n, m), c • f (t, p, q)⁆ ∈
      W.fil c f all (W.wt n m + W.wt p q - W.w) := by
  rw [smul_lie]
  apply Submodule.smul_mem
  have h := W.basic c f all ht p q
  cases s with
  | none =>
    refine W.widen c f all ?_ (W.scalar_acts all H ha n m h)
    unfold wt; linarith [W.hu, W.hv]
  | some X =>
    refine W.widen c f all ?_ (W.matrix_acts all H ha X n m h)
    unfold wt; exact le_of_eq (by ring)

end W1Infinity.DoubleCurrent.Weights
