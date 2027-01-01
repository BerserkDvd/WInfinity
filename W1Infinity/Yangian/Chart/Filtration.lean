module

public import VertexAlgebraTools.LinearAlgebra.WordFiltration
public import W1Infinity.Yangian.Chart.Vertical
public import W1Infinity.Yangian.Chart.Generation
public import Mathlib.Tactic.Linarith

/-!
# Filtrations for A, B and D

Use degree u·n + v·m + w. Taking (1, 1, 1) gives the diagonal filtration,
(1, 0, 0) and (0, 1, 0) the vertical and horizontal ones, and w = 1 the shifted
versions. The condition w ≤ u+v controls products in the correction terms.
Scale the generators by c, where ε₁ = c r. This includes c = 1 and c = ε₁.

This file is a step in the proof of the basis theorem (`W1Infinity.Yangian.Basis.Descent`). It follows sections 2 and
6 of D. Gaiotto, M. Rapčák and Y. Zhou, arXiv:2309.16929, where the relations (A0)–(A5) and the algebras `A`, `B`, `D`
for matrices of size `K` are defined.
-/

@[expose] public section
noncomputable section
namespace W1Infinity.DoubleCurrent

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Linear costs on the two indices with an offset and the inequalities needed for brackets. -/
structure Weights where
  u : ℤ
  v : ℤ
  w : ℤ
  hu : 0 ≤ u
  hv : 0 ≤ v
  hw : 0 ≤ w
  bound : w ≤ u+v

namespace Weights
/-- Total degree with a unit cost for each letter. -/
def diag : Weights := ⟨1, 1, 1, by decide, by decide, by decide, by decide⟩
/-- First coordinate degree. -/
def vert : Weights := ⟨1, 0, 0, by decide, by decide, by decide, by decide⟩
/-- Second coordinate degree. -/
def horiz : Weights := ⟨0, 1, 0, by decide, by decide, by decide, by decide⟩
/-- First coordinate degree with one added per letter. -/
def vertPlus : Weights := ⟨1, 0, 1, by decide, by decide, by decide, by decide⟩
/-- Second coordinate degree with one added per letter. -/
def horizPlus : Weights := ⟨0, 1, 1, by decide, by decide, by decide, by decide⟩

/-- Cost of a mode with the given indices. -/
def wt (W : Weights) (n m : ℕ) := W.u*n + W.v*m + W.w

variable {R : Type*} [CommRing R] {K : ℕ} {B : Type*} [Ring B] [Algebra R B]
  (W : Weights) (c : R) (f : Modes R K B) (all : Prop)

/-- Admit all matrix slots and allow the scalar slot when requested. -/
def allowed (all : Prop) (s : Slot R K) := s.isSome = true ∨ all

/-- Allowed labels paired with the two nonnegative indices. -/
abbrev Index (R : Type*) (K : ℕ) (all : Prop) :=
  {g : Gen R K // allowed all g.1}

/-- The scaled mode family with its assigned costs. -/
def family : VertexAlgebraTools.Weighted (Index R K all) B :=
  ⟨fun g => c • f g.val, fun g => W.wt g.val.2.1 g.val.2.2⟩

/-- Span of scaled words of cost at most the given integer. -/
abbrev fil (k : ℤ) := (W.family c f all).piece R k

/-- An adjoint action that raises the cost by at most the given integer. -/
abbrev acts (x : B) (k : ℤ) := (W.family c f all).Acts R x k

/-- An allowed generator lies in the piece of its cost. -/
theorem basic {s : Slot R K} (hs : allowed all s) (n m : ℕ) :
    c • f (s, n, m) ∈ W.fil c f all (W.wt n m) :=
  (W.family c f all).mem R ⟨(s, n, m), hs⟩

/-- The piece of the assigned cost contains every matrix mode. -/
theorem mat (X : Mat R K) (n m : ℕ) :
    c • f (some X, n, m) ∈ W.fil c f all (W.wt n m) :=
  W.basic c f all (Or.inl rfl) n m

/-- Increasing the bound enlarges the filtered piece. -/
theorem widen {i j : ℤ} (h : i ≤ j) : W.fil c f all i ≤ W.fil c f all j :=
  (W.family c f all).mono R h

/-- The cost bound for a product is additive. -/
theorem mul {x y : B} {i j : ℤ} (hx : x ∈ W.fil c f all i) (hy : y ∈ W.fil c f all j) :
    x*y ∈ W.fil c f all (i+j) := (W.family c f all).mul R hx hy

/-- It suffices to bound an adjoint action on the generators. -/
theorem acts_gen {x : B} {k : ℤ} (h : ∀ s, allowed all s → ∀ n m,
    c • ⁅x, f (s, n, m)⁆ ∈ W.fil c f all (k + W.wt n m)) : W.acts c f all x k := by
  apply VertexAlgebraTools.Weighted.acts_of_gen
  rintro ⟨⟨s, n, m⟩, hs⟩
  change ⁅x, c • f (s, n, m)⁆ ∈ W.fil c f all (k + W.wt n m)
  rw [lie_smul]
  exact h s hs n m

variable {c f} {a b r : R}

/-- The scaled quadratic matrix contribution lies in the expected piece. -/
theorem scaled_omega (ha : a = c*r) (m l : ℕ) (X Y : Mat R K) :
    c • a • omegaPair f m l X Y ∈ W.fil c f all (W.wt 0 m + W.wt 0 l) := by
  unfold omegaPair
  simp only [Finset.smul_sum]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  rw [ha, mul_comm c r, mul_smul, smul_comm c r, ← smul_mul_assoc, ← mul_smul_comm]
  exact Submodule.smul_mem _ _ (W.mul c f all (W.mat c f all _ _ _) (W.mat c f all _ _ _))

variable [Algebra ℚ R] (H : Satisfies a b f)
include H

/-- The low modes act with the coordinate degree bounds. -/
theorem low_acts (c : R) (p q : ℕ) (hp : p+q ≤ 2) :
    W.acts c f all (f (none, p, q)) (W.u*p + W.v*q - (W.u+W.v)) := by
  apply W.acts_gen
  intro s hs n m
  rw [H.low p q hp]
  by_cases h : p+n = 0 ∨ q+m = 0
  · have he : (m : R)*p - (n : R)*q = 0 := by
      rcases h with h|h
      · rw [show p = 0 by omega, show n = 0 by omega]; simp
      · rw [show q = 0 by omega, show m = 0 by omega]; simp
    rw [he, zero_smul, smul_zero]; exact zero_mem _
  rw [smul_comm]
  refine Submodule.smul_mem _ _ (W.widen c f all ?_ (W.basic c f all hs _ _))
  unfold wt
  rw [Nat.cast_sub (by omega : 1 ≤ p+n), Nat.cast_sub (by omega : 1 ≤ q+m)]
  push_cast
  exact le_of_eq (by ring)

/-- The raising operator acts with the prescribed filtration shift. -/
theorem E_acts (c : R) : W.acts c f all (f (none, 2, 0)) (W.u-W.v) := by
  rw [show W.u-W.v = W.u*((2 : ℕ) : ℤ) + W.v*((0 : ℕ) : ℤ) - (W.u+W.v) by push_cast; ring]
  exact W.low_acts all H c 2 0 (by decide)

/-- The lowering operator acts with the prescribed filtration shift. -/
theorem F_acts (c : R) : W.acts c f all (f (none, 0, 2)) (W.v-W.u) := by
  rw [show W.v-W.u = W.u*((0 : ℕ) : ℤ) + W.v*((2 : ℕ) : ℤ) - (W.u+W.v) by push_cast; ring]
  exact W.low_acts all H c 0 2 (by decide)

omit H in
/-- The mixed bracket differs from its leading term by a lower degree contribution. -/
theorem mixed_error (ha : a = c*r) (b : R) (n : ℕ) (X Y : Mat R K) :
    c • (mixed a b f n X Y - f (some (X*Y-Y*X), 1, n)) ∈
      W.fil c f all (W.v*n - W.v + 2*W.w) := by
  cases n with
  | zero => simp [mixed]
  | succ d =>
    let k := W.v*((d+1 : ℕ) : ℤ) - W.v + 2*W.w
    have h1 (Z : Mat R K) : c • f (some Z, 0, d) ∈ W.fil c f all k := by
      refine W.widen c f all ?_ (W.mat c f all Z 0 d)
      unfold k wt
      push_cast; linarith [W.hw]
    have ho (m : ℕ) (hm : m ∈ Finset.range (d+1)) (P Q : Mat R K) :
        c • a • omegaPair f m (d-m) P Q ∈ W.fil c f all k := by
      refine W.widen c f all ?_ (W.scaled_omega all ha _ _ P Q)
      unfold k wt
      rw [Nat.cast_sub (Nat.le_of_lt_succ (Finset.mem_range.mp hm))]
      push_cast; exact le_of_eq (by ring)
    have split (x u v w z : B) : x-u-v+w+z-x = -u-v+w+z := by abel
    unfold mixed
    rw [split, Nat.succ_sub_one, smul_add, smul_add, smul_sub, smul_neg, smul_comm c,
      smul_comm c (((d+1 : ℕ) : R)*a*Y.trace)]
    refine add_mem (add_mem (sub_mem (neg_mem (Submodule.smul_mem _ _ (h1 _)))
      (Submodule.smul_mem _ _ (h1 _))) ?_) ?_
    · rw [Finset.smul_sum, Finset.smul_sum]
      refine Submodule.sum_mem _ fun m hm => ?_
      rw [smul_comm a, smul_comm c]
      exact Submodule.smul_mem _ _ (ho m hm _ _)
    · rw [Finset.smul_sum, Finset.smul_sum]
      refine Submodule.sum_mem _ fun m hm => ?_
      rw [smul_sub, smul_sub]
      exact sub_mem (ho m hm _ _) (ho m hm _ _)

/-- The first matrix bracket has a bounded remainder. -/
theorem matrix_one_error (ha : a = c*r) (X Y : Mat R K) (n m : ℕ) :
    c • (⁅f (some X, 1, 0), f (some Y, n, m)⁆ - f (some (X*Y-Y*X), n+1, m)) ∈
      W.fil c f all (W.u*n + W.v*m - W.v + 2*W.w) := by
  induction n generalizing m with
  | zero =>
    have h := H (.matrix m X Y)
    simp only [defect, sub_eq_zero] at h
    rw [h, Nat.cast_zero, mul_zero, zero_add]
    exact W.mixed_error all ha b m X Y
  | succ n ih =>
    have h := W.E_acts all H c (ih (m+1))
    rw [lie_smul, lie_sub, jacobi_of_zero (H.up_zero _ _), H.up, H.up, lie_smul,
      ← smul_sub, smul_comm c] at h
    apply unscale _ (n := 2*(m+1)) (by omega)
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_succ]
    refine W.widen c f all ?_ h
    push_cast; exact le_of_eq (by ring)

/-- The matrix mode of first index one acts with the required degree shift. -/
theorem matrix_one_acts (ha : a = c*r) (X : Mat R K) :
    W.acts c f all (f (some X, 1, 0)) W.u := by
  apply W.acts_gen
  intro s hs n m
  cases s with
  | none =>
    cases m with
    | zero => rw [H.transfer_zero, smul_zero]; exact zero_mem _
    | succ m =>
      rw [H.transfer, smul_comm]
      refine Submodule.smul_mem _ _ (W.widen c f all ?_ (W.mat c f all X n m))
      unfold wt; push_cast; linarith [W.hu, W.hv]
  | some Y =>
    have he := W.matrix_one_error all H ha X Y n m
    rw [smul_sub] at he
    have h := W.mat c f all (X*Y-Y*X) (n+1) m
    refine (Submodule.sub_mem_iff_left _ (W.widen c f all ?_ h)).mp (W.widen c f all ?_ he)
    all_goals unfold wt; push_cast; linarith [W.bound]

end Weights
end W1Infinity.DoubleCurrent
