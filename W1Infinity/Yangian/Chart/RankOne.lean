module

public import W1Infinity.Yangian.Chart.Generation
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Eliminating the matrix modes for K = 1

This is Lemma 2.0.7 of the paper below.
The scalar presentation retains every cubic bracket. We check the full
matrix relation (A3), including both contractions, even at ε₂ = 0.

This file is a step in the proof of the basis theorem (`W1Infinity.Yangian.Basis.Descent`). It follows sections 2 and
6 of D. Gaiotto, M. Rapčák and Y. Zhou, arXiv:2309.16929, where the relations (A0)–(A5) and the algebras `A`, `B`, `D`
for matrices of size `K` are defined.
-/

@[expose] public section
noncomputable section
namespace W1Infinity.DoubleCurrent.RankOne
attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type*} [CommRing R] [Algebra ℚ R] {B : Type*} [Ring B] [Algebra R B]
  {a b : R}

/-- Second elementary symmetric function of the three roots. -/
def sigma2 (a b : R) := a*b + b*eps3 1 a b + eps3 1 a b*a
/-- Product of the three roots. -/
def sigma3 (a b : R) := a*b*eps3 1 a b

/-- Scalar generators indexed by two natural numbers. -/
abbrev Seq (B : Type*) := ℕ → ℕ → B

/-- The rank-one correction in the cubic relation. -/
def scalarCorrection (a b : R) (t : Seq B) (d : ℕ) :=
  -(((d : R)+3)*(d+2)*(d+1)*rat R (1/4)*sigma2 a b) • t 0 d
  + (rat R (3/2)*sigma3 a b) • ∑ m ∈ Finset.range (d+1),
      (((m : R)+1)*((d : R)+1-m)) • (t 0 m * t 0 (d-m))

/-- The relations on scalar generators after eliminating the matrix labels. -/
structure Laws (a b : R) (t : Seq B) : Prop where
  low (p q : ℕ) (hp : p+q ≤ 2) (n m : ℕ) :
    ⁅t p q, t n m⁆ = ((m : R)*p - (n : R)*q) • t (p+n-1) (q+m-1)
  cubic (d : ℕ) :
    ⁅t 3 0, t 0 (d+3)⁆ = (3*((d : R)+3)) • t 2 (d+2) + scalarCorrection a b t d

/-- Reconstruct matrix modes from the scalar family. -/
def expand (b : R) (t : Seq B) : Modes R 1 B
  | (none, n, m) => t n m
  | (some X, n, m) => (X 0 0 * b) • t n m

/-- Retain just the scalar slots. -/
def restrict (f : Modes R 1 B) : Seq B := fun n m => f (none, n, m)

/-- Reconstructing the restriction gives the original family in rank one. -/
theorem expand_restrict {f : Modes R 1 B} (H : Satisfies a b f) :
    expand b (restrict f) = f := by
  funext ⟨s, n, m⟩
  cases s with
  | none => rfl
  | some X =>
    have h := H (.smul n m (X 0 0) 1)
    have he : X 0 0 • (1 : Mat R 1) = X := by
      ext i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simp
    simp only [defect, sub_eq_zero, he, H.identity_mode, ← mul_smul] at h
    exact h.symm

omit [Algebra ℚ R] in
/-- Evaluate the matrix contraction in rank one. -/
theorem pair (b : R) (t : Seq B) (m l : ℕ) (X Y : Mat R 1) :
    omegaPair (expand b t) m l X Y =
      (X 0 0 * Y 0 0 * b^2) • (t 0 m * t 0 l) := by
  simp only [omegaPair, Fin.sum_univ_one, expand, Matrix.mul_apply,
    Matrix.single_apply_same, mul_one, smul_mul_assoc, mul_smul_comm]
  module

/-- The matrix correction reduces to the scalar correction. -/
theorem correction_eq (a b : R) (t : Seq B) (d : ℕ) :
    correction a b (expand b t) d = scalarCorrection a b t d := by
  have h : a^2 - b*eps3 1 a b = -sigma2 a b := by
    simp only [sigma2, eps3, Nat.cast_one]; ring
  unfold correction scalarCorrection
  simp only [expand, h, mul_neg, sub_eq_add_neg]
  congr 1
  rw [← neg_smul, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [pair]
  simp only [Matrix.one_apply_eq, sigma3, eps3, Nat.cast_one]
  module

/-- The mixed relation reduces to the scalar relation. -/
theorem mixed_eq (a b : R) (t : Seq B) (n : ℕ) (X Y : Mat R 1) :
    mixed a b (expand b t) n X Y =
      (X 0 0 * Y 0 0 * b^2 * (n : R)) • t 0 (n-1) := by
  have h : (X*Y - Y*X) 0 0 = 0 := by
    simp [Matrix.mul_apply, mul_comm]
  have hp (m l : ℕ) : omegaPair (expand b t) m l X Y =
      omegaPair (expand b t) m l (X*Y) 1 := by
    simp only [pair, Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq, mul_one]
  have ht : Y.trace = Y 0 0 := by simp [Matrix.trace]
  have hh : rat R (1/2) + rat R (1/2) = 1 := by
    rw [← map_add, show (1/2 : ℚ) + 1/2 = 1 by norm_num, map_one]
  unfold mixed
  simp only [hp, sub_self, pair, expand, h, zero_mul, zero_smul, smul_zero,
    Finset.sum_const_zero, add_zero, ht, Matrix.add_apply, Matrix.mul_apply,
    Fin.sum_univ_one, eps3, Nat.cast_one, neg_mul, one_mul]
  have hc : (X 0 0*Y 0 0 + Y 0 0*X 0 0) * rat R (1/2) = X 0 0*Y 0 0 := by
    calc
      _ = X 0 0*Y 0 0 * (rat R (1/2) + rat R (1/2)) := by ring
      _ = _ := by rw [hh, mul_one]
  rw [← mul_smul, show (-a - b) * (n : R) * rat R (1/2) *
      ((X 0 0*Y 0 0 + Y 0 0*X 0 0)*b) =
      (-a-b) * n * ((X 0 0*Y 0 0 + Y 0 0*X 0 0) * rat R (1/2)) * b by ring, hc]
  module

/-- Restrict a full family of modes to a scalar solution. -/
theorem laws_of_full {f : Modes R 1 B} (H : Satisfies a b f) : Laws a b (restrict f) where
  low p q hp n m := H.low p q hp none n m
  cubic d := by
    have h := H (.cubic d)
    simp only [defect, sub_eq_zero] at h
    rw [← correction_eq, expand_restrict H]
    exact h

/-- Reconstruct a full rank-one solution from the scalar relations. -/
theorem full_of_laws {t : Seq B} (h : Laws a b t) : Satisfies a b (expand b t) := by
  intro r
  have h0 (n : ℕ) : ⁅t 0 0, t 0 n⁆ = 0 := by simpa using h.low 0 0 (by decide) 0 n
  have h1 (n : ℕ) : ⁅t 1 0, t 0 n⁆ = (n : R) • t 0 (n-1) := by
    simpa using h.low 1 0 (by decide) 0 n
  cases r with
  | unit n m => simp [defect, expand]
  | add n m X Y => simp only [defect, expand, Matrix.add_apply]; module
  | smul n m c X => simp only [defect, expand, Matrix.smul_apply, smul_eq_mul]; module
  | act n X Y =>
    simp [defect, expand, smul_lie, lie_smul, h0, Matrix.mul_apply, mul_comm]
  | inv n X => simp [defect, expand, h0]
  | low p q hp s n m =>
    cases s with
    | none => exact sub_eq_zero.mpr (h.low p q hp n m)
    | some X =>
      simp only [defect, expand, lie_smul, h.low p q hp]
      module
  | matrix n X Y =>
    simp only [defect, expand, mixed_eq, smul_lie, lie_smul, h1]
    module
  | scalar n X => simp only [defect, expand, smul_lie, h1]; module
  | cubic d => simp only [defect, expand, correction_eq, h.cubic, sub_self]

end W1Infinity.DoubleCurrent.RankOne
