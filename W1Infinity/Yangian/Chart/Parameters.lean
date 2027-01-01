module

public import W1Infinity.Yangian.Chart.Ordered
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Matrix labels over the polynomial parameter ring

This file is a step in the proof of the basis theorem (`W1Infinity.Yangian.Basis.Descent`). It follows sections 2 and
6 of D. Gaiotto, M. Rapčák and Y. Zhou, arXiv:2309.16929, where the relations (A0)–(A5) and the algebras `A`, `B`, `D`
for matrices of size `K` are defined.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.DoubleCurrent.Specialization
variable {R S : Type*} [CommRing R] [CommRing S] {K : ℕ}
    {B C : Type*} [Ring B] [Ring C] [Algebra R B] [Algebra S C]
    (φ : R →+* S)
/-- Scalar multiplication of matrix labels commutes with change of coefficients. -/
theorem matrix_smul (r : R) (X : Mat R K) :
    φ.mapMatrix (r • X) = φ r • φ.mapMatrix X := by
  ext i j
  exact map_mul φ _ _

/-- Taking the trace commutes with change of coefficients. -/
theorem matrix_trace (X : Mat R K) : φ X.trace = (φ.mapMatrix X).trace := by
  simp [Matrix.trace]

/-- Change of coefficients preserves a single-entry matrix. -/
theorem matrix_single (i j : Fin K) :
    φ.mapMatrix (Matrix.single i j (1 : R)) = Matrix.single i j 1 := by
  rw [RingHom.mapMatrix_apply, Matrix.map_single, map_one]

end W1Infinity.DoubleCurrent.Specialization

namespace W1Infinity.DoubleCurrent

section
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
  {K : ℕ} {B : Type*} [Ring B] [Algebra S B]
namespace Parameters
open MvPolynomial Specialization

/-- Polynomial coefficient ring on two roots. -/
abbrev Poly (R : Type*) [CommRing R] := MvPolynomial (Fin 2) R

/-- Values of the two root variables under specialization. -/
def values (k t : R) (i : Fin 2) := if i = 0 then k else t

end Parameters
end

section
open MvPolynomial Specialization

namespace Satisfies
variable {R : Type*} [CommRing R] [Algebra ℚ R] {K : ℕ} {B : Type*} [Ring B] [Algebra R B]
  {a b : R} {f : Modes R K B} (H : Satisfies a b f)
include H

/-- For fixed indices the mode `T_{n,m}(X)`, as a linear function of the matrix `X`. -/
def matLinear (n m : ℕ) : Mat R K →ₗ[R] B where
  toFun X := f (some X, n, m)
  map_add' X Y := sub_eq_zero.mp (H (.add n m X Y))
  map_smul' r X := sub_eq_zero.mp (H (.smul n m r X))
end Satisfies
end

end W1Infinity.DoubleCurrent

namespace W1Infinity.DoubleCurrent.PBW
open Parameters MvPolynomial Ordered
variable {R : Type*} [CommRing R] {K : ℕ} (S : Set (Mat R K))

/-- The matrices of `S`, with their entries regarded as constant polynomials. -/
def constants : Set (Mat (Poly R) K) := (C.mapMatrix : Mat R K →+* Mat (Poly R) K) '' S

/-- If `S` and the identity span the matrices over `R`, then their images span the matrices over the polynomial ring. -/
theorem span_constants (hS : Submodule.span R (insert 1 S) = ⊤) :
    Submodule.span (Poly R) (insert 1 (constants S)) = ⊤ := by
  let M := Submodule.span (Poly R) (insert 1 (constants S))
  have lift (X : Mat R K) : C.mapMatrix X ∈ M := by
    have h : X ∈ Submodule.span R (insert 1 S) := by rw [hS]; exact Submodule.mem_top
    induction h using Submodule.span_induction with
    | mem X hx =>
      apply Submodule.subset_span
      rcases hx with rfl | h
      · exact Or.inl (map_one _)
      · exact Or.inr ⟨X, h, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add X Y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul r X _ hx => rw [Specialization.matrix_smul]; exact M.smul_mem _ hx
  apply top_unique
  intro Z _
  rw [Matrix.matrix_eq_sum_single Z]
  refine M.sum_mem fun i _ => M.sum_mem fun j _ => ?_
  have e := lift (Matrix.single i j 1)
  rw [Specialization.matrix_single] at e
  simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using M.smul_mem (Z i j) e

end W1Infinity.DoubleCurrent.PBW
