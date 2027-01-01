module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.RingQuot
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NormNum

/-!
# The deformed double current algebra by generators and relations

We use two sorts of modes, even when ε₂ is a zero divisor. The value of a
relation is its left hand side minus its right hand side. In particular the
quotient below imposes *all* the cubic relations, with no bound on the modes.

This file is a step in the proof of the basis theorem (`W1Infinity.Yangian.Basis.Descent`). It follows sections 2 and
6 of D. Gaiotto, M. Rapčák and Y. Zhou, arXiv:2309.16929, where the relations (A0)–(A5) and the algebras `A`, `B`, `D`
for matrices of size `K` are defined.
-/

@[expose] public section
noncomputable section
namespace W1Infinity.DoubleCurrent

/-- Square matrices labelling the current generators. -/
abbrev Mat (R : Type*) (K : ℕ) := Matrix (Fin K) (Fin K) R
/-- Either a scalar slot or a matrix label. -/
abbrev Slot (R : Type*) (K : ℕ) := Option (Mat R K)
/-- A slot with two nonnegative mode indices. -/
abbrev Gen (R : Type*) (K : ℕ) := Slot R K × ℕ × ℕ
/-- A family of double current modes. -/
abbrev Modes (R : Type*) (K : ℕ) (B : Type*) := Gen R K → B

variable {R : Type*} [CommRing R] {K : ℕ} {B C : Type*} [Ring B] [Ring C]
  [Algebra R B] [Algebra R C]

/-- The third deformation parameter for matrix rank K. -/
def eps3 (K : ℕ) (a b : R) := -(K : R) * a - b

/-- The contraction with (X ⊗ Y) Ω, keeping the displayed factor order. -/
def omegaPair (f : Modes R K B) (m l : ℕ) (X Y : Mat R K) : B :=
  ∑ i : Fin K, ∑ j : Fin K,
    f (some (X * Matrix.single i j 1), 0, m) *
    f (some (Y * Matrix.single j i 1), 0, l)

variable [Algebra ℚ R]

/-- The canonical rational scalar in the coefficient ring. -/
def rat (R : Type*) [CommRing R] [Algebra ℚ R] := algebraMap ℚ R

/-- Right hand side of the matrix equation of (A3). -/
def mixed (a b : R) (f : Modes R K B) (n : ℕ) (X Y : Mat R K) : B :=
  f (some (X*Y - Y*X), 1, n)
  - (eps3 K a b * n * rat R (1/2)) • f (some (X*Y + Y*X), 0, n-1)
  - ((n : R) * a * Y.trace) • f (some X, 0, n-1)
  + a • ∑ m ∈ Finset.range n, rat R (((m : ℚ)+1)/(n+1)) •
      omegaPair f m (n-1-m) (X*Y - Y*X) 1
  + a • ∑ m ∈ Finset.range n,
      (omegaPair f m (n-1-m) X Y - omegaPair f m (n-1-m) (X*Y) 1)

/-- Lower terms of (A4) at n = d+3. -/
def correction (a b : R) (f : Modes R K B) (d : ℕ) : B :=
  (((d : R)+3)*(d+2)*(d+1)*rat R (1/4)*(a^2 - b*eps3 K a b)) • f (none, 0, d)
  - (rat R (3/2)*a) • ∑ m ∈ Finset.range (d+1),
      (((m : R)+1)*((d : R)+1-m)) •
        (omegaPair f m (d-m) 1 1 + (a*b) • (f (none, 0, m) * f (none, 0, d-m)))

/-- One of the defining double current relations. -/
inductive Rule (R : Type*) (K : ℕ) where
  | unit (n m : ℕ)
  | add (n m : ℕ) (X Y : Mat R K)
  | smul (n m : ℕ) (r : R) (X : Mat R K)
  | act (n : ℕ) (X Y : Mat R K)
  | inv (n : ℕ) (X : Mat R K)
  | low (p q : ℕ) (h : p + q ≤ 2) (s : Slot R K) (n m : ℕ)
  | matrix (n : ℕ) (X Y : Mat R K)
  | scalar (n : ℕ) (X : Mat R K)
  | cubic (d : ℕ)

/-- Difference between the two sides of a defining relation. -/
def defect (a b : R) (f : Modes R K B) : Rule R K → B
  | .unit n m => f (some 1, n, m) - b • f (none, n, m)
  | .add n m X Y => f (some (X+Y), n, m) - (f (some X, n, m) + f (some Y, n, m))
  | .smul n m r X => f (some (r • X), n, m) - r • f (some X, n, m)
  | .act n X Y => ⁅f (some X, 0, 0), f (some Y, 0, n)⁆ - f (some (X*Y - Y*X), 0, n)
  | .inv n X => ⁅f (some X, 0, 0), f (none, 0, n)⁆
  | .low p q _ s n m => ⁅f (none, p, q), f (s, n, m)⁆ -
      ((m : R)*p - (n : R)*q) • f (s, p+n-1, q+m-1)
  | .matrix n X Y => ⁅f (some X, 1, 0), f (some Y, 0, n)⁆ - mixed a b f n X Y
  | .scalar n X => ⁅f (some X, 1, 0), f (none, 0, n)⁆ - (n : R) • f (some X, 0, n-1)
  | .cubic d => ⁅f (none, 3, 0), f (none, 0, d+3)⁆ -
      ((3*((d : R)+3)) • f (none, 2, d+2) + correction a b f d)

/-- A mode family satisfies every relation. -/
def Satisfies (a b : R) (f : Modes R K B) : Prop := ∀ r, defect a b f r = 0

/-- Algebra homomorphisms preserve the defect of each relation. -/
theorem map_defect (a b : R) (f : Modes R K B) (φ : B →ₐ[R] C) (r : Rule R K) :
    φ (defect a b f r) = defect a b (φ ∘ f) r := by
  cases r <;> simp only [defect, mixed, correction, omegaPair, Ring.lie_def,
    map_sub, map_add, map_mul, map_smul, map_sum, Function.comp_apply]

/-- The free algebra on the labelled generators. -/
abbrev Free (R : Type*) [CommRing R] (K : ℕ) := FreeAlgebra R (Gen R K)

/-- The relation imposed on the free generators. -/
def rel (K : ℕ) (a b : R) (x y : Free R K) : Prop :=
  ∃ r : Rule R K, x = defect a b (FreeAlgebra.ι R) r ∧ y = 0

/-- The deformed double current algebra of matrices of size `K`, over a commutative `ℚ`-algebra. -/
abbrev A (K : ℕ) (a b : R) := RingQuot (rel K a b)

/-- The two parameters are indeterminates in the universal version. -/
abbrev Universal (R : Type*) [CommRing R] [Algebra ℚ R] (K : ℕ) :=
  A K (MvPolynomial.X (R := R) (0 : Fin 2)) (MvPolynomial.X 1)

namespace A
variable {a b : R}

/-- The class of a generator in the presented algebra. -/
def gen (K : ℕ) (a b : R) : Modes R K (A K a b) :=
  (RingQuot.mkAlgHom R (rel K a b)) ∘ FreeAlgebra.ι R

/-- The canonical modes satisfy all defining relations. -/
theorem satisfies (K : ℕ) (a b : R) : Satisfies a b (gen K a b) := by
  intro r
  unfold gen
  rw [← map_defect]
  exact (RingQuot.mkAlgHom_rel R (s := rel K a b) ⟨r, rfl, rfl⟩).trans (map_zero _)

/-- The universal property for maps to an arbitrary associative R-algebra. -/
def lift (f : Modes R K B) (h : Satisfies a b f) : A K a b →ₐ[R] B :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R f, by
    rintro _ _ ⟨r, rfl, rfl⟩
    rw [map_defect, map_zero, show (FreeAlgebra.lift R f) ∘ (FreeAlgebra.ι R) = f from
      funext (fun x => FreeAlgebra.lift_ι_apply f x)]
    exact h r⟩

/-- The homomorphism induced by a solution takes generators to the given modes. -/
@[simp] theorem lift_gen (f : Modes R K B) (h : Satisfies a b f) (g : Gen R K) :
    lift f h (gen K a b g) = f g := by
  unfold lift gen
  rw [Function.comp_apply, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

/-- Algebra maps agreeing on the modes agree everywhere. -/
theorem hom_ext {φ ψ : A K a b →ₐ[R] B}
    (h : ∀ g, φ (gen K a b g) = ψ (gen K a b g)) : φ = ψ := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  exact funext h

/-- Induction on elements of the presented algebra using its generators. -/
theorem induction {P : A K a b → Prop}
    (mode : ∀ g, P (gen K a b g)) (base : ∀ r, P (algebraMap R _ r))
    (add : ∀ x y, P x → P y → P (x+y)) (mul : ∀ x y, P x → P y → P (x*y))
    (x : A K a b) : P x := by
  obtain ⟨w, rfl⟩ := RingQuot.mkAlgHom_surjective R (rel K a b) x
  induction w using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact base r
  | grade1 g => exact mode g
  | add x y hx hy => rw [map_add]; exact add _ _ hx hy
  | mul x y hx hy => rw [map_mul]; exact mul _ _ hx hy

end A
end W1Infinity.DoubleCurrent
