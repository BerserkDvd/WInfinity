module

public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Polynomial families of vectors

Use finite sums of monomials with vector coefficients. Linear maps
preserve this class, as does multiplication in any algebra. A family
that vanishes for infinitely many values of the parameter is zero: linear
forms reduce this to polynomials, which have finitely many roots.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- Finite sums of powers of the parameter times fixed vectors. -/
def PolynomialFamily (f : K → V) : Prop :=
  f ∈ Submodule.span K (Set.range (fun p : ℕ × V => fun t : K => t ^ p.1 • p.2))

namespace PolynomialFamily

variable {f g : K → V}

/-- A single monomial defines a polynomial family. -/
theorem monomial (n : ℕ) (v : V) : PolynomialFamily (fun t : K => t^n • v) :=
  Submodule.subset_span ⟨(n, v), rfl⟩

/-- Constant families are polynomial. -/
theorem const (v : V) : PolynomialFamily (fun _ : K => v) := by
  simpa using monomial (K := K) 0 v

/-- Pointwise addition preserves polynomial families. -/
theorem add (hf : PolynomialFamily f) (hg : PolynomialFamily g) :
    PolynomialFamily (fun t => f t + g t) := Submodule.add_mem _ hf hg

/-- Scaling a polynomial family preserves polynomial dependence. -/
theorem smul (hf : PolynomialFamily f) (c : K) : PolynomialFamily (fun t => c • f t) :=
  Submodule.smul_mem _ c hf

/-- A fixed linear map preserves polynomial dependence. -/
theorem map (hf : PolynomialFamily f) (L : V →ₗ[K] W) : PolynomialFamily (fun t => L (f t)) := by
  unfold PolynomialFamily at hf
  induction hf using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨⟨n, v⟩, rfl⟩ := hu
    simp only [map_smul]
    exact monomial _ _
  | zero => simpa using const (K := K) (0 : W)
  | add u v _ _ hu hv => simpa only [Pi.add_apply, map_add] using hu.add hv
  | smul r u _ hu => simpa only [Pi.smul_apply, map_smul] using hu.smul r

/-- Pointwise multiplication preserves polynomial families. -/
theorem mul {A : Type*} [Ring A] [Algebra K A] {u v : K → A}
    (hu : PolynomialFamily u) (hv : PolynomialFamily v) :
    PolynomialFamily (fun t => u t * v t) := by
  unfold PolynomialFamily at *
  induction hu, hv using Submodule.span_induction₂ with
  | mem_mem _ _ hx hy =>
    obtain ⟨⟨n, a⟩, rfl⟩ := hx
    obtain ⟨⟨m, b⟩, rfl⟩ := hy
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add]
    exact monomial _ _
  | zero_left => simp; exact const 0
  | zero_right => simp; exact const 0
  | add_left _ _ _ _ _ _ h k =>
    simp only [Pi.add_apply, add_mul]
    exact Submodule.add_mem _ h k
  | add_right _ _ _ _ _ _ h k =>
    simp only [Pi.add_apply, mul_add]
    exact Submodule.add_mem _ h k
  | smul_left r _ _ _ _ h =>
    simp only [Pi.smul_apply, smul_mul_assoc]
    exact Submodule.smul_mem _ r h
  | smul_right r _ _ _ _ h =>
    simp only [Pi.smul_apply, mul_smul_comm]
    exact Submodule.smul_mem _ r h

section

open Polynomial

private theorem scalar (hf : PolynomialFamily f) (L : V →ₗ[K] K) :
    ∃ q : K[X], ∀ t, q.eval t = L (f t) := by
  unfold PolynomialFamily at hf
  induction hf using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨⟨n, v⟩, rfl⟩ := hu
    exact ⟨X^n * C (L v), fun t => by simp; exact mul_comm _ _⟩
  | zero => exact ⟨0, fun t => by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨p, hp⟩ := hu
    obtain ⟨q, hq⟩ := hv
    exact ⟨p+q, fun t => by simp [hp, hq]⟩
  | smul r u _ hu =>
    obtain ⟨p, hp⟩ := hu
    exact ⟨C r * p, fun t => by simp [hp]⟩

end

open Polynomial in
/-- If a family of vectors depends polynomially on a parameter in a field and vanishes for infinitely many values of
it, then it vanishes for all values. -/
theorem vanishes (hf : PolynomialFamily f) (h : Set.Infinite {t | f t = 0}) (t : K) : f t = 0 := by
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro L
  obtain ⟨q, hq⟩ := hf.scalar L
  have e : q = 0 := q.eq_of_infinite_eval_eq 0 (h.mono fun x hx => by
    change f x = 0 at hx
    change q.eval x = eval x (0 : K[X])
    rw [hq, hx, map_zero, eval_zero])
  rw [← hq, e, eval_zero]

end PolynomialFamily

end VertexAlgebraTools
