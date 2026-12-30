module

public import W1Infinity.Construction.Interpolation.Summation
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Determination of a bivariate polynomial at large integer ranks

The structure constants of `W_{1+∞}` are polynomials in two parameters `α` and `λ`. Free bosons determine their values
only if `λ` is a natural number `L`, the number of bosons or *rank*, and `L` is large. This file proves that these
values determine a polynomial.

* `poly_eq_zero_of_eval_nat_eventually`: a polynomial in one variable over `ℚ` is zero if it vanishes at all natural
  numbers `L ≥ N₀`, for some `N₀`.
* `mvPoly2_eq_zero_of_evalL_eventually`: let `P ∈ ℚ[α, λ]`. If the polynomial `P(α, L) ∈ ℚ[α]` is zero for all natural
  numbers `L ≥ N₀`, then `P = 0`.
* `mvPoly2_eq_zero_of_eventually`: it is sufficient that `P(α, L) = 0` for all rational numbers `α` and all natural
  numbers `L ≥ N₀`.

No bound on the degree of `P` is needed, because infinitely many values of `L` are used. `N₀` can depend on `P`.

The homomorphism `evalL L` maps `P(α, λ)` to `P(α, L)`. For the second statement `ℚ[α, λ]` is identified with the ring
of polynomials in `α` whose coefficients are polynomials in `λ` (`toPolyAlpha`, with the inverse `ofPolyAlpha`). The
first statement is applied to each of these coefficients.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Fock

section PolyRigidity

/-- A polynomial in one variable over `ℚ` is zero if it vanishes at all natural numbers `L ≥ N₀`, for some `N₀`. -/
theorem poly_eq_zero_of_eval_nat_eventually {q : Polynomial ℚ} {N₀ : ℕ}
    (h : ∀ L : ℕ, N₀ ≤ L → q.eval (L : ℚ) = 0) : q = 0 := by
  by_contra hq
  let S : Finset ℚ := (Finset.Ico N₀ (N₀ + q.natDegree + 1)).image (Nat.cast : ℕ → ℚ)
  have hS_card : S.card = q.natDegree + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Ico]
    omega
  have hS_sub : S ⊆ q.roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨L, hL, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hq, Polynomial.IsRoot]
    exact h L (Finset.mem_Ico.mp hL).1
  have hle1 : S.card ≤ q.roots.toFinset.card := Finset.card_le_card hS_sub
  have hle2 : q.roots.toFinset.card ≤ q.roots.card := Multiset.toFinset_card_le _
  have hle3 : q.roots.card ≤ q.natDegree := Polynomial.card_roots' q
  omega

/-- A nonzero polynomial in one variable over `ℚ` has nonzero values at arbitrarily large natural numbers. -/
theorem exists_nat_eval_ne_zero {q : Polynomial ℚ} (hq : q ≠ 0) (N₀ : ℕ) :
    ∃ L : ℕ, N₀ ≤ L ∧ q.eval (L : ℚ) ≠ 0 := by
  by_contra hall
  push Not at hall
  exact hq (poly_eq_zero_of_eval_nat_eventually hall)

/-- The specialization `λ = L` of polynomials in `α` and `λ` at a natural number `L`: the homomorphism
`P(α, λ) ↦ P(α, L)` of `ℚ`-algebras from `ℚ[α, λ]` to `ℚ[α]`. In Lean `α` is the variable `X 0`, and `λ` is the
variable `X 1`. -/
def evalL (L : ℕ) : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Polynomial ℚ :=
  MvPolynomial.aeval fun i : Fin 2 => if i = 0 then Polynomial.X else Polynomial.C (L : ℚ)

@[simp] theorem evalL_X0 (L : ℕ) : evalL L (MvPolynomial.X 0) = Polynomial.X := by
  simp [evalL]

@[simp] theorem evalL_X1 (L : ℕ) : evalL L (MvPolynomial.X 1) = Polynomial.C (L : ℚ) := by
  simp [evalL]

/-- The value of the polynomial `P(α, L) ∈ ℚ[α]` at a rational number `α` is the value of `P` at `(α, L)`. -/
theorem eval_evalL (α : ℚ) (L : ℕ) (P : MvPolynomial (Fin 2) ℚ) :
    (evalL L P).eval α = evalAL α L P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [evalL, evalAL]
  | add p q hp hq => rw [map_add, map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Polynomial.eval_mul, hp]
    fin_cases i <;> simp [evalL, evalAL]

/-- Two polynomials in one variable, with coefficients in a semiring, are equal if all their
coefficients are equal. -/
private theorem poly_ext {R : Type*} [Semiring R] {p q : Polynomial R}
    (h : ∀ k, p.coeff k = q.coeff k) : p = q :=
  AddMonoidAlgebra.ext (Finsupp.ext h)

private theorem poly_coeff_sum {ι R : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k :=
  map_sum (Polynomial.lcoeff R k) f s

/-- A polynomial `q(λ)` in one variable over `ℚ`, regarded as a polynomial in `α` and `λ` that does not contain `α`. -/
def liftLambda (q : Polynomial ℚ) : MvPolynomial (Fin 2) ℚ :=
  Polynomial.aeval (MvPolynomial.X 1) q

/-- The specialization `λ = L` of a polynomial `q(λ)` that does not contain `α` is the constant `q(L)`. -/
@[simp] theorem evalL_liftLambda (L : ℕ) (q : Polynomial ℚ) :
    evalL L (liftLambda q) = Polynomial.C (q.eval (L : ℚ)) := by
  unfold liftLambda
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ => rw [map_add, map_add, Polynomial.eval_add, map_add, hp₁, hp₂]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, map_mul, map_pow, evalL_X1,
      AlgHom.commutes, Polynomial.algebraMap_eq, ← map_pow, ← map_mul]

/-- The identification of `ℚ[α, λ]` with the ring of the polynomials in `α` whose coefficients are polynomials in `λ`.
The inverse map is `ofPolyAlpha`. -/
def toPolyAlpha : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Polynomial (Polynomial ℚ) :=
  MvPolynomial.aeval fun i : Fin 2 => if i = 0 then Polynomial.X else Polynomial.C Polynomial.X

/-- The inverse of `toPolyAlpha`: a polynomial in `α` whose coefficients are polynomials in `λ`, regarded as an element
of `ℚ[α, λ]`. -/
def ofPolyAlpha : Polynomial (Polynomial ℚ) →ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
  Polynomial.eval₂AlgHom (Polynomial.aeval (MvPolynomial.X 1)) (MvPolynomial.X 0)
    (fun _ => Commute.all _ _)

@[simp] theorem toPolyAlpha_X0 : toPolyAlpha (MvPolynomial.X 0) = Polynomial.X := by
  simp [toPolyAlpha]

@[simp] theorem toPolyAlpha_X1 : toPolyAlpha (MvPolynomial.X 1) = Polynomial.C Polynomial.X := by
  simp [toPolyAlpha]

@[simp] theorem ofPolyAlpha_C (q : Polynomial ℚ) :
    ofPolyAlpha (Polynomial.C q) = liftLambda q := by
  simp [ofPolyAlpha, liftLambda]

@[simp] theorem ofPolyAlpha_X :
    ofPolyAlpha (Polynomial.X : Polynomial (Polynomial ℚ)) = MvPolynomial.X 0 := by
  simp [ofPolyAlpha]

/-- The map `ofPolyAlpha` is a left inverse of `toPolyAlpha`. -/
theorem ofPolyAlpha_toPolyAlpha (P : MvPolynomial (Fin 2) ℚ) :
    ofPolyAlpha (toPolyAlpha P) = P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [map_C_eq_algebraMap]
    · simp [ofPolyAlpha, toPolyAlpha]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp]
    fin_cases i
    · simp [ofPolyAlpha, toPolyAlpha]
    · simp [ofPolyAlpha, toPolyAlpha]
where
  map_C_eq_algebraMap (a : ℚ) : MvPolynomial.C a = algebraMap ℚ (MvPolynomial (Fin 2) ℚ) a := rfl

/-- The map `ofPolyAlpha` is a right inverse of `toPolyAlpha`. -/
theorem toPolyAlpha_ofPolyAlpha (Q : Polynomial (Polynomial ℚ)) :
    toPolyAlpha (ofPolyAlpha Q) = Q := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, ofPolyAlpha_C, ofPolyAlpha_X,
      map_mul, map_pow, toPolyAlpha_X0]
    congr 1
    unfold liftLambda
    induction c using Polynomial.induction_on' with
    | add c₁ c₂ hc₁ hc₂ => rw [map_add, map_add, map_add, hc₁, hc₂]
    | monomial m a =>
      rw [Polynomial.aeval_monomial, map_mul, map_pow, toPolyAlpha_X1, AlgHom.commutes,
        ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      rfl

theorem toPolyAlpha_injective : Function.Injective toPolyAlpha :=
  Function.LeftInverse.injective ofPolyAlpha_toPolyAlpha

/-- The specialization `λ = L` acts on the coefficients: if `P(α, λ) = ∑ₖ cₖ(λ) α^k`, then `P(α, L) = ∑ₖ cₖ(L) α^k`. -/
theorem evalL_eq_map_toPolyAlpha (L : ℕ) (P : MvPolynomial (Fin 2) ℚ) :
    evalL L P = (toPolyAlpha P).map (Polynomial.evalRingHom (L : ℚ)) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have h1 : evalL L (MvPolynomial.C a) = Polynomial.C a := by
      simp [evalL]
    have h2 : toPolyAlpha (MvPolynomial.C a) = Polynomial.C (Polynomial.C a) := by
      simp [toPolyAlpha, Polynomial.algebraMap_eq]
    rw [h1, h2, Polynomial.map_C]
    simp
  | add p q hp hq => rw [map_add, map_add, Polynomial.map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Polynomial.map_mul, hp]
    fin_cases i
    · simp [evalL, toPolyAlpha]
    · simp [evalL, toPolyAlpha]

/-- Let `P` be a polynomial in `α` and `λ` over `ℚ`. If the polynomial `P(α, L)` in `α` is zero for all natural numbers
`L ≥ N₀`, for some `N₀`, then `P = 0`. -/
theorem mvPoly2_eq_zero_of_evalL_eventually {P : MvPolynomial (Fin 2) ℚ} {N₀ : ℕ}
    (h : ∀ L : ℕ, N₀ ≤ L → evalL L P = 0) : P = 0 := by
  apply toPolyAlpha_injective
  rw [map_zero]
  apply poly_ext; intro k
  rw [Polynomial.coeff_zero]
  refine poly_eq_zero_of_eval_nat_eventually (N₀ := N₀) fun L hL => ?_
  have h1 := congrArg (fun p : Polynomial ℚ => p.coeff k) (h L hL)
  rw [evalL_eq_map_toPolyAlpha, Polynomial.coeff_map, Polynomial.coeff_zero] at h1
  exact h1

/-- Let `P` be a polynomial in `α` and `λ` over `ℚ`. If `P(α, L) = 0` for all rational numbers `α` and all natural
numbers `L ≥ N₀`, for some `N₀`, then `P = 0`. -/
theorem mvPoly2_eq_zero_of_eventually {P : MvPolynomial (Fin 2) ℚ} {N₀ : ℕ}
    (h : ∀ L : ℕ, N₀ ≤ L → ∀ α : ℚ, evalAL α L P = 0) : P = 0 := by
  refine mvPoly2_eq_zero_of_evalL_eventually (N₀ := N₀) fun L hL => ?_
  refine poly_eq_zero_of_eval_nat_eventually (N₀ := 0) fun k _ => ?_
  rw [eval_evalL]
  exact h L hL (k : ℚ)

end PolyRigidity

end W1Infinity.Fock
