module

public import VertexAlgebraTools.Algebra.SignsAndSums
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.MvPolynomial.Ideal

import Mathlib.Tactic.Ring

/-!
# Polynomials in variables and their derivatives

Let `a⁽ʳ⁾`, `a ∈ G`, `r ≥ 0`, be variables, where `a⁽ʳ⁾` stands for the `r`-th derivative of `a⁽⁰⁾`, divided by `r!`.

* `classicalDeriv`: the derivation `∂` of the polynomials with `∂a⁽ʳ⁾ = (r + 1) a⁽ʳ⁺¹⁾`.
* `injective_aeval_of_sub_mem`: an endomorphism of a polynomial ring is injective, if it maps every variable to the sum
  of a constant, the variable itself and terms of degree at least two.
* `linearIndependent_multiset_prod`: the products of algebraically independent elements over finite multisets are
  linearly independent.
* `algebraicIndependent_derivatives`: if every polynomial `P_a` is the sum of a constant, of the variable `a⁽⁰⁾` and of
  terms of degree at least two, then all derivatives `∂ʳP_a/r!` are algebraically independent.
* `algebraicIndependent_derivatives_of_point`: a criterion for any family of polynomials `Pᵢ`, by their linear parts at
  a point `a⁽⁰⁾ = c_a`. For example `P = a⁽⁰⁾a⁽⁰⁾` satisfies it at `c = 1`.

*Proof of `injective_aeval_of_sub_mem`.* One removes the constants by a translation. Then the endomorphism does not
change the terms of the lowest degree of a polynomial.

*Sources.* In the same way, by linear parts at a point, the algebraic independence of the invariants of generalized
Takiff algebras is proved in M. Raïs and P. Tauvel, *Indice et polynômes invariants pour certaines algèbres de Lie*,
J. Reine Angew. Math. 425 (1992), 123–140, Section III; see also D. I. Panyushev, arXiv:math/0506579v2, Theorem 11.1.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open MvPolynomial

/-! ### Polynomial maps with the identity as linear part -/

section Injective

variable {R σ : Type*} [CommRing R]

/-- Let an endomorphism of a polynomial ring change the variables by terms of degree at least two. Then it changes a
polynomial without terms of degree smaller than `n` by terms of degree at least `n + 1`. -/
private theorem aeval_sub_mem {P : σ → MvPolynomial σ R} (h : ∀ x, P x - X x ∈ idealOfVars σ R ^ 2) (n : ℕ) :
    ∀ p ∈ idealOfVars σ R ^ n, aeval (R := R) P p - p ∈ idealOfVars σ R ^ (n + 1) := by
  -- up to terms of degree two the endomorphism is the identity
  have h0 : ∀ p, aeval (R := R) P p - p ∈ idealOfVars σ R ^ 2 := fun p => by
    rw [← Ideal.Quotient.eq]
    refine DFunLike.congr_fun (algHom_ext (f := (Ideal.Quotient.mkₐ R (idealOfVars σ R ^ 2)).comp (aeval P))
      (g := Ideal.Quotient.mkₐ R (idealOfVars σ R ^ 2)) fun x => ?_) p
    rw [AlgHom.comp_apply, aeval_X]
    exact Ideal.Quotient.eq.mpr (h x)
  induction n with
  | zero => exact fun p _ => Ideal.pow_le_pow_right one_le_two (h0 p)
  | succ n ih =>
    intro p hp
    rw [pow_succ] at hp
    refine Submodule.mul_induction_on hp (fun q hq x hx => ?_) fun x y hx hy => ?_
    · have h1 : aeval (R := R) P q ∈ idealOfVars σ R ^ n := by
        have h2 := add_mem (Ideal.pow_le_pow_right (Nat.le_succ n) (ih q hq)) hq
        rwa [sub_add_cancel] at h2
      have h2 : aeval (R := R) P q * (aeval (R := R) P x - x) + (aeval (R := R) P q - q) * x ∈
          idealOfVars σ R ^ (n + 1 + 1) := by
        refine add_mem ?_ ?_
        · have h3 := Ideal.mul_mem_mul h1 (h0 x)
          rwa [← pow_add] at h3
        · rw [pow_succ]; exact Ideal.mul_mem_mul (ih q hq) hx
      convert h2 using 1
      rw [map_mul]; ring
    · have h1 := add_mem hx hy
      convert h1 using 1
      rw [map_add]; ring

/-- An endomorphism of a polynomial ring that changes the variables by terms of degree at least two is injective. -/
private theorem injective_aeval_aux {P : σ → MvPolynomial σ R} (h : ∀ x, P x - X x ∈ idealOfVars σ R ^ 2) :
    Function.Injective (aeval (R := R) P) := by
  refine (injective_iff_map_eq_zero _).mpr fun p hp => ?_
  have h1 : ∀ n, p ∈ idealOfVars σ R ^ n := by
    intro n
    induction n with
    | zero => rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    | succ n ih =>
      have h2 := aeval_sub_mem h n p ih
      rwa [hp, zero_sub, neg_mem_iff] at h2
  exact MvPolynomial.ext p 0 fun x => (mem_pow_idealOfVars_iff' _ p).mp (h1 (x.degree + 1)) x (Nat.lt_succ_self _)

/-- **Polynomial maps with the identity as linear part.** An endomorphism of a polynomial ring that maps every variable
`x` to the sum of a constant, the variable `x` and terms of degree at least two is injective. -/
theorem injective_aeval_of_sub_mem {Q : σ → MvPolynomial σ R} {k : σ → R}
    (h : ∀ x, Q x - C (k x) - X x ∈ idealOfVars σ R ^ 2) : Function.Injective (aeval (R := R) Q) := by
  -- the translation by the constants is an automorphism
  have h1 : aeval (R := R) Q = (aeval fun x => Q x - C (k x)).comp (aeval fun x => X x + C (k x)) :=
    algHom_ext fun x => by simp
  have h2 : Function.LeftInverse (aeval (R := R) fun x : σ => X x - C (k x)) (aeval fun x => X x + C (k x)) :=
    fun p => DFunLike.congr_fun (algHom_ext (f := (aeval (R := R) fun x : σ => X x - C (k x)).comp
      (aeval fun x => X x + C (k x))) (g := AlgHom.id R _) fun x => by simp) p
  rw [h1, AlgHom.coe_comp]
  exact (injective_aeval_aux h).comp h2.injective

end Injective

/-! ### Products over multisets -/

/-- The products of the members of an algebraically independent family over finite multisets are linearly independent.
-/
theorem linearIndependent_multiset_prod {R ι A : Type*} [CommRing R] [CommRing A] [Algebra R A] {P : ι → A}
    (hP : AlgebraicIndependent R P) : LinearIndependent R fun m : Multiset ι => (m.map P).prod := by
  classical
  have h1 := (MvPolynomial.basisMonomials ι R).linearIndependent.map' (MvPolynomial.aeval P).toLinearMap
    (LinearMap.ker_eq_bot.mpr hP)
  have h2 : ∀ m : Multiset ι, MvPolynomial.aeval P (MvPolynomial.monomial (Multiset.toFinsupp m) (1 : R)) =
      (m.map P).prod := fun m => by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons x m ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, ← ih, ← Multiset.singleton_add, map_add, Multiset.toFinsupp_singleton,
        ← one_mul (1 : R), ← MvPolynomial.monomial_mul_monomial, map_mul, one_mul]
      congr 1
      exact MvPolynomial.aeval_X _ x
  have h3 := h1.comp Multiset.toFinsupp Multiset.toFinsupp.injective
  convert h3 using 1
  funext m
  exact (h2 m).symm

/-! ### Derivatives -/

section Derivative

variable (R G : Type*) [CommRing R]

/-- The derivation `∂` of the polynomials in the variables `a⁽ʳ⁾`, `a ∈ G`, `r ≥ 0`, with `∂a⁽ʳ⁾ = (r + 1)a⁽ʳ⁺¹⁾`. So
the variable `a⁽ʳ⁾` is the `r`-th derivative of `a⁽⁰⁾`, divided by `r!`. -/
def classicalDeriv : Derivation R (MvPolynomial (G × ℕ) R) (MvPolynomial (G × ℕ) R) :=
  mkDerivation R fun x => ((x.2 + 1 : ℕ) : R) • X (x.1, x.2 + 1)

variable {R G}

/-- The derivatives of the variables. -/
theorem classicalDeriv_X (a : G) (r : ℕ) :
    classicalDeriv R G (X (a, r)) = ((r + 1 : ℕ) : R) • X (a, r + 1) := mkDerivation_X _ _ _

/-- The variables belong to the ideal that they generate. -/
theorem X_mem_idealOfVars (x : G × ℕ) : (X x : MvPolynomial (G × ℕ) R) ∈ idealOfVars (G × ℕ) R :=
  Ideal.subset_span ⟨x, rfl⟩

/-- The derivatives of polynomials have no constant term. -/
private theorem classicalDeriv_mem (p : MvPolynomial (G × ℕ) R) :
    classicalDeriv R G p ∈ idealOfVars (G × ℕ) R := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [derivation_C]; exact zero_mem _
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p x hp =>
    rw [Derivation.leibniz, classicalDeriv_X]
    refine add_mem (Ideal.mul_mem_left _ _ ?_) (Ideal.mul_mem_right _ _ (X_mem_idealOfVars x))
    rw [smul_eq_C_mul]
    exact Ideal.mul_mem_left _ _ (X_mem_idealOfVars _)

/-- The derivatives of polynomials without terms of degree smaller than two have no such terms either. -/
private theorem classicalDeriv_mem_sq {p : MvPolynomial (G × ℕ) R} (hp : p ∈ idealOfVars (G × ℕ) R ^ 2) :
    classicalDeriv R G p ∈ idealOfVars (G × ℕ) R ^ 2 := by
  rw [pow_two] at hp ⊢
  refine Submodule.mul_induction_on hp (fun q hq x hx => ?_) fun x y hx hy => ?_
  · rw [Derivation.leibniz]
    refine add_mem (Ideal.mul_mem_mul hq (classicalDeriv_mem x)) ?_
    rw [smul_eq_mul]
    exact Ideal.mul_mem_mul hx (classicalDeriv_mem q)
  · rw [map_add]; exact add_mem hx hy

/-- The `r`-th derivative of a polynomial with the linear part `a⁽⁰⁾` has the linear part `r! a⁽ʳ⁾`. -/
theorem classicalDeriv_iterate_sub_mem {p : MvPolynomial (G × ℕ) R} {a : G} {k : R}
    (h : p - C k - X (a, 0) ∈ idealOfVars (G × ℕ) R ^ 2) (r : ℕ) :
    ∃ k', (classicalDeriv R G)^[r] p - C k' - (r.factorial : R) • X (a, r) ∈ idealOfVars (G × ℕ) R ^ 2 := by
  induction r with
  | zero => exact ⟨k, by simpa using h⟩
  | succ r ih =>
    obtain ⟨k', hk'⟩ := ih
    refine ⟨0, ?_⟩
    have h1 := classicalDeriv_mem_sq hk'
    rw [map_sub, map_sub, derivation_C, Derivation.map_smul, classicalDeriv_X, smul_smul, ← Nat.cast_mul, mul_comm,
      ← Nat.factorial_succ] at h1
    rwa [Function.iterate_succ_apply', C_0]

end Derivative

/-- **The derivatives of polynomials with the linear parts `a⁽⁰⁾` are algebraically independent.** Let the polynomials
`P_a` be the sums of constants, of the variables `a⁽⁰⁾` and of terms of degree at least two. Then the polynomials
`∂ʳP_a/r!`, for all `a` and `r ≥ 0`, are algebraically independent. -/
theorem algebraicIndependent_derivatives {R G : Type*} [CommRing R] [Algebra ℚ R] {P : G → MvPolynomial (G × ℕ) R}
    {k : G → R} (h : ∀ a, P a - C (k a) - X (a, 0) ∈ idealOfVars (G × ℕ) R ^ 2) :
    AlgebraicIndependent R fun x : G × ℕ => invFact R x.2 • (classicalDeriv R G)^[x.2] (P x.1) := by
  have h1 : ∀ x : G × ℕ, ∃ k' : R, invFact R x.2 • (classicalDeriv R G)^[x.2] (P x.1) - C k' - X x ∈
      idealOfVars (G × ℕ) R ^ 2 := fun ⟨a, r⟩ => by
    obtain ⟨k', hk'⟩ := classicalDeriv_iterate_sub_mem (h a) r
    refine ⟨invFact R r * k', ?_⟩
    have h2 := Ideal.mul_mem_left _ (C (invFact R r)) hk'
    rwa [← smul_eq_C_mul, smul_sub, smul_sub, smul_smul, invFact_mul_fact, one_smul, smul_eq_C_mul (C k'),
      ← C_mul] at h2
  choose k' hk' using h1
  exact injective_aeval_of_sub_mem hk'

/-- **A criterion for algebraic independence at a point.** Let `Pᵢ` be polynomials in the variables `a⁽ʳ⁾`. Substitute
`a⁽⁰⁾ = c_a + ∑ᵢ N_{ai} zᵢ⁽⁰⁾` and `a⁽ʳ⁾ = ∑ᵢ N_{ai} zᵢ⁽ʳ⁾` for `r > 0`, with numbers `c_a` and `N_{ai}`. If `Pᵢ`
becomes the sum of a constant, of the variable `zᵢ⁽⁰⁾` and of terms of degree at least two, for every `i`, then the
polynomials `∂ʳPᵢ/r!`, for all `i` and `r ≥ 0`, are algebraically independent. -/
theorem algebraicIndependent_derivatives_of_point {R G ι : Type*} [CommRing R] [Algebra ℚ R]
    {P : ι → MvPolynomial (G × ℕ) R} (c : G → R) (N : G → ι →₀ R) {k : ι → R}
    (h : ∀ i, aeval (fun x : G × ℕ => C (if x.2 = 0 then c x.1 else 0) +
      Finsupp.linearCombination R (fun j => (X (j, x.2) : MvPolynomial (ι × ℕ) R)) (N x.1)) (P i) - C (k i) - X (i, 0) ∈
        idealOfVars (ι × ℕ) R ^ 2) :
    AlgebraicIndependent R fun x : ι × ℕ => invFact R x.2 • (classicalDeriv R G)^[x.2] (P x.1) := by
  set F : MvPolynomial (G × ℕ) R →ₐ[R] MvPolynomial (ι × ℕ) R := aeval fun x : G × ℕ =>
    C (if x.2 = 0 then c x.1 else 0) +
      Finsupp.linearCombination R (fun j => (X (j, x.2) : MvPolynomial (ι × ℕ) R)) (N x.1)
  -- the substitution commutes with the derivation
  have hF : ∀ p, F (classicalDeriv R G p) = classicalDeriv R ι (F p) := fun p => by
    induction p using MvPolynomial.induction_on with
    | C a => rw [derivation_C, map_zero, aeval_C, algebraMap_eq, derivation_C]
    | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
    | mul_X p x hp =>
      obtain ⟨a, r⟩ := x
      have h1 : F (classicalDeriv R G (X (a, r))) = classicalDeriv R ι (F (X (a, r))) := by
        rw [classicalDeriv_X, map_smul, aeval_X, aeval_X, map_add, derivation_C, zero_add]
        dsimp only
        rw [ite_eq_right (Nat.succ_ne_zero r), C_0, zero_add, Finsupp.linearCombination_apply,
          Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum, map_sum, Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [Derivation.map_smul, classicalDeriv_X, smul_comm]
      rw [Derivation.leibniz, map_add, map_mul, Derivation.leibniz, ← h1, ← hp]
      simp only [smul_eq_mul, map_mul]
  refine AlgebraicIndependent.of_comp F ?_
  convert algebraicIndependent_derivatives h using 1
  funext x
  rw [Function.comp_apply, map_smul]
  exact congrArg _ (Function.Semiconj.iterate_right (f := F) hF x.2 (P x.1))

end VertexAlgebraTools
