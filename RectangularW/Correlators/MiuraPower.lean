module

public import RectangularW.Correlators.Cycles
public import VertexAlgebraTools.Algebra.UnipotentPowers
public import VertexAlgebraTools.DifferentialOperators.FirstOrderFactors

import Mathlib.Tactic.Ring

/-!
# Powers of the correlator of `n` matrix Miura operators

Let `J` be the matrix of currents of one copy of the affine vertex algebra of `𝔤𝔩(I)`, and let `ε₃ = ε₁α`. Take `n`
operators `ε₁J(xᵢ) - ε₃∂ᵢ` that act on the different factors of the tensor product `(ℂ^I)^{⊗n}`. By Wick's theorem, see
`RectangularW.Correlators.Currents`, their vacuum expectation value is a matrix `𝒟` of differential operators in
`x₀, …, x_{n-1}`, with rows `a` and columns `b` in `Iⁿ`:

`𝒟 = ∑_σ ∏_{cycles c of σ} w(c)`, where `σ` runs over the permutations of the points, with

* `w(i) = -ε₃ ∂ᵢ` for a fixed point `i`,
* `w(i j) = (ε₁ε₃ P_{ij} + ε₁²)/(xᵢ - xⱼ)²` for the transposition of `i` and `j`,
* `w(c) = -ε₁^(ℓ-1) ε₃ P_c ∏_{i ∈ c} 1/(x_{c(i)} - xᵢ)` for a cycle `c` of length `ℓ ≥ 3`.

Here `P_c` permutes the factors of the tensor product; its matrix elements are `∏_{i ∈ c} δ(aᵢ, b_{c(i)})`. The part of
the matrix element for `σ` without the derivatives is `permMatrix ε₁ ε₃ q a b σ`, with `q(i, j) = 1/(xⱼ - xᵢ)`.

This file defines the power `𝒟^λ` for every element `λ` of a commutative `ℚ`-algebra. A family of functions `G_s(a)`,
`s ∈ ℕⁿ`, stands for the formal sum `∑ₛ G_s(a) ∏ᵢ (-ε₃∂ᵢ)^{λ-sᵢ}`. Composition with `𝒟` on the left maps such sums to
sums of the same kind with `λ + 1` instead of `λ`. On the families this is the operator `miuraOp`. It is unipotent:
`miuraOp - 1` raises the total index `∑ᵢ sᵢ` (`raises_miuraOp`). The reason is that the identity permutation gives the
leading term `∏ᵢ (-ε₃∂ᵢ)` of `𝒟`, which does not change the coefficients with the lowest total index, and that all
other terms of `𝒟` have fewer than `n` derivatives. So the binomial series `∑ₖ C(λ, k) (miuraOp - 1)ᵏ`, applied to the
family of the operator `1`, is a finite sum for every coefficient (`unipotentPow` in
`VertexAlgebraTools.Algebra.UnipotentPowers`). These coefficients of `𝒟^λ` are
`miuraPow`. They are polynomials in `λ`.

* `miuraPow_natCast`: for a natural number `λ = N` the power is the `N`-fold composition.
* `map_miuraPow`: the powers are compatible with homomorphisms of the rings of functions and of the constants.

Everything is defined over an arbitrary commutative ring with additive maps `∂ᵢ` and elements `q(i, j)`, which stand
for the partial derivatives and for `1/(xⱼ - xᵢ)`. No division by `ε₃` is needed. If `I` has only one element, the
contributions of the cycles of length at least three cancel in the sum over the permutations
(`cycleSum_expand_of_subsingleton`), and the remaining terms are those of the operator of one free boson in
`W1Infinity.Correlators.Family` (`miuraOp_eq_wickOp` in `RectangularW.Correlators.RankOneFormula`).
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools Equiv

/-! ### Matrix elements of permutations -/

section Matrix

variable {A : Type*} [CommRing A] {n : ℕ} {I : Type*} [DecidableEq I]

/-- **The matrix element `(a, b)` of the term of a permutation `σ`**, without the derivatives: the product of the
weights of the cycles of length at least two, with the parameters `κ = ε₁ε₃`, `η = ε₁`, `τ = ε₁²`, and of `δ(aᵢ, bᵢ)`
for the fixed points `i`. -/
def permMatrix (ε₁ ε₃ : A) (q : Fin n → Fin n → A) (a b : Fin n → I) (σ : Perm (Fin n)) : A :=
  permWeight (ε₁ * ε₃) ε₁ (ε₁ ^ 2) q a b σ * ∏ i, if σ i = i then dl A (a i) (b i) else 1

/-- The weight of a cycle of length `ℓ ≥ 3` in `permMatrix` is `-ε₁^(ℓ-1) ε₃ ∏_{i ∈ c} δ(aᵢ, b_{c(i)}) q(i, c(i))`. -/
theorem cycleWeight_of_three_le (ε₁ ε₃ : A) (q : Fin n → Fin n → A) (a b : Fin n → I) {c : Perm (Fin n)}
    (hc : 3 ≤ c.support.card) : cycleWeight (ε₁ * ε₃) ε₁ (ε₁ ^ 2) q a b c =
      -(ε₁ ^ (c.support.card - 1) * ε₃ * ∏ i ∈ c.support, dl A (a i) (b (c i)) * q i (c i)) := by
  rw [cycleWeight, ite_eq_right (by omega), sub_zero, show c.support.card - 1 = c.support.card - 2 + 1 by omega,
    pow_succ]
  ring

/-- A product of Kronecker symbols. -/
theorem prod_dl (a b : Fin n → I) : ∏ i, dl A (a i) (b i) = if a = b then 1 else 0 := by
  split_ifs with h
  · subst h; exact Finset.prod_eq_one fun i _ => dl_self _
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (dl_ne hi)

/-- The term of the identity permutation is the identity matrix. -/
theorem permMatrix_one (ε₁ ε₃ : A) (q : Fin n → Fin n → A) (a b : Fin n → I) :
    permMatrix ε₁ ε₃ q a b 1 = if a = b then 1 else 0 := by
  rw [permMatrix, permWeight_one, one_mul, ← prod_dl]
  exact Finset.prod_congr rfl fun i _ => ite_eq_left rfl

/-- The matrix elements of permutations are compatible with ring homomorphisms. -/
theorem map_permMatrix {A' : Type*} [CommRing A'] (h : A →+* A') (ε₁ ε₃ : A) (q : Fin n → Fin n → A)
    (a b : Fin n → I) (σ : Perm (Fin n)) : h (permMatrix ε₁ ε₃ q a b σ) =
      permMatrix (h ε₁) (h ε₃) (fun i j => h (q i j)) a b σ := by
  simp only [permMatrix, map_mul, map_permWeight, map_pow, map_prod, apply_ite h, map_dl, map_one]

end Matrix

/-! ### The operator on families -/

/-- The points that are moved by a permutation are the points of its support. -/
theorem moved_eq_iff {n : ℕ} (σ : Perm (Fin n)) (χ : Fin n → Bool) :
    movedPoints σ = χ ↔ σ.support = Finset.univ.filter fun i => χ i = true := by
  rw [funext_iff, Finset.ext_iff]
  refine forall_congr' fun i => ?_
  rw [movedPoints, Perm.mem_support, Finset.mem_filter, and_iff_right (Finset.mem_univ i), Bool.eq_iff_iff,
    decide_eq_true_iff]

section Operator

variable {A : Type*} [CommRing A] {n : ℕ} {I : Type*} [DecidableEq I] [Fintype I]

/-- **Composition with the operator `𝒟`**, on families `G_s(a)` that stand for `∑ₛ G_s(a) ∏ᵢ (-ε₃∂ᵢ)^{λ-sᵢ}`. The term
of the permutation `σ` multiplies the vector `(G_s(e))_e` by the matrix `permMatrix σ` after composition with `-ε₃∂ᵢ`
at the fixed points `i` of `σ`. The result stands for a sum with the exponents `λ + 1 - sᵢ`. -/
def miuraOp (der : Fin n → A →+ A) (q : Fin n → Fin n → A) (ε₁ ε₃ : A) :
    AddMonoid.End ((Fin n → ℕ) → (Fin n → I) → A) where
  toFun G s a := ∑ σ, ∑ e, permMatrix ε₁ ε₃ q a e σ *
    firstOrderSteps der ε₃ (movedPoints σ) (List.finRange n) (fun s => G s e) s
  map_zero' := by
    funext s a
    have h : ∀ (σ : Perm (Fin n)) (e : Fin n → I), firstOrderSteps der ε₃ (movedPoints σ) (List.finRange n)
        (fun s => (0 : (Fin n → ℕ) → (Fin n → I) → A) s e) s = 0 := fun σ _ =>
      congrFun (map_zero (firstOrderSteps der ε₃ (movedPoints σ) (List.finRange n))) s
    simp only [h, mul_zero, Finset.sum_const_zero]
    rfl
  map_add' G H := by
    funext s a
    have h : ∀ (σ : Perm (Fin n)) (e : Fin n → I),
        firstOrderSteps der ε₃ (movedPoints σ) (List.finRange n) (fun s => (G + H) s e) s =
          firstOrderSteps der ε₃ (movedPoints σ) (List.finRange n) (fun s => G s e) s +
            firstOrderSteps der ε₃ (movedPoints σ) (List.finRange n) (fun s => H s e) s := fun σ e =>
      congrFun (map_add (firstOrderSteps der ε₃ (movedPoints σ) (List.finRange n)) (fun s => G s e) fun s => H s e) s
    simp only [h, mul_add, Finset.sum_add_distrib]
    rfl

/-- The coefficients of the composition with `𝒟`. -/
theorem miuraOp_apply (der : Fin n → A →+ A) (q : Fin n → Fin n → A) (ε₁ ε₃ : A)
    (G : (Fin n → ℕ) → (Fin n → I) → A) (s : Fin n → ℕ) (a : Fin n → I) : miuraOp der q ε₁ ε₃ G s a =
      ∑ σ, ∑ e, permMatrix ε₁ ε₃ q a e σ * firstOrderSteps der ε₃ (movedPoints σ) (List.finRange n) (fun s => G s e)
        s := rfl

/-- **The operator is unipotent**: only the identity permutation contributes to the coefficients with the lowest total
index. -/
theorem raises_miuraOp (der : Fin n → A →+ A) (q : Fin n → Fin n → A) (ε₁ ε₃ : A) :
    RaisesTotalIndex (miuraOp (I := I) der q ε₁ ε₃ - 1) := fun m G hG s hs => by
  funext a
  have hG' : ∀ e, VanishBelow m fun s => G s e := fun e s hs => congrFun (hG s hs) e
  change miuraOp der q ε₁ ε₃ G s a - G s a = 0
  rw [miuraOp_apply, Finset.sum_eq_single 1, Finset.sum_eq_single a, sub_eq_zero]
  · have h : movedPoints (1 : Perm (Fin n)) = fun _ => false := funext fun i => decide_eq_false fun h => h rfl
    rw [h, (hG' a).firstOrderSteps_false der ε₃ hs, permMatrix_one, ite_eq_left rfl, one_mul]
  · exact fun e _ he => by rw [permMatrix_one, ite_eq_right (Ne.symm he), zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h
  · intro σ _ hσ
    obtain ⟨i, hi⟩ : ∃ i, σ i ≠ i := by
      by_contra! h
      exact hσ (Equiv.ext h)
    exact Finset.sum_eq_zero fun e _ => by
      rw [(hG' e).firstOrderSteps_of_true der ε₃ (decide_eq_true hi) _ (List.mem_finRange i) s hs, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The column `b` of the identity matrix, as a family: `𝒟⁰ = 1`. -/
def unitMatrix (b : Fin n → I) (s : Fin n → ℕ) (a : Fin n → I) : A := if s = 0 then ∏ i, dl A (a i) (b i) else 0

/-- **The coefficients of the power `𝒟^λ`**: `miuraPow f der q ε₁ ε₃ λ s a b` is the coefficient of
`∏ᵢ (-ε₃∂ᵢ)^{λ-sᵢ}` in the matrix element `(a, b)`. The homomorphism `f` maps the ring that contains `λ` to the ring of
functions. -/
def miuraPow {R : Type*} [CommRing R] [Algebra ℚ R] (f : R →+* A) (der : Fin n → A →+ A) (q : Fin n → Fin n → A)
    (ε₁ ε₃ : A) (lam : R) (s : Fin n → ℕ) (a b : Fin n → I) : A :=
  unipotentPow ((Pi.constRingHom (Fin n → I) A).comp f) (miuraOp der q ε₁ ε₃) lam (unitMatrix b) s a

/-- For a natural number `N` the power is the `N`-fold composition. -/
theorem miuraPow_natCast {R : Type*} [CommRing R] [Algebra ℚ R] (f : R →+* A) (der : Fin n → A →+ A)
    (q : Fin n → Fin n → A) (ε₁ ε₃ : A) (N : ℕ) (s : Fin n → ℕ) (a b : Fin n → I) :
    miuraPow f der q ε₁ ε₃ (N : R) s a b = (miuraOp der q ε₁ ε₃ ^ N) (unitMatrix b) s a := by
  rw [miuraPow, unipotentPow_natCast _ (raises_miuraOp der q ε₁ ε₃)]

section Map

variable {A' : Type*} [CommRing A'] (h : A →+* A') {der : Fin n → A →+ A} {der' : Fin n → A' →+ A'}
  (hder : ∀ i x, h (der i x) = der' i (h x))
include hder

/-- The operator is compatible with ring homomorphisms that commute with the derivatives. -/
theorem map_miuraOp (q : Fin n → Fin n → A) (ε₁ ε₃ : A) (G : (Fin n → ℕ) → (Fin n → I) → A) (s : Fin n → ℕ)
    (a : Fin n → I) : h (miuraOp der q ε₁ ε₃ G s a) =
      miuraOp der' (fun i j => h (q i j)) (h ε₁) (h ε₃) (fun s e => h (G s e)) s a := by
  simp only [miuraOp_apply, map_sum, map_mul, map_permMatrix, map_firstOrderSteps h hder]

/-- **The powers are compatible with ring homomorphisms** that commute with the derivatives. -/
theorem map_miuraPow {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] (g : R →+* S) (f : R →+* A)
    (f' : S →+* A') (hf : ∀ r, h (f r) = f' (g r)) (q : Fin n → Fin n → A) (ε₁ ε₃ : A) (lam : R) (s : Fin n → ℕ)
    (a b : Fin n → I) : h (miuraPow f der q ε₁ ε₃ lam s a b) =
      miuraPow f' der' (fun i j => h (q i j)) (h ε₁) (h ε₃) (g lam) s a b := by
  have h1 := map_unipotentPow (h.compLeft (Fin n → I)) g (f := (Pi.constRingHom (Fin n → I) A).comp f)
    (f' := (Pi.constRingHom (Fin n → I) A').comp f') (fun r => funext fun _ => hf r) (D := miuraOp der q ε₁ ε₃)
    (D' := miuraOp der' (fun i j => h (q i j)) (h ε₁) (h ε₃))
    (fun G s => funext fun a => map_miuraOp h hder q ε₁ ε₃ G s a) lam (unitMatrix b) s
  have h2 : (fun s => h.compLeft (Fin n → I) (unitMatrix b s)) = unitMatrix b := by
    funext s a
    change h (if s = 0 then _ else _) = if s = 0 then _ else _
    split_ifs
    · rw [map_prod]; exact Finset.prod_congr rfl fun i _ => map_dl h _ _
    · exact map_zero h
  rw [h2] at h1
  exact congrFun h1 a

end Map

end Operator

end RectangularW
