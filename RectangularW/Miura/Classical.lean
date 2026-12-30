module

public import VertexAlgebraTools.Algebra.ConstantMatrices
public import VertexAlgebraTools.Algebra.PolynomialDerivatives

import Mathlib.LinearAlgebra.Matrix.SemiringInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The classical limit of the matrix Miura operator

Let `x₀, x₁, x₂, …` be square matrices whose entries are commuting variables, together with all their derivatives. The
elementary symmetric functions of the first `L` matrices are the matrices

`eₛ = ∑ x_{i₁} x_{i₂} ⋯ x_{iₛ}`,   `L > i₁ > i₂ > ⋯ > iₛ ≥ 0`.

They are the leading terms of the coefficients `Uₛ` of the matrix Miura operator with `L` factors.

* `classicalMiura R L s a b`: the matrix entry `(a, b)` of `eₛ`, defined by the recursion in `L`.
* `algebraicIndependent_classicalLetter`: the matrix entries of the derivatives `∂ʳeₛ`, `1 ≤ s ≤ L`, `r ≥ 0`, are
  algebraically independent over every commutative `ℚ`-algebra. So the monomials in them are linearly independent
  (`linearIndependent_classicalLetter`).

*Proof.* Substitute `xᵢ = cᵢ + yᵢ` with the constants `cᵢ = i + 1`. The part of `eₛ₊₁` that is linear in the variables
`y` is `∑ᵢ mₛᵢ yᵢ`, where `mₛᵢ` is the coefficient of `zˢ` in the polynomial `∏_{j ≠ i} (1 + cⱼz)`, `j < L`. The
polynomial with the index `i` vanishes at the points `z = -1/cₖ`, `k ≠ i`, and not at `z = -1/cᵢ`. So the matrix
`(mₛᵢ)`, `s, i < L`, is invertible, and after a linear change of the variables the linear part of `∂ʳeₛ₊₁/r!` is a
variable. It remains to apply `algebraicIndependent_derivatives_of_point` of
`VertexAlgebraTools.Algebra.PolynomialDerivatives`.
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools MvPolynomial

/-! ### An invertible matrix of rational numbers -/

section Scalars

/-- The product of the polynomials `1 + (j + 1)z` for `j < L`. -/
private def fullProd (L : ℕ) : Polynomial ℚ :=
  ∏ j ∈ Finset.range L, (1 + Polynomial.C (j + 1 : ℚ) * Polynomial.X)

/-- The product of the polynomials `1 + (j + 1)z` for `j < L`, `j ≠ i`. -/
private def omitProd (L i : ℕ) : Polynomial ℚ :=
  ∏ j ∈ (Finset.range L).erase i, (1 + Polynomial.C (j + 1 : ℚ) * Polynomial.X)

/-- The coefficients of the product of a polynomial and `1 + cz`. -/
private theorem coeff_mul_linear (p : Polynomial ℚ) (c : ℚ) (s : ℕ) :
    (p * (1 + Polynomial.C c * Polynomial.X)).coeff (s + 1) = p.coeff (s + 1) + c * p.coeff s := by
  rw [mul_add, mul_one, Polynomial.coeff_add, ← mul_assoc, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, mul_comm c]

/-- The coefficients of the polynomials `omitProd L i`, `i < L`, form an invertible matrix, because the values of these
polynomials at the points `-1/(k + 1)`, `k < L`, form a diagonal matrix without zeros on the diagonal. -/
private theorem exists_inverse (L : ℕ) : ∃ B : ℕ → ℕ → ℚ, ∀ s < L, ∀ t < L,
    ∑ i ∈ Finset.range L, (omitProd L i).coeff s * B i t = if s = t then 1 else 0 := by
  have hc : ∀ k : ℕ, (k + 1 : ℚ) ≠ 0 := fun k => by positivity
  -- the points of evaluation
  let z : ℕ → ℚ := fun k => -(k + 1 : ℚ)⁻¹
  have hev : ∀ i k, (omitProd L i).eval (z k) = ∏ j ∈ (Finset.range L).erase i, (1 + (j + 1 : ℚ) * z k) :=
    fun i k => by simp [omitProd, Polynomial.eval_prod]
  have h0 : ∀ i < L, ∀ k < L, i ≠ k → (omitProd L i).eval (z k) = 0 := fun i _ k hk h => by
    rw [hev]
    refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm h, Finset.mem_range.mpr hk⟩) ?_
    change 1 + (k + 1 : ℚ) * -(k + 1 : ℚ)⁻¹ = 0
    rw [mul_neg, mul_inv_cancel₀ (hc k), add_neg_cancel]
  have h1 : ∀ k < L, (omitProd L k).eval (z k) ≠ 0 := fun k _ => by
    rw [hev]
    refine Finset.prod_ne_zero_iff.mpr fun j hj h => Finset.ne_of_mem_erase hj ?_
    have h2 := hc k
    change 1 + (j + 1 : ℚ) * -(k + 1 : ℚ)⁻¹ = 0 at h
    field_simp at h
    have h3 : (j : ℚ) = k := by linear_combination -h
    exact_mod_cast h3
  have hdeg : ∀ i < L, (omitProd L i).natDegree < L := fun i hi => by
    refine lt_of_le_of_lt ((Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_card_nsmul _ _ 1 fun j _ => ?_)) ?_
    · exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
        ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
    · rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hi), Finset.card_range, smul_eq_mul, mul_one]
      omega
  let M : Matrix (Fin L) (Fin L) ℚ := fun s i => (omitProd L i).coeff s
  let N : Matrix (Fin L) (Fin L) ℚ := fun k s => ((omitProd L k).eval (z k))⁻¹ * z k ^ (s : ℕ)
  have hNM : N * M = 1 := by
    ext k i
    have e : ∑ s : Fin L, N k s * M s i = ((omitProd L k).eval (z k))⁻¹ * (omitProd L i).eval (z k) := by
      rw [Polynomial.eval_eq_sum_range' (hdeg i i.2), Finset.mul_sum, ← Fin.sum_univ_eq_sum_range fun s =>
        ((omitProd L k).eval (z k))⁻¹ * ((omitProd L i).coeff s * z k ^ s)]
      exact Finset.sum_congr rfl fun s _ => by change _ * _ * _ = _; ring
    rw [Matrix.mul_apply, e]
    by_cases h : k = i
    · subst h; rw [inv_mul_cancel₀ (h1 k k.2), Matrix.one_apply_eq]
    · rw [h0 i i.2 k k.2 fun h' => h (Fin.ext h'.symm), mul_zero, Matrix.one_apply_ne h]
  have hMN : M * N = 1 := mul_eq_one_comm.mp hNM
  refine ⟨fun i t => ((omitProd L i).eval (z i))⁻¹ * z i ^ t, fun s hs t ht => ?_⟩
  have h2 := congrFun (congrFun hMN ⟨s, hs⟩) ⟨t, ht⟩
  rw [Matrix.mul_apply, Matrix.one_apply] at h2
  rw [← Fin.sum_univ_eq_sum_range fun i => (omitProd L i).coeff s * (((omitProd L i).eval (z i))⁻¹ * z i ^ t)]
  simpa using h2

end Scalars

/-! ### The elementary symmetric functions of matrices -/

section Classical


variable {R I : Type*} [CommRing R] [DecidableEq I] [Fintype I]

variable (R) in
/-- The matrix entry `(a, b)` of the elementary symmetric function `eₛ = ∑ x_{i₁} x_{i₂} ⋯ x_{iₛ}`,
`L > i₁ > ⋯ > iₛ ≥ 0`, of the matrices `x₀, …, x_{L-1}`. The variable with the index `((i, a, b), r)` is the `r`-th
derivative of the matrix entry `(a, b)` of `xᵢ`, divided by `r!`. -/
def classicalMiura : ℕ → ℕ → I → I → MvPolynomial ((ℕ × I × I) × ℕ) R
  | _, 0, a, b => C (dl R a b)
  | 0, _ + 1, _, _ => 0
  | L + 1, s + 1, a, b => classicalMiura L (s + 1) a b + ∑ e, X ((L, a, e), 0) * classicalMiura L s e b

/-- The function `e₀` is the identity matrix. -/
@[simp] theorem classicalMiura_zero (L : ℕ) (a b : I) : classicalMiura R L 0 a b = C (dl R a b) := by
  cases L <;> rfl

/-- There are no elementary symmetric functions of positive degree of an empty list of matrices. -/
@[simp] theorem classicalMiura_zero_succ (s : ℕ) (a b : I) : classicalMiura R 0 (s + 1) a b = 0 := rfl

/-- One more matrix in the elementary symmetric functions. -/
theorem classicalMiura_succ (L s : ℕ) (a b : I) : classicalMiura R (L + 1) (s + 1) a b =
    classicalMiura R L (s + 1) a b + ∑ e, X ((L, a, e), 0) * classicalMiura R L s e b := rfl

variable [Algebra ℚ R]

/-- The linear part of the elementary symmetric functions at the point `xᵢ = i + 1`. Let a homomorphism map the matrix
`xᵢ` to `i + 1 + yᵢ`, where all products of two entries of the matrices `y` vanish. Then the image of `eₛ` is the
elementary symmetric function `eₛ` of the numbers `1, …, L` plus the sum over `i` of `yᵢ` times the elementary symmetric
function `eₛ₋₁` of these numbers without `i + 1`. -/
private theorem map_classicalMiura {A : Type*} [CommRing A] [Algebra R A]
    {F : MvPolynomial ((ℕ × I × I) × ℕ) R →ₐ[R] A} {y : ℕ → I → I → A} (hy : ∀ i a b j c d, y i a b * y j c d = 0)
    (hF : ∀ i a b, F (X ((i, a, b), 0)) = algebraMap R A (algebraMap ℚ R (i + 1) * dl R a b) + y i a b) (L s : ℕ)
    (a b : I) : F (classicalMiura R L s a b) = algebraMap R A (algebraMap ℚ R ((fullProd L).coeff s) * dl R a b) +
      ∑ i ∈ Finset.range L, algebraMap ℚ R ((Polynomial.X * omitProd L i).coeff s) • y i a b := by
  have h0 : ∀ L, (fullProd L).coeff 0 = 1 := fun L => by
    rw [Polynomial.coeff_zero_eq_eval_zero, fullProd, Polynomial.eval_prod]; simp
  induction L generalizing s a b with
  | zero =>
    cases s with
    | zero => rw [classicalMiura_zero, h0]; simp [← algebraMap_eq]
    | succ s => simp [fullProd, Polynomial.coeff_one]
  | succ L ih =>
    cases s with
    | zero => rw [classicalMiura_zero, h0]; simp [← algebraMap_eq]
    | succ s =>
      have h1 : ∀ e, y L a e *
          ∑ i ∈ Finset.range L, algebraMap ℚ R ((Polynomial.X * omitProd L i).coeff s) • y i e b = 0 := fun e => by
        rw [Finset.mul_sum]
        exact Finset.sum_eq_zero fun i _ => by rw [mul_smul_comm, hy, smul_zero]
      have h2 : ∀ e, F (X ((L, a, e), 0)) * F (classicalMiura R L s e b) =
          dl R a e • (algebraMap ℚ R (L + 1) • F (classicalMiura R L s e b)) +
            dl R e b • (algebraMap ℚ R ((fullProd L).coeff s) • y L a e) := fun e => by
        rw [hF, add_mul]
        congr 1
        · rw [← Algebra.smul_def, smul_smul, mul_comm (dl R a e)]
        · rw [ih, mul_add, h1, add_zero, mul_comm, ← Algebra.smul_def, smul_smul, mul_comm (dl R e b)]
      -- the recursions of the coefficients
      have h3 : (fullProd (L + 1)).coeff (s + 1) = (fullProd L).coeff (s + 1) + (L + 1) * (fullProd L).coeff s := by
        rw [← coeff_mul_linear, fullProd, Finset.prod_range_succ, fullProd]
      have h4 : ∀ i ∈ Finset.range L, (Polynomial.X * omitProd (L + 1) i).coeff (s + 1) =
          (Polynomial.X * omitProd L i).coeff (s + 1) + (L + 1 : ℚ) * (Polynomial.X * omitProd L i).coeff s :=
        fun i hi => by
          have hi' := Finset.mem_range.mp hi
          rw [← coeff_mul_linear, mul_assoc, omitProd, omitProd, Finset.range_add_one,
            Finset.erase_insert_of_ne (by omega), Finset.prod_insert (by simp), mul_comm (1 + _)]
      have h5 : (Polynomial.X * omitProd (L + 1) L).coeff (s + 1) = (fullProd L).coeff s := by
        rw [Polynomial.coeff_X_mul, omitProd, Finset.range_add_one, Finset.erase_insert (by simp), fullProd]
      have h6 : ∑ i ∈ Finset.range (L + 1),
          algebraMap ℚ R ((Polynomial.X * omitProd (L + 1) i).coeff (s + 1)) • y i a b =
          ∑ i ∈ Finset.range L, algebraMap ℚ R ((Polynomial.X * omitProd L i).coeff (s + 1)) • y i a b +
            algebraMap ℚ R (L + 1) •
              ∑ i ∈ Finset.range L, algebraMap ℚ R ((Polynomial.X * omitProd L i).coeff s) • y i a b +
            algebraMap ℚ R ((fullProd L).coeff s) • y L a b := by
        rw [Finset.sum_range_succ, h5, Finset.smul_sum, ← Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_congr rfl fun i hi => by rw [h4 i hi, map_add, map_mul, add_smul, mul_smul]
      rw [classicalMiura_succ, map_add, map_sum]
      simp only [map_mul, h2, Finset.sum_add_distrib, sum_dl_smul, sum_dl_smul']
      rw [ih, ih, h3, h6]
      simp only [map_add, map_mul, Algebra.smul_def]
      ring

variable (R) in
/-- The classical limit of the letter `((s, a, b), r)`: the `r`-th derivative of the matrix entry `(a, b)` of `eₛ₊₁`,
divided by `r!`. -/
def classicalLetter (L : ℕ) (x : (ℕ × I × I) × ℕ) : MvPolynomial ((ℕ × I × I) × ℕ) R :=
  invFact R x.2 • (classicalDeriv R (ℕ × I × I))^[x.2] (classicalMiura R L (x.1.1 + 1) x.1.2.1 x.1.2.2)

/-- **Algebraic independence of the elementary symmetric functions of matrices.** The matrix entries of the derivatives
`∂ʳeₛ/r!`, `1 ≤ s ≤ L`, `r ≥ 0`, are algebraically independent over every commutative `ℚ`-algebra. -/
theorem algebraicIndependent_classicalLetter (L : ℕ) :
    AlgebraicIndependent R fun x : {x : ℕ × I × I // x.1 < L} × ℕ => classicalLetter R L (x.1.1, x.2) := by
  obtain ⟨B, hB⟩ := exists_inverse L
  -- the substitution `xᵢ = i + 1 + yᵢ`, where `yᵢ` is a linear form
  let N : ℕ × I × I → {x : ℕ × I × I // x.1 < L} →₀ R := fun x =>
    ∑ t : Fin L, Finsupp.single ⟨(t, x.2), t.2⟩ (algebraMap ℚ R (B x.1 t))
  refine algebraicIndependent_derivatives_of_point (P := fun x : {x : ℕ × I × I // x.1 < L} =>
    classicalMiura R L (x.1.1 + 1) x.1.2.1 x.1.2.2) (fun x => algebraMap ℚ R (x.1 + 1) * dl R x.2.1 x.2.2) N
    (k := fun x => algebraMap ℚ R ((fullProd L).coeff (x.1.1 + 1)) * dl R x.1.2.1 x.1.2.2) fun ⟨⟨s, a, b⟩, hs⟩ => ?_
  set F : MvPolynomial ((ℕ × I × I) × ℕ) R →ₐ[R] MvPolynomial ({x : ℕ × I × I // x.1 < L} × ℕ) R := aeval _ with hF
  let y : ℕ → I → I → MvPolynomial ({x : ℕ × I × I // x.1 < L} × ℕ) R := fun i a b =>
    ∑ t : Fin L, algebraMap ℚ R (B i t) • X (⟨(t, a, b), t.2⟩, 0)
  have hy : ∀ i a b, y i a b ∈ idealOfVars ({x : ℕ × I × I // x.1 < L} × ℕ) R := fun i a b => sum_mem fun t _ => by
    rw [smul_eq_C_mul]; exact Ideal.mul_mem_left _ _ (X_mem_idealOfVars _)
  -- the linear part of the elementary symmetric functions
  have h2 := map_classicalMiura
    (F := (Ideal.Quotient.mkₐ R (idealOfVars ({x : ℕ × I × I // x.1 < L} × ℕ) R ^ 2)).comp F)
    (y := fun i a b => Ideal.Quotient.mkₐ R _ (y i a b))
    (fun i a b j c d => by
      rw [← map_mul]
      refine Ideal.Quotient.eq_zero_iff_mem.mpr ?_
      rw [pow_two]
      exact Ideal.mul_mem_mul (hy _ _ _) (hy _ _ _))
    (fun i a b => by
      rw [AlgHom.comp_apply, hF, aeval_X, map_add]
      congr 1
      refine congrArg _ ?_
      simp only [N, y, map_sum, Finsupp.linearCombination_single]) L (s + 1) a b
  have h3 : ∑ i ∈ Finset.range L, algebraMap ℚ R ((Polynomial.X * omitProd L i).coeff (s + 1)) • y i a b =
      X (⟨(s, a, b), hs⟩, 0) := by
    simp only [y, Finset.smul_sum, smul_smul, Polynomial.coeff_X_mul, ← map_mul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, ← map_sum]
    rw [Finset.sum_congr rfl fun t _ => by rw [hB s hs t t.2], Finset.sum_eq_single ⟨s, hs⟩]
    · simp
    · exact fun t _ ht => by rw [ite_eq_right fun h => ht (Fin.ext h.symm), map_zero, zero_smul]
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [sub_sub, ← Ideal.Quotient.eq, map_add, ← h3, map_sum]
  exact h2

/-- **The monomials in the derivatives of the elementary symmetric functions are linearly independent.** A monomial is
given by the finite multiset of its letters `((s, a, b), r)`, `s < L`. -/
theorem linearIndependent_classicalLetter (L : ℕ) :
    LinearIndependent R fun m : {m : Multiset ((ℕ × I × I) × ℕ) // ∀ p ∈ m, p.1.1 < L} =>
      (m.1.map (classicalLetter R L)).prod := by
  let g : ∀ p : (ℕ × I × I) × ℕ, p.1.1 < L → {x : ℕ × I × I // x.1 < L} × ℕ := fun p h => (⟨p.1, h⟩, p.2)
  have hg : ∀ (m : Multiset ((ℕ × I × I) × ℕ)) (h : ∀ p ∈ m, p.1.1 < L),
      (m.pmap g h).map (fun x => (x.1.1, x.2)) = m := fun m h => by
    rw [Multiset.map_pmap, Multiset.pmap_eq_map _ (fun x => x), Multiset.map_id']
  convert (linearIndependent_multiset_prod (algebraicIndependent_classicalLetter (R := R) (I := I) L)).comp
    (fun m : {m : Multiset ((ℕ × I × I) × ℕ) // ∀ p ∈ m, p.1.1 < L} => m.1.pmap g m.2) fun m m' h =>
      Subtype.ext ((hg m.1 m.2).symm.trans ((congrArg _ h).trans (hg m'.1 m'.2))) using 1
  funext m
  conv_lhs => rw [← hg m.1 m.2, Multiset.map_map]
  rfl

end Classical

end RectangularW
