module

public import VertexAlgebraTools.DifferentialOperators.MatrixComposition
public import Mathlib.Algebra.Group.ForwardDiff

import VertexAlgebraTools.DifferentialOperators.CalogeroHamiltonians
import VertexAlgebraTools.Series.FaithfulExpansion

/-!
# Powers of matrices of pseudo-differential operators

Let `R` be a commutative `ℚ`-algebra. For `c ∈ R` let

`𝓕_c = A_c ∏ᵢ ∂ᵢ^{λᵢ(c)}`,   `A_c = 1 + ∑_{s≠0} A_c(s) ∏ᵢ ∂ᵢ^(-sᵢ)`,   `s ∈ ℕⁿ`,

be normalized matrices of pseudo-differential operators in the variables `z₀, …, z_{n-1}`: the matrix elements of
`A_c(s)` are homogeneous polynomials of degree `|s| = s₀ + ⋯ + s_{n-1}` in the inverse differences `1/(zᵢ - zⱼ)`.
Suppose that `𝓕_0 = 1`, that the composition of `𝓕_c` and `𝓕_{c'}` is `𝓕_{c+c'}`, and that the coefficients of the
expansions of the functions `A_{xc}(s)` are polynomials in `x` (`IsPowerFamily`). Then `𝓕_{xc}` is the power of `𝓕_c`
with the exponent `x`, for every `x ∈ R`. In detail, let `m` be the composition with `𝓕_c` from the left, that is
`m(X) = A_c (∂^λ X ∂^(-λ))`, `λ = λ(c)` (`leftComposition`).

* `IsPowerFamily.natCast_mul`: for a natural number `N` the power is the `N`-fold composition, `A_{Nc} = m^N(1)`.
* `IsPowerFamily.coeffFam_mul`: **for every `x ∈ R` the power is given by the binomial series**

  `A_{xc}(s) = ∑_{0 ≤ j ≤ |s|} C(x, j) ((m - 1)^j(1))(s)`.

  The terms with `j > |s|` vanish.
* `IsPowerFamily.coeffFam_mul_fwdDiff`: the operator `(m - 1)^j(1)` is the `j`-th iterated difference
  `∑ᵢ (-1)^(j-i) C(j, i) A_{ic}`, so the series is Newton's interpolation formula. The coefficients `A_{ic}(s)` for
  `i = 0, 1, …, |s|` determine `A_{xc}(s)` for every `x`.
* `IsPowerFamily.exists_coeffFam_eq_sum`: the matrix elements of `A_c(s)` are polynomials in `c`, of degree at most
  `|s|`.

The condition on the coefficients holds if the functions `A_{xc}(s)` for all `x ∈ R` are the specializations of one
function with coefficients in the polynomial ring `R[X]` (`isPolyFun_of_specialization`).

*Proof.* For natural numbers the formula for the composition gives the `N`-fold composition. The leading coefficient of
`A_c` is the identity matrix. So if an operator contains only terms with `|s| ≥ d`, its image under `m - 1` contains
only terms with `|s| ≥ d + 1`. Hence in the binomial theorem for `m^N = (1 + (m - 1))^N` the terms with `j > |s|` do not
contribute to the coefficient with the index `s`. This is the formula for `x = N`. Both sides of the formula are
polynomials in `x`, and two polynomials with coefficients in a module over a commutative `ℚ`-algebra are equal if their
values at all natural numbers are equal.

*Source.* D. Gaiotto, M. Rapčák and Y. Zhou, arXiv:2309.16929v3, Proposition 4.1.2, define the powers of operators of
this form, with arbitrary leading exponents, by two properties: for natural numbers they are the usual powers, and their
coefficients are polynomials in the exponent.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open PsiDS Calogero
open Finset (range)

variable {R : Type*} [CommRing R] [Algebra ℚ R] {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Algebra ℚ R] in
/-- **Specializations of one function depend polynomially on the parameter.** Let `P` be a rational function of the
points with coefficients in the polynomial ring `R[X]`, and for every `x ∈ R` let `F x` be the function that arises from
`P` for `X = x`. Then the coefficients of the expansion of `F x` are polynomials in `x`. -/
theorem isPolyFun_of_specialization {F : R → ConfigRing n R} {P : ConfigRing n (Polynomial R)}
    (h : ∀ x, Ser.map (Polynomial.evalRingHom x) n (expand (Polynomial R) n P) = expand R n (F x)) (e : Fin n → ℤ) :
    IsPolyFun R fun x => Ser.coeff (expand R n (F x)) e := by
  have h1 (x : R) : Ser.coeff (expand R n (F x)) e = (Ser.coeff (expand (Polynomial R) n P) e).eval x • (1 : R) := by
    rw [← h, Ser.coeff_map, smul_eq_mul, mul_one]; rfl
  simp only [h1]
  exact IsPolyFun.poly_smul _ (IsPolyFun.const 1)

/-- **A family of powers.** For every `c ∈ R` let `A c` be a normalized matrix of pseudo-differential operators, with
the exponents `lam c`. The family consists of powers, if `A 0` is the identity, if the composition of `A c ∂^{lam c}`
and `A c' ∂^{lam c'}` is `A (c + c') ∂^{lam c + lam c'}`, and if the coefficients of the expansions of the coefficients
of `A (x c)` are polynomials in `x`. -/
structure IsPowerFamily (A : R → Matrix ι ι (MultivarPsiDO n R)) (lam : R → Fin n → R) : Prop where
  /-- All matrices are normalized. -/
  normalized (c : R) : IsNormalizedMatrix (A c)
  /-- The matrix for `c = 0` is the identity. -/
  zero : A 0 = 1
  /-- The composition of two matrices of the family is the matrix for the sum of the parameters. -/
  add (c c' : R) : A (c + c') = leftComposition (A c) (lam c) (A c')
  /-- The coefficients are polynomials on every line `x ↦ x c`. -/
  poly (c : R) (a b : ι) (s : Fin n → ℕ) (e : Fin n → ℤ) :
    IsPolyFun R fun x => Ser.coeff (expand R n (coeffFam (A (x * c) a b) s)) e

namespace IsPowerFamily

variable {A : R → Matrix ι ι (MultivarPsiDO n R)} {lam : R → Fin n → R} (h : IsPowerFamily A lam) (c : R)
include h

/-- **Natural powers.** For a natural number `N` the operator for `Nc` is the `N`-fold composition of the operator for
`c` with itself. -/
theorem natCast_mul (N : ℕ) : A (N * c) = (leftComposition (A c) (lam c) ^ N) 1 := by
  induction N with
  | zero => rw [Nat.cast_zero, zero_mul, h.zero]; rfl
  | succ N ih => rw [pow_succ', mul_apply_eq_comp, ← ih, ← h.add, Nat.cast_succ, add_mul, one_mul, add_comm]

/-- **The operator for `xc` is the power of the operator for `c` with the exponent `x`**, for every `x ∈ R`. Let `m` be
the composition with the operator for `c` from the left. The coefficient of `∏ᵢ ∂ᵢ^(-sᵢ)` in `A (xc)` is

`∑_{0 ≤ j ≤ |s|} C(x, j) ((m - 1)^j(1))(s)`,   `|s| = s₀ + ⋯ + s_{n-1}`,

where `((m - 1)^j(1))(s)` is the coefficient of `∏ᵢ ∂ᵢ^(-sᵢ)` in the operator `(m - 1)^j(1)`. This is the binomial
series for `m^x = (1 + (m - 1))^x`. The terms with `j > |s|` vanish. -/
theorem coeffFam_mul (x : R) (a b : ι) (s : Fin n → ℕ) : coeffFam (A (x * c) a b) s = ∑ j ∈ range (natWeight s + 1),
    genChoose x j • coeffFam (((leftComposition (A c) (lam c) - 1) ^ j) 1 a b) s := by
  refine (eq_iff_expand_coeff _ _).mpr fun e => ?_
  -- a coefficient of the expansion as a linear function
  let L : ConfigRing n R →ₗ[R] R :=
    { toFun := fun f => Ser.coeff (expand R n f) e
      map_add' := fun f g => by rw [map_add, Ser.coeff_add]
      map_smul' := fun r f => by rw [expand_smul, Ser.coeff_const_mul]; rfl }
  refine IsPolyFun.eq_of_nat (h.poly c a b s e) (IsPolyFun.map_linear L
    (IsPolyFun.sum _ fun j _ => IsPolyFun.genChoose_smul j (IsPolyFun.const _))) (fun N => congrArg L ?_) x
  rw [h.natCast_mul]
  exact (h.normalized c).coeffFam_leftComposition_pow _ N a b s

/-- **Newton's interpolation formula.** Let `F(t)` be the coefficient of `∏ᵢ ∂ᵢ^(-sᵢ)` in `A t`, let
`|s| = s₀ + ⋯ + s_{n-1}`, and let `Δ` be the difference operator `(ΔF)(t) = F(t + c) - F(t)`, in Lean `fwdDiff c`. Then

`F(xc) = ∑_{0 ≤ j ≤ |s|} C(x, j) (Δ^j F)(0)`,   `(Δ^j F)(0) = ∑_{0 ≤ i ≤ j} (-1)^(j-i) C(j, i) F(ic)`.

So the values at `0, c, 2c, …, |s|c` determine the coefficient for every `xc`. -/
theorem coeffFam_mul_fwdDiff (x : R) (a b : ι) (s : Fin n → ℕ) : coeffFam (A (x * c) a b) s =
    ∑ j ∈ range (natWeight s + 1), genChoose x j • (fwdDiff c)^[j] (fun t => coeffFam (A t a b) s) 0 := by
  let L : Matrix ι ι (MultivarPsiDO n R) →ₗ[R] ConfigRing n R :=
    { toFun := fun X => coeffFam (X a b) s
      map_add' := fun X Y => coeffMono_add _ _ _
      map_smul' := fun r X => coeffMono_smul _ _ _ }
  let D := leftComposition (A c) (lam c) - 1
  -- the difference in the parameter is the operator `m - 1`
  have h1 (t : R) : D (A t) = A (t + c) - A t := by rw [add_comm t c, h.add]; rfl
  have h2 (j : ℕ) (t : R) : (fwdDiff c)^[j] (fun t => L (A t)) t = L ((D ^ j) (A t)) := by
    induction j generalizing t with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', fwdDiff, ih, ih, ← map_sub, ← map_sub, ← h1, pow_succ, mul_apply_eq_comp]
  rw [h.coeffFam_mul]
  refine Finset.sum_congr rfl fun j _ => congrArg _ ((h2 j 0).trans ?_).symm
  rw [h.zero]
  rfl

omit c in
/-- **The coefficients are polynomials in the parameter `c`.** For the coefficient of `∏ᵢ ∂ᵢ^(-sᵢ)` the degree is at
most `s₀ + ⋯ + s_{n-1}`. The coefficients `v₀, v₁, …` of the polynomial are rational functions of the points. -/
theorem exists_coeffFam_eq_sum (a b : ι) (s : Fin n → ℕ) : ∃ v : ℕ → ConfigRing n R, ∀ c : R,
    coeffFam (A c a b) s = ∑ d ∈ range (natWeight s + 1), c ^ d • v d := by
  have hdeg (j : ℕ) : (genChoosePoly R j).natDegree ≤ j := by
    refine (Polynomial.natDegree_smul_le _ _).trans ?_
    rw [← descPochhammer_map (Int.castRingHom R)]
    exact Polynomial.natDegree_map_le.trans (descPochhammer_natDegree ℤ j).le
  refine ⟨fun d => ∑ j ∈ range (natWeight s + 1), (genChoosePoly R j).coeff d •
    coeffFam (((leftComposition (A 1) (lam 1) - 1) ^ j) 1 a b) s, fun c => ?_⟩
  -- the binomial series for `c · 1`
  have h1 := h.coeffFam_mul 1 c a b s
  rw [mul_one] at h1
  simp only [h1, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← eval_genChoosePoly, Polynomial.eval_eq_sum_range' ((hdeg j).trans_lt (Finset.mem_range.mp hj)),
    Finset.sum_smul]
  exact Finset.sum_congr rfl fun d _ => by rw [mul_comm]

end IsPowerFamily

end VertexAlgebraTools
