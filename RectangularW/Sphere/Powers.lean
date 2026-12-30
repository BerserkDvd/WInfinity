module

public import RectangularW.Sphere.Correlators
public import VertexAlgebraTools.DifferentialOperators.MatrixComposition
public import Mathlib.Algebra.Group.ForwardDiff

/-!
# The correlators at the levels `xc` as powers

Let `K ≥ 2` be the number of matrix indices, let `Kε₁ + ε₂ + ε₃ = 0`, and let `ε₂` and `ε₃` be units in a commutative
`ℚ`-algebra `R`. Consider `n` Miura operators of the two kinds, in any mixture, in `W_{1+∞}` with matrix coefficients
and the parameters `ε₁, ε₃, c`. Divided by a constant, their vacuum correlator is

`𝓕_c = A_c ∏ᵢ ∂ᵢ^{λᵢ}`,   `A_c = 1 + ∑_{s≠0} A_c(s) ∏ᵢ ∂ᵢ^(-sᵢ)`,   `s ∈ ℕⁿ`,

where the matrix elements of `A_c(s)` are rational functions of the points (`RectangularW.Sphere.Correlators`). The
exponents `λᵢ` are linear in the level `c`, with different factors for the two kinds. The composition of `𝓕_c` and
`𝓕_{c'}` is `𝓕_{c+c'}`. This file shows that **`𝓕_{xc}` is the power of `𝓕_c` with the exponent `x`**, for every
`x ∈ R`.

Let `m` be the composition with `𝓕_c` from the left, that is `m(X) = A_c (∂^λ X ∂^(-λ))` (`leftComposition`), and let
`|s| = s₀ + ⋯ + s_{n-1}`.

* `MatW1Inf.miuraCorrelator_natCast_mul`: for a natural number `N` the power is the `N`-fold composition,
  `A_{Nc} = m^N(1)`.
* `MatW1Inf.coeffFam_miuraCorrelator_mul`: **for every `x ∈ R` the power is given by the binomial series**

  `A_{xc}(s) = ∑_{0 ≤ j ≤ |s|} C(x, j) ((m - 1)^j(1))(s)`.

  The terms with `j > |s|` vanish.
* `MatW1Inf.coeffFam_miuraCorrelator_mul_fwdDiff`: the operator `(m - 1)^j(1)` is the `j`-th iterated difference
  `∑ᵢ (-1)^(j-i) C(j, i) A_{ic}`, so the series is Newton's interpolation formula. The coefficients `A_{ic}(s)` for
  `i = 0, 1, …, |s|` determine `A_{xc}(s)` for every `x`.
* `MatW1Inf.exists_coeffFam_miuraCorrelator_eq_sum`: the matrix elements of `A_c(s)` are polynomials in the level `c`,
  of degree at most `|s|`.

If `ε₁` is a unit, one can take `c = 1/ε₁`. The vertex algebra of the currents of `𝔤𝔩_K` is a quotient of the algebra at
this level (`RectangularW.Truncation`), and the exponents are `1` for the first kind and `ε₃/ε₂` for the second kind. So
the correlators at all levels are powers of correlators that can be computed with the currents.

*Proof.* For natural numbers the formula for the composition gives the `N`-fold composition. The leading coefficient of
`A_c` is the identity matrix. So if an operator contains only terms with `|s| ≥ d`, its image under `m - 1` contains
only terms with `|s| ≥ d + 1`. Hence in the binomial theorem for `m^N = (1 + (m - 1))^N` the terms with `j > |s|` do not
contribute to the coefficient with the index `s`. This is the formula for `x = N`. Both sides of the formula are
polynomials in `x`: the algebras at the levels `xc` are the specializations of the algebra over the polynomial ring
`R[X]` at the level `Xc`. Two polynomials with coefficients in a module over a commutative `ℚ`-algebra are equal if
their values at all natural numbers are equal.

*Source.* D. Gaiotto, M. Rapčák and Y. Zhou, arXiv:2309.16929v3, Proposition 4.1.2, define the powers of operators of
this form, with arbitrary leading exponents, by two properties: for natural numbers they are the usual powers, and their
coefficients are polynomials in the exponent. For Miura operators of one kind the correlators for `L` copies of the
currents are the `L`-th powers of those for one copy, (4.12), and polynomials in `L`, Proposition 4.1.3.
-/

@[expose] public section

noncomputable section

/-! ### The correlators of the Miura operators -/

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra Calogero Ser
open PsiDS
open Finset (range)

namespace MatW1Inf

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I] [Fintype I] [Nontrivial I]
variable (ε₁ : R) (ε₂ ε₃ : Rˣ) (hε : (Fintype.card I : R) * ε₁ + ε₂ + ε₃ = 0) (c : R)
variable {n : ℕ} (kind : Fin n → Bool)

/-- **Natural powers.** For a natural number `N` the correlator at the level `Nc` is the `N`-fold composition of the
correlator at the level `c` with itself. -/
theorem miuraCorrelator_natCast_mul (N : ℕ) : miuraCorrelator (I := I) ε₁ ε₂ ε₃ hε (N * c) kind =
    (leftComposition (miuraCorrelator ε₁ ε₂ ε₃ hε c kind) (fun i => kindExponent ε₁ ε₂ ε₃ c (kind i)) ^ N) 1 := by
  induction N with
  | zero => rw [Nat.cast_zero, zero_mul, miuraCorrelator_level_zero]; rfl
  | succ N ih =>
    rw [pow_succ', mul_apply_eq_comp, ← ih, leftComposition_apply, ← miuraCorrelator_add, Nat.cast_succ, add_mul,
      one_mul, add_comm]

/-- The coefficients of the expansions of the correlators at the levels `xc` are the values of polynomials at `x`. These
polynomials are the corresponding coefficients for the algebra over the ring `R[X]` at the level `Xc`. -/
private theorem isPolyFun_expand_miuraCorrelator (a b : Fin n → I) (s : Fin n → ℕ) (e : Fin n → ℤ) :
    IsPolyFun R fun x => Ser.coeff (expand R n (coeffFam (miuraCorrelator ε₁ ε₂ ε₃ hε (x * c) kind a b) s)) e := by
  let C : R →+* Polynomial R := Polynomial.C
  let u (ε : Rˣ) : (Polynomial R)ˣ := Units.map (C : R →* Polynomial R) ε
  have hε' : (Fintype.card I : Polynomial R) * C ε₁ + u ε₂ + u ε₃ = 0 := by
    have h := congrArg C hε
    rwa [map_add, map_add, map_mul, map_natCast, map_zero] at h
  let P : Polynomial R := Ser.coeff (expand _ n (coeffFam
    (miuraCorrelator (C ε₁) (u ε₂) (u ε₃) hε' (Polynomial.X * C c) kind a b) s)) e
  have h (x : R) : Ser.coeff (expand R n (coeffFam (miuraCorrelator ε₁ ε₂ ε₃ hε (x * c) kind a b) s)) e =
      P.eval x • (1 : R) := by
    have hc : Polynomial.evalRingHom x (Polynomial.X * C c) = x * c := by
      rw [map_mul]; exact congrArg₂ _ Polynomial.eval_X Polynomial.eval_C
    rw [← map_expand_miuraCorrelator kind (Polynomial.evalRingHom x) (ε₁ := C ε₁) (ε₂ := u ε₂) (ε₃ := u ε₃)
      Polynomial.eval_C Polynomial.eval_C Polynomial.eval_C hc hε' hε, Ser.coeff_map, smul_eq_mul, mul_one]
    rfl
  simp only [h]
  exact IsPolyFun.poly_smul P (IsPolyFun.const 1)

/-- **The correlators at the level `xc` are the powers of the correlators at the level `c` with the exponent `x`**, for
every `x ∈ R` and for operators of the two kinds in any mixture. Let `m` be the composition with the correlator at the
level `c` from the left. The coefficient of `∏ᵢ ∂ᵢ^(-sᵢ)` in the correlator at the level `xc` is

`∑_{0 ≤ j ≤ |s|} C(x, j) ((m - 1)^j(1))(s)`,   `|s| = s₀ + ⋯ + s_{n-1}`,

where `((m - 1)^j(1))(s)` is the coefficient of `∏ᵢ ∂ᵢ^(-sᵢ)` in the operator `(m - 1)^j(1)`. This is the binomial
series for `m^x = (1 + (m - 1))^x`. The terms with `j > |s|` vanish. -/
theorem coeffFam_miuraCorrelator_mul (x : R) (a b : Fin n → I) (s : Fin n → ℕ) :
    coeffFam (miuraCorrelator ε₁ ε₂ ε₃ hε (x * c) kind a b) s = ∑ j ∈ range (natWeight s + 1),
      genChoose x j • coeffFam (((leftComposition (miuraCorrelator ε₁ ε₂ ε₃ hε c kind)
        (fun i => kindExponent ε₁ ε₂ ε₃ c (kind i)) - 1) ^ j) 1 a b) s := by
  refine (eq_iff_expand_coeff _ _).mpr fun e => ?_
  -- a coefficient of the expansion as a linear function
  let L : ConfigRing n R →ₗ[R] R :=
    { toFun := fun f => Ser.coeff (expand R n f) e
      map_add' := fun f g => by rw [map_add, Ser.coeff_add]
      map_smul' := fun r f => by rw [expand_smul, Ser.coeff_const_mul]; rfl }
  refine IsPolyFun.eq_of_nat (isPolyFun_expand_miuraCorrelator ε₁ ε₂ ε₃ hε c kind a b s e) (IsPolyFun.map_linear L
    (IsPolyFun.sum _ fun j _ => IsPolyFun.genChoose_smul j (IsPolyFun.const _))) (fun N => congrArg L ?_) x
  rw [miuraCorrelator_natCast_mul]
  exact (isNormalizedMatrix_miuraCorrelator ε₁ ε₂ ε₃ hε c kind).coeffFam_leftComposition_pow _ N a b s

/-- **Newton's interpolation formula for the correlators as functions of the level.** Let `F(t)` be the coefficient of
`∏ᵢ ∂ᵢ^(-sᵢ)` in the correlator at the level `t`, let `|s| = s₀ + ⋯ + s_{n-1}`, and let `Δ` be the difference operator
`(ΔF)(t) = F(t + c) - F(t)`, in Lean `fwdDiff c`. Then

`F(xc) = ∑_{0 ≤ j ≤ |s|} C(x, j) (Δ^j F)(0)`,   `(Δ^j F)(0) = ∑_{0 ≤ i ≤ j} (-1)^(j-i) C(j, i) F(ic)`.

So the values at the levels `0, c, 2c, …, |s|c` determine the coefficient at every level `xc`. -/
theorem coeffFam_miuraCorrelator_mul_fwdDiff (x : R) (a b : Fin n → I) (s : Fin n → ℕ) :
    coeffFam (miuraCorrelator ε₁ ε₂ ε₃ hε (x * c) kind a b) s = ∑ j ∈ range (natWeight s + 1),
      genChoose x j • (fwdDiff c)^[j] (fun t => coeffFam (miuraCorrelator ε₁ ε₂ ε₃ hε t kind a b) s) 0 := by
  let L : Matrix (Fin n → I) (Fin n → I) (MultivarPsiDO n R) →ₗ[R] ConfigRing n R :=
    { toFun := fun X => coeffFam (X a b) s
      map_add' := fun X Y => coeffMono_add _ _ _
      map_smul' := fun r X => coeffMono_smul _ _ _ }
  let D := leftComposition (miuraCorrelator (I := I) ε₁ ε₂ ε₃ hε c kind) (fun i => kindExponent ε₁ ε₂ ε₃ c (kind i)) - 1
  -- the difference in the level is the operator `m - 1`
  have h1 (t : R) : D (miuraCorrelator ε₁ ε₂ ε₃ hε t kind) =
      miuraCorrelator ε₁ ε₂ ε₃ hε (t + c) kind - miuraCorrelator ε₁ ε₂ ε₃ hε t kind := by
    rw [add_comm t c, miuraCorrelator_add, ← leftComposition_apply]
    rfl
  have h2 (j : ℕ) (t : R) : (fwdDiff c)^[j] (fun t => L (miuraCorrelator ε₁ ε₂ ε₃ hε t kind)) t =
      L ((D ^ j) (miuraCorrelator ε₁ ε₂ ε₃ hε t kind)) := by
    induction j generalizing t with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', fwdDiff, ih, ih, ← map_sub, ← map_sub, ← h1, pow_succ, mul_apply_eq_comp]
  rw [coeffFam_miuraCorrelator_mul]
  refine Finset.sum_congr rfl fun j _ => congrArg _ ((h2 j 0).trans ?_).symm
  rw [miuraCorrelator_level_zero]
  rfl

/-- **The coefficients of the correlators are polynomials in the level `c`.** For the coefficient of `∏ᵢ ∂ᵢ^(-sᵢ)` the
degree is at most `s₀ + ⋯ + s_{n-1}`. The coefficients `v₀, v₁, …` of the polynomial are rational functions of the
points that do not depend on `c`. -/
theorem exists_coeffFam_miuraCorrelator_eq_sum (a b : Fin n → I) (s : Fin n → ℕ) :
    ∃ v : ℕ → ConfigRing n R, ∀ c : R, coeffFam (miuraCorrelator ε₁ ε₂ ε₃ hε c kind a b) s =
      ∑ d ∈ range (natWeight s + 1), c ^ d • v d := by
  have hdeg (j : ℕ) : (genChoosePoly R j).natDegree ≤ j := by
    refine (Polynomial.natDegree_smul_le _ _).trans ?_
    rw [← descPochhammer_map (Int.castRingHom R)]
    exact Polynomial.natDegree_map_le.trans (descPochhammer_natDegree ℤ j).le
  refine ⟨fun d => ∑ j ∈ range (natWeight s + 1), (genChoosePoly R j).coeff d • coeffFam (((leftComposition
    (miuraCorrelator ε₁ ε₂ ε₃ hε 1 kind) (fun i => kindExponent ε₁ ε₂ ε₃ 1 (kind i)) - 1) ^ j) 1 a b) s, fun c => ?_⟩
  -- the binomial series for the level `c · 1`
  have h := coeffFam_miuraCorrelator_mul ε₁ ε₂ ε₃ hε 1 kind c a b s
  rw [mul_one] at h
  simp only [h, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← eval_genChoosePoly, Polynomial.eval_eq_sum_range' ((hdeg j).trans_lt (Finset.mem_range.mp hj)),
    Finset.sum_smul]
  exact Finset.sum_congr rfl fun d _ => by rw [mul_comm]

end MatW1Inf

end RectangularW
