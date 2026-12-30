module

public import RectangularW.Currents
public import RectangularW.Stress
public import VertexAlgebraTools.Algebra.Determinants
public import RectangularW.VacuumWeights
public import VertexAlgebraTools.SimpleQuotients.Quotients
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.AlgebraicIndependent.Defs

import RectangularW.LargeCharge
import VertexAlgebraTools.SimpleQuotients.Simplicity
import VertexAlgebraTools.Constructions.GeneratedImages
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Null vectors, and simplicity for generic parameters

Let `⟨0|x⟩` be the vacuum expectation value of a vector `x` of the algebra `MatW1Inf I R ε₁ ε₃ c`, that is, its
coefficient at the empty word (`MatW1Inf.vacExp`). A vector `x` is a *null vector* if `⟨0|b₍ₙ₎x⟩ = 0` for all vectors
`b` and all integers `n`. The null vectors are the elements of `rad (vacExp I ε₁ ε₃ c)`. The matrices have at least two
rows.

**Simplicity.** Let the base ring be a field, and let `ε₂ = -(Kε₁ + ε₃)`, where `K = |I|`.

* `MatW1Inf.isSimple_iff`: the algebra is simple if and only if zero is its only null vector, for all parameters.
* `MatW1Inf.simpleQuotient_simple`: the quotient by the null vectors is simple, for all parameters. If `ε₂ ≠ 0`, then
  the null vectors are the largest proper ideal (`MatW1Inf.IsIdeal.le_rad`).
* `MatW1Inf.isSimple_of_algebraicIndependent`: the algebra is simple if `ε₃/ε₁` and `ε₁c` are algebraically independent
  over `ℚ`.
* `MatW1Inf.isSimple_of_transcendental`: for `ε₁ = 0` the algebra is simple if `ε₃c` is transcendental over `ℚ`. For
  matrices of size one it is simple for `ε₁ = 0` if and only if `ε₃c` is not an integer: Kac and Radul,
  arXiv:hep-th/9308153; Frenkel, Kac, Radul and Wang, arXiv:hep-th/9405121, Remark 5.3.
* `MatW1Inf.not_isSimple`: for `ε₂ = 0` the algebra is not simple.

**Discriminants.** Let `R` be a commutative `ℚ`-algebra.

* `MatW1Inf.discriminant I d`: for every weight `d` a polynomial in `ε₁`, `ε₃`, `c` with rational coefficients. It is a
  determinant of matrix elements `⟨0|b₍ₙ₎b'⟩`, where `b'` runs over the basis vectors of weight `d`. It is not zero
  (`MatW1Inf.discriminant_ne_zero`). The rows `(b, n)` are not explicit: they are some rows for which the determinant is
  not zero. So a zero of the discriminant does not mean that there is a null vector.
* `MatW1Inf.eq_zero_of_mem_rad_of_mem_wt`: if multiplication by the value of the discriminant in weight `d` is injective
  on `R`, then zero is the only null vector of weight `d`.
* `MatW1Inf.eq_zero_of_mem_rad`, `MatW1Inf.eq_zero_of_mem_rad_of_injective`: if this holds for all `d`, for example if
  `R` is a domain and `ε₁, ε₃, c` are algebraically independent over `ℚ`, then zero is the only null vector.

## Proofs

*The discriminant.* The matrix elements between basis vectors are polynomials in the parameters. Suppose that at one
point there is no null vector of weight `d` except zero. Then the rows of matrix elements at this point separate the
vectors of weight `d`, so some of the rows have a nonzero determinant. The same rows define the discriminant for all
parameters. If `x` is a null vector of weight `d`, then the matrix of these rows annihilates the coordinates of `x`, and
by Cramer's rule its determinant annihilates them as well.

*A point without null vectors* is `ε₁ = 0`, `ε₃ = 1`, `c = X²` over the polynomial ring `ℚ[X]`, the limit of a large
charge (`MatW1Inf.eq_zero_of_mem_rad_polynomial` in `RectangularW.LargeCharge`).

*Two parameters.* If the vectors `uₛ` have the operator products for the parameters `ε₁, ε₃, tc`, then the vectors
`tˢuₛ` have those for `tε₁, tε₃, c` (`MatrixOPE.smul`). This rescaling multiplies the discriminants by factors different
from zero (`MatW1Inf.discriminant_rescale`). So for `ε₁ ≠ 0` one can put `ε₁ = 1`, and for `ε₁ = 0` one can put
`ε₃ = 1`.

*Ideals.* Let zero be the only null vector. Then an ideal that does not contain the vacuum is zero. This and the
statement on the quotient hold for every vertex algebra with a grading of CFT type (`le_rad_of_cftType` and
`nullQuotient_simple` in `VertexAlgebraTools.SimpleQuotients.Simplicity`). If `ε₂ ≠ 0`, then every ideal is stable under
the operator `L₀` of the conformal vector, so it contains the homogeneous components of its elements. Hence an ideal
with an element of nonzero vacuum expectation value contains the vacuum, and all other ideals consist of null vectors.
If `ε₂ = 0`, then the trace current `∑ₐ u₀^{aa}` commutes with all fields. So it is a null vector, and the algebra is
not simple.
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra
open scoped Polynomial

/-! ### Rescaling the generators -/

section Rescale

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V] {I : Type*}
  {ε₁ ε₃ c t : R} {u : ℕ → I → I → V}

/-- The sums `tail` for the vectors `tˢuₛ`. -/
private theorem tail_smul {y : R} {f f' : ℕ → R} (hf : ∀ k, y * f' k = t ^ k * f k) (x : R) (s : ℕ) (a b a' b' : I) :
    y • tail f' x (fun s a b => t ^ s • u s a b) s a b a' b' = t ^ s • tail f x u s a b a' b' := by
  rw [tail, tail, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [pow_zero, one_smul, map_smul, smul_smul, smul_smul, smul_smul, ← Finset.HasAntidiagonal.mem_antidiagonal.mp hp]
  congr 1
  linear_combination (descPoch (x - ((p.2 + 1 : ℕ) : R)) p.1 * t ^ p.2) * hf p.1

/-- **Rescaling.** If the vectors `uₛ` have the operator products for the parameters `ε₁, ε₃, tc`, then the vectors
`tˢuₛ` have the operator products for the parameters `tε₁, tε₃, c`. -/
theorem MatrixOPE.smul [DecidableEq I] (H : MatrixOPE ε₁ ε₃ (t * c) u) :
    MatrixOPE (t * ε₁) (t * ε₃) c fun s a b => t ^ s • u s a b := by
  have hc : t * ε₁ * c = ε₁ * (t * c) := by ring
  refine ⟨fun s a b a' b' => ?_, fun r n a b a' b' => ?_, fun s a b a' b' => ?_, fun h a b a' b' => ?_,
    fun a b hab s a' b' => ?_⟩
  · rw [pow_zero, one_smul, map_smul, H.one_zero]
    module
  · rw [pow_zero, one_smul, map_smul, H.one_succ, hc]
    module
  · rw [pow_zero, one_smul, map_smul, H.one_top, hc]
    module
  · rw [map_smul, map_smul, LinearMap.smul_apply, H.one_gt h, smul_zero, smul_zero]
  · have h1 := tail_smul (t := t) (u := u) (y := 1) (f := fun k => (-ε₃) ^ k) (f' := fun k => (-(t * ε₃)) ^ k)
      (fun k => by rw [one_mul, ← mul_neg, mul_pow]) (ε₁ * (t * c)) s a b' a' b
    have h2 := tail_smul (t := t) (u := u) (y := t) (f := fun k => if k = 0 then 0 else (-ε₃) ^ (k - 1))
      (f' := fun k => if k = 0 then 0 else (-(t * ε₃)) ^ (k - 1)) (fun k => by
        rcases k with _ | k
        · simp
        · simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, ← mul_neg, mul_pow]
          ring) (ε₁ * (t * c)) s a b a' b'
    simp only [hc, pow_zero, one_smul, map_smul, LinearMap.smul_apply, H.two_zero a b hab] at h1 ⊢
    linear_combination (norm := module) (t * ε₁) • h1 - (t * ε₁ ^ 2) • h2

end Rescale

namespace MatW1Inf

variable {I : Type*} [DecidableEq I] [Fintype I] [Nontrivial I] {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₃ c : R}

/-! ### Discriminants -/

section Discriminant

variable (I ε₁ ε₃ c) in
/-- The matrix elements `⟨0|b₍ₙ₎b'⟩` between two basis vectors `b`, `b'`, for `w = (b, n)`. -/
def pairing (w : MatMonomial I × ℤ) (m : MatMonomial I) : R :=
  vacExp I ε₁ ε₃ c (prod (𝕜 := R) w.2 (basis w.1) (basis m))

/-- The matrix elements are compatible with a change of the parameters. So they are polynomials in the parameters. -/
theorem map_pairing {R' : Type*} [CommRing R'] [Algebra ℚ R'] (f : R →+* R') {ε₁' ε₃' c' : R'} (h₁ : f ε₁ = ε₁')
    (h₃ : f ε₃ = ε₃') (hc : f c = c') (w : MatMonomial I × ℤ) (m : MatMonomial I) :
    f (pairing I ε₁ ε₃ c w m) = pairing I ε₁' ε₃' c' w m := by
  have h := (map_isVertexHom (I := I) f h₁ h₃ hc).map_prod w.2 (basis w.1) (basis m)
  rw [map_basis, map_basis] at h
  exact congrArg (vacExp I ε₁' ε₃' c') h

variable (I) in
/-- The monomials of weight `d`. -/
abbrev WtMonomial (d : ℕ) : Type _ := {m : MatMonomial I // monWeight m = d}

instance (d : ℕ) : Fintype (WtMonomial I d) :=
  have : Finite (WtMonomial I d) := finite_monWeight_eq d
  Fintype.ofFinite _

omit [DecidableEq I] [Nontrivial I] in
/-- A vector of weight `d` in the basis. -/
private theorem eq_sum_wt {d : ℕ} {x : MatW1Inf I R ε₁ ε₃ c} (hx : x ∈ wt I ε₁ ε₃ c d) :
    x = ∑ j : WtMonomial I d, x.coeff j.1 • basis j.1 := by
  conv_lhs => rw [eq_sum_basis x]
  rw [← Finset.sum_subtype (finite_monWeight_eq d).toFinset (fun m => by simp) fun m => x.coeff m • basis m]
  refine Finset.sum_subset (fun m hm => ?_) fun m _ hm => by rw [Finsupp.notMem_support_iff.mp hm, zero_smul]
  simpa using mem_wt.mp hx m (Finsupp.mem_support_iff.mp hm)

private theorem pairing_dotProduct {d : ℕ} (w : MatMonomial I × ℤ) (y : WtMonomial I d → R) :
    (fun j : WtMonomial I d => pairing I ε₁ ε₃ c w j.1) ⬝ᵥ y =
      vacExp I ε₁ ε₃ c (prod (𝕜 := R) w.2 (basis w.1) (∑ j : WtMonomial I d, y j • basis j.1)) := by
  simp only [map_sum, map_smul, smul_eq_mul, dotProduct, pairing, mul_comm]

/-- At `ε₁ = 0`, `ε₃ = 1`, `c = X²` the matrix elements separate the vectors of weight `d`. -/
theorem pairing_separates (d : ℕ) (y : WtMonomial I d → ℚ[X])
    (h : ∀ w, (fun j : WtMonomial I d => pairing I 0 1 (Polynomial.X ^ 2) w j.1) ⬝ᵥ y = 0) : y = 0 := by
  let x : MatW1Inf I ℚ[X] 0 1 (Polynomial.X ^ 2) := ∑ j : WtMonomial I d, y j • basis j.1
  have hx : x ∈ rad (vacExp I 0 1 (Polynomial.X ^ 2)) := fun b n =>
    LinearMap.congr_fun (f := (vacExp I 0 1 (Polynomial.X ^ 2)).comp ((prod (𝕜 := ℚ[X]) n).flip x)) (g := 0)
      (basis.ext fun m => (pairing_dotProduct (m, n) y).symm.trans (h (m, n))) b
  exact funext (Fintype.linearIndependent_iff.mp
    (basis.linearIndependent.comp (fun j : WtMonomial I d => j.1) Subtype.val_injective) y
      (eq_zero_of_mem_rad_polynomial hx))

variable (I) in
/-- The rows of the discriminant in weight `d`: pairs `(b, n)` for which the determinant of the matrix elements
`⟨0|b₍ₙ₎b'⟩`, where `b'` runs over the basis vectors of weight `d`, is not zero at `ε₁ = 0`, `ε₃ = 1`, `c = X²`. This
is a choice of some rows with this property. -/
def discriminantRow (d : ℕ) : WtMonomial I d → MatMonomial I × ℤ :=
  (exists_det_ne_zero _ (pairing_separates (I := I) d)).choose

variable (I) in
/-- **A discriminant in weight `d`**: the determinant of the matrix elements `⟨0|b₍ₙ₎b'⟩`, where `b'` runs over the
basis vectors of weight `d` and `(b, n)` over the rows `discriminantRow I d`, as a polynomial in the parameters `ε₁`,
`ε₃`, `c`. If its value is not zero, there is no null vector of weight `d` except zero
(`eq_zero_of_mem_rad_of_mem_wt`). The converse is not true in general, because the rows are chosen without further
conditions. -/
def discriminant (d : ℕ) : MatPar :=
  (Matrix.of fun i j : WtMonomial I d => pairing I MatPar.e₁ MatPar.e₃ MatPar.c (discriminantRow I d i) j.1).det

variable (ε₁ ε₃ c) in
/-- The value of the discriminant is the determinant of the matrix elements at the given parameters. -/
theorem matParHom_discriminant (d : ℕ) : matParHom ε₁ ε₃ c (discriminant I d) =
    (Matrix.of fun i j : WtMonomial I d => pairing I ε₁ ε₃ c (discriminantRow I d i) j.1).det := by
  rw [discriminant, RingHom.map_det]
  exact congrArg Matrix.det (Matrix.ext fun i j =>
    map_pairing _ (matParHom_e₁ ε₁ ε₃ c) (matParHom_e₃ ε₁ ε₃ c) (matParHom_c ε₁ ε₃ c) _ _)

/-- The discriminant for `ε₁ = 0` and `ε₃ = 1` is a polynomial in `c` different from zero. -/
theorem discriminant_linear_ne_zero (d : ℕ) : matParHom 0 1 (Polynomial.X : ℚ[X]) (discriminant I d) ≠ 0 := fun h => by
  have h1 := matParHom_discriminant (I := I) (0 : ℚ[X]) 1 (Polynomial.X ^ 2) d
  have h2 := ringHom_comp_matParHom 0 1 (Polynomial.X : ℚ[X]) (Polynomial.compRingHom (Polynomial.X ^ 2))
  rw [map_zero, map_one, Polynomial.coe_compRingHom_apply, Polynomial.X_comp] at h2
  rw [← h2, RingHom.comp_apply, h, map_zero] at h1
  exact (exists_det_ne_zero _ (pairing_separates (I := I) d)).choose_spec h1.symm

/-- **The discriminants are not zero.** -/
theorem discriminant_ne_zero (d : ℕ) : discriminant I d ≠ 0 := fun h =>
  discriminant_linear_ne_zero d (by rw [h, map_zero])

/-- **No null vectors of weight `d`.** If multiplication by the value of the discriminant in weight `d` is injective on
`R`, then zero is the only null vector of weight `d`. -/
theorem eq_zero_of_mem_rad_of_mem_wt {d : ℕ} (hd : IsSMulRegular R (matParHom ε₁ ε₃ c (discriminant I d)))
    {x : MatW1Inf I R ε₁ ε₃ c} (hx : x ∈ wt I ε₁ ε₃ c d) (h : x ∈ rad (vacExp I ε₁ ε₃ c)) : x = 0 := by
  -- the matrix of the discriminant annihilates the coordinates `y` of `x`
  let M : Matrix (WtMonomial I d) (WtMonomial I d) R :=
    Matrix.of fun i j => pairing I ε₁ ε₃ c (discriminantRow I d i) j.1
  let y : WtMonomial I d → R := fun j => x.coeff j.1
  have h1 : M.mulVec y = 0 := funext fun i =>
    (pairing_dotProduct _ y).trans ((congrArg _ (congrArg _ (eq_sum_wt hx).symm)).trans (h _ _))
  have h2 : matParHom ε₁ ε₃ c (discriminant I d) • y = 0 := by
    rw [matParHom_discriminant, ← Matrix.one_mulVec y, ← Matrix.smul_mulVec, ← Matrix.adjugate_mul,
      ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_zero]
  have h3 : ∀ j : WtMonomial I d, x.coeff j.1 = 0 := fun j => hd ((congrFun h2 j).trans (smul_zero _).symm)
  rw [eq_sum_wt hx]
  exact Finset.sum_eq_zero fun j _ => by rw [h3, zero_smul]

end Discriminant

/-! ### Rescaling the parameters in the discriminants -/

section DiscriminantRescale

omit [DecidableEq I] [Fintype I] [Nontrivial I] in
/-- The value of a polynomial in the parameters under a homomorphism of rings. -/
private theorem map_matParHom {R' : Type*} [CommRing R'] [Algebra ℚ R'] (f : R →+* R') (x : MatPar) :
    f (matParHom ε₁ ε₃ c x) = matParHom (f ε₁) (f ε₃) (f c) x :=
  RingHom.congr_fun (ringHom_comp_matParHom ε₁ ε₃ c f) x

variable {𝕜 : Type*} [Field 𝕜] [Algebra ℚ 𝕜] {ε₁ ε₃ c t : 𝕜}

/-- The factor of a word under the rescaling `uₛ ↦ tˢuₛ`. -/
private def scaleFactor (t : 𝕜) (m : MatMonomial I) : 𝕜 := ((ordered m).map fun p => t ^ p.1.1).prod

omit [DecidableEq I] [Fintype I] [Nontrivial I] [Algebra ℚ 𝕜] in
private theorem scaleFactor_ne_zero (ht : t ≠ 0) (m : MatMonomial I) : scaleFactor t m ≠ 0 :=
  List.prod_ne_zero fun h => by
    obtain ⟨p, -, hp⟩ := List.mem_map.mp h
    exact pow_ne_zero _ ht hp

/-- Rescaling the parameters multiplies the matrix elements by factors different from zero. -/
private theorem pairing_rescale (ht : t ≠ 0) (h₃ : ε₃ ≠ 0) (w : MatMonomial I × ℤ) (m : MatMonomial I) :
    pairing I (t * ε₁) (t * ε₃) c w m = scaleFactor t w.1 * scaleFactor t m * pairing I ε₁ ε₃ (t * c) w m := by
  -- the homomorphism `uₛ ↦ tˢuₛ`
  let u : ℕ → I → I → MatW1Inf I 𝕜 ε₁ ε₃ (t * c) := fun s a b => t ^ s • gen ε₁ ε₃ (t * c) s a b
  let φ : MatW1Inf I 𝕜 (t * ε₁) (t * ε₃) c →ₗ[𝕜] MatW1Inf I 𝕜 ε₁ ε₃ (t * c) := eval u
  have hφ : IsVertexHom φ := eval_isVertexHom_of_isUnit (mul_ne_zero ht h₃).isUnit gen_matrixOPE.smul
  have h1 : ∀ m, φ (basis m) = scaleFactor t m • basis m := fun m => by
    have h : matGen u = fun i => (fun i : ℕ × I × I => t ^ i.1) i • matGen (gen ε₁ ε₃ (t * c)) i := rfl
    rw [eval_basis, basis_eq_modeWord, h, modeWord_smul]
    rfl
  -- it preserves the vacuum expectation value
  have h2 : ∀ x, vacExp I ε₁ ε₃ (t * c) (φ x) = vacExp I (t * ε₁) (t * ε₃) c x :=
    LinearMap.congr_fun (f := (vacExp I ε₁ ε₃ (t * c)).comp φ) (basis.ext fun m => by
      rw [LinearMap.comp_apply, h1, map_smul]
      by_cases hm : m = 0
      · rw [hm, vacExp_basis_zero, vacExp_basis_zero, scaleFactor, ordered, Multiset.toList_zero, List.map_nil,
          List.prod_nil, one_smul]
      · rw [vacExp_basis hm, vacExp_basis hm, smul_zero])
  rw [pairing, ← h2, hφ.map_prod, h1, h1, map_smul, map_smul, map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul,
    smul_eq_mul, pairing]
  ring

/-- The zeros of the discriminants do not change if the parameters are rescaled. -/
theorem discriminant_rescale (ht : t ≠ 0) (h₃ : ε₃ ≠ 0) (d : ℕ) :
    matParHom (t * ε₁) (t * ε₃) c (discriminant I d) = 0 ↔ matParHom ε₁ ε₃ (t * c) (discriminant I d) = 0 := by
  have h : matParHom (t * ε₁) (t * ε₃) c (discriminant I d) = (∏ i, scaleFactor t (discriminantRow I d i).1) *
      ((∏ j : WtMonomial I d, scaleFactor t j.1) * matParHom ε₁ ε₃ (t * c) (discriminant I d)) := by
    rw [matParHom_discriminant, matParHom_discriminant, ← Matrix.det_mul_row, ← Matrix.det_mul_column]
    exact congrArg Matrix.det (Matrix.ext fun i j => (pairing_rescale ht h₃ _ _).trans (mul_assoc _ _ _))
  rw [h, mul_eq_zero, mul_eq_zero, or_iff_right (Finset.prod_ne_zero_iff.mpr fun _ _ => scaleFactor_ne_zero ht _),
    or_iff_right (Finset.prod_ne_zero_iff.mpr fun _ _ => scaleFactor_ne_zero ht _)]

/-- **The discriminant for `ε₁ = 1`** is a polynomial in `ε₃` and `c` different from zero. -/
theorem discriminant_one_ne_zero (d : ℕ) :
    matParHom 1 (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) (MvPolynomial.X 1) (discriminant I d) ≠ 0 := fun h => by
  -- let `g` and `q` be independent variables, and compare the points `(1, 1/g, g q)` and `(g, 1, q)`
  let P := MvPolynomial (Fin 2) ℚ
  let F := FractionRing P
  let g : F := algebraMap P F (MvPolynomial.X 0)
  let q : F := algebraMap P F (MvPolynomial.X 1)
  have hg : g ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective P F)).mpr (MvPolynomial.X_ne_zero _)
  have h1 := congrArg (MvPolynomial.aeval ![g⁻¹ * 1, g * q] : P →ₐ[ℚ] F).toRingHom h
  rw [map_zero, map_matParHom] at h1
  have h2 : matParHom (g⁻¹ * g) (g⁻¹ * 1) (g * q) (discriminant I d) = 0 := by
    rw [inv_mul_cancel₀ hg]
    simpa using h1
  rw [discriminant_rescale (inv_ne_zero hg) one_ne_zero, inv_mul_cancel_left₀ hg] at h2
  have h3 : matParHom (MvPolynomial.X 0 : P) 1 (MvPolynomial.X 1) (discriminant I d) = 0 :=
    IsFractionRing.injective P F (by rw [map_matParHom, map_one, map_zero]; exact h2)
  -- then put `g = 0`
  have h4 := congrArg (MvPolynomial.aeval ![0, Polynomial.X] : P →ₐ[ℚ] ℚ[X]).toRingHom h3
  rw [map_zero, map_matParHom] at h4
  exact discriminant_linear_ne_zero (I := I) d (by simpa using h4)

end DiscriminantRescale

/-! ### Null vectors of all weights -/

/-- **No null vectors.** If multiplication by the values of all discriminants is injective on `R`, then zero is the only
null vector. -/
theorem eq_zero_of_mem_rad (hd : ∀ d, IsSMulRegular R (matParHom ε₁ ε₃ c (discriminant I d)))
    {x : MatW1Inf I R ε₁ ε₃ c} (h : x ∈ rad (vacExp I ε₁ ε₃ c)) : x = 0 :=
  -- the null vectors are a graded subspace, and its components are zero
  have h1 : (⨆ d, rad (vacExp I ε₁ ε₃ c) ⊓ (NonnegWeights.ofGrading (weightGrading_cftType I ε₁ ε₃ c)).wt d) ≤ ⊥ :=
    iSup_le fun d _ hy => (Submodule.mem_bot R).mpr (eq_zero_of_mem_rad_of_mem_wt (hd d) hy.2 hy.1)
  (Submodule.mem_bot R).mp (h1 ((NonnegWeights.ofGrading (weightGrading_cftType I ε₁ ε₃ c)).rad_le_iSup
    (fun _ h _ => vacExp_eq_zero_of_mem_wt (Nat.cast_ne_zero.mpr h)) h))

/-- **No null vectors for algebraically independent parameters.** If `R` is a domain and the homomorphism
`ℚ[ε₁, ε₃, c] → R` is injective, then zero is the only null vector. -/
theorem eq_zero_of_mem_rad_of_injective [IsDomain R] (hinj : Function.Injective (matParHom ε₁ ε₃ c))
    {x : MatW1Inf I R ε₁ ε₃ c} (h : x ∈ rad (vacExp I ε₁ ε₃ c)) : x = 0 :=
  eq_zero_of_mem_rad (fun d => (isRegular_iff_ne_zero.mpr
    ((map_ne_zero_iff _ hinj).mpr (discriminant_ne_zero d))).left.isSMulRegular) h

/-! ### Ideals -/

/-- An **ideal** of `W_{1+∞}` with matrix coefficients: a subspace that is stable under all operators `a₍ₙ₎`. If `ε₂`
is a unit, then the derivative is one of these operators, and the ideals are two-sided (`IsIdeal.prod_right`). -/
def IsIdeal (J : Submodule R (MatW1Inf I R ε₁ ε₃ c)) : Prop :=
  ∀ (a : MatW1Inf I R ε₁ ε₃ c) (n : ℤ) (x : MatW1Inf I R ε₁ ε₃ c), x ∈ J → prod (𝕜 := R) n a x ∈ J

variable (I ε₁ ε₃ c) in
/-- The null vectors form an ideal. -/
theorem rad_isIdeal : IsIdeal (rad (vacExp I ε₁ ε₃ c)) := fun a n _ hx => prod_mem_rad_left hx a n

namespace IsIdeal

variable {J : Submodule R (MatW1Inf I R ε₁ ε₃ c)} (hJ : IsIdeal J)
include hJ

/-- An ideal that contains the vacuum is the whole algebra. -/
theorem eq_top (hvac : vac (𝕜 := R) ∈ J) : J = ⊤ := eq_top_iff.mpr fun x _ => by
  have h := hJ x (-1) _ hvac
  rwa [prod_vac_neg_one] at h

/-- If `ε₂` is a unit, then ideals are two-sided: they contain `x₍ₙ₎a` with `x`. -/
theorem prod_right {e : R} (he : eps₂ I ε₁ ε₃ * e = 1) {x : MatW1Inf I R ε₁ ε₃ c} (hx : x ∈ J)
    (a : MatW1Inf I R ε₁ ε₃ c) (n : ℤ) : prod (𝕜 := R) n x a ∈ J := by
  have h : ∀ (k : ℕ) (y : MatW1Inf I R ε₁ ε₃ c), y ∈ J → (T (𝕜 := R))^[k] y ∈ J := fun k y hy => by
    induction k with
    | zero => exact hy
    | succ k ih =>
      rw [Function.iterate_succ_apply', ← (virasoro c he).L_neg_one_eq_T]
      exact hJ _ _ _ ih
  rw [skew_formula]
  exact finiteSum_mem _ fun j => J.smul_mem _ (h _ _ (hJ _ _ _ hx))

end IsIdeal

/-- For `ε₂ = 0` the trace current commutes with all fields, and so it is a null vector. -/
theorem traceCurrent_mem_rad (he : eps₂ I ε₁ ε₃ = 0) :
    traceCurrent (gen ε₁ ε₃ c) ∈ rad (vacExp I ε₁ ε₃ c) := by
  have he' : ε₃ + Fintype.card I * ε₁ = 0 := by
    rw [eps₂, neg_eq_zero, add_comm] at he
    exact he
  have H := gen_matrixOPE (I := I) (ε₁ := ε₁) (ε₃ := ε₃) (c := c)
  have h0 : ∀ (i : ℕ × I × I) (n : ℕ),
      prod (𝕜 := R) (n : ℤ) (traceCurrent (gen ε₁ ε₃ c)) (matGen (gen ε₁ ε₃ c) i) = 0 := by
    rintro ⟨s, a, b⟩ n
    rcases n with _ | n
    · exact H.trace_zero s a b
    · rcases lt_trichotomy n s with h | rfl | h
      · obtain ⟨r, rfl⟩ : ∃ r, s = r + n + 1 := ⟨s - n - 1, by omega⟩
        exact (H.trace_succ r n a b).trans (by rw [he', zero_mul, zero_mul, zero_smul])
      · exact (H.trace_top n a b).trans (by simp only [he', zero_mul, zero_smul])
      · exact H.trace_gt (by omega) a b
  have h1 := allWords_le_carrier (commutantOf R (traceCurrent (gen (I := I) ε₁ ε₃ c))) h0
  refine mem_rad_of_left vacExp_T fun b n => ?_
  rcases lt_or_ge n 0 with hn | hn
  · obtain ⟨r, rfl⟩ : ∃ r : ℕ, n = -1 - (r : ℤ) := ⟨(-1 - n).toNat, by omega⟩
    rw [traceCurrent, map_sum, LinearMap.sum_apply, map_sum]
    exact Finset.sum_eq_zero fun a _ => vacExp_gen 0 a a r b
  · lift n to ℕ using hn
    have h2 : b ∈ allWords R (matGen (gen ε₁ ε₃ c)) := allWords_gen (I := I) ε₁ ε₃ c ▸ Submodule.mem_top
    rw [h1 h2 n, map_zero]

/-! ### Simplicity -/

section Field

variable {𝕜 : Type*} [Field 𝕜] [Algebra ℚ 𝕜] {ε₁ ε₃ c : 𝕜}

omit [DecidableEq I] [Nontrivial I] in
/-- Over a field the trace current is not zero, if there is at least one matrix index. -/
private theorem traceCurrent_ne_zero [Nonempty I] : traceCurrent (gen (I := I) ε₁ ε₃ c) ≠ 0 := fun h => by
  obtain ⟨a⟩ := ‹Nonempty I›
  have hinj : Function.Injective fun a : I => ({((0, a, a), 0)} : MatMonomial I) := fun a b hab => by simpa using hab
  exact one_ne_zero (Fintype.linearIndependent_iff.mp
    ((basis (R := 𝕜) (ε₁ := ε₁) (ε₃ := ε₃) (c := c)).linearIndependent.comp _ hinj) (fun _ => 1)
      (by simpa [traceCurrent, gen] using h) a)

/-- Over a field the vacuum is not a null vector. -/
theorem vac_notMem_rad : vac (𝕜 := 𝕜) ∉ rad (vacExp I ε₁ ε₃ c) := fun h => by
  have h1 := apply_eq_zero_of_mem_rad h
  rw [vacExp_vac] at h1
  exact one_ne_zero h1

/-- **The null vectors form the largest proper ideal**, if `ε₂ ≠ 0`. -/
theorem IsIdeal.le_rad (he : eps₂ I ε₁ ε₃ ≠ 0) {J : Submodule 𝕜 (MatW1Inf I 𝕜 ε₁ ε₃ c)} (hJ : IsIdeal J)
    (hvac : vac (𝕜 := 𝕜) ∉ J) : J ≤ rad (vacExp I ε₁ ε₃ c) :=
  le_rad_of_conformal (weightGrading_cftType I ε₁ ε₃ c) (fun _ hd _ => vacExp_eq_zero_of_mem_wt hd)
    (fun _ _ hx => (weightGrading_isCompatible (virasoro_prod_one c (mul_inv_cancel₀ he))).mode_zero hx) hJ hvac

variable (I ε₁ ε₃ c) in
/-- The algebra is **simple**: it has no ideals except zero and the whole algebra. -/
def IsSimple : Prop := ∀ J : Submodule 𝕜 (MatW1Inf I 𝕜 ε₁ ε₃ c), IsIdeal J → J = ⊥ ∨ J = ⊤

/-- **The algebra is simple if and only if zero is its only null vector**, for all parameters in a field. -/
theorem isSimple_iff : IsSimple I ε₁ ε₃ c ↔ ∀ x ∈ rad (vacExp I ε₁ ε₃ c), x = 0 := by
  refine ⟨fun h x hx => ?_, fun h J hJ => ?_⟩
  · rcases h _ (rad_isIdeal I ε₁ ε₃ c) with h1 | h1
    · rwa [h1, Submodule.mem_bot] at hx
    · exact absurd (h1 ▸ Submodule.mem_top) (vac_notMem_rad (ε₁ := ε₁) (ε₃ := ε₃) (c := c))
  · by_cases hvac : vac (𝕜 := 𝕜) ∈ J
    · exact Or.inr (hJ.eq_top hvac)
    · refine Or.inl (eq_bot_iff.mpr fun x hx => (Submodule.mem_bot 𝕜).mpr (h x ?_))
      exact le_rad_of_cftType (weightGrading_cftType I ε₁ ε₃ c) (fun _ hd _ => vacExp_eq_zero_of_mem_wt hd)
        (fun y hy => h y hy ▸ zero_mem J) hJ hvac hx

/-- For `ε₂ = 0` the algebra is not simple: the trace current is a null vector different from zero. -/
theorem not_isSimple (he : eps₂ I ε₁ ε₃ = 0) : ¬ IsSimple I ε₁ ε₃ c := fun h =>
  traceCurrent_ne_zero (isSimple_iff.mp h _ (traceCurrent_mem_rad he))

/-- The algebra is simple at parameters in a field where no discriminant vanishes. -/
theorem isSimple_of_discriminant (h : ∀ d, matParHom ε₁ ε₃ c (discriminant I d) ≠ 0) : IsSimple I ε₁ ε₃ c :=
  isSimple_iff.mpr fun _ => eq_zero_of_mem_rad fun d => (isRegular_iff_ne_zero.mpr (h d)).left.isSMulRegular

/-- **Simplicity for generic parameters.** Let `ε₃/ε₁` and `ε₁c` be algebraically independent over `ℚ`; in particular
`ε₁ ≠ 0`. Then the algebra is simple. -/
theorem isSimple_of_algebraicIndependent (h : AlgebraicIndependent ℚ ![ε₃ / ε₁, ε₁ * c]) : IsSimple I ε₁ ε₃ c := by
  have h₁ : ε₁ ≠ 0 := fun h0 => h.ne_zero 0 (by simp [h0])
  refine isSimple_of_discriminant fun d h1 => discriminant_one_ne_zero (I := I) d (h.eq_zero_of_aeval_eq_zero _ ?_)
  have h2 := discriminant_rescale (I := I) (ε₁ := 1) (ε₃ := ε₃ / ε₁) (c := c) h₁ (h.ne_zero 0) d
  rw [mul_one, mul_div_cancel₀ _ h₁] at h2
  refine (map_matParHom (MvPolynomial.aeval ![ε₃ / ε₁, ε₁ * c] : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] 𝕜).toRingHom
    _).trans (Eq.trans ?_ (h2.mp h1))
  simp

/-- The algebra is simple if `ε₁, ε₃, c` are algebraically independent over `ℚ`, that is, if the homomorphism
`ℚ[ε₁, ε₃, c] → 𝕜` is injective. -/
theorem isSimple_of_injective (h : Function.Injective (matParHom ε₁ ε₃ c)) : IsSimple I ε₁ ε₃ c :=
  isSimple_of_discriminant fun d => (map_ne_zero_iff _ h).mpr (discriminant_ne_zero d)

/-- **Simplicity at `ε₁ = 0`.** If `ε₃c` is transcendental over `ℚ`, then the algebra for `ε₁ = 0` is simple. -/
theorem isSimple_of_transcendental (h : Transcendental ℚ (ε₃ * c)) : IsSimple I 0 ε₃ c := by
  have h₃ : ε₃ ≠ 0 := left_ne_zero_of_mul h.ne_zero
  refine isSimple_of_discriminant fun d h1 => discriminant_linear_ne_zero (I := I) d
    (transcendental_iff_injective.mp h ?_)
  have h2 := discriminant_rescale (I := I) (ε₁ := 0) (ε₃ := 1) (c := c) h₃ one_ne_zero d
  rw [mul_zero, mul_one] at h2
  rw [map_zero]
  refine (map_matParHom (Polynomial.aeval (ε₃ * c) : ℚ[X] →ₐ[ℚ] 𝕜).toRingHom _).trans (Eq.trans ?_ (h2.mp h1))
  simp

/-! ### The simple quotient -/

variable (I) in
/-- The quotient of the algebra by its null vectors. It is simple (`simpleQuotient_simple`). If `ε₂ ≠ 0`, it is the only
simple quotient, because the null vectors are the largest proper ideal. -/
abbrev SimpleQuotient (ε₁ ε₃ c : 𝕜) : Type _ := NullQuotient (χ := vacExp I ε₁ ε₃ c) vacExp_T

/-- **The quotient by the null vectors is simple**: a subspace that is stable under all operators `a₍ₙ₎` is zero or the
whole quotient. -/
theorem simpleQuotient_simple {J : Submodule 𝕜 (SimpleQuotient I ε₁ ε₃ c)}
    (hJ : ∀ (a : SimpleQuotient I ε₁ ε₃ c) (n : ℤ), ∀ x ∈ J, prod (𝕜 := 𝕜) n a x ∈ J) : J = ⊥ ∨ J = ⊤ :=
  nullQuotient_simple (weightGrading_cftType I ε₁ ε₃ c) (fun _ hd _ => vacExp_eq_zero_of_mem_wt hd) vacExp_T hJ

end Field

end MatW1Inf

end RectangularW
