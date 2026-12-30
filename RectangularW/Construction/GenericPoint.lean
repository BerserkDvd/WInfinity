module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.Localization.Away.Basic

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# The ring of the points `c = L/ε₁`

`GenRing` is the ring `ℚ[ε₁, ε₁⁻¹, ε₃]`. A pair of a unit `ε₁` and an element `ε₃` of a commutative `ℚ`-algebra `R` is
the same as a homomorphism `GenRing → R` (`GenRing.hom`). So identities for the matrix Miura operator with `α = ε₃/ε₁`
have to be checked only over this ring.

For every number `L` a polynomial in the parameters `ε₁, ε₃, c` has a value in `GenRing` at `c = L/ε₁` (`genPt`). These
values determine the polynomial (`eq_zero_of_genPt`), and they detect divisibility by `ε₃` (`dvd_of_genPt`). So an
identity between polynomials in the parameters can be proved for the Miura operators with `L` factors, `L ≥ L₀`, and a
factor `ε₃` can be recognized there.

*Proof.* A polynomial in `ε₁`, `ε₃`, `c` is a polynomial in `c` with coefficients in the domain `GenRing`. If it is not
zero, it has only finitely many zeros, but the points `L/ε₁` are different from each other. For the second statement one
applies the first one to the polynomial with `ε₃ = 0`.
-/

@[expose] public section

noncomputable section

namespace RectangularW

/-! ### Polynomials that vanish at the multiples of an element -/

section Multiples

variable {A F : Type*} [CommRing A] [CommRing F] [IsDomain F] [Algebra ℚ F] {e : F}

/-- The multiples `L e` of an element `e ≠ 0` of a domain that contains `ℚ` are different from each other. -/
theorem natCast_mul_injective (he : e ≠ 0) : Function.Injective fun L : ℕ => (L : F) * e := fun _ _ h =>
  have := algebraRat.charZero F
  Nat.cast_injective (mul_right_cancel₀ he h)

/-- Let `j : A → F` be an injective homomorphism to a domain that contains `ℚ`, and `e ≠ 0`. A polynomial with
coefficients in `A` that vanishes at the points `L e` for all large `L` is zero. -/
theorem eq_zero_of_eval₂_natCast_mul {j : A →+* F} (hj : Function.Injective j) (he : e ≠ 0) {p : Polynomial A} (L₀ : ℕ)
    (h : ∀ L : ℕ, L₀ ≤ L → p.eval₂ j (L * e) = 0) : p = 0 := by
  refine (Polynomial.map_eq_zero_iff hj).mp (Polynomial.eq_zero_of_infinite_isRoot _
    (((Set.Ici_infinite L₀).image (natCast_mul_injective he).injOn).mono ?_))
  rintro _ ⟨L, hL, rfl⟩
  exact (Polynomial.eval_map _ _).trans (h L hL)

end Multiples

/-! ### The ring `ℚ[ε₁, ε₁⁻¹, ε₃]` -/

/-- The ring `ℚ[ε₁, ε₁⁻¹, ε₃]`. -/
abbrev GenRing : Type := Localization.Away (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ)

namespace GenRing

/-- The unit `ε₁`. -/
def eps₁ : GenRing := algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X 0)

/-- The parameter `ε₃`. -/
def eps₃ : GenRing := algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X 1)

/-- The inverse of `ε₁`. -/
def inv : GenRing := IsLocalization.Away.invSelf (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ)

/-- The element `inv` is the inverse of `ε₁`. -/
theorem eps₁_mul_inv : eps₁ * inv = 1 := IsLocalization.Away.mul_invSelf _

/-- The parameter `ε₁` is a unit. -/
theorem isUnit_eps₁ : IsUnit eps₁ := .of_mul_eq_one _ eps₁_mul_inv

/-- `α = ε₃/ε₁`. -/
theorem eps₁_mul_alpha : eps₁ * (eps₃ * inv) = eps₃ := by
  rw [mul_left_comm, eps₁_mul_inv, mul_one]

/-- `c = L/ε₁`. -/
theorem eps₁_mul_charge (L : ℕ) : eps₁ * (L * inv) = L := by
  rw [mul_left_comm, eps₁_mul_inv, mul_one]

variable {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ e : R}

/-- The homomorphism from `ℚ[ε₁, ε₁⁻¹, ε₃]` with given values of `ε₁` and `ε₃`. -/
def hom (he : ε₁ * e = 1) (ε₃ : R) : GenRing →+* R :=
  IsLocalization.Away.lift (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ)
    (g := MvPolynomial.eval₂Hom (algebraMap ℚ R) ![ε₁, ε₃])
    (by rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]; exact .of_mul_eq_one _ he)

/-- The value of `ε₁`. -/
@[simp] theorem hom_eps₁ (he : ε₁ * e = 1) (ε₃ : R) : hom he ε₃ eps₁ = ε₁ := by
  rw [hom, eps₁, IsLocalization.Away.lift_eq, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]; rfl

/-- The value of `ε₃`. -/
@[simp] theorem hom_eps₃ (he : ε₁ * e = 1) (ε₃ : R) : hom he ε₃ eps₃ = ε₃ := by
  rw [hom, eps₃, IsLocalization.Away.lift_eq, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]; rfl

/-- The value of the inverse of `ε₁`. -/
@[simp] theorem hom_inv (he : ε₁ * e = 1) (ε₃ : R) : hom he ε₃ inv = e := by
  have h := congrArg (hom he ε₃) eps₁_mul_inv
  rw [map_mul, hom_eps₁, map_one] at h
  calc hom he ε₃ inv = (ε₁ * e) * hom he ε₃ inv := by rw [he, one_mul]
    _ = e * (ε₁ * hom he ε₃ inv) := by ring
    _ = e := by rw [h, mul_one]

/-- The ring `ℚ[ε₁, ε₁⁻¹, ε₃]` is a domain. -/
instance : IsDomain GenRing := Localization.Away.isDomain (MvPolynomial.X_ne_zero 0)

/-- The polynomials in `ε₁`, `ε₃` form a subring of `ℚ[ε₁, ε₁⁻¹, ε₃]`. -/
theorem algebraMap_injective : Function.Injective (algebraMap (MvPolynomial (Fin 2) ℚ) GenRing) :=
  IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors (MvPolynomial.X_ne_zero 0))

/-- `ε₃` is not a zero divisor. -/
theorem eps₃_ne_zero : eps₃ ≠ 0 := (map_ne_zero_iff _ algebraMap_injective).mpr (MvPolynomial.X_ne_zero 1)

/-- The points `L/ε₁` are different from each other. -/
theorem natCast_mul_inv_injective : Function.Injective fun L : ℕ => (L : GenRing) * inv :=
  natCast_mul_injective (right_ne_zero_of_mul_eq_one eps₁_mul_inv)

end GenRing

/-! ### Values of polynomials in the parameters -/

/-- The value of a polynomial in `ε₁ = X₀`, `ε₃ = X₁`, `c = X₂` at `c = L/ε₁`. -/
def genPt (L : ℕ) : MvPolynomial (Fin 3) ℚ →+* GenRing :=
  MvPolynomial.eval₂Hom (algebraMap ℚ GenRing) ![GenRing.eps₁, GenRing.eps₃, L * GenRing.inv]

/-- The value of `ε₁` at a point. -/
@[simp] theorem genPt_X_zero (L : ℕ) : genPt L (MvPolynomial.X 0) = GenRing.eps₁ := MvPolynomial.eval₂Hom_X' _ _ 0

/-- The value of `ε₃` at a point. -/
@[simp] theorem genPt_X_one (L : ℕ) : genPt L (MvPolynomial.X 1) = GenRing.eps₃ := MvPolynomial.eval₂Hom_X' _ _ 1

/-- The value of `c` at a point is `L/ε₁`. -/
@[simp] theorem genPt_X_two (L : ℕ) : genPt L (MvPolynomial.X 2) = L * GenRing.inv := MvPolynomial.eval₂Hom_X' _ _ 2

/-- Two ring homomorphisms on the polynomials in the parameters are equal if they agree on the three parameters. -/
private theorem hom_ext {A : Type*} [Ring A] {f g : MvPolynomial (Fin 3) ℚ →+* A} (h0 : f (.X 0) = g (.X 0))
    (h1 : f (.X 1) = g (.X 1)) (h2 : f (.X 2) = g (.X 2)) : f = g :=
  MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) fun i => by fin_cases i; exacts [h0, h1, h2]

/-- **Polynomials in the parameters are determined by their values at `c = L/ε₁`** for large `L`. -/
theorem eq_zero_of_genPt {p : MvPolynomial (Fin 3) ℚ} (L₀ : ℕ) (h : ∀ L, L₀ ≤ L → genPt L p = 0) : p = 0 := by
  -- `φ p` is `p` as a polynomial in `c` with coefficients in `ℚ[ε₁, ε₃]`, and `ψ` is the inverse of this map
  let φ : MvPolynomial (Fin 3) ℚ →+* Polynomial (MvPolynomial (Fin 2) ℚ) :=
    MvPolynomial.eval₂Hom (algebraMap ℚ _) ![.C (.X 0), .C (.X 1), .X]
  let ψ : Polynomial (MvPolynomial (Fin 2) ℚ) →+* MvPolynomial (Fin 3) ℚ :=
    Polynomial.eval₂RingHom (MvPolynomial.eval₂Hom MvPolynomial.C ![.X 0, .X 1]) (.X 2)
  have hψ : ψ.comp φ = .id _ := hom_ext (by simp [φ, ψ]) (by simp [φ, ψ]) (by simp [φ, ψ])
  have hφ (L : ℕ) : (Polynomial.eval₂RingHom (algebraMap _ GenRing) (L * GenRing.inv)).comp φ = genPt L :=
    hom_ext (by simp [φ, GenRing.eps₁]) (by simp [φ, GenRing.eps₃]) (by simp [φ])
  have h0 : φ p = 0 := eq_zero_of_eval₂_natCast_mul GenRing.algebraMap_injective
    (right_ne_zero_of_mul_eq_one GenRing.eps₁_mul_inv) L₀ fun L hL => (RingHom.congr_fun (hφ L) p).trans (h L hL)
  exact (RingHom.congr_fun hψ p).symm.trans (by rw [RingHom.comp_apply, h0, map_zero])

/-- The point `ε₃ = 0`. -/
def genZero : GenRing →+* GenRing := GenRing.hom GenRing.eps₁_mul_inv 0

/-- **Divisibility by `ε₃`** can be checked on the values at `c = L/ε₁` and `ε₃ = 0` for large `L`. -/
theorem dvd_of_genPt {p : MvPolynomial (Fin 3) ℚ} (L₀ : ℕ) (h : ∀ L, L₀ ≤ L → genZero (genPt L p) = 0) :
    MvPolynomial.X 1 ∣ p := by
  -- the polynomial with `ε₃ = 0` is zero, and it is equal to `p` modulo `ε₃`
  let σ : MvPolynomial (Fin 3) ℚ →+* MvPolynomial (Fin 3) ℚ := MvPolynomial.eval₂Hom MvPolynomial.C ![.X 0, 0, .X 2]
  have hσ (L : ℕ) : (genPt L).comp σ = genZero.comp (genPt L) :=
    hom_ext (by simp [σ, genZero]) (by simp [σ, genZero]) (by simp [σ, genZero])
  have h0 : σ p = 0 := eq_zero_of_genPt L₀ fun L hL => (RingHom.congr_fun (hσ L) p).trans (h L hL)
  have h1 : (Ideal.Quotient.mk (Ideal.span {(.X 1 : MvPolynomial (Fin 3) ℚ)})).comp σ = Ideal.Quotient.mk _ :=
    hom_ext (by simp [σ]) (by simp [σ]) (by simp [σ])
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, ← h1, RingHom.comp_apply, h0, map_zero]

end RectangularW
