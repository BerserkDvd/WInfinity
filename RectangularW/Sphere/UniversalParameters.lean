module

public import RectangularW.Construction.Parameters
public import RectangularW.Sphere.KindParameters
public import Mathlib.RingTheory.Localization.FractionRing

import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Universal parameters for the two Miura operators

The closed formulas for the correlators of pairs of degenerate fields hold if all numbers `1 + λ - m`,
`m = 0, 1, 2, …`, are units, where `λ` are the exponents of the two kinds of Miura operators
(`RectangularW.Sphere.KindParameters`). Consequences of these formulas that are polynomial identities hold without this
condition. To see this, one uses that all parameters are the images of parameters in a subring of a field, in which the
numbers are different from zero.

* `MatW1Inf.exists_universalParameters`: **universal parameters.** Let `K` be an integer, and let `ε₁, ε₂, ε₃, c` be
  elements of a commutative `ℚ`-algebra with units `ε₂`, `ε₃` and `Kε₁ + ε₂ + ε₃ = 0`. They are the images of such
  parameters in a ring `S`, which is a subring of a field. In this field the numbers `1 + λ - m` are different from zero
  for both kinds.
* `exists_units_fractionRing`: in the field of rational functions of `ε₁, ε₃, c` the elements `ε₃` and
  `ε₂ = -(Kε₁ + ε₃)` are units.

*Proof.* The ring `S` is the ring of polynomials in `ε₁, ε₃, c`, with the inverses of `ε₃` and `ε₂ = -(Kε₁ + ε₃)`. It
has no zero divisors, and the field is its field of fractions. The numbers `1 + λ - m` are different from zero, because
they are at the point `ε₁ = 2`, `ε₃ = 1`, `c = 1/4`, where `ε₂ = -(2K + 1)` is an odd integer and the exponents are
`1/2` and `-1/(2(2K + 1))`.
-/

@[expose] public section

noncomputable section

namespace RectangularW

/-- The polynomial `ε₂ = -(Kε₁ + ε₃)` in the variables `ε₁, ε₃, c`. -/
private def polyEps₂ (K : ℤ) : MatPar := -(K * MatPar.e₁ + MatPar.e₃)

/-- The relation `Kε₁ + ε₂ + ε₃ = 0`. -/
private theorem polyEps₂_add (K : ℤ) : K * MatPar.e₁ + polyEps₂ K + MatPar.e₃ = 0 := by rw [polyEps₂]; ring

/-- The values of the polynomial `polyEps₂`. -/
private theorem matParHom_polyEps₂ {R : Type*} [CommRing R] [Algebra ℚ R] (K : ℤ) (ε₁ ε₃ c : R) :
    matParHom ε₁ ε₃ c (polyEps₂ K) = -(K * ε₁ + ε₃) := by
  rw [polyEps₂, map_neg, map_add, map_mul, map_intCast, matParHom_e₁, matParHom_e₃]

/-- **The field of rational functions of the parameters.** In the field of fractions of the ring of polynomials in the
variables `ε₁, ε₃, c` the elements `ε₃` and `ε₂ = -(Kε₁ + ε₃)` are units, for every integer `K`. -/
theorem exists_units_fractionRing (K : ℤ) : ∃ u₂ u₃ : (FractionRing MatPar)ˣ,
    algebraMap MatPar (FractionRing MatPar) MatPar.e₃ = u₃ ∧
      (K : FractionRing MatPar) * algebraMap MatPar (FractionRing MatPar) MatPar.e₁ + u₂ + u₃ = 0 := by
  let j := algebraMap MatPar (FractionRing MatPar)
  have h0 {x : MatPar} (hx : x ≠ 0) : j x ≠ 0 := (map_ne_zero_iff j (IsFractionRing.injective MatPar _)).mpr hx
  have h2 : polyEps₂ K ≠ 0 := fun h => by
    have h1 := congrArg (matParHom (0 : ℚ) (-1) 0) h
    rw [matParHom_polyEps₂, mul_zero, zero_add, neg_neg, map_zero] at h1
    exact one_ne_zero h1
  have h3 : MatPar.e₃ ≠ 0 := MvPolynomial.X_ne_zero 1
  refine ⟨.mk0 _ (h0 h2), .mk0 _ (h0 h3), rfl, ?_⟩
  change _ + j _ + j _ = 0
  rw [← map_intCast j, ← map_mul, ← map_add, ← map_add, polyEps₂_add, map_zero]

namespace MatW1Inf

variable {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ : R} {ε₂ ε₃ : Rˣ}

/-- All parameters are the images of parameters in a domain, for which the numbers `1 + λ - m` are not zero. -/
private theorem exists_parameters_domain {K : ℤ} (hε : (K : R) * ε₁ + ε₂ + ε₃ = 0) (c : R) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra ℚ S) (_ : IsDomain S) (f : S →+* R) (e₁ t : S) (e₂ e₃ : Sˣ),
      (K : S) * e₁ + e₂ + e₃ = 0 ∧ f e₁ = ε₁ ∧ f e₂ = ε₂ ∧ f e₃ = ε₃ ∧ f t = c ∧
        ∀ (k : Bool) (m : ℕ), 1 + kindExponent e₁ e₂ e₃ t k - m ≠ 0 := by
  let x : MatPar := polyEps₂ K * MatPar.e₃
  -- the value at the point `(2, 1, 1/4)`
  have hx : matParHom (2 : ℚ) 1 (1 / 4) x = -(2 * K + 1) := by
    rw [map_mul, matParHom_polyEps₂, matParHom_e₃]; ring
  have hodd : (-(2 * K + 1) : ℚ) ≠ 0 := by exact_mod_cast (by omega : -(2 * K + 1) ≠ 0)
  have hx0 : x ≠ 0 := fun h => hodd (by rw [← hx, h, map_zero])
  have hu := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away x) x
  rw [map_mul] at hu
  have h₂ := isUnit_of_mul_isUnit_left hu
  have h₃ := isUnit_of_mul_isUnit_right hu
  have hR : IsUnit (matParHom ε₁ (ε₃ : R) c x) := by
    rw [map_mul, matParHom_polyEps₂, matParHom_e₃, show -(K * ε₁ + ε₃) = (ε₂ : R) by linear_combination -hε]
    exact ε₂.isUnit.mul ε₃.isUnit
  refine ⟨Localization.Away x, inferInstance, inferInstance, Localization.Away.isDomain hx0,
    IsLocalization.Away.lift x hR, algebraMap _ _ MatPar.e₁, algebraMap _ _ MatPar.c, h₂.unit, h₃.unit, ?_, ?_, ?_, ?_,
    ?_, fun k m h => ?_⟩
  · rw [IsUnit.unit_spec, IsUnit.unit_spec, ← map_intCast (algebraMap MatPar (Localization.Away x)), ← map_mul,
      ← map_add, ← map_add, polyEps₂_add, map_zero]
  · rw [IsLocalization.Away.lift_eq, matParHom_e₁]
  · rw [IsUnit.unit_spec, IsLocalization.Away.lift_eq, matParHom_polyEps₂]
    linear_combination -hε
  · rw [IsUnit.unit_spec, IsLocalization.Away.lift_eq, matParHom_e₃]
  · rw [IsLocalization.Away.lift_eq, matParHom_c]
  · let g := IsLocalization.Away.lift (S := Localization.Away x) (g := matParHom (2 : ℚ) 1 (1 / 4)) x
      (by rw [hx]; exact hodd.isUnit)
    let q : ℚˣ := Units.mk0 _ hodd
    have h3 := map_kindExponent g (ε₂ := h₂.unit) (ε₃ := h₃.unit) (ε₁' := (2 : ℚ)) (ε₂' := q) (ε₃' := 1)
      (c' := 1 / 4) (by rw [IsLocalization.Away.lift_eq, matParHom_e₁])
      (by rw [IsUnit.unit_spec, IsLocalization.Away.lift_eq, matParHom_polyEps₂]
          change _ = -(2 * (K : ℚ) + 1); ring)
      (by rw [IsUnit.unit_spec, IsLocalization.Away.lift_eq, matParHom_e₃, Units.val_one])
      (by rw [IsLocalization.Away.lift_eq, matParHom_c]) k
    have h6 := congrArg g h
    rw [map_sub, map_add, map_one, map_natCast, h3, map_zero] at h6
    cases k with
    | true =>
      rw [kindExponent_true] at h6
      have h7 : (3 : ℚ) = 2 * m := by linarith
      have h8 : (3 : ℤ) = 2 * m := by exact_mod_cast h7
      omega
    | false =>
      have h7 : ((q⁻¹ : ℚˣ) : ℚ) * -(2 * K + 1) = 1 := q.inv_mul
      have h9 : kindExponent (2 : ℚ) q 1 (1 / 4) false = 1 / 2 * ((q⁻¹ : ℚˣ) : ℚ) := by
        rw [kindExponent, kindMass, ite_eq_right Bool.false_ne_true, Units.val_one]; ring
      rw [h9] at h6
      have h8 : (2 * (1 - m) * -(2 * K + 1) + 1 : ℚ) = 0 := by
        linear_combination 2 * (-(2 * K + 1)) * h6 - h7
      have h10 : 2 * (1 - (m : ℤ)) * -(2 * K + 1) + 1 = 0 := by exact_mod_cast h8
      have h11 : (2 : ℤ) ∣ 1 := ⟨(1 - m) * (2 * K + 1), by linear_combination h10⟩
      omega

/-- **Universal parameters.** Let `K` be an integer. All parameters `ε₁, ε₂, ε₃, c` with units `ε₂`, `ε₃` and
`Kε₁ + ε₂ + ε₃ = 0` are the images of such parameters in a commutative `ℚ`-algebra `S` under a homomorphism `f` of
rings. The ring `S` has an injective homomorphism `i` to a field `F`, and in this field the numbers `1 + λ - m`,
`m = 0, 1, 2, …`, are different from zero for both kinds. -/
theorem exists_universalParameters {K : ℤ} (hε : (K : R) * ε₁ + ε₂ + ε₃ = 0) (c : R) :
    ∃ (S F : Type) (_ : CommRing S) (_ : Algebra ℚ S) (_ : Field F) (_ : Algebra ℚ F) (f : S →+* R) (i : S →+* F)
      (e₁ t : S) (e₂ e₃ : Sˣ), (K : S) * e₁ + e₂ + e₃ = 0 ∧ f e₁ = ε₁ ∧ f e₂ = ε₂ ∧ f e₃ = ε₃ ∧ f t = c ∧
        Function.Injective i ∧ (K : F) * i e₁ + Units.map i.toMonoidHom e₂ + Units.map i.toMonoidHom e₃ = 0 ∧
          ∀ (k : Bool) (m : ℕ),
            IsUnit (1 + kindExponent (i e₁) (Units.map i.toMonoidHom e₂) (Units.map i.toMonoidHom e₃) (i t) k - m) := by
  obtain ⟨S, _, _, _, f, e₁, t, e₂, e₃, h, h₁, h₂, h₃, hc, h0⟩ := exists_parameters_domain hε c
  let i := algebraMap S (FractionRing S)
  have hi : Function.Injective i := IsFractionRing.injective S _
  refine ⟨S, FractionRing S, inferInstance, inferInstance, inferInstance, inferInstance, f, i, e₁, t, e₂, e₃, h, h₁, h₂,
    h₃, hc, hi, ?_, fun k m => ?_⟩
  · have h' := congrArg i h
    rwa [map_add, map_add, map_mul, map_intCast, map_zero] at h'
  · rw [isUnit_iff_ne_zero, ← map_kindExponent (ε₂ := e₂) (ε₃ := e₃) i rfl rfl rfl rfl, ← map_natCast i, ← map_one i,
      ← map_add, ← map_sub]
    exact (map_ne_zero_iff i hi).mpr (h0 k m)

end MatW1Inf

end RectangularW
