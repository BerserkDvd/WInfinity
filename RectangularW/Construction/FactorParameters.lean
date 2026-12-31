module

public import RectangularW.Construction.GenericPoint
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Regular.IsSMulRegular

/-!
# The parameters of a tensor product of three factors

`MatPar₃` is the polynomial ring `ℚ[ε₁, ε₃, c₀, c₁, c₂]`, with one parameter `cᵢ` for each factor of a tensor product.
Five elements of a commutative `ℚ`-algebra `R` are the same as a homomorphism `MatPar₃ → R` (`MatPar₃.hom`). Numbers
`L₀, L₁, L₂` define the point `cᵢ = Lᵢ/ε₁` with values in `ℚ[ε₁, ε₁⁻¹, ε₃]` (`MatPar₃.valueAt`), which belongs to the
Miura operators with `Lᵢ` factors. A polynomial that vanishes at these points for all large `Lᵢ` is zero
(`MatPar₃.eq_zero_of_valueAt`). So an identity between polynomials in the parameters can be checked at these points.
The parameter `ε₃` is not a zero divisor (`MatPar₃.isSMulRegular_e₃`).
-/

@[expose] public section

noncomputable section

namespace RectangularW

/-- The parameter of a tensor product at the points: `ε₁(L/ε₁ + L'/ε₁) = L + L'`. -/
theorem GenRing.eps₁_mul_add_charge (L L' : ℕ) :
    GenRing.eps₁ * (L * GenRing.inv + L' * GenRing.inv) = ((L + L' : ℕ) : GenRing) := by
  rw [mul_add, GenRing.eps₁_mul_charge, GenRing.eps₁_mul_charge, Nat.cast_add]

/-- The polynomial ring `ℚ[ε₁, ε₃, c₀, c₁, c₂]`: the parameters `ε₁`, `ε₃` and one parameter `c` for each of the three
factors of a tensor product. -/
def MatPar₃ : Type := MvPolynomial (Fin 3) (MvPolynomial (Fin 2) ℚ)

namespace MatPar₃

open Filter

instance : CommRing MatPar₃ := inferInstanceAs (CommRing (MvPolynomial (Fin 3) (MvPolynomial (Fin 2) ℚ)))

instance : Algebra ℚ MatPar₃ := inferInstanceAs (Algebra ℚ (MvPolynomial (Fin 3) (MvPolynomial (Fin 2) ℚ)))

/-- The parameter `ε₁`. -/
def e₁ : MatPar₃ := MvPolynomial.C (MvPolynomial.X 0)

/-- The parameter `ε₃`. -/
def e₃ : MatPar₃ := MvPolynomial.C (MvPolynomial.X 1)

/-- The parameter `c` of the factor `i`. -/
def c (i : Fin 3) : MatPar₃ := MvPolynomial.X i

section Hom

variable {R : Type*} [CommRing R] [Algebra ℚ R] (ε₁ ε₃ : R) (x : Fin 3 → R)

/-- Specialization of the parameters: the homomorphism `ℚ[ε₁, ε₃, c₀, c₁, c₂] → R` with given values. -/
def hom : MatPar₃ →+* R := MvPolynomial.eval₂Hom (MvPolynomial.eval₂Hom (algebraMap ℚ R) ![ε₁, ε₃]) x

/-- The value of `ε₁` under the specialization. -/
theorem hom_e₁ : hom ε₁ ε₃ x e₁ = ε₁ :=
  (MvPolynomial.eval₂Hom_C _ _ _).trans (MvPolynomial.eval₂Hom_X' _ _ 0)

/-- The value of `ε₃` under the specialization. -/
theorem hom_e₃ : hom ε₁ ε₃ x e₃ = ε₃ :=
  (MvPolynomial.eval₂Hom_C _ _ _).trans (MvPolynomial.eval₂Hom_X' _ _ 1)

/-- The values of the parameters `cᵢ` under the specialization. -/
theorem hom_c (i : Fin 3) : hom ε₁ ε₃ x (c i) = x i := MvPolynomial.eval₂Hom_X' _ _ i

end Hom

/-- The value of a polynomial at the point `cᵢ = Lᵢ/ε₁`, in the ring `ℚ[ε₁, ε₁⁻¹, ε₃]`. -/
def valueAt (L : Fin 3 → ℕ) : MatPar₃ →+* GenRing :=
  MvPolynomial.eval₂Hom (algebraMap (MvPolynomial (Fin 2) ℚ) GenRing) fun i => L i * GenRing.inv

/-- The value of `ε₁` at every point is the variable `ε₁`. -/
theorem valueAt_e₁ (L : Fin 3 → ℕ) : valueAt L e₁ = GenRing.eps₁ := MvPolynomial.eval₂Hom_C _ _ _

/-- The value of `ε₃` at every point is the variable `ε₃`. -/
theorem valueAt_e₃ (L : Fin 3 → ℕ) : valueAt L e₃ = GenRing.eps₃ := MvPolynomial.eval₂Hom_C _ _ _

/-- The value of `cᵢ` is `Lᵢ/ε₁`. -/
theorem valueAt_c (L : Fin 3 → ℕ) (i : Fin 3) : valueAt L (c i) = L i * GenRing.inv :=
  MvPolynomial.eval₂Hom_X' _ _ i

/-- **Polynomials in the parameters are determined by their values at the points** `cᵢ = Lᵢ/ε₁` for large `Lᵢ`. -/
theorem eq_zero_of_valueAt {p : MatPar₃} (h : ∀ᶠ L in atTop, valueAt L p = 0) : p = 0 := by
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp h
  -- the elements `L/ε₁` are different from each other
  refine (map_eq_zero_iff (MvPolynomial.map (algebraMap (MvPolynomial (Fin 2) ℚ) GenRing))
    (MvPolynomial.map_injective _ GenRing.algebraMap_injective)).mp
    (MvPolynomial.funext_set (fun i => (fun L : ℕ => (L : GenRing) * GenRing.inv) '' Set.Ici (L₀ i))
      (fun i => (Set.Ici_infinite _).image GenRing.natCast_mul_inv_injective.injOn) fun x hx => ?_)
  choose L hL hx using fun i => hx i trivial
  rw [← funext hx]
  exact (MvPolynomial.eval_map _ _ _).trans ((hL₀ L hL).trans (map_zero _).symm)

/-- `ε₃` is not a zero divisor in the polynomial ring. -/
theorem isSMulRegular_e₃ : IsSMulRegular MatPar₃ e₃ := by
  have : IsDomain MatPar₃ := inferInstanceAs (IsDomain (MvPolynomial (Fin 3) (MvPolynomial (Fin 2) ℚ)))
  have h : e₃ ≠ 0 := fun h => GenRing.eps₃_ne_zero (by rw [← valueAt_e₃ 0, h, map_zero])
  exact fun _ _ h' => mul_left_cancel₀ h h'

end MatPar₃

end RectangularW
