module

public import VertexAlgebraTools.Series.HahnLocalization

/-!
# Faithfulness of Laurent expansion

Multiplication by a coordinate shifts its Laurent exponent by one. Hence all polynomial
coefficients can be recovered, even over rings with zero divisors. This also proves
injectivity for every localization to which the expansion extends.

*Source.* For complex coefficients and all nonzero polynomials as denominators the injectivity is stated in H. Li,
arXiv:math/0404110, Adv. Math. 202 (2006), 232–286, (2.4).
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

variable {R : Type*} [CommRing R] {n : ℕ}

open Ser

private theorem coeff_polyExpand_monomial (d : Fin n →₀ ℕ) (r : R) (e : Fin n → ℤ) :
    coeff (polyExpand R n (MvPolynomial.monomial d r)) e =
      if (fun i => (d i : ℤ)) = e then r else 0 := by
  induction d using Finsupp.induction₂ generalizing e with
  | zero =>
    rw [← MvPolynomial.C_apply, polyExpand_C, ← mul_one (const R n r), coeff_const_mul, coeff_one]
    change r * (if e = 0 then 1 else 0) = if (0 : Fin n → ℤ) = e then r else 0
    rw [mul_ite, mul_one, mul_zero]
    exact if_congr eq_comm rfl rfl
  | add_single i k d _ hk ih =>
    clear hk
    induction k generalizing e with
    | zero => simpa using ih e
    | succ k h =>
      have step : d + Finsupp.single i (k + 1) = d + Finsupp.single i k + Finsupp.single i 1 := by
        rw [Finsupp.single_add, add_assoc]
      rw [step, MvPolynomial.monomial_add_single, pow_one, map_mul, polyExpand_X, mul_comm,
        coeff_x_mul, h]
      have shift (u : Fin n →₀ ℕ) :
          (fun j => ((u + Finsupp.single i 1 : Fin n →₀ ℕ) j : ℤ)) = (fun j => (u j : ℤ)) + Pi.single i 1 := by
        funext j
        by_cases hj : j = i
        · subst j; simp
        · simp [Finsupp.single_eq_of_ne hj, Pi.single_eq_of_ne hj]
      rw [shift]
      exact if_congr eq_sub_iff_add_eq rfl rfl

/-- Read a polynomial coefficient at the corresponding nonnegative Laurent exponent. -/
theorem coeff_polyExpand (p : MvPolynomial (Fin n) R) (d : Fin n →₀ ℕ) :
    coeff (polyExpand R n p) (fun i => (d i : ℤ)) = p.coeff d := by
  induction p using MvPolynomial.induction_on' with
  | monomial u r =>
    have h : (fun i => (u i : ℤ)) = (fun i => (d i : ℤ)) ↔ u = d := by
      constructor
      · intro he
        exact Finsupp.ext fun i => Int.ofNat_inj.mp (congrFun he i)
      · rintro rfl; rfl
    rw [coeff_polyExpand_monomial, MvPolynomial.coeff_monomial]
    exact if_congr h rfl rfl
  | add p q hp hq => rw [map_add, coeff_add, hp, hq]; rfl

/-- The iterated Laurent coordinates are algebraically independent over the coefficient ring. -/
theorem polyExpand_injective : Function.Injective (polyExpand R n) := by
  intro p q h
  ext d
  rw [← coeff_polyExpand, h, coeff_polyExpand]

/-- Polynomial expansion is faithful in lexicographically ordered Hahn series as well. -/
theorem Ser.hahnPoly_injective : Function.Injective (hahnPoly R n) := by
  intro p q h
  apply polyExpand_injective (R := R) (n := n)
  apply toHahn_injective
  rw [← mul_one (polyExpand R n p), ← mul_one (polyExpand R n q), toHahn_poly_mul, toHahn_poly_mul, h]

/-- Any extension of polynomial expansion across a localization is faithful. -/
theorem localization_expand_injective (M : Submonoid (MvPolynomial (Fin n) R))
    {A : Type*} [CommRing A] [Algebra (MvPolynomial (Fin n) R) A] [IsLocalization M A]
    (θ : A →+* Ser R n) (ht : ∀ p, θ (algebraMap (MvPolynomial (Fin n) R) A p) = polyExpand R n p) :
    Function.Injective θ := by
  apply (IsLocalization.injective_iff_map_algebraMap_eq M θ).mpr
  intro p q
  refine ⟨congrArg θ, fun h => ?_⟩
  rw [ht, ht] at h
  exact congrArg _ (polyExpand_injective h)

end VertexAlgebraTools
