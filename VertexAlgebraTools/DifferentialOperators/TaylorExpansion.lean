module

public import VertexAlgebraTools.DifferentialOperators.NonPositive
public import Mathlib.RingTheory.MvPowerSeries.Basic

import Mathlib.Tactic.Ring

/-!
# Taylor expansions as homomorphisms of rings

Let `∂₁, …, ∂ₙ` be commuting derivations of a commutative algebra `A` over a ring that contains the rational numbers.
The Taylor expansion

`f ↦ ∑_{r ∈ ℕⁿ} ∂ʳf/r! u₁^{r₁} ⋯ uₙ^{rₙ}`

is a homomorphism of rings from `A` to the power series in `u₁, …, uₙ` (`taylorHom`). For functions of `n` points it is
`f(x) ↦ f(x + u)` (`taylor_z`). The proof is the Leibniz rule.

*Source.* In differential algebra this is the classical Taylor morphism, for the identity map of `A`: G. Ng, *Taylor
Morphisms*, arXiv:2308.11731v3, Section 1 and Example 4.3.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools


variable {R A : Type*} [CommRing R] [Algebra ℚ R] [CommRing A] [Algebra R A] {n : ℕ}

/-- **The Taylor expansion** `f ↦ ∑ᵣ ∂ʳf/r! uʳ` for commuting derivations `∂₁, …, ∂ₙ`. -/
def taylor (D : CommDerivFamily R n A) : A →ₗ[R] MvPowerSeries (Fin n) A where
  toFun f d := (∏ i, invFact R (d i)) • D.iterMulti d f
  map_add' f g := funext fun d => by rw [map_add, smul_add]; rfl
  map_smul' c f := funext fun d => by rw [map_smul, smul_comm]; rfl

/-- The coefficients of the Taylor expansion. -/
theorem coeff_taylor (D : CommDerivFamily R n A) (f : A) (d : Fin n →₀ ℕ) :
    MvPowerSeries.coeff d (taylor D f) = (∏ i, invFact R (d i)) • D.iterMulti d f := rfl

/-- `1/(m! ) C(m, k) = 1/(k! (m-k)!)` for lists of numbers. -/
theorem prod_invFact_mul_choose {d r : Fin n → ℕ} (h : ∀ i, r i ≤ d i) :
    (∏ i, invFact R (d i)) * ((∏ i, (d i).choose (r i) : ℕ) : R) =
      (∏ i, invFact R (r i)) * ∏ i, invFact R ((d - r) i) := by
  rw [Nat.cast_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => invFact_mul_choose R (h i)

/-- The coefficients of the product of a Taylor expansion with a power series. -/
theorem coeff_taylor_mul (D : CommDerivFamily R n A) (f : A) (G : MvPowerSeries (Fin n) A) (d : Fin n →₀ ℕ) :
    MvPowerSeries.coeff d (taylor D f * G) = ∑ r ∈ multiIdxLeCoord d, (∏ i, invFact R (r i)) •
      (D.iterMulti r f * MvPowerSeries.coeff (d - Finsupp.equivFunOnFinite.symm r) G) := by
  rw [MvPowerSeries.coeff_mul]
  refine (Finset.sum_bij' (fun r _ => (Finsupp.equivFunOnFinite.symm r, d - Finsupp.equivFunOnFinite.symm r))
    (fun p _ => ⇑p.1) (fun r hr => ?_) (fun p hp => ?_) (fun r hr => rfl) (fun p hp => ?_) fun r hr => ?_).symm
  · rw [Finset.mem_antidiagonal]
    exact add_tsub_cancel_of_le fun i => mem_multiIdxLeCoord.mp hr i
  · rw [Finset.mem_antidiagonal] at hp
    exact mem_multiIdxLeCoord.mpr fun i => by rw [← hp]; exact Nat.le_add_right _ _
  · rw [Finset.mem_antidiagonal] at hp
    refine Prod.ext (Finsupp.ext fun i => rfl) (Finsupp.ext fun i => ?_)
    rw [← hp]
    exact Nat.add_sub_cancel_left (p.1 i) (p.2 i)
  · rw [coeff_taylor, smul_mul_assoc]
    rfl

/-- **The Taylor expansion is multiplicative.** -/
theorem taylor_mul (D : CommDerivFamily R n A) (f g : A) : taylor D (f * g) = taylor D f * taylor D g := by
  refine MvPowerSeries.ext fun d => ?_
  rw [coeff_taylor_mul, coeff_taylor, CommDerivFamily.iterMulti_leibniz, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [coeff_taylor, mul_smul_comm, smul_smul, ← Nat.cast_smul_eq_nsmul R, smul_smul]
  exact congrArg₂ (· • ·) (prod_invFact_mul_choose (mem_multiIdxLeCoord.mp hr)) rfl

/-- The Taylor expansion of `1`. -/
theorem taylor_one (D : CommDerivFamily R n A) : taylor D (1 : A) = 1 := by
  classical
  refine MvPowerSeries.ext fun d => ?_
  rw [coeff_taylor, CommDerivFamily.iterMulti_one_ring, MvPowerSeries.coeff_one]
  by_cases hd : d = 0
  · subst hd
    rw [ite_eq_left (show ((0 : Fin n →₀ ℕ) : Fin n → ℕ) = 0 from rfl), ite_eq_left rfl,
      Finset.prod_eq_one fun i _ => by simp [invFact], one_smul]
  · rw [ite_eq_right hd, ite_eq_right (show ¬(d : Fin n → ℕ) = 0 from fun h => hd (DFunLike.coe_injective h)),
      smul_zero]

/-- The Taylor expansion as a homomorphism of rings. -/
def taylorHom (D : CommDerivFamily R n A) : A →+* MvPowerSeries (Fin n) A where
  toFun := taylor D
  map_one' := taylor_one D
  map_mul' := taylor_mul D
  map_zero' := map_zero _
  map_add' := map_add _

/-- The Taylor expansion of a coordinate is `xᵢ + uᵢ`. -/
theorem taylor_z (i : Fin n) : taylor (CommDerivFamily.configRing n R) (ConfigRing.z i) =
    MvPowerSeries.C (ConfigRing.z i) + MvPowerSeries.X i := by
  classical
  refine MvPowerSeries.ext fun d => ?_
  rw [coeff_taylor, map_add, MvPowerSeries.coeff_C, MvPowerSeries.coeff_X]
  by_cases hd : d = 0
  · subst hd
    rw [ite_eq_left rfl, ite_eq_right (fun h => by simpa using congrArg (· i) h), add_zero,
      show ((0 : Fin n →₀ ℕ) : Fin n → ℕ) = 0 from rfl, CommDerivFamily.iterMulti_zero,
      Finset.prod_eq_one fun j _ => by simp [invFact], one_smul]
  · -- one derivative
    obtain ⟨j, hj⟩ : ∃ j, d j ≠ 0 := by
      by_contra h
      push Not at h
      exact hd (Finsupp.ext h)
    obtain ⟨e, rfl⟩ : ∃ e, d = e + Finsupp.single j 1 :=
      ⟨d - Finsupp.single j 1, (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hj))).symm⟩
    have h1 : ((e + Finsupp.single j 1 : Fin n →₀ ℕ) : Fin n → ℕ) = (e : Fin n → ℕ) + Pi.single j 1 := by
      rw [Finsupp.coe_add, Finsupp.single_eq_pi_single]
    rw [ite_eq_right hd, zero_add, h1, CommDerivFamily.iterMulti_add, CommDerivFamily.iterMulti_single_one]
    change _ • (CommDerivFamily.configRing n R).iterMulti e (ConfigRing.pderiv j (ConfigRing.z i)) = _
    rw [ConfigRing.pderiv_z]
    by_cases hji : j = i
    · subst hji
      rw [ite_eq_left rfl, CommDerivFamily.iterMulti_one_ring]
      by_cases he : e = 0
      · subst he
        rw [ite_eq_left (show ((0 : Fin n →₀ ℕ) : Fin n → ℕ) = 0 from rfl), zero_add, ite_eq_left rfl,
          Finset.prod_eq_one fun l _ => ?_, one_smul]
        by_cases hl : l = j
        · subst hl; simp [invFact]
        · simp [Pi.single_eq_of_ne hl, invFact]
      · rw [ite_eq_right (show ¬(e : Fin n → ℕ) = 0 from fun h => he (DFunLike.coe_injective h)), smul_zero,
          ite_eq_right fun h => he (by simpa using h)]
    · rw [ite_eq_right hji, map_zero, smul_zero, ite_eq_right fun h => hji ?_]
      by_contra
      have h2 := congrArg (· j) h
      simp [Finsupp.single_eq_of_ne hji] at h2

end VertexAlgebraTools
