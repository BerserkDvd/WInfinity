module

public import W1Infinity.Invariant

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The invariants of `ℚ[ε₁, ε₂, ψ]` under permutations of the `εᵢ`

The symmetric group acts on `ℚ[ε₁, ε₂, ψ]` by permuting `ε₁, ε₂, ε₃ = -ε₁ - ε₂` (`permRing`). The
invariants are the polynomials in `σ₂`, `σ₃`, `ψ` (`exists_symInc_eq`), and `σ₂`, `σ₃`, `ψ` are
algebraically independent (`symInc_injective`). Both statements follow from the fundamental theorem on
symmetric polynomials in three variables `x₁, x₂, x₃`, with `εᵢ = xᵢ - (x₁ + x₂ + x₃)/3`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools W1Infinity.Fock VertexSuperAlgebra

open MvPolynomial (X C esymm psum rename)

namespace W1Inf

/-- The inclusion of `ℚ[σ₂, σ₃, ψ]` into `ℚ[ε₁, ε₂, ψ]`. The three variables of the source are
written `Par.e₁`, `Par.e₂`, `Par.ψ`. -/
def symInc : Par →+* Par := paramHom (sigma₂ Par.e₁ Par.e₂) (sigma₃ Par.e₁ Par.e₂) Par.ψ

/-- The action of a permutation on `ℚ[ε₁, ε₂, ψ]`. -/
def permRing (π : Equiv.Perm (Fin 3)) : Par →+* Par :=
  paramHom (univEps (π 0)) (univEps (π 1)) Par.ψ

/-- Ring homomorphisms out of `ℚ[ε₁, ε₂, ψ]` are determined by the values on the variables. -/
theorem parHom_ext {S : Type*} [CommRing S] [Algebra ℚ S] {f g : Par →+* S} (h₁ : f Par.e₁ = g Par.e₁)
    (h₂ : f Par.e₂ = g Par.e₂) (h₃ : f Par.ψ = g Par.ψ) : f = g := by
  apply MvPolynomial.ringHom_ext
  · intro q
    exact (map_ratAlgebraMap f q).trans (map_ratAlgebraMap g q).symm
  · intro i
    fin_cases i
    · exact h₁
    · exact h₂
    · exact h₃

/-! ### Three variables -/

/-- The ring `ℚ[ψ][x₁, x₂, x₃]`. -/
abbrev Par3 : Type := MvPolynomial (Fin 3) (Polynomial ℚ)

theorem par3Hom_ext {S : Type*} [CommRing S] [Algebra ℚ S] {f g : Par3 →+* S}
    (h : ∀ i, f (X i) = g (X i)) (hψ : f (C Polynomial.X) = g (C Polynomial.X)) : f = g := by
  apply MvPolynomial.ringHom_ext
  · intro q
    have h1 : f.comp C = g.comp C := by
      apply Polynomial.ringHom_ext
      · intro a
        have h2 : (C (Polynomial.C a) : Par3) = algebraMap ℚ Par3 a := rfl
        change f (C (Polynomial.C a)) = g (C (Polynomial.C a))
        rw [h2, map_ratAlgebraMap, map_ratAlgebraMap]
      · exact hψ
    exact RingHom.congr_fun h1 q
  · exact h

/-- The mean of the three variables. -/
def mean : Par3 := ratThird Par3 * ∑ i, X i

theorem three_mul_mean : 3 * mean = ∑ i, (X i : Par3) := by
  unfold mean
  linear_combination (∑ i, (X i : Par3)) * three_mul_ratThird (R := Par3)

theorem rename_mean (π : Equiv.Perm (Fin 3)) : rename π mean = mean := by
  unfold mean
  rw [map_mul, map_sum]
  have h1 : rename π (ratThird Par3) = ratThird Par3 :=
    map_ratThird (R := Par3) (S := Par3) (rename (R := Polynomial ℚ) π).toRingHom
  rw [h1]
  congr 1
  simp only [MvPolynomial.rename_X]
  exact Equiv.sum_comp π fun i => (X i : Par3)

/-- `εᵢ ↦ xᵢ - (x₁ + x₂ + x₃)/3`. -/
def liftPar : Par →+* Par3 := paramHom (X 0 - mean) (X 1 - mean) (C Polynomial.X)

theorem liftPar_univEps (i : Fin 3) : liftPar (univEps i) = X i - mean := by
  fin_cases i
  · exact paramHom_e₁ _ _ _
  · exact paramHom_e₂ _ _ _
  · change liftPar (-Par.e₁ - Par.e₂) = X 2 - mean
    have h := three_mul_mean
    rw [Fin.sum_univ_three] at h
    rw [map_sub, map_neg]
    unfold liftPar
    rw [paramHom_e₁, paramHom_e₂]
    linear_combination h

theorem rename_liftPar (π : Equiv.Perm (Fin 3)) (p : Par) :
    rename π (liftPar p) = liftPar (permRing π p) := by
  have h : ((rename π).toRingHom.comp liftPar : Par →+* Par3) = liftPar.comp (permRing π) := by
    refine parHom_ext ?_ ?_ ?_
    · change rename π (liftPar (univEps 0)) = liftPar (permRing π Par.e₁)
      unfold permRing
      rw [paramHom_e₁, liftPar_univEps, liftPar_univEps, map_sub, rename_mean, MvPolynomial.rename_X]
    · change rename π (liftPar (univEps 1)) = liftPar (permRing π Par.e₂)
      unfold permRing
      rw [paramHom_e₂, liftPar_univEps, liftPar_univEps, map_sub, rename_mean, MvPolynomial.rename_X]
    · change rename π (liftPar Par.ψ) = liftPar (permRing π Par.ψ)
      unfold permRing liftPar
      rw [paramHom_ψ, paramHom_ψ, MvPolynomial.rename_C, paramHom_ψ]
  exact RingHom.congr_fun h p

/-- `xᵢ ↦ εᵢ`. -/
def restrictPar : Par3 →+* Par :=
  MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom (algebraMap ℚ Par) Par.ψ) univEps

theorem restrictPar_X (i : Fin 3) : restrictPar (X i) = univEps i := by
  unfold restrictPar; rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]

theorem restrictPar_ψ : restrictPar (C Polynomial.X) = Par.ψ := by
  unfold restrictPar
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
  exact Polynomial.eval₂_X _ _

theorem restrictPar_sum : restrictPar (∑ i, X i) = 0 := by
  rw [map_sum, Finset.sum_congr rfl fun i _ => restrictPar_X i, sum_univEps]

theorem restrictPar_mean : restrictPar mean = 0 := by
  unfold mean; rw [map_mul, restrictPar_sum, mul_zero]

theorem restrictPar_liftPar (p : Par) : restrictPar (liftPar p) = p := by
  have h : restrictPar.comp liftPar = RingHom.id Par := by
    refine parHom_ext ?_ ?_ ?_
    · change restrictPar (liftPar (univEps 0)) = Par.e₁
      rw [liftPar_univEps, map_sub, restrictPar_X, restrictPar_mean, sub_zero]; rfl
    · change restrictPar (liftPar (univEps 1)) = Par.e₂
      rw [liftPar_univEps, map_sub, restrictPar_X, restrictPar_mean, sub_zero]; rfl
    · change restrictPar (liftPar Par.ψ) = Par.ψ
      unfold liftPar
      rw [paramHom_ψ, restrictPar_ψ]
  exact RingHom.congr_fun h p

/-! ### Elementary symmetric polynomials of the `εᵢ` -/

theorem restrictPar_psum (k : ℕ) :
    restrictPar (psum (Fin 3) (Polynomial ℚ) k) = ∑ i, univEps i ^ k := by
  rw [psum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_pow, restrictPar_X]

theorem restrictPar_esymm_one : restrictPar (esymm (Fin 3) (Polynomial ℚ) 1) = 0 := by
  rw [MvPolynomial.esymm_one, restrictPar_sum]

theorem restrictPar_esymm_two : restrictPar (esymm (Fin 3) (Polynomial ℚ) 2) =
    sigma₂ Par.e₁ Par.e₂ := by
  have h1 := congrArg restrictPar (psum_two_eq (R := Polynomial ℚ) 3)
  rw [restrictPar_psum, map_sub, map_pow, map_mul, restrictPar_esymm_one, map_ofNat] at h1
  have h2 := sigma₂_eq_sum univEps sum_univEps
  have h3 := two_mul_ratHalf (R := Par)
  change sigma₂ Par.e₁ Par.e₂ = _ at h2
  rw [h2]
  linear_combination (ratHalf Par) * h1 - restrictPar (esymm (Fin 3) (Polynomial ℚ) 2) * h3

theorem restrictPar_esymm_three : restrictPar (esymm (Fin 3) (Polynomial ℚ) 3) =
    sigma₃ Par.e₁ Par.e₂ := by
  have h1 := congrArg restrictPar (psum_three (R := Polynomial ℚ) 3)
  rw [restrictPar_psum, map_add, map_sub, map_mul, map_mul, map_mul, map_pow, restrictPar_esymm_one,
    map_ofNat, Fin.sum_univ_three] at h1
  have h3 := three_mul_ratThird (R := Par)
  have h4 : univEps 0 ^ 3 + univEps 1 ^ 3 + univEps 2 ^ 3 = 3 * sigma₃ Par.e₁ Par.e₂ := by
    change Par.e₁ ^ 3 + Par.e₂ ^ 3 + (-Par.e₁ - Par.e₂) ^ 3 = _
    unfold sigma₃ eps₃
    ring
  rw [h4] at h1
  linear_combination (-ratThird Par) * h1 +
    (sigma₃ Par.e₁ Par.e₂ - restrictPar (esymm (Fin 3) (Polynomial ℚ) 3)) * h3

/-- `x₁ ↦ 0`, `x₂ ↦ σ₂`, `x₃ ↦ σ₃` as variables of `ℚ[σ₂, σ₃, ψ]`. -/
def dropPar : Par3 →+* Par :=
  MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom (algebraMap ℚ Par) Par.ψ) ![0, Par.e₁, Par.e₂]

theorem dropPar_X (i : Fin 3) :
    dropPar (X i) = (![0, Par.e₁, Par.e₂] : Fin 3 → Par) i := by
  unfold dropPar; rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]

theorem dropPar_ψ : dropPar (C Polynomial.X) = Par.ψ := by
  unfold dropPar
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
  exact Polynomial.eval₂_X _ _

/-- Substituting the elementary symmetric polynomials and restricting to `∑ xᵢ = 0`. -/
theorem restrictPar_esymmSubst (Q : Par3) :
    restrictPar (esymmSubst (Polynomial ℚ) 3 Q) = symInc (dropPar Q) := by
  have h : restrictPar.comp (esymmSubst (Polynomial ℚ) 3).toRingHom = symInc.comp dropPar := by
    refine par3Hom_ext (fun i => ?_) ?_
    · change restrictPar (esymmSubst (Polynomial ℚ) 3 (X i)) = symInc (dropPar (X i))
      rw [esymmSubst, MvPolynomial.aeval_X, dropPar_X]
      unfold symInc
      fin_cases i
      · exact restrictPar_esymm_one.trans (map_zero _).symm
      · exact restrictPar_esymm_two.trans (paramHom_e₁ _ _ _).symm
      · exact restrictPar_esymm_three.trans (paramHom_e₂ _ _ _).symm
    · change restrictPar (esymmSubst (Polynomial ℚ) 3 (C Polynomial.X)) =
        symInc (dropPar (C Polynomial.X))
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq, restrictPar_ψ,
        dropPar_ψ]
      unfold symInc
      rw [paramHom_ψ]
  exact RingHom.congr_fun h Q

/-- **The invariants are the polynomials in `σ₂`, `σ₃`, `ψ`.** -/
theorem exists_symInc_eq {p : Par} (h : ∀ π, permRing π p = p) : ∃ q, symInc q = p := by
  have hsym : (liftPar p).IsSymmetric := fun π => by rw [rename_liftPar, h]
  obtain ⟨Q, hQ⟩ := MvPolynomial.esymmAlgHom_fin_surjective (Polynomial ℚ) (le_refl 3)
    ⟨liftPar p, hsym⟩
  have h1 : esymmSubst (Polynomial ℚ) 3 Q = liftPar p := by
    have h2 := congrArg Subtype.val hQ
    rwa [MvPolynomial.esymmAlgHom_apply] at h2
  exact ⟨dropPar Q, by rw [← restrictPar_esymmSubst, h1, restrictPar_liftPar]⟩

/-! ### Algebraic independence -/

/-- The polynomials that express `σ₂`, `σ₃` of `xᵢ - mean` through the elementary symmetric
polynomials. -/
def shiftPar : Par →+* Par3 :=
  paramHom (X 1 - ratThird Par3 * X 0 ^ 2)
    (X 2 - ratThird Par3 * (X 0 * X 1) + 2 * ratThird Par3 ^ 3 * X 0 ^ 3) (C Polynomial.X)

theorem liftPar_symInc (q : Par) :
    liftPar (symInc q) = esymmSubst (Polynomial ℚ) 3 (shiftPar q) := by
  have ht : esymmSubst (Polynomial ℚ) 3 (ratThird Par3) = ratThird Par3 :=
    map_ratThird (esymmSubst (Polynomial ℚ) 3).toRingHom
  have hX : ∀ i : Fin 3, esymmSubst (Polynomial ℚ) 3 (X i) =
      esymm (Fin 3) (Polynomial ℚ) (i + 1) := fun i => by rw [esymmSubst, MvPolynomial.aeval_X]
  have h1 : esymm (Fin 3) (Polynomial ℚ) 1 = X 0 + X 1 + X 2 := by
    rw [MvPolynomial.esymm_one, Fin.sum_univ_three]
  have h2 := psum_two_eq (R := Polynomial ℚ) 3
  have h3 := psum_three (R := Polynomial ℚ) 3
  rw [psum, Fin.sum_univ_three, h1] at h2 h3
  have a2 := two_mul_ratHalf (R := Par3)
  have a3 := three_mul_ratThird (R := Par3)
  -- the elementary symmetric polynomials in three variables
  have e2 : esymm (Fin 3) (Polynomial ℚ) 2 = X 0 * X 1 + X 1 * X 2 + X 2 * X 0 := by
    linear_combination (ratHalf Par3) * h2 - (esymm (Fin 3) (Polynomial ℚ) 2 -
      (X 0 * X 1 + X 1 * X 2 + X 2 * X 0)) * a2
  have e3 : esymm (Fin 3) (Polynomial ℚ) 3 = X 0 * X 1 * X 2 := by
    rw [e2] at h3
    linear_combination (-ratThird Par3) * h3 - (esymm (Fin 3) (Polynomial ℚ) 3 -
      X 0 * X 1 * X 2) * a3
  have hm : mean = ratThird Par3 * (X 0 + X 1 + X 2) := by unfold mean; rw [Fin.sum_univ_three]
  have h : liftPar.comp symInc = (esymmSubst (Polynomial ℚ) 3).toRingHom.comp shiftPar := by
    refine parHom_ext ?_ ?_ ?_
    · change liftPar (symInc Par.e₁) = esymmSubst (Polynomial ℚ) 3 (shiftPar Par.e₁)
      unfold symInc shiftPar
      rw [paramHom_e₁, paramHom_e₁, map_sigma₂, map_sub, map_mul, map_pow, ht, hX, hX]
      unfold liftPar
      rw [paramHom_e₁, paramHom_e₂]
      change _ = esymm (Fin 3) (Polynomial ℚ) 2 - ratThird Par3 * esymm (Fin 3) (Polynomial ℚ) 1 ^ 2
      rw [e2, h1, hm]
      unfold sigma₂ eps₃
      linear_combination ((X 0 + X 1 + X 2) * (X 0 + X 1) - ratThird Par3 * (X 0 + X 1 + X 2) ^ 2 : Par3) * a3
    · change liftPar (symInc Par.e₂) = esymmSubst (Polynomial ℚ) 3 (shiftPar Par.e₂)
      unfold symInc shiftPar
      rw [paramHom_e₂, paramHom_e₂, map_sigma₃, map_add, map_sub, map_mul, map_mul, map_mul, map_mul,
        map_pow, map_pow, map_ofNat, ht, hX, hX, hX]
      unfold liftPar
      rw [paramHom_e₁, paramHom_e₂]
      change _ = esymm (Fin 3) (Polynomial ℚ) 3 - ratThird Par3 * (esymm (Fin 3) (Polynomial ℚ) 1 *
        esymm (Fin 3) (Polynomial ℚ) 2) + 2 * ratThird Par3 ^ 3 * esymm (Fin 3) (Polynomial ℚ) 1 ^ 3
      rw [e2, e3, h1, hm]
      unfold sigma₃ eps₃
      generalize ratThird Par3 = t at a3
      linear_combination ((X 0 - t * (X 0 + X 1 + X 2)) * (X 1 - t * (X 0 + X 1 + X 2)) *
        (X 0 + X 1 + X 2) - t ^ 2 * (X 0 + X 1 + X 2) ^ 3 : Par3) * a3
    · change liftPar (symInc Par.ψ) = esymmSubst (Polynomial ℚ) 3 (shiftPar Par.ψ)
      unfold symInc shiftPar liftPar
      rw [paramHom_ψ, paramHom_ψ, paramHom_ψ, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  exact RingHom.congr_fun h q

theorem dropPar_shiftPar (q : Par) : dropPar (shiftPar q) = q := by
  have h : dropPar.comp shiftPar = RingHom.id Par := by
    refine parHom_ext ?_ ?_ ?_
    · change dropPar (shiftPar Par.e₁) = Par.e₁
      unfold shiftPar
      rw [paramHom_e₁, map_sub, map_mul, map_pow, dropPar_X, dropPar_X]
      simp
    · change dropPar (shiftPar Par.e₂) = Par.e₂
      unfold shiftPar
      rw [paramHom_e₂]
      simp only [map_add, map_sub, map_mul, map_pow, dropPar_X]
      simp
    · change dropPar (shiftPar Par.ψ) = Par.ψ
      unfold shiftPar
      rw [paramHom_ψ, dropPar_ψ]
  exact RingHom.congr_fun h q

/-- **`σ₂`, `σ₃`, `ψ` are algebraically independent.** -/
theorem symInc_injective : Function.Injective symInc := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  have h1 := liftPar_symInc q
  rw [hq, map_zero] at h1
  have h2 : shiftPar q = 0 := esymmSubst_injective 3 (h1.symm.trans (map_zero _).symm)
  rw [← dropPar_shiftPar q, h2, map_zero]

end W1Inf

end W1Infinity
