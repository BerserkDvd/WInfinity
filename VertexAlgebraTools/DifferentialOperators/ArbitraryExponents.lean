module

public import VertexAlgebraTools.DifferentialOperators.NonPositive

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Operators with arbitrary exponents in normal order

Let `λ = (λ₁, …, λₙ)` be a list of elements of the base ring. An operator

`(∑ₛ Jₛ ∂₁^(-s₁) ⋯ ∂ₙ^(-sₙ)) ∂₁^λ₁ ⋯ ∂ₙ^λₙ`,   `s ∈ ℕⁿ`,

is recorded by the pseudo-differential operator in the brackets, `ofFam J`, whose coefficients `Jₛ` are functions of
`n` distinct points. The exponents enter through the rule `∂^λ B = tauVec λ B ∂^λ`, so the composition of two such
operators is

`(A ∂^λ)(B ∂^μ) = A (tauVec λ B) ∂^(λ+μ)`.

## Main statements

* `coeffFam_ofFam`, `ofFam_coeffFam`: families of coefficients are the same as operators without positive powers of the
  derivatives.
* `coeffFam_mul_tauVec`: the coefficients of the composition,
  `∑_{a+r+b=s} C(λ-a, r) J_a ∂ʳK_b`. Here `C(λ-a, r)` is the product of the binomial coefficients `C(λᵢ-aᵢ, rᵢ)`.

*Source.* Operators of this form, with the coefficients on the right of the derivatives, are the pseudodifferential
symbols of D. Gaiotto, M. Rapčák and Y. Zhou, arXiv:2309.16929v3, Definition 4.1.1.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.Calogero

open PsiDS

variable {𝕜 : Type*} [CommRing 𝕜] {n : ℕ}

/-! ### Exponents -/

/-- The exponent `-s` of the monomial `∂₁^(-s₁) ⋯ ∂ₙ^(-sₙ)`. -/
abbrev negExp (s : Fin n → ℕ) : Fin n → ℤ := fun i => -(s i : ℤ)

/-- The monomial `∂^(-s)` has the order `-|s|`. -/
theorem totalDegZ_negExp (s : Fin n → ℕ) : totalDegZ (negExp s) = -(natWeight s : ℤ) := by
  unfold totalDegZ natWeight
  push_cast
  exact Finset.sum_neg_distrib _

/-- Different multi-indices give different monomials. -/
theorem negExp_injective : Function.Injective (negExp (n := n)) := fun s t h => funext fun i => by
  have h1 : -(s i : ℤ) = -(t i : ℤ) := congrFun h i
  omega

/-- Exponents `αᵢ ≤ 0` have the form `-s`. -/
theorem negExp_toNat {α : Fin n → ℤ} (h : ∀ i, α i ≤ 0) : negExp (fun i => (-α i).toNat) = α := funext fun i => by
  change -(((-α i).toNat : ℕ) : ℤ) = _
  rw [Int.toNat_of_nonneg (neg_nonneg.mpr (h i)), neg_neg]

/-- The multi-index `s + 1ᵢ` in terms of its entries. -/
theorem add_single_one (s : Fin n → ℕ) (i : Fin n) : s + Pi.single i 1 = Function.update s i (s i + 1) :=
  funext fun k => by
    by_cases hk : k = i
    · subst hk; rw [Pi.add_apply, Pi.single_eq_same, Function.update_self]
    · rw [Pi.add_apply, Pi.single_eq_of_ne hk, Function.update_of_ne hk, add_zero]

/-- The exponent of `∂^(-s) ∂ᵢ⁻¹`. -/
theorem negExp_sub_single (s : Fin n → ℕ) (i : Fin n) : negExp s - Pi.single i 1 = negExp (s + Pi.single i 1) :=
  funext fun j => by
    change -(s j : ℤ) - (Pi.single i 1 : Fin n → ℤ) j = -((s j + (Pi.single i 1 : Fin n → ℕ) j : ℕ) : ℤ)
    by_cases h : j = i
    · subst h; rw [Pi.single_eq_same, Pi.single_eq_same]; push_cast; ring
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h]; push_cast; ring

/-- `|s - a| + |a| = |s|` for `a ≤ s`. -/
theorem natWeight_sub {s a : Fin n → ℕ} (h : ∀ i, a i ≤ s i) : natWeight (s - a) + natWeight a = natWeight s := by
  rw [← natWeight_add]
  congr 1
  funext i
  exact Nat.sub_add_cancel (h i)

/-! ### Operators from families of coefficients -/

/-- **The operator `∑ₛ Jₛ ∂₁^(-s₁) ⋯ ∂ₙ^(-sₙ)`** with the coefficients `Jₛ`. -/
def ofFam (J : (Fin n → ℕ) → ConfigRing n 𝕜) : MultivarPsiDO n 𝕜 :=
  ofHahnCoeff (fun k => if 0 ≤ k then ∑ s ∈ multiIdxOfSum n k.toNat, AddMonoidAlgebra.single (negExp s) (J s) else 0)
    (bddBelow_def.mpr ⟨0, fun k hk => by by_contra h; exact hk (ite_eq_right h)⟩) fun k => by
      split
      · rename_i hk
        refine RawSymbol.IsHomog.sum fun s hs => RawSymbol.isHomog_single ?_ _
        rw [totalDegZ_negExp, mem_multiIdxOfSum.mp hs, Int.toNat_of_nonneg hk]
      · exact RawSymbol.isHomog_zero _

/-- The part of order `-k` of `ofFam J`. -/
theorem toHahn_coeff_ofFam (J : (Fin n → ℕ) → ConfigRing n 𝕜) (k : ℤ) : (ofFam J).toHahn.coeff k =
    if 0 ≤ k then ∑ s ∈ multiIdxOfSum n k.toNat, AddMonoidAlgebra.single (negExp s) (J s) else 0 := rfl

/-- The coefficient of `∂^(-s)` in `ofFam J` is `Jₛ`. -/
theorem coeffMono_ofFam (J : (Fin n → ℕ) → ConfigRing n 𝕜) (s : Fin n → ℕ) : (ofFam J).coeffMono (negExp s) = J s := by
  unfold coeffMono
  rw [toHahn_coeff_ofFam, totalDegZ_negExp, neg_neg, ite_eq_left (Int.natCast_nonneg _), Int.toNat_natCast,
    RawSymbol.coeff_sum_apply, Finset.sum_eq_single s]
  · exact Finsupp.single_eq_same
  · intro t _ ht
    exact Finsupp.single_eq_of_ne fun h => ht (negExp_injective h.symm)
  · exact fun h => absurd (mem_multiIdxOfSum.mpr rfl) h

/-- The coefficients of `ofFam J` are the `Jₛ`. -/
@[simp] theorem coeffFam_ofFam (J : (Fin n → ℕ) → ConfigRing n 𝕜) : coeffFam (ofFam J) = J :=
  funext fun s => coeffMono_ofFam J s

/-- `ofFam J` contains no positive power of a derivative. -/
theorem nonPos_ofFam (J : (Fin n → ℕ) → ConfigRing n 𝕜) : NonPos (ofFam J) := fun β k hk => by
  unfold coeffMono
  rw [toHahn_coeff_ofFam]
  split
  · rw [RawSymbol.coeff_sum_apply]
    refine Finset.sum_eq_zero fun s _ => Finsupp.single_eq_of_ne ?_
    rintro rfl
    exact absurd hk (not_lt.mpr (neg_nonpos.mpr (Int.natCast_nonneg _)))
  · rfl

/-- An operator without positive powers of the derivatives is determined by its coefficients. -/
theorem ofFam_coeffFam {A : MultivarPsiDO n 𝕜} (hA : NonPos A) : ofFam (coeffFam A) = A :=
  (nonPos_ofFam _).ext hA fun s => congrFun (coeffFam_ofFam _) s

/-- An operator without positive powers of the derivatives has order at most zero. -/
theorem toHahn_coeff_eq_zero {A : MultivarPsiDO n 𝕜} (hA : NonPos A) {k : ℤ} (hk : k < 0) : A.toHahn.coeff k = 0 := by
  refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun α => ?_)
  rw [toHahn_coeff_apply]
  split
  · rename_i h
    obtain ⟨i, hi⟩ : ∃ i, 0 < α i := by
      by_contra! h'
      have h1 : totalDegZ α ≤ 0 := Finset.sum_nonpos fun i _ => h' i
      omega
    exact hA α i hi
  · rfl

/-! ### Conjugation by a power -/

variable [Algebra ℚ 𝕜]

omit [Algebra ℚ 𝕜] in
/-- The coefficients of `∑ₐ (∂ʳSₐ) ξ^(α-r)` for a symbol `S = ∑ₐ Sₐ ξ^α`. -/
theorem coeff_symShiftDeriv (γ : Fin n → ℕ) (S : RawSymbol n (ConfigRing n 𝕜)) (α : Fin n → ℤ) :
    (symShiftDeriv (CommDerivFamily.configRing n 𝕜) γ S).coeff α =
      (CommDerivFamily.configRing n 𝕜).iterMulti γ (S.coeff (α + natToInt γ)) := by
  rw [← RawSymbol.sum_single S, map_sum, RawSymbol.coeff_sum_apply, RawSymbol.coeff_sum_apply, map_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [symShiftDeriv_single, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single]
  by_cases h : α + natToInt γ = β
  · rw [h, Finsupp.single_eq_same, ← h, add_sub_cancel_right, Finsupp.single_eq_same]
  · rw [Finsupp.single_eq_of_ne h, map_zero, Finsupp.single_eq_of_ne fun h' => h (by rw [h', sub_add_cancel])]

/-- The coefficients of `∂^μ G ∂^(-μ)`. The number `N` bounds the order of the derivatives. -/
theorem coeffMono_tauVec {G : MultivarPsiDO n 𝕜} (hG : NonPos G) (μ : Fin n → 𝕜) (α : Fin n → ℤ) {N : ℕ}
    (hN : -totalDegZ α ≤ N) : (tauVec μ G).coeffMono α = ∑ r ∈ multiIdxLe n N, multiGenChooseVec μ r •
      (CommDerivFamily.configRing n 𝕜).iterMulti r (G.coeffMono (α + natToInt r)) := by
  have h1 : (tauVec μ G).toHahn.coeff (-totalDegZ α) = ∑ m ∈ Finset.range (N + 1),
      symTauDrop (CommDerivFamily.configRing n 𝕜) μ m (G.toHahn.coeff (-totalDegZ α - m)) :=
    tauVecFun_toHahn_coeff_box μ G _ 0 N (fun _ hx => toHahn_coeff_eq_zero hG hx) (by omega)
  rw [coeffMono, h1, RawSymbol.coeff_sum_apply]
  have h2 (m : ℕ) (hm : m ∈ Finset.range (N + 1)) :
      (symTauDrop (CommDerivFamily.configRing n 𝕜) μ m (G.toHahn.coeff (-totalDegZ α - m))).coeff α =
        ∑ r ∈ (multiIdxLe n N).filter fun r => natWeight r = m, multiGenChooseVec μ r •
          (CommDerivFamily.configRing n 𝕜).iterMulti r (G.coeffMono (α + natToInt r)) := by
    unfold symTauDrop
    rw [LinearMap.sum_apply, RawSymbol.coeff_sum_apply]
    refine Finset.sum_congr ?_ fun r hr => ?_
    · ext r
      rw [mem_multiIdxOfSum, Finset.mem_filter, mem_multiIdxLe, iff_and_self]
      rintro rfl
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    · have hr' : natWeight r = m := (Finset.mem_filter.mp hr).2
      rw [LinearMap.smul_apply, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, coeff_symShiftDeriv,
        toHahn_coeff_apply, ite_eq_left]
      rw [totalDegZ_add, totalDegZ_natToInt, hr']
      ring
  rw [Finset.sum_congr rfl h2]
  exact Finset.sum_fiberwise_of_maps_to
    (fun r hr => Finset.mem_range.mpr (Nat.lt_succ_of_le (mem_multiIdxLe.mp hr))) _

/-- Conjugation by a power creates no positive powers of the derivatives. -/
theorem NonPos.tauVec {G : MultivarPsiDO n 𝕜} (hG : NonPos G) (μ : Fin n → 𝕜) : NonPos (tauVec μ G) := fun β k hk => by
  rw [coeffMono_tauVec hG μ β (N := (-totalDegZ β).toNat) (Int.self_le_toNat _)]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [hG _ k, map_zero, smul_zero]
  rw [Pi.add_apply]
  have : (0 : ℤ) ≤ natToInt r k := Int.natCast_nonneg _
  omega

/-- The coefficients of `∂^μ G ∂^(-μ)` are `∑_{r ≤ t} C(μ, r) ∂ʳ G_{t-r}`. -/
theorem coeffFam_tauVec {G : MultivarPsiDO n 𝕜} (hG : NonPos G) (μ : Fin n → 𝕜) (t : Fin n → ℕ) :
    coeffFam (tauVec μ G) t = ∑ r ∈ multiIdxLeCoord t, multiGenChooseVec μ r •
      (CommDerivFamily.configRing n 𝕜).iterMulti r (coeffFam G (t - r)) := by
  have h := coeffMono_tauVec hG μ (negExp t) (N := natWeight t) (by rw [totalDegZ_negExp]; omega)
  refine h.trans ?_
  rw [← Finset.sum_subset (s₁ := multiIdxLeCoord t)]
  · refine Finset.sum_congr rfl fun r hr => ?_
    rw [mem_multiIdxLeCoord] at hr
    congr 3
    funext i
    change -(t i : ℤ) + (r i : ℤ) = -((t i - r i : ℕ) : ℤ)
    have := hr i
    omega
  · intro r hr
    rw [mem_multiIdxLeCoord] at hr
    exact mem_multiIdxLe.mpr (Finset.sum_le_sum fun i _ => hr i)
  · intro r _ hr
    rw [mem_multiIdxLeCoord] at hr
    push Not at hr
    obtain ⟨i, hi⟩ := hr
    rw [hG _ i, map_zero, smul_zero]
    change 0 < -(t i : ℤ) + (r i : ℤ)
    omega

/-! ### Composition -/

/-- A derivative with an integer exponent moves to the right past an operator. -/
theorem xiPow_mul_eq (α : Fin n → ℤ) (G : MultivarPsiDO n 𝕜) :
    xiPow α * G = tauVec (fun i => (α i : 𝕜)) G * xiPow α := by
  rw [tauVec_int, mul_assoc, xiPow_mul_xiPow, neg_add_cancel, xiPow_zero, mul_one]

/-- The coefficients of a composition. The number `N` bounds the order. -/
theorem coeffMono_mul {F G : MultivarPsiDO n 𝕜} (hF : NonPos F) (hG : NonPos G) (α : Fin n → ℤ) {N : ℕ}
    (hN : -totalDegZ α ≤ N) : (F * G).coeffMono α = ∑ a ∈ multiIdxLe n N,
      coeffFam F a * (tauVec (fun i => ((negExp a i : ℤ) : 𝕜)) G).coeffMono (α - negExp a) := by
  -- the terms of `F` of order less than `-N` do not contribute
  let F' : MultivarPsiDO n 𝕜 := ∑ a ∈ multiIdxLe n N, singleMon (negExp a) (coeffFam F a)
  have hF' : ∀ k < (N : ℤ) + 1, (F - F').toHahn.coeff k = 0 := by
    intro k hk
    refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun β => ?_)
    rw [toHahn_coeff_apply]
    split
    swap
    · rfl
    rename_i hβ
    have h1 : (F - F').coeffMono β = F.coeffMono β - F'.coeffMono β := by
      rw [eq_sub_iff_add_eq, ← coeffMono_add, sub_add_cancel]
    rw [h1, coeffMono_sum]
    simp only [coeffMono_singleMon]
    by_cases hp : ∃ i, 0 < β i
    · obtain ⟨i, hi⟩ := hp
      rw [hF β i hi, Finset.sum_eq_zero, sub_zero]
      · rfl
      · intro a _
        refine ite_eq_right ?_
        rintro rfl
        exact absurd hi (not_lt.mpr (neg_nonpos.mpr (Int.natCast_nonneg _)))
    · push Not at hp
      let b : Fin n → ℕ := fun i => (-β i).toNat
      have hb : negExp b = β := negExp_toNat hp
      rw [Finset.sum_eq_single b, ite_eq_left hb]
      · change F.coeffMono β - F.coeffMono (negExp b) = 0
        rw [hb, sub_self]
      · intro a _ ha
        exact ite_eq_right fun h => ha (negExp_injective (h.trans hb.symm))
      · intro h
        refine absurd (mem_multiIdxLe.mpr ?_) h
        have h2 := totalDegZ_negExp b
        rw [hb, hβ] at h2
        omega
  have h1 : (F * G).coeffMono α = (F' * G).coeffMono α := by
    have h2 : ((F - F') * G).coeffMono α = 0 := by
      unfold coeffMono
      rw [mul_toHahn_coeff_eq_zero_of_lt (F - F') G hF' (fun _ h => toHahn_coeff_eq_zero hG h) (by omega)]
      rfl
    have h3 : F * G = (F - F') * G + F' * G := by rw [← add_mul, sub_add_cancel]
    rw [h3, coeffMono_add, h2, zero_add]
  rw [h1, Finset.sum_mul, coeffMono_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← ofCoeff_mul_xiPow, mul_assoc, coeffMono_ofCoeff_mul, xiPow_mul_eq, coeffMono_mul_xiPow]

/-- The operators without positive powers of the derivatives are closed under composition. -/
theorem NonPos.mul {F G : MultivarPsiDO n 𝕜} (hF : NonPos F) (hG : NonPos G) : NonPos (F * G) := fun β k hk => by
  rw [coeffMono_mul hF hG β (N := (-totalDegZ β).toNat) (Int.self_le_toNat _)]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [NonPos.tauVec hG _ _ k, mul_zero]
  change 0 < β k - -(a k : ℤ)
  omega

/-- **The coefficients of a composition** `(A ∂^λ)(B ∂^μ) = A (tauVec λ B) ∂^(λ+μ)`:
`∑_{a+r+b=s} C(λ-a, r) A_a ∂ʳB_b`. -/
theorem coeffFam_mul_tauVec {A B : MultivarPsiDO n 𝕜} (hA : NonPos A) (hB : NonPos B) (lam : Fin n → 𝕜)
    (s : Fin n → ℕ) : coeffFam (A * tauVec lam B) s = ∑ a ∈ multiIdxLeCoord s, ∑ r ∈ multiIdxLeCoord (s - a),
      multiGenChooseVec (fun i => lam i - a i) r •
        (coeffFam A a * (CommDerivFamily.configRing n 𝕜).iterMulti r (coeffFam B (s - a - r))) := by
  have h := coeffMono_mul hA (NonPos.tauVec hB lam) (negExp s) (N := natWeight s) (by rw [totalDegZ_negExp]; omega)
  refine h.trans ?_
  rw [← Finset.sum_subset (s₁ := multiIdxLeCoord s)]
  · refine Finset.sum_congr rfl fun a ha => ?_
    rw [mem_multiIdxLeCoord] at ha
    have e1 : (fun i => ((negExp a i : ℤ) : 𝕜)) + lam = fun i => lam i - a i := funext fun i => by
      rw [Pi.add_apply]
      push_cast
      ring
    have e2 : negExp s - negExp a = negExp (s - a) := funext fun i => by
      change -(s i : ℤ) - -(a i : ℤ) = -((s i - a i : ℕ) : ℤ)
      have := ha i
      omega
    rw [tauVec_comp, e1, e2]
    change _ * coeffFam (tauVec _ B) (s - a) = _
    rw [coeffFam_tauVec hB, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => mul_smul_comm _ _ _
  · intro a ha
    rw [mem_multiIdxLeCoord] at ha
    exact mem_multiIdxLe.mpr (Finset.sum_le_sum fun i _ => ha i)
  · intro a _ ha
    rw [mem_multiIdxLeCoord] at ha
    push Not at ha
    obtain ⟨i, hi⟩ := ha
    rw [NonPos.tauVec (NonPos.tauVec hB lam) _ _ i, mul_zero]
    change 0 < -(s i : ℤ) - -(a i : ℤ)
    omega

end VertexAlgebraTools.Calogero
