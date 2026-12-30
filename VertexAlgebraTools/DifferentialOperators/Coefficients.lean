module

public import VertexAlgebraTools.DifferentialOperators.FractionalPowers
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Coefficients of products and of powers of operators

Let `F = ∑_α F_α ξ^α`, `α ∈ ℤⁿ`, be a formal pseudodifferential operator in `n` variables. The coefficient `F_α` of the
monomial `ξ^α = ξ₁^α₁ ⋯ ξₙ^αₙ` in the formal derivatives is `coeffMono F α` (in
`VertexAlgebraTools.DifferentialOperators.PseudoDifferential`), an element of an associative algebra `A` with commuting
derivations `∂₁, …, ∂ₙ`. The base ring `𝕜` is a commutative `ℚ`-algebra. This file contains the rules for the
coefficients of simple products and of the powers of an operator.

* `coeffMono_mul_xiPow`: `(F ξ^β)_α = F_{α-β}`.
* `coeffMono_ofCoeff_mul`: `(f F)_α = f F_α` for `f ∈ A`.
* `coeffMono_xi_mul`: `(ξᵣ F)_α = F_{α-eᵣ} + ∂ᵣ(F_α)`, where `eᵣ` is the unit vector in the direction `r`. This is the
  Leibniz rule.

Let `P` be an operator with the leading term `L₀ = ξ₁ ⋯ ξₙ`, and let `P^λ`, `λ ∈ 𝕜`, be its powers. The operator
`P^λ L₀^(-λ)` is `fractionalPowFactor` in `VertexAlgebraTools.DifferentialOperators.FractionalPowers`.

* `coeffMono_fractionalPowFactor_isPolyFun`: every coefficient of `P^λ L₀^(-λ)` is a polynomial in `λ` with coefficients
  in `A`.
* `coeffMono_fractionalPowFactor_eq_zero`: if the coefficient of `ξ^α` in `P^k L₀^(-k)` is zero for every natural number
  `k`, then it is zero in `P^λ L₀^(-λ)` for every `λ ∈ 𝕜`.

The last statement follows because a polynomial that vanishes at all natural numbers is zero. The file contains no
formula for the coefficients of the product of two arbitrary operators. This product is defined in
`VertexAlgebraTools.DifferentialOperators.Composition`.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools


section Coefficients

variable {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] {n : ℕ} {A : Type*} [Ring A] [Algebra 𝕜 A]
  {D : CommDerivFamily 𝕜 n A}

open PsiDS

omit [Algebra ℚ 𝕜] in
/-- The coefficient of `ξ^α` in a sum `F + G` of two operators is the sum of the coefficients of `ξ^α` in `F` and in
`G`. -/
theorem coeffMono_add (F G : PsiDS D) (α : Fin n → ℤ) :
    (F + G).coeffMono α = F.coeffMono α + G.coeffMono α := by
  unfold coeffMono
  rw [toHahn_add, HahnSeries.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

omit [Algebra ℚ 𝕜] in
/-- The coefficients of the operator zero. -/
theorem coeffMono_zero (α : Fin n → ℤ) : (0 : PsiDS D).coeffMono α = 0 := by
  unfold coeffMono
  rw [toHahn_zero, HahnSeries.coeff_zero]; rfl

/-- The coefficient of `ξ^α` in a finite sum of operators is the sum of the coefficients of `ξ^α` in its terms. -/
theorem coeffMono_sum {ι : Type*} (s : Finset ι) (f : ι → PsiDS D) (α : Fin n → ℤ) :
    (∑ i ∈ s, f i).coeffMono α = ∑ i ∈ s, (f i).coeffMono α := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, coeffMono_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, coeffMono_add, ih]

/-- Composition with `ξ^β` from the right shifts the coefficients: the coefficient of `ξ^α` in `F ξ^β` is the
coefficient of `ξ^(α-β)` in `F`. -/
theorem coeffMono_mul_xiPow (F : PsiDS D) (α β : Fin n → ℤ) :
    (F * xiPow β).coeffMono α = F.coeffMono (α - β) := by
  unfold coeffMono
  rw [mul_xiPow_coeff]
  have e : -totalDegZ α + totalDegZ β = -totalDegZ (α - β) := by rw [totalDegZ_sub]; ring
  rw [e, AddMonoidAlgebra.coeff_mul_single_apply, mul_one, sub_eq_add_neg]

/-- Multiplication by an element `f` of `A` from the left: the coefficient of `ξ^α` in `f F` is `f F_α`, where `F_α` is
the coefficient of `ξ^α` in `F`. -/
theorem coeffMono_ofCoeff_mul (f : A) (F : PsiDS D) (α : Fin n → ℤ) :
    (ofCoeff (D := D) f * F).coeffMono α = f * F.coeffMono α := by
  unfold coeffMono
  set c := -totalDegZ α with hc
  have h0 : ∀ a : ℤ, a ≠ 0 → (ofCoeff (D := D) f).toHahn.coeff a = 0 := fun a ha => by
    rw [ofCoeff, toHahn_singleMon, totalDegZ_zero, neg_zero, HahnSeries.coeff_single_of_ne ha]
  have h1 : (ofCoeff (D := D) f).toHahn.coeff 0 = AddMonoidAlgebra.single 0 f := by
    rw [ofCoeff, toHahn_singleMon, totalDegZ_zero, neg_zero, HahnSeries.coeff_single_same]
  have hF : ∀ b < F.toHahn.order, F.toHahn.coeff b = 0 := fun _ h =>
    HahnSeries.coeff_eq_zero_of_lt_order h
  have key : (ofCoeff (D := D) f * F).toHahn.coeff c =
      AddMonoidAlgebra.single 0 f * F.toHahn.coeff c := by
    rw [mul_toHahn_coeff_box (ofCoeff f) F c 0 F.toHahn.order (max 0 (c - F.toHahn.order))
      (c - F.toHahn.order).toNat (fun a ha => h0 a ha.ne) hF (by omega) (le_max_right _ _),
      Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single 0]
      · rw [symMulDrop_zero, h1, sub_zero, Nat.cast_zero, sub_zero]
      · intro a _ ha; rw [h0 a ha, symMulDrop_zero_left]
      · intro h; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, le_max_left _ _⟩) h
    · intro m _ hm
      refine Finset.sum_eq_zero fun a _ => ?_
      by_cases ha : a = 0
      · subst ha
        rw [h1]
        unfold symMulDrop
        refine Finset.sum_eq_zero fun γ hγ => ?_
        have hγ0 : γ ≠ 0 := fun h => hm (by
          rw [← mem_multiIdxOfSum.mp hγ, h, natWeight_zero])
        unfold symPair
        rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
        refine Finset.sum_eq_zero fun β _ => ?_
        have h2 : multiGenChoose (𝕜 := 𝕜) (0 : Fin n → ℤ) γ = 0 := by
          have h3 := multiGenChooseVec_zero_left_eq_zero (𝕜 := 𝕜) hγ0
          unfold multiGenChoose
          rw [← h3]
          congr 1
          funext r
          simp
        dsimp only
        rw [h2, zero_smul]
      · rw [h0 a ha, symMulDrop_zero_left]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h
  rw [key, AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff α fun γ _ => by rw [zero_add]]

/-- Composition with the formal derivative `ξᵣ` from the left: the coefficient of `ξ^α` in `ξᵣ F` is
`F_{α-eᵣ} + ∂ᵣ(F_α)`. Here `F_α` is the coefficient of `ξ^α` in `F`, and `eᵣ` is the unit vector in the direction
`r`. This is the Leibniz rule. -/
theorem coeffMono_xi_mul (r : Fin n) (F : PsiDS D) (α : Fin n → ℤ) :
    (xi (D := D) r * F).coeffMono α =
      F.coeffMono (α - Pi.single r 1) + D.deriv r (F.coeffMono α) := by
  have key : ∀ c : ℤ, (xi (D := D) r * F).toHahn.coeff c =
      AddMonoidAlgebra.single (Pi.single r 1) 1 * F.toHahn.coeff (c + 1) +
        RawSymbol.derivZSym D r (F.toHahn.coeff c) := by
    intro c
    let Mmax : ℕ := max 1 (c + 1 - F.toHahn.order).toNat
    rw [xi, xiPow_mul_coeff (Pi.single r 1) F c Mmax (by rw [totalDegZ_single]; omega)]
    have hsub : Finset.range 2 ⊆ Finset.range (Mmax + 1) := Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_range_succ, Finset.sum_range_one, symMulDrop_zero, symMulDrop_one,
        totalDegZ_single, Nat.cast_zero, sub_zero, Nat.cast_one, add_sub_cancel_right]
      congr 1
      rw [Finset.sum_eq_single r]
      · rw [RawSymbol.derivXiSym_single, Pi.single_eq_same, Int.cast_one, one_smul, sub_self,
          ← AddMonoidAlgebra.one_def, one_mul]
      · intro s _ hsr
        rw [RawSymbol.derivXiSym_single, Pi.single_eq_of_ne hsr, Int.cast_zero, zero_smul, zero_mul]
      · intro h; exact absurd (Finset.mem_univ r) h
    · intro m _ hm
      have hm2 : 2 ≤ m := by rw [Finset.mem_range] at hm; omega
      unfold symMulDrop
      refine Finset.sum_eq_zero fun γ hγ => ?_
      have hw : natWeight γ = m := mem_multiIdxOfSum.mp hγ
      unfold symPair
      rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
      refine Finset.sum_eq_zero fun β _ => ?_
      dsimp only
      have hzero : multiGenChoose (𝕜 := 𝕜) (Pi.single r 1) γ = 0 := by
        by_cases hex : ∃ s : Fin n, s ≠ r ∧ γ s ≠ 0
        · obtain ⟨s, hsr, hgs⟩ := hex
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hgs
          unfold multiGenChoose multiGenChooseVec
          refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
          simp [Pi.single_eq_of_ne hsr, hk]
        · push Not at hex
          have hgr : γ r = m := by
            rw [← hw, natWeight, Finset.sum_eq_single r]
            · intro s _ hsr; exact hex s hsr
            · intro h; exact absurd (Finset.mem_univ r) h
          unfold multiGenChoose multiGenChooseVec
          refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
          simp only [Pi.single_eq_same, Int.cast_one]
          rw [show (1 : 𝕜) = ((1 : ℕ) : 𝕜) by simp, genChoose_natCast,
            Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
      rw [hzero, zero_smul]
  unfold coeffMono
  rw [key, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, RawSymbol.single_one_mul_apply,
    RawSymbol.derivZSym_apply]
  have e : -totalDegZ α + 1 = -totalDegZ (α - Pi.single r 1) := by
    rw [totalDegZ_sub, totalDegZ_single]; ring
  rw [e]

omit [Algebra ℚ 𝕜] in
/-- The coefficient of `ξ^α` in the operator `1` is `1` for `α = 0` and `0` otherwise. -/
theorem coeffMono_one (α : Fin n → ℤ) : (1 : PsiDS D).coeffMono α = if α = 0 then 1 else 0 := by
  unfold coeffMono
  rw [toHahn_one]
  by_cases h : α = 0
  · subst h
    rw [totalDegZ_zero, neg_zero, HahnSeries.coeff_single_same, ite_eq_left rfl]
    exact Finsupp.single_eq_same
  · rw [ite_eq_right h]
    by_cases h0 : -totalDegZ α = 0
    · rw [h0, HahnSeries.coeff_single_same]
      exact Finsupp.single_eq_of_ne h
    · rw [HahnSeries.coeff_single_of_ne h0]; rfl

omit [Algebra ℚ 𝕜] in
/-- The coefficient of `ξ^α` in the operator `f ξ^β` is `f` for `α = β` and `0` otherwise. -/
theorem coeffMono_singleMon (β : Fin n → ℤ) (f : A) (α : Fin n → ℤ) :
    (singleMon (D := D) β f).coeffMono α = if β = α then f else 0 := by
  unfold coeffMono
  rw [toHahn_singleMon]
  by_cases h : β = α
  · subst h
    rw [HahnSeries.coeff_single_same, ite_eq_left rfl]
    exact Finsupp.single_eq_same
  · rw [ite_eq_right h]
    by_cases h0 : -totalDegZ α = -totalDegZ β
    · rw [h0, HahnSeries.coeff_single_same]
      exact Finsupp.single_eq_of_ne (Ne.symm h)
    · rw [HahnSeries.coeff_single_of_ne h0]; rfl

/-- Let `P` be an operator with the leading term `L₀ = ξ₁ ⋯ ξₙ`. The coefficient of `ξ^α` in `P^λ L₀^(-λ)`
(`fractionalPowFactor`) is a polynomial in the exponent `λ ∈ 𝕜`, with coefficients in `A`. -/
theorem coeffMono_fractionalPowFactor_isPolyFun {P : PsiDS D} (hP : IsMonic P) (α : Fin n → ℤ) :
    IsPolyFun 𝕜 fun lam : 𝕜 => (fractionalPowFactor P hP lam).coeffMono α := by
  let L : RawSymbol n A →ₗ[𝕜] A :=
    { toFun := fun S => S.coeff α
      map_add' := fun S T => by rw [AddMonoidAlgebra.coeff_add]; rfl
      map_smul' := fun r S => by rw [AddMonoidAlgebra.coeff_smul]; rfl }
  exact IsPolyFun.map_linear L (fractionalPowFactor_isPolyFun hP (-totalDegZ α))

/-- Let `P` be an operator with the leading term `L₀ = ξ₁ ⋯ ξₙ`. If the coefficient of `ξ^α` in `P^k L₀^(-k)` is zero
for every natural number `k`, then the coefficient of `ξ^α` in `P^λ L₀^(-λ)` (`fractionalPowFactor`) is zero for
every `λ ∈ 𝕜`. The base ring `𝕜` can be any commutative `ℚ`-algebra. -/
theorem coeffMono_fractionalPowFactor_eq_zero {P : PsiDS D} (hP : IsMonic P) (α : Fin n → ℤ)
    (h : ∀ k : ℕ, (P ^ k * prodDerivPow (-(k : ℤ))).coeffMono α = 0) (lam : 𝕜) :
    (fractionalPowFactor P hP lam).coeffMono α = 0 := by
  refine IsPolyFun.eq_of_nat (coeffMono_fractionalPowFactor_isPolyFun hP α) (IsPolyFun.const 0)
    (fun k => ?_) lam
  rw [fractionalPowFactor_nat, h]

end Coefficients

end VertexAlgebraTools
