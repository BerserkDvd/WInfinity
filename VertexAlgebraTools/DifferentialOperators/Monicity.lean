module

public import VertexAlgebraTools.DifferentialOperators.FractionalPowers
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A criterion for monicity of finite sums of monomials

The powers `P^λ` of a pseudodifferential operator `P` in `n` variables are defined if `P` has the leading term
`∂₁ ⋯ ∂ₙ`, that is, if the order of `P - ∂₁ ⋯ ∂ₙ` is at most `n - 1`. Such an operator is called monic (`IsMonic` in
`VertexAlgebraTools.DifferentialOperators.FractionalPowers`). This file verifies the condition for finite sums of
monomials `a ∂₁^α₁ ⋯ ∂ₙ^αₙ`, `α ∈ ℤⁿ`. The order of such a monomial is at most `α₁ + ⋯ + αₙ`. The formal derivatives,
elsewhere denoted by `ξᵢ`, are written `∂ᵢ` here. The coefficients `a` lie in an associative algebra over a commutative
`ℚ`-algebra, with arbitrary commuting derivations. The algebra need not be commutative.

* `monic_of_top_term`: the condition holds if one term of the sum is `∂₁ ⋯ ∂ₙ` with the coefficient `1` and
  `α₁ + ⋯ + αₙ < n` for all other terms.
* `monic_of_permutations`: let `s` be a finite set of permutations `σ` of `n` points that contains the identity. The
  condition holds for `∑_{σ ∈ s} a_σ ∏_{σ(i) = i} ∂ᵢ` if the coefficient `a_σ` of the identity is `1`. The product is
  over the fixed points of `σ`. Its exponents, one at the fixed points and zero elsewhere, are `fixedExponents σ`.

The second statement follows from the first, because only the identity fixes all `n` points. The permutations need not
be involutions. For involutions the sum has the form that appears in Wick's theorem: `σ` exchanges the points of each
contracted pair, and every other point contributes a derivative.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open PsiDS

variable {𝕜 : Type*} [CommRing 𝕜] {n : ℕ}

section Monicity

variable {A : Type*} [Ring A] [Algebra 𝕜 A] {D : CommDerivFamily 𝕜 n A}

/-- Consider a finite sum of monomials `a ∂₁^α₁ ⋯ ∂ₙ^αₙ` with `α ∈ ℤⁿ`. If one term is `∂₁ ⋯ ∂ₙ` with the coefficient
`1`, and if `α₁ + ⋯ + αₙ < n` for all other terms, then the sum has the leading term `∂₁ ⋯ ∂ₙ` in the sense of
`IsMonic`. So its powers with arbitrary exponents in the commutative `ℚ`-algebra `𝕜` are defined
(`fractionalPow`). -/
theorem monic_of_top_term [Algebra ℚ 𝕜] {ι : Type*} (s : Finset ι) {i : ι} (hi : i ∈ s)
    (α : ι → Fin n → ℤ) (a : ι → A) (hα : α i = fun _ => 1) (ha : a i = 1)
    (hlower : ∀ j ∈ s, j ≠ i → totalDegZ (α j) < (n : ℤ)) :
    IsMonic (∑ j ∈ s, singleMon (D := D) (α j) (a j)) := by
  classical
  let f := fun j => singleMon (D := D) (α j) (a j)
  have htop : f i = prodDerivPow 1 := by
    unfold f
    rw [hα, ha]
    rfl
  have hrest : ordTot (∑ j ∈ s.erase i, f j) ≤ (((n : ℤ) - 1 : ℤ) : WithBot ℤ) := by
    refine ordTot_sum_le _ f _ fun j hj => (ordTot_singleMon_le (α j) (a j)).trans ?_
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hj
    exact WithBot.coe_le_coe.mpr (Int.le_sub_one_of_lt (hlower j hmem hne))
  unfold IsMonic
  rw [← Finset.add_sum_erase s f hi, htop, add_mul, ← prodDerivPow_add, add_neg_cancel, prodDerivPow_zero,
    add_comm (1 : PsiDS D), add_sub_cancel_right]
  simpa only [Int.mul_neg_one, sub_eq_add_neg, add_right_comm, add_neg_cancel, zero_add] using
    ordTot_mul_prodDerivPow_le _ (-1) hrest

/-- The exponents of the product `∏_{σ(i) = i} ∂ᵢ` of the derivatives over the fixed points of a permutation `σ`: the
exponent of `∂ᵢ` is `1` if `σ` fixes `i`, and `0` otherwise. -/
def fixedExponents (σ : Equiv.Perm (Fin n)) (i : Fin n) : ℤ := if σ i = i then 1 else 0

/-- Let `s` be a finite set of permutations of `n` points that contains the identity, and let `a_σ` be coefficients,
with the value `1` for the identity. Then the sum `∑_{σ ∈ s} a_σ ∏_{σ(i) = i} ∂ᵢ` has the leading term `∂₁ ⋯ ∂ₙ` in
the sense of `IsMonic`. The reason is that only the identity fixes all `n` points. The permutations can have
cycles of any length. -/
theorem monic_of_permutations [Algebra ℚ 𝕜] (s : Finset (Equiv.Perm (Fin n))) (h : 1 ∈ s)
    (a : Equiv.Perm (Fin n) → A) (ha : a 1 = 1) :
    IsMonic (∑ σ ∈ s, singleMon (D := D) (fixedExponents σ) (a σ)) := by
  refine monic_of_top_term s h fixedExponents a (by funext i; simp [fixedExponents]) ha ?_
  intro σ _ hσ
  obtain ⟨i, hi⟩ : ∃ i, σ i ≠ i := by
    by_contra! hfix
    exact hσ (Equiv.ext hfix)
  calc
    totalDegZ (fixedExponents σ) < ∑ _i : Fin n, (1 : ℤ) := by
      refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
      · unfold fixedExponents; split <;> simp
      · simp [fixedExponents, hi]
    _ = (n : ℤ) := by simp

end Monicity

end VertexAlgebraTools
