module

public import W1Infinity.Operators.FractionalPower
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A criterion for monicity of finite sums of monomials
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.Algebra
open W1Infinity.Algebra.PsiDS

variable {𝕜 : Type*} [CommRing 𝕜] {n : ℕ}

section Monicity

variable {A : Type*} [Ring A] [Algebra 𝕜 A] {D : CommDerivFamily 𝕜 n A}

/-- A finite symbol with one leading term `∂₁ ⋯ ∂ₙ` and lower-order remainder
is monic in the sense used by the fractional power construction. -/
theorem monic_of_top_term [Algebra ℚ 𝕜] {ι : Type*} (s : Finset ι) {i : ι} (hi : i ∈ s)
    (α : ι → Fin n → ℤ) (a : ι → A) (hα : α i = fun _ => 1) (ha : a i = 1)
    (hlower : ∀ j ∈ s, j ≠ i → totalDegZ (α j) < (n : ℤ)) :
    IsMonicL0 (∑ j ∈ s, singleMon (D := D) (α j) (a j)) := by
  classical
  let f := fun j => singleMon (D := D) (α j) (a j)
  have htop : f i = L0Pow 1 := by
    unfold f
    rw [hα, ha]
    rfl
  have hrest : ordTot (∑ j ∈ s.erase i, f j) ≤ (((n : ℤ) - 1 : ℤ) : WithBot ℤ) := by
    refine ordTot_sum_le _ f _ fun j hj => (ordTot_singleMon_le (α j) (a j)).trans ?_
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hj
    exact WithBot.coe_le_coe.mpr (Int.le_sub_one_of_lt (hlower j hmem hne))
  unfold IsMonicL0
  rw [← Finset.add_sum_erase s f hi, htop, add_mul, ← L0Pow_add, add_neg_cancel, L0Pow_zero,
    add_comm (1 : PsiDS D), add_sub_cancel_right]
  simpa only [Int.mul_neg_one, sub_eq_add_neg, add_right_comm, add_neg_cancel, zero_add] using
    ordTot_mul_L0Pow_le _ (-1) hrest

/-- The derivative exponents of the fixed points of a permutation. -/
def fixedExponents (σ : Equiv.Perm (Fin n)) (i : Fin n) : ℤ := if σ i = i then 1 else 0

/-- The unique term of order `n` is indexed by the identity, even if the chosen
permutations include cycles of length greater than two. -/
theorem monic_of_permutations [Algebra ℚ 𝕜] (s : Finset (Equiv.Perm (Fin n))) (h : 1 ∈ s)
    (a : Equiv.Perm (Fin n) → A) (ha : a 1 = 1) :
    IsMonicL0 (∑ σ ∈ s, singleMon (D := D) (fixedExponents σ) (a σ)) := by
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

end W1Infinity
