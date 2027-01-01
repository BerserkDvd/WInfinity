module

public import W1Infinity.Yangian.Automorphisms.Shift

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The Serre relations of the affine Yangian of `gl₁`

The Serre relations `∑ [e_p, [e_q, e_{r+1}]] = 0`, where the sum is over the permutations `(p, q, r)` of three
indices, follow from the single relation `[e₀, [e₀, e₁]] = 0` and the relations between the `ψ_i` and the `e_j`, which
are proved in `W1Infinity.Yangian.Automorphisms.Shift`. See Arbesfeld and Schiffmann, arXiv:1209.0429, (3.4) and Theorem
3.1.

* `Serre.sym3_serre_eq_zero`: if there are elements `T₁`, `T₂`, `T₃` with `[T_n, X_j] = X_{j+n}` for all `j`, then the
  Serre relations for `X` follow from the one at `(0, 0, 0)`. Think of the indices `(i, j, k)` as the symmetrized
  monomial `xⁱyʲzᵏ`. The bracket with `T_n` is then the multiplication by the power sum `xⁿ + yⁿ + zⁿ`, and the power
  sums of degrees `1`, `2`, `3` generate the symmetric polynomials in three variables over a `ℚ`-algebra.
  `Serre.eq_zero_of_powerSums` is the elementary form of this argument.
* `Serre.shiftTwo`, `Serre.shiftThree`: such elements `T₂`, `T₃`, made from `t`, `ψ₁`, `ψ₂`, `ψ₄`, `ψ₅`. One can take
  `T₁ = t`.
* `Seed.serre_e_all`, `Seed.serre_f_all`: the Serre relations for all indices.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian

open VertexAlgebraTools

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Serre

/-! ### Symmetric functions of three indices -/

section Symmetric

/-- A sum over all permutations of three indices does not change when the first two indices are exchanged. -/
theorem sym3_swap_left {B : Type*} [AddCommMonoid B] (F : ℕ → ℕ → ℕ → B) (i j k : ℕ) :
    sym3 F i j k = sym3 F j i k := by
  unfold sym3; abel

/-- A sum over all permutations of three indices does not change when the last two indices are exchanged. -/
theorem sym3_swap_right {B : Type*} [AddCommMonoid B] (F : ℕ → ℕ → ℕ → B) (i j k : ℕ) :
    sym3 F i j k = sym3 F i k j := by
  unfold sym3; abel

/-- Let `S` be a symmetric function of three indices with `S 0 0 0 = 0`. If the products of `S` with the power sums of
degrees `1`, `2`, `3` vanish wherever `S` vanishes, then `S = 0`. -/
theorem eq_zero_of_powerSums (R : Type*) {B : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup B] [Module R B]
    {S : ℕ → ℕ → ℕ → B} (swap_left : ∀ i j k, S i j k = S j i k) (swap_right : ∀ i j k, S i j k = S i k j)
    (zero : S 0 0 0 = 0)
    (step : ∀ n, 1 ≤ n → n ≤ 3 → ∀ i j k, S i j k = 0 → S (i + n) j k + S i (j + n) k + S i j (k + n) = 0)
    (i j k : ℕ) : S i j k = 0 := by
  suffices H : ∀ d i j k, i + j + k = d → S i j k = 0 from H _ i j k rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  have p₁ : ∀ i j k, i + j + k + 1 = d → S (i + 1) j k + S i (j + 1) k + S i j (k + 1) = 0 := fun i j k h =>
    step 1 le_rfl (by omega) i j k (ih _ (by omega) i j k rfl)
  have p₂ : ∀ i j k, i + j + k + 2 = d → S (i + 2) j k + S i (j + 2) k + S i j (k + 2) = 0 := fun i j k h =>
    step 2 (by omega) (by omega) i j k (ih _ (by omega) i j k rfl)
  have p₃ : ∀ i j k, i + j + k + 3 = d → S (i + 3) j k + S i (j + 3) k + S i j (k + 3) = 0 := fun i j k h =>
    step 3 (by omega) le_rfl i j k (ih _ (by omega) i j k rfl)
  -- multiplication by the elementary symmetric polynomials of degrees two and three
  have e₂ : ∀ i j k, i + j + k + 2 = d → S (i + 1) (j + 1) k + S (i + 1) j (k + 1) + S i (j + 1) (k + 1) = 0 := by
    intro i j k h
    have a₁ : S (i + 2) j k + S (i + 1) (j + 1) k + S (i + 1) j (k + 1) = 0 := p₁ (i + 1) j k (by omega)
    have a₂ : S (i + 1) (j + 1) k + S i (j + 2) k + S i (j + 1) (k + 1) = 0 := p₁ i (j + 1) k (by omega)
    have a₃ : S (i + 1) j (k + 1) + S i (j + 1) (k + 1) + S i j (k + 2) = 0 := p₁ i j (k + 1) (by omega)
    refine eq_zero_of_natCast_smul (R := R) (n := 2) (by omega) ?_
    push_cast
    linear_combination (norm := module) a₁ + a₂ + a₃ - p₂ i j k h
  have e₃ : ∀ i j k, i + j + k + 3 = d → S (i + 1) (j + 1) (k + 1) = 0 := by
    intro i j k h
    have a₁ : S (i + 2) (j + 1) k + S (i + 2) j (k + 1) + S (i + 1) (j + 1) (k + 1) = 0 := e₂ (i + 1) j k (by omega)
    have a₂ : S (i + 1) (j + 2) k + S (i + 1) (j + 1) (k + 1) + S i (j + 2) (k + 1) = 0 := e₂ i (j + 1) k (by omega)
    have a₃ : S (i + 1) (j + 1) (k + 1) + S (i + 1) j (k + 2) + S i (j + 1) (k + 2) = 0 := e₂ i j (k + 1) (by omega)
    have b₁ : S (i + 3) j k + S (i + 2) (j + 1) k + S (i + 2) j (k + 1) = 0 := p₁ (i + 2) j k (by omega)
    have b₂ : S (i + 1) (j + 2) k + S i (j + 3) k + S i (j + 2) (k + 1) = 0 := p₁ i (j + 2) k (by omega)
    have b₃ : S (i + 1) j (k + 2) + S i (j + 1) (k + 2) + S i j (k + 3) = 0 := p₁ i j (k + 2) (by omega)
    refine eq_zero_of_natCast_smul (R := R) (n := 3) (by omega) ?_
    push_cast
    linear_combination (norm := module) a₁ + a₂ + a₃ - b₁ - b₂ - b₃ + p₃ i j k h
  -- one index is zero
  have c₂ : ∀ i j, i + j + 2 = d → S (i + 1) (j + 1) 0 = 0 := by
    intro i j h
    have h₂ : S (i + 1) (j + 1) 0 + S (i + 1) j 1 + S i (j + 1) 1 = 0 := e₂ i j 0 (by omega)
    rcases i with _ | i <;> rcases j with _ | j
    · refine eq_zero_of_natCast_smul (R := R) (n := 3) (by omega) ?_
      rw [swap_right (0 + 1) 0 1, swap_left 0 (0 + 1) 1, swap_right (0 + 1) 0 1] at h₂
      push_cast
      linear_combination (norm := module) h₂
    · refine eq_zero_of_natCast_smul (R := R) (n := 2) (by omega) ?_
      have h₃ : S (0 + 1) (j + 1) 1 = 0 := e₃ 0 j 0 (by omega)
      rw [h₃, swap_left 0 (j + 1 + 1) 1, swap_right (j + 1 + 1) 0 1, swap_left (j + 1 + 1) 1 0] at h₂
      push_cast
      linear_combination (norm := module) h₂
    · refine eq_zero_of_natCast_smul (R := R) (n := 2) (by omega) ?_
      have h₃ : S (i + 1) (0 + 1) 1 = 0 := e₃ i 0 0 (by omega)
      rw [h₃, swap_right (i + 1 + 1) 0 1] at h₂
      push_cast
      linear_combination (norm := module) h₂
    · have h₃ : S (i + 1 + 1) (j + 1) 1 = 0 := e₃ (i + 1) j 0 (by omega)
      have h₄ : S (i + 1) (j + 1 + 1) 1 = 0 := e₃ i (j + 1) 0 (by omega)
      rwa [h₃, h₄, add_zero, add_zero] at h₂
  -- two indices are zero
  have c₁ : ∀ i, i + 1 = d → S (i + 1) 0 0 = 0 := by
    intro i h
    have h₁ : S (i + 1) 0 0 + S i 1 0 + S i 0 1 = 0 := p₁ i 0 0 (by omega)
    rw [swap_right i 0 1] at h₁
    rcases i with _ | i
    · refine eq_zero_of_natCast_smul (R := R) (n := 3) (by omega) ?_
      rw [swap_left 0 1 0] at h₁
      push_cast
      linear_combination (norm := module) h₁
    · have h₂ : S (i + 1) 1 0 = 0 := c₂ i 0 (by omega)
      rwa [h₂, add_zero, add_zero] at h₁
  intro i j k h
  rcases i with _ | i <;> rcases j with _ | j <;> rcases k with _ | k
  · exact zero
  · rw [swap_right, swap_left]; exact c₁ k (by omega)
  · rw [swap_left]; exact c₁ j (by omega)
  · rw [swap_left, swap_right]; exact c₂ j k (by omega)
  · exact c₁ i (by omega)
  · rw [swap_right]; exact c₂ i k (by omega)
  · exact c₂ i j (by omega)
  · exact e₃ i j k (by omega)

end Symmetric

/-! ### Elements that shift the index -/

section Shift

variable {A : Type*} [Ring A]

/-- If the bracket with `T` adds `n` to the index of `X`, then it multiplies the Serre expression by the power sum of
degree `n`. -/
theorem lie_sym3_serre {X : ℕ → A} {T : A} {n : ℕ} (hT : ∀ j, ⁅T, X j⁆ = X (j + n)) (i j k : ℕ) :
    ⁅T, sym3 (fun p q r => ⁅X p, ⁅X q, X (r + 1)⁆⁆) i j k⁆ =
      sym3 (fun p q r => ⁅X p, ⁅X q, X (r + 1)⁆⁆) (i + n) j k +
        sym3 (fun p q r => ⁅X p, ⁅X q, X (r + 1)⁆⁆) i (j + n) k +
        sym3 (fun p q r => ⁅X p, ⁅X q, X (r + 1)⁆⁆) i j (k + n) := by
  have key : ∀ p q r, ⁅T, ⁅X p, ⁅X q, X (r + 1)⁆⁆⁆ =
      ⁅X (p + n), ⁅X q, X (r + 1)⁆⁆ + ⁅X p, ⁅X (q + n), X (r + 1)⁆⁆ + ⁅X p, ⁅X q, X (r + n + 1)⁆⁆ := by
    intro p q r
    rw [leibniz_lie T, leibniz_lie T, hT, hT, hT, lie_add, Nat.add_right_comm r 1 n, ← add_assoc]
  simp only [sym3, lie_add, key]
  abel

/-- **The Serre relations from shifts.** If `T₁`, `T₂`, `T₃` satisfy `[T_n, X_j] = X_{j+n}` and `[X₀, [X₀, X₁]] = 0`,
then the Serre relations hold for all indices. -/
theorem sym3_serre_eq_zero (R : Type*) [CommRing R] [Algebra ℚ R] [Algebra R A] {X : ℕ → A} {T₁ T₂ T₃ : A}
    (h₁ : ∀ j, ⁅T₁, X j⁆ = X (j + 1)) (h₂ : ∀ j, ⁅T₂, X j⁆ = X (j + 2)) (h₃ : ∀ j, ⁅T₃, X j⁆ = X (j + 3))
    (base : ⁅X 0, ⁅X 0, X 1⁆⁆ = 0) (i j k : ℕ) :
    sym3 (fun p q r => ⁅X p, ⁅X q, X (r + 1)⁆⁆) i j k = 0 := by
  refine eq_zero_of_powerSums R (S := sym3 fun p q r => ⁅X p, ⁅X q, X (r + 1)⁆⁆) (sym3_swap_left _) (sym3_swap_right _)
    ?_ ?_ i j k
  · simp only [sym3, Nat.zero_add, base, add_zero]
  · intro n hn hn' i j k h
    obtain ⟨T, hT⟩ : ∃ T : A, ∀ j, ⁅T, X j⁆ = X (j + n) := by
      obtain rfl | rfl | rfl : n = 1 ∨ n = 2 ∨ n = 3 := by omega
      exacts [⟨T₁, h₁⟩, ⟨T₂, h₂⟩, ⟨T₃, h₃⟩]
    rw [← lie_sym3_serre hT, h, lie_zero]

end Shift

/-! ### The shifts made from `t` and the `ψ_i` -/

section Construction

variable {R A : Type*} [CommRing R] [Algebra ℚ R] [Ring A] [Algebra R A]

/-- The element `T₂ = (ψ₄ - 6σ₃ψ₀ t + σ₂ψ₂ - σ₃ψ₁ψ₂)/12`, whose bracket with `e_j` is `e_{j+2}`. Here `ψ₀ = p`. -/
def shiftTwo (σ₂ σ₃ p : R) (t : A) (Ψ : ℕ → A) : A :=
  ratInv R 12 • (Ψ 4 - (6 * (σ₃ * p)) • t + σ₂ • Ψ 2 - σ₃ • (Ψ 1 * Ψ 2))

/-- The element `T₃ = (ψ₅ - (σ₃/2)ψ₂² - 12σ₃ψ₀ T₂ + 10σ₂ t - 6σ₃ψ₁ t + σ₂σ₃ψ₀ψ₂)/20`, whose bracket with `e_j` is
`e_{j+3}`. Here `ψ₀ = p`. -/
def shiftThree (σ₂ σ₃ p : R) (t : A) (Ψ : ℕ → A) : A :=
  ratInv R 20 • (Ψ 5 - (ratInv R 2 * σ₃) • (Ψ 2 * Ψ 2) - (12 * (σ₃ * p)) • shiftTwo σ₂ σ₃ p t Ψ + (10 * σ₂) • t -
    (6 * σ₃) • (Ψ 1 * t) + (σ₂ * (σ₃ * p)) • Ψ 2)

end Construction

end Serre

/-! ### The Serre relations -/

section Relations

variable {R A : Type*} [CommRing R] [Algebra ℚ R] [Ring A] [Algebra R A] {σ₂ σ₃ p : R} {t e₀ f₀ : A}

/-- `[ψ₅, e_j] = 20 e_{j+3} + 12σ₃ψ₀ e_{j+2} - 10σ₂ e_{j+1} + 6σ₃ψ₁e_{j+1} - 2σ₂σ₃ψ₀ e_j + σ₃(ψ₂e_j + e_jψ₂)`. -/
theorem Seed.psi5_e_all (h : Seed σ₂ σ₃ p t e₀ f₀) (j : ℕ) :
    ⁅psiMode t e₀ f₀ 5, eMode t e₀ j⁆ = (20 : R) • eMode t e₀ (j + 3) + (12 * (σ₃ * p)) • eMode t e₀ (j + 2) -
      (10 * σ₂) • eMode t e₀ (j + 1) + (6 * σ₃) • (psiMode t e₀ f₀ 1 * eMode t e₀ (j + 1)) -
      (2 * (σ₂ * (σ₃ * p))) • eMode t e₀ j +
      σ₃ • (psiMode t e₀ f₀ 2 * eMode t e₀ j + eMode t e₀ j * psiMode t e₀ f₀ 2) := by
  have h1 := h.psie_all 2 j
  simp only [cubic, anti, Nat.reduceAdd, h.psi4_e_all, h.psi3_e_all, h.psi2_e_all, Nat.add_assoc] at h1
  linear_combination (norm := module) h1

/-- The bracket with `T₂` shifts the index by two. -/
theorem Seed.lie_shiftTwo (h : Seed σ₂ σ₃ p t e₀ f₀) (j : ℕ) :
    ⁅Serre.shiftTwo σ₂ σ₃ p t (psiMode t e₀ f₀), eMode t e₀ j⁆ = eMode t e₀ (j + 2) := by
  have r : (12 : R) * ratInv R 12 = 1 := mul_ratInv R (n := 12) (by omega)
  rw [Serre.shiftTwo, smul_lie, sub_lie, add_lie, sub_lie, smul_lie, smul_lie, smul_lie, mul_lie_eq, lie_eMode,
    h.psi1_e_all, h.psi2_e_all, h.psi4_e_all, zero_mul, add_zero, mul_smul_comm]
  linear_combination (norm := module) congrArg (· • eMode t e₀ (j + 2)) r

/-- The bracket with `T₃` shifts the index by three. -/
theorem Seed.lie_shiftThree (h : Seed σ₂ σ₃ p t e₀ f₀) (j : ℕ) :
    ⁅Serre.shiftThree σ₂ σ₃ p t (psiMode t e₀ f₀), eMode t e₀ j⁆ = eMode t e₀ (j + 3) := by
  have r : (20 : R) * ratInv R 20 = 1 := mul_ratInv R (n := 20) (by omega)
  have r₂ : (2 : R) * ratInv R 2 = 1 := mul_ratInv R (n := 2) (by omega)
  rw [Serre.shiftThree, smul_lie, add_lie, sub_lie, add_lie, sub_lie, sub_lie, smul_lie, smul_lie, smul_lie, smul_lie,
    smul_lie, h.lie_shiftTwo, mul_lie_eq, mul_lie_eq, lie_eMode, h.psi1_e_all, h.psi2_e_all, h.psi5_e_all, zero_mul,
    add_zero, mul_smul_comm, smul_mul_assoc]
  linear_combination (norm := module) congrArg (· • eMode t e₀ (j + 3)) r - congrArg (· • (ratInv R 20 * σ₃) •
    (psiMode t e₀ f₀ 2 * eMode t e₀ j + eMode t e₀ j * psiMode t e₀ f₀ 2)) r₂

/-- **The Serre relations of the `e_j`** for all indices. -/
theorem Seed.serre_e_all (h : Seed σ₂ σ₃ p t e₀ f₀) (i j k : ℕ) :
    sym3 (fun p q r => ⁅eMode t e₀ p, ⁅eMode t e₀ q, eMode t e₀ (r + 1)⁆⁆) i j k = 0 :=
  Serre.sym3_serre_eq_zero R (lie_eMode t e₀) h.lie_shiftTwo h.lie_shiftThree h.serre_e i j k

/-- **The Serre relations of the `f_j`** for all indices, by the symmetry `Seed.symm`. -/
theorem Seed.serre_f_all (h : Seed σ₂ σ₃ p t e₀ f₀) (i j k : ℕ) :
    sym3 (fun p q r => ⁅fMode t f₀ p, ⁅fMode t f₀ q, fMode t f₀ (r + 1)⁆⁆) i j k = 0 := by
  simpa only [eMode_neg] using h.symm.serre_e_all i j k

end Relations

end W1Infinity.Yangian
