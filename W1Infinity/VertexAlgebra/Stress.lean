module

public import W1Infinity.VertexAlgebra.Words

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Modes of a conformal vector

Let `ω` be a vector with `ω₍₀₎b = Tb` and `ω₍₁₎b = h b`. The commutators of the modes `ω₍₁₎` and
`ω₍₂₎` with the modes of `b` are

* `[ω₍₁₎, b₍ₙ₎] = (h - n - 1) b₍ₙ₎`,
* `[ω₍₂₎, b₍ₙ₎] = (2h - n - 2) b₍ₙ₊₁₎ + (ω₍₂₎b)₍ₙ₎`.

If `ω₍₀₎` agrees with `T` on a generating family it agrees with `T` everywhere
(`stress_zero_eq_T`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.VOA VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V]
  [VertexAlgebra R V]

theorem genChoose_nat (m j : ℕ) : genChoose (((m : ℕ) : ℤ) : R) j = (Nat.choose m j : R) := by
  rw [Int.cast_natCast]; exact genChoose_natCast m j

/-- The commutator formula for a nonnegative mode, as a finite sum. -/
theorem comm_formula_nat (a b c : V) (m : ℕ) (n : ℤ) :
    prod (𝕜 := R) (m : ℤ) a (prod (𝕜 := R) n b c) =
      prod (𝕜 := R) n b (prod (𝕜 := R) (m : ℤ) a c) +
        ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : R) •
          prod (𝕜 := R) (m + n - j) (prod (𝕜 := R) (j : ℤ) a b) c := by
  rw [comm_formula]
  congr 1
  rw [finiteSum_eq_sum_range (N := m + 1) fun j hj => by
    rw [genChoose_nat, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_smul]]
  exact Finset.sum_congr rfl fun j _ => by rw [genChoose_nat]

section Modes

variable {ω b : V} {h : R}

theorem stress_one_mode (h0 : prod (𝕜 := R) 0 ω b = T (𝕜 := R) b)
    (h1 : prod (𝕜 := R) 1 ω b = h • b) (n : ℤ) (c : V) :
    prod (𝕜 := R) 1 ω (prod (𝕜 := R) n b c) =
      prod (𝕜 := R) n b (prod (𝕜 := R) 1 ω c) + (h - n - 1) • prod (𝕜 := R) n b c := by
  have e := comm_formula_nat (R := R) ω b c 1 n
  rw [Finset.sum_range_succ, Finset.sum_range_one] at e
  simp only [Nat.cast_one, Nat.cast_zero, Nat.choose_zero_right, Nat.choose_self, one_smul,
    sub_zero, h0, h1, prod_T_left] at e
  rw [e]
  have e1 : (1 : ℤ) + n - 1 = n := by ring
  rw [e1, map_smul, LinearMap.smul_apply]
  push_cast
  module

theorem stress_two_mode (h0 : prod (𝕜 := R) 0 ω b = T (𝕜 := R) b)
    (h1 : prod (𝕜 := R) 1 ω b = h • b) (n : ℤ) (c : V) :
    prod (𝕜 := R) 2 ω (prod (𝕜 := R) n b c) =
      prod (𝕜 := R) n b (prod (𝕜 := R) 2 ω c) +
        ((2 * h - n - 2) • prod (𝕜 := R) (n + 1) b c +
          prod (𝕜 := R) n (prod (𝕜 := R) 2 ω b) c) := by
  have e := comm_formula_nat (R := R) ω b c 2 n
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at e
  have hc : Nat.choose 2 1 = 2 := by decide
  simp only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, Nat.choose_zero_right, Nat.choose_self,
    one_smul, sub_zero, h0, h1, hc, prod_T_left] at e
  rw [e]
  have e1 : (2 : ℤ) + n - 1 = n + 1 := by ring
  have e2 : (2 : ℤ) + n - 2 = n := by ring
  rw [e1, e2, map_smul, LinearMap.smul_apply]
  push_cast
  module

theorem stress_one_T (h0 : prod (𝕜 := R) 0 ω b = T (𝕜 := R) b) :
    prod (𝕜 := R) 1 ω (T (𝕜 := R) b) = T (𝕜 := R) (prod (𝕜 := R) 1 ω b) + T (𝕜 := R) b := by
  rw [prod_T_right, sub_self, h0]; push_cast; rw [one_smul]

theorem stress_two_T : prod (𝕜 := R) 2 ω (T (𝕜 := R) b) =
    T (𝕜 := R) (prod (𝕜 := R) 2 ω b) + (2 : R) • prod (𝕜 := R) 1 ω b := by
  rw [prod_T_right]; push_cast; rfl

end Modes

/-- If `ω₍₀₎` is the translation on a generating family, it is the translation. -/
theorem stress_zero_eq_T {ι : Type*} {g : ι → V} (htop : allWords R g = ⊤) {ω : V}
    (h : ∀ i, prod (𝕜 := R) 0 ω (g i) = T (𝕜 := R) (g i)) (v : V) :
    prod (𝕜 := R) 0 ω v = T (𝕜 := R) v := by
  let M : Submodule R V := LinearMap.ker (prod (𝕜 := R) 0 ω - T (𝕜 := R))
  have hM : ∀ x, x ∈ M ↔ prod (𝕜 := R) 0 ω x = T (𝕜 := R) x := by
    intro x
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  have hle : allWords R g ≤ M := by
    refine allWords_le ?_ fun i r x hx => ?_
    · rw [hM, prod_vac_nonneg 0 ω (le_refl 0), T_vac]
    · rw [hM] at hx ⊢
      rw [prod_zero_leibniz, h, hx, T_prod]
  exact (hM v).mp (hle (htop ▸ Submodule.mem_top))

end W1Infinity
