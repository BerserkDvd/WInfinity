module

public import VertexAlgebraTools.Basic.EvenAlgebras

import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Modes of a conformal vector

Let `ω` be an even vector of a vertex superalgebra, for example a conformal vector, and let `b` be a vector with
`ω₍₀₎b = Tb` and `ω₍₁₎b = h b`. The commutators of the modes `ω₍₁₎` and `ω₍₂₎` with the modes of `b` are

* `[ω₍₁₎, b₍ₙ₎] = (h - n - 1) b₍ₙ₎` (`stress_one_mode_of_even`),
* `[ω₍₂₎, b₍ₙ₎] = (2h - n - 2) b₍ₙ₊₁₎ + (ω₍₂₎b)₍ₙ₎` (`stress_two_mode_of_even`).

No signs occur, because `ω` is even; the vector `b` can have any parity. In an algebra without odd vectors the formulas
hold for every `ω` (`stress_one_mode`, `stress_two_mode`).

If `ω₍₀₎` agrees with `T` on a generating family it agrees with `T` everywhere
(`stress_zero_eq_T` in `VertexAlgebraTools.Constructions.GeneratedImages`).
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra

section Modes

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V] {ω b : V}
  {h : R}

/-- **The commutator** `[ω₍₁₎, b₍ₙ₎] = (h - n - 1) b₍ₙ₎` for an even vector `ω`, if `ω₍₀₎b = Tb` and `ω₍₁₎b = h b`. -/
theorem stress_one_mode_of_even (hω : proj (𝕜 := R) .even ω = ω) (h0 : prod (𝕜 := R) 0 ω b = T (𝕜 := R) b)
    (h1 : prod (𝕜 := R) 1 ω b = h • b) (n : ℤ) (c : V) :
    prod (𝕜 := R) 1 ω (prod (𝕜 := R) n b c) =
      prod (𝕜 := R) n b (prod (𝕜 := R) 1 ω c) + (h - n - 1) • prod (𝕜 := R) n b c := by
  have e := comm_formula_nat_of_even (R := R) (b := b) (.inl hω) c 1 n
  rw [Finset.sum_range_succ, Finset.sum_range_one] at e
  simp only [Nat.cast_one, Nat.cast_zero, Nat.choose_zero_right, Nat.choose_self, one_smul,
    sub_zero, h0, h1, prod_T_left] at e
  rw [e]
  have e1 : (1 : ℤ) + n - 1 = n := by ring
  rw [e1, map_smul, LinearMap.smul_apply]
  push_cast
  module

/-- **The commutator** `[ω₍₂₎, b₍ₙ₎] = (2h - n - 2) b₍ₙ₊₁₎ + (ω₍₂₎b)₍ₙ₎` for an even vector `ω`, if `ω₍₀₎b = Tb` and
`ω₍₁₎b = h b`. -/
theorem stress_two_mode_of_even (hω : proj (𝕜 := R) .even ω = ω) (h0 : prod (𝕜 := R) 0 ω b = T (𝕜 := R) b)
    (h1 : prod (𝕜 := R) 1 ω b = h • b) (n : ℤ) (c : V) :
    prod (𝕜 := R) 2 ω (prod (𝕜 := R) n b c) =
      prod (𝕜 := R) n b (prod (𝕜 := R) 2 ω c) +
        ((2 * h - n - 2) • prod (𝕜 := R) (n + 1) b c +
          prod (𝕜 := R) n (prod (𝕜 := R) 2 ω b) c) := by
  have e := comm_formula_nat_of_even (R := R) (b := b) (.inl hω) c 2 n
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

/-- `ω₍₁₎(Tb) = T(ω₍₁₎b) + Tb`, if `ω₍₀₎b = Tb`. -/
theorem stress_one_T (h0 : prod (𝕜 := R) 0 ω b = T (𝕜 := R) b) :
    prod (𝕜 := R) 1 ω (T (𝕜 := R) b) = T (𝕜 := R) (prod (𝕜 := R) 1 ω b) + T (𝕜 := R) b := by
  rw [prod_T_right, sub_self, h0]; push_cast; rw [one_smul]

/-- `ω₍₂₎(Tb) = T(ω₍₂₎b) + 2 ω₍₁₎b`. -/
theorem stress_two_T : prod (𝕜 := R) 2 ω (T (𝕜 := R) b) =
    T (𝕜 := R) (prod (𝕜 := R) 2 ω b) + (2 : R) • prod (𝕜 := R) 1 ω b := by
  rw [prod_T_right]; push_cast; rfl

end Modes

section Even

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V] {ω b : V} {h : R}

/-- **The commutator** `[ω₍₁₎, b₍ₙ₎] = (h - n - 1) b₍ₙ₎`, if `ω₍₀₎b = Tb` and `ω₍₁₎b = h b`. -/
theorem stress_one_mode (h0 : prod (𝕜 := R) 0 ω b = T (𝕜 := R) b)
    (h1 : prod (𝕜 := R) 1 ω b = h • b) (n : ℤ) (c : V) :
    prod (𝕜 := R) 1 ω (prod (𝕜 := R) n b c) =
      prod (𝕜 := R) n b (prod (𝕜 := R) 1 ω c) + (h - n - 1) • prod (𝕜 := R) n b c :=
  stress_one_mode_of_even (VertexAlgebra.proj_even_eq ω) h0 h1 n c

/-- **The commutator** `[ω₍₂₎, b₍ₙ₎] = (2h - n - 2) b₍ₙ₊₁₎ + (ω₍₂₎b)₍ₙ₎`, if `ω₍₀₎b = Tb` and `ω₍₁₎b = h b`. -/
theorem stress_two_mode (h0 : prod (𝕜 := R) 0 ω b = T (𝕜 := R) b)
    (h1 : prod (𝕜 := R) 1 ω b = h • b) (n : ℤ) (c : V) :
    prod (𝕜 := R) 2 ω (prod (𝕜 := R) n b c) =
      prod (𝕜 := R) n b (prod (𝕜 := R) 2 ω c) +
        ((2 * h - n - 2) • prod (𝕜 := R) (n + 1) b c +
          prod (𝕜 := R) n (prod (𝕜 := R) 2 ω b) c) :=
  stress_two_mode_of_even (VertexAlgebra.proj_even_eq ω) h0 h1 n c

end Even

end VertexAlgebraTools
