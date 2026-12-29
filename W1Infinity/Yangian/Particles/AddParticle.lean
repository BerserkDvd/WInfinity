module

public import W1Infinity.Yangian.Shifted.TopRelations

import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Adding a particle to an action of the algebra of M2 branes

Let the algebra of M2 branes act by the operators `E` and `J_n`, the images of `t₂,₀` and `t₀,ₙ`. This file adds a
particle at a point `x`. The operators are

`E + ε∂² + 2τ S'(x)` and `J_n + xⁿ/ε`,

where `S(x)` is a power series in `x` of operators. The structure `IsParticleData` lists the commutators that are
used. They are those of the coordinate `x`, of the derivative, and of the series `S(x) = ∑ₘ xᵐ J₋ₘ₋₁` of creation
operators of a current of level `ψ`. Everything takes place in an arbitrary associative algebra.

**Theorem** (`IsParticleData.isM2Action`). Let `σ₂ = τ - ε²` and `σ₃ = ετ`, so that `ε` is a root of `ε³ + σ₂ε = σ₃`.
Then the two operators above satisfy all relations of the algebra of M2 branes.

For one particle this is the mixed coproduct (2.43) of Gaiotto and Rapčák, arXiv:2012.04118, composed with the action of
`x` and `ε∂²` on functions.

*Proof.* The commutators with `E + ε∂² + 2τ S'` give the images of `t₁,_q`, `t₂,₁` and `t₃,₀` (`raise_one`,
`raise_two`, `raise_three`). By `IsM2Action.of_low` it remains to check `[t₂,₀, t_{d,0}] = 0` for `d ≤ 3`, three
simple relations, and the cubic relations. For `d = 3` (`lie_three`) the action of `t₃,₀` on the creation operators
and `ε³ + σ₂ε = σ₃` are used. In the cubic relations (`cubic`) one writes `3n t₂,ₙ₋₁` as `(3/2) [t₂,₀, t₁,ₙ]` and
compares the coefficients of `xⁿ⁻¹∂²`, `xⁿ⁻²∂`, `xⁿ⁻³`, `xⁿ⁻¹S'` and `xᵐ J_{n-3-m}`. -/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.Particles

open Shifted
open Finset (range)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type*} [CommRing R] [Algebra ℚ R] {𝒪 : Type*} [Ring 𝒪] [Algebra R 𝒪]

/-- **Operators on functions of a point `x` with values in a module.** The operators `E` and `J₀, J₁, …` come from the
algebra of M2 branes, `x` and `d` are the coordinate and the derivative, and `S r` is the `r`-th derivative of the
series `∑ₘ xᵐ J₋ₘ₋₁` of creation operators. The fields are the commutators that are needed for the action on the
functions. -/
structure IsParticleData (σ₂ σ₃ ψ : R) (E : 𝒪) (J : ℕ → 𝒪) (x d : 𝒪) (S : ℕ → 𝒪) : Prop where
  /-- The algebra of M2 branes acts by `E` and the `J_n`. -/
  m2 : IsM2Action σ₂ σ₃ E J
  E_x : E * x = x * E
  J_x : ∀ n, J n * x = x * J n
  S_x : ∀ r, S r * x = x * S r
  d_x : d * x = x * d + 1
  d_E : d * E = E * d
  d_J : ∀ n, d * J n = J n * d
  d_S : ∀ r, d * S r = S r * d + S (r + 1)
  S_S : ∀ r t, S r * S t = S t * S r
  /-- `[J_n, S(x)] = nψ xⁿ⁻¹`. -/
  J_S : ∀ n, ⁅J n, S 0⁆ = ((n : R) * ψ) • x ^ (n - 1)
  /-- The action of `t₁,_q` on the creation operators. -/
  D_S : ∀ q, ⁅raise R E J 1 q, S 0⁆ = -(x ^ q * S 1) - (q : R) • (x ^ (q - 1) * S 0) -
    ∑ m ∈ range (q - 1), ((m : R) + 1) • (x ^ m * J (q - 2 - m)) -
      (algebraMap ℚ R (1 / 2) * σ₃ * ψ ^ 2 * (q * (q - 1))) • x ^ (q - 2)
  S_L : ⁅S 1, ⁅E, S 0⁆⁆ = -(algebraMap ℚ R (1 / 6) • S 4)
  /-- The action of `t₂,₁` on the creation operators. -/
  S_T : ⁅S 1, raise R E J 2 1⁆ = -(x * ⁅E, S 1⁆) - (2 : R) • ⁅E, S 0⁆ - (σ₃ * ψ) • S 2
  /-- The action of `t₃,₀` on the creation operators. -/
  S_W : (2 : R) • ⁅S 1, raise R E J 3 0⁆ = algebraMap ℚ R (3 / 2) • ⁅E, ⁅E, S 0⁆⁆ -
    (algebraMap ℚ R (1 / 2) * σ₂) • S 4 + (6 * σ₃) • (S 1 * S 2)

section Rules

omit [Algebra ℚ R] [Algebra R 𝒪] in
/-- A rule for a product at the beginning of a longer product. -/
theorem assoc_rule {a b c : 𝒪} (h : a * b = c) (y : 𝒪) : a * (b * y) = c * y := by rw [← mul_assoc, h]

omit [CommRing R] [Algebra ℚ R] [Algebra R 𝒪] in
/-- An element that commutes with `x` commutes with `xⁿ`. -/
theorem comm_pow {a x : 𝒪} (ha : a * x = x * a) (n : ℕ) : a * x ^ n = x ^ n * a :=
  (Commute.pow_right (show Commute a x from ha) n).eq

/-- The elements `u_{n,m}` of the family commute with an element that commutes with `E` and all `J_n`. -/
theorem raise_comm {E a : 𝒪} {J : ℕ → 𝒪} (hE : E * a = a * E) (hJ : ∀ n, J n * a = a * J n) (n m : ℕ) :
    raise R E J n m * a = a * raise R E J n m := by
  induction n generalizing m with
  | zero => exact hJ m
  | succ n ih =>
    rw [raise, Ring.lie_def]
    have h1 : Commute E a := hE
    have h2 : Commute (raise R E J n (m + 1)) a := ih (m + 1)
    exact (((h1.mul_left h2).sub_left (h2.mul_left h1)).smul_left _).eq

end Rules

namespace IsParticleData

variable {σ₂ σ₃ ψ : R} {E : 𝒪} {J : ℕ → 𝒪} {x d : 𝒪} {S : ℕ → 𝒪} (h : IsParticleData σ₂ σ₃ ψ E J x d S)
include h

/-- `d xⁿ = xⁿ d + n xⁿ⁻¹`. -/
theorem d_pow (n : ℕ) : d * x ^ n = x ^ n * d + (n : R) • x ^ (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, add_mul, mul_assoc, h.d_x, Nat.add_sub_cancel]
    rcases n with _ | n
    · simp
    · rw [Nat.add_sub_cancel, smul_mul_assoc, ← pow_succ, mul_add, mul_one, ← mul_assoc]
      push_cast
      module

/-- The bracket of a constant with the next derivative of the series `S`. -/
theorem lie_S_succ {a : 𝒪} (ha : d * a = a * d) (r : ℕ) : ⁅a, S (r + 1)⁆ = ⁅d, ⁅a, S r⁆⁆ := by
  have e : S (r + 1) = ⁅d, S r⁆ := by rw [Ring.lie_def, h.d_S]; abel
  rw [e, leibniz_lie d a, show ⁅d, a⁆ = 0 by rw [Ring.lie_def, ha, sub_self], zero_lie, zero_add]

/-- `[S', J_n] = -n(n-1)ψ xⁿ⁻²`. -/
theorem lie_S_one_J (n : ℕ) : ⁅S 1, J n⁆ = -(((n : R) * ((n - 1 : ℕ) : R) * ψ) • x ^ (n - 2)) := by
  rw [← lie_skew, h.lie_S_succ (h.d_J n), h.J_S, lie_smul, Ring.lie_def, h.d_pow, add_sub_cancel_left, smul_smul,
    Nat.sub_sub]
  congr 2
  ring

/-- `[S'', J_n] = -n(n-1)(n-2)ψ xⁿ⁻³`. -/
theorem lie_S_two_J (n : ℕ) :
    ⁅S 2, J n⁆ = -(((n : R) * ((n - 1 : ℕ) : R) * ((n - 2 : ℕ) : R) * ψ) • x ^ (n - 3)) := by
  have e := h.lie_S_one_J n
  rw [← lie_skew, neg_inj] at e
  rw [← lie_skew, h.lie_S_succ (h.d_J n), e, lie_smul, Ring.lie_def, h.d_pow, add_sub_cancel_left, smul_smul,
    Nat.sub_sub]
  congr 2
  ring

/-- `[∂², xⁿ⁺¹] = 2(n+1) xⁿ∂ + (n+1)n xⁿ⁻¹`. -/
theorem lie_dd_pow (n : ℕ) : ⁅d * d, x ^ (n + 1)⁆ = (2 * ((n : R) + 1)) • (x ^ n * d) +
    (((n : R) + 1) * n) • x ^ (n - 1) := by
  rw [mul_lie_eq, show ⁅d, x ^ (n + 1)⁆ = ((n + 1 : ℕ) : R) • x ^ n by
    rw [Ring.lie_def, h.d_pow, add_sub_cancel_left, Nat.add_sub_cancel], mul_smul_comm, smul_mul_assoc, h.d_pow]
  push_cast
  module

end IsParticleData

/-! ### The operators with one more particle -/

section Lift

variable (ε ε' τ ψ : R) (E : 𝒪) (J : ℕ → 𝒪) (x d : 𝒪) (S : ℕ → 𝒪)

/-- The operator `E + ε∂² + 2τ S'(x)`, where `τ = σ₃/ε`. -/
def addE : 𝒪 := E + ε • (d * d) + (2 * τ) • S 1

/-- The operators `J_n + xⁿ/ε`. -/
def addJ (n : ℕ) : 𝒪 := J n + ε' • x ^ n

end Lift

namespace IsParticleData

variable {ψ ε ε' τ : R} {E : 𝒪} {J : ℕ → 𝒪} {x d : 𝒪} {S : ℕ → 𝒪}
  (h : IsParticleData (τ - ε ^ 2) (ε * τ) ψ E J x d S) (hε : ε' * ε = 1)
include h hε

/-- **The image of `t₁,_q`**: `t₁,_q + xᵠ∂ + q(1/2 + λ) xᵠ⁻¹` with `λ = -τψ`. -/
theorem raise_one (q : ℕ) : raise R (addE ε τ E d S) (addJ ε' J x) 1 q =
    raise R E J 1 q + x ^ q * d + ((q : R) * (algebraMap ℚ R (1 / 2) - τ * ψ)) • x ^ (q - 1) := by
  refine eq_of_natCast_smul_eq (R := R) (n := 2 * (q + 1)) (by omega) ?_
  rw [nat_smul_raise, raise_zero, smul_add, smul_add, nat_smul_raise, raise_zero]
  have hE : ⁅E, x ^ (q + 1)⁆ = 0 := by rw [Ring.lie_def, comm_pow h.E_x, sub_self]
  have hS : ⁅S 1, x ^ (q + 1)⁆ = 0 := by rw [Ring.lie_def, comm_pow (h.S_x 1), sub_self]
  have hd : ⁅d * d, J (q + 1)⁆ = 0 := by
    rw [mul_lie_eq, show ⁅d, J (q + 1)⁆ = 0 by rw [Ring.lie_def, h.d_J, sub_self], mul_zero, zero_mul, add_zero]
  have hh : (2 : R) * algebraMap ℚ R (1 / 2) = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num
  simp only [addE, addJ, add_lie, lie_add, smul_lie, lie_smul, hE, hS, hd, h.lie_dd_pow, h.lie_S_one_J, smul_zero,
    add_zero, zero_add, Nat.add_sub_cancel, show q + 1 - 2 = q - 1 by omega]
  push_cast
  linear_combination (norm := module) (hε * (2 * ((q : R) + 1))) • (x ^ q * d) +
    (hε * (((q : R) + 1) * q)) • x ^ (q - 1) - (hh * (((q : R) + 1) * q)) • x ^ (q - 1)

omit hε in
/-- The bracket of `S'` with `t₁,₂`. -/
theorem lie_S_one_two : ⁅S 1, raise R E J 1 2⁆ = x * (x * S 2) + (4 : R) • (x * S 1) + (2 : R) • S 0 := by
  have hd := raise_comm (R := R) (E := E) (a := d) (J := J) h.d_E.symm (fun n => (h.d_J n).symm) 1 2
  have e := h.D_S 2
  simp only [show 2 - 1 = 1 from rfl, Finset.sum_range_one, Nat.sub_self, pow_zero, pow_one, one_mul, Nat.cast_zero,
    zero_add, one_smul] at e
  rw [← lie_skew, h.lie_S_succ hd.symm, e]
  simp only [Ring.lie_def, mul_sub, sub_mul, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
    pow_two, mul_assoc, h.d_J, assoc_rule h.d_x, h.d_S, add_mul, mul_add]
  push_cast
  module

/-- **The image of `t₂,₁`**. -/
theorem raise_two : raise R (addE ε τ E d S) (addJ ε' J x) 2 1 = raise R E J 2 1 +
    ε • (x * (d * d) + (1 - τ * ψ) • d) + τ • ((2 : R) • (x * S 1) + S 0) := by
  refine eq_of_natCast_smul_eq (R := R) (n := 2 * (1 + 1)) (by omega) ?_
  rw [nat_smul_raise, h.raise_one hε, show 1 + 1 = 2 from rfl]
  have h1 : ⁅E, raise R E J 1 2⁆ = (4 : R) • raise R E J 2 1 := by
    rw [lie_raise (R := R) (E := E) (v := J) 1 1]
    norm_num
  have hd := raise_comm (R := R) (E := E) (a := d) (J := J) h.d_E.symm (fun n => (h.d_J n).symm) 1 2
  have hh : (2 : R) * algebraMap ℚ R (1 / 2) = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num
  have h2 : ⁅d * d, raise R E J 1 2⁆ = 0 := by
    rw [mul_lie_eq, show ⁅d, raise R E J 1 2⁆ = 0 by rw [Ring.lie_def, hd, sub_self], mul_zero, zero_mul, add_zero]
  have h3 : ⁅E, x ^ 2 * d⁆ = 0 := by rw [Ring.lie_def, ← mul_assoc, comm_pow h.E_x, mul_assoc, h.d_E.symm, mul_assoc,
    sub_self]
  have h4 : ⁅E, x⁆ = 0 := by rw [Ring.lie_def, h.E_x, sub_self]
  have h5 : ⁅d * d, x ^ 2 * d⁆ = (4 : R) • (x * (d * d)) + (2 : R) • d := by
    simp only [Ring.lie_def, pow_two, mul_assoc, assoc_rule h.d_x, add_mul, mul_add, one_mul]
    module
  have h6 : ⁅d * d, x⁆ = (2 : R) • d := by
    simp only [Ring.lie_def, mul_assoc, h.d_x, assoc_rule h.d_x, add_mul, mul_add, one_mul, mul_one]
    module
  have h7 : ⁅S 1, x ^ 2 * d⁆ = -(x * (x * S 2)) := by
    simp only [Ring.lie_def, pow_two, mul_assoc, h.d_S, assoc_rule (h.S_x _), mul_add]
    abel
  have h8 : ⁅S 1, x⁆ = 0 := by rw [Ring.lie_def, h.S_x, sub_self]
  simp only [addE, add_lie, lie_add, smul_lie, lie_smul, pow_one, show 2 - 1 = 1 from rfl, h1, h2, h3, h4, h5, h6, h7,
    h8, h.lie_S_one_two, smul_zero, add_zero, zero_add]
  push_cast
  linear_combination (norm := module) (2 * hh * ε) • d

/-- **The image of `t₃,₀`**. -/
theorem raise_three : raise R (addE ε τ E d S) (addJ ε' J x) 3 0 = raise R E J 3 0 + (ε ^ 2) • (d * (d * d)) +
    (3 * ε * τ) • (S 1 * d + algebraMap ℚ R (1 / 2) • S 2) - (algebraMap ℚ R (3 / 2) * τ) • ⁅E, S 0⁆ := by
  refine eq_of_natCast_smul_eq (R := R) (n := 2 * (0 + 1)) (by omega) ?_
  rw [nat_smul_raise, h.raise_two hε, zero_add]
  have h1 : ⁅E, raise R E J 2 1⁆ = (2 : R) • raise R E J 3 0 := by
    rw [lie_raise (R := R) (E := E) (v := J) 2 0]
    norm_num
  have hh : (2 : R) * algebraMap ℚ R (1 / 2) = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num
  have hh3 : (2 : R) * algebraMap ℚ R (3 / 2) = 3 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_ofNat (algebraMap ℚ R) 3, ← map_mul]; norm_num
  have hd := raise_comm (R := R) (E := E) (a := d) (J := J) h.d_E.symm (fun n => (h.d_J n).symm) 2 1
  have h2 : ⁅d * d, raise R E J 2 1⁆ = 0 := by
    rw [mul_lie_eq, show ⁅d, raise R E J 2 1⁆ = 0 by rw [Ring.lie_def, hd, sub_self], mul_zero, zero_mul, add_zero]
  have h3 : ⁅E, x * (d * d)⁆ = 0 := by
    rw [Ring.lie_def, ← mul_assoc, h.E_x, mul_assoc, ← mul_assoc E, ← h.d_E, mul_assoc d, ← h.d_E]
    simp only [mul_assoc, sub_self]
  have h4 : ⁅E, d⁆ = 0 := by rw [Ring.lie_def, h.d_E, sub_self]
  have h5 : ⁅E, x * S 1⁆ = x * ⁅E, S 1⁆ := by
    rw [lie_mul_eq, show ⁅E, x⁆ = 0 by rw [Ring.lie_def, h.E_x, sub_self], zero_mul, zero_add]
  have h6 : ⁅d * d, x * (d * d)⁆ = (2 : R) • (d * (d * d)) := by
    simp only [Ring.lie_def, mul_assoc, assoc_rule h.d_x, add_mul, mul_add, one_mul]
    module
  have h7 : ⁅d * d, d⁆ = 0 := by rw [Ring.lie_def, mul_assoc, sub_self]
  have h8 : ⁅d * d, x * S 1⁆ = (2 : R) • (S 1 * d) + (2 : R) • (x * (S 2 * d)) + (2 : R) • S 2 + x * S 3 := by
    simp only [Ring.lie_def, mul_assoc, assoc_rule h.d_x, h.d_S, assoc_rule (h.d_S _), add_mul, mul_add, one_mul]
    module
  have h9 : ⁅d * d, S 0⁆ = (2 : R) • (S 1 * d) + S 2 := by
    simp only [Ring.lie_def, mul_assoc, h.d_S, assoc_rule (h.d_S _), add_mul, mul_add]
    module
  have h10 : ⁅S 1, x * (d * d)⁆ = -((2 : R) • (x * (S 2 * d)) + x * S 3) := by
    simp only [Ring.lie_def, mul_assoc, h.d_S, assoc_rule (h.d_S _), assoc_rule (h.S_x _), add_mul, mul_add]
    module
  have h11 : ⁅S 1, d⁆ = -S 2 := by
    rw [Ring.lie_def, h.d_S]
    abel
  have h12 : ⁅S 1, x * S 1⁆ = 0 := by rw [Ring.lie_def, ← mul_assoc, h.S_x, sub_self]
  have h13 : ⁅S 1, S 0⁆ = 0 := by rw [Ring.lie_def, h.S_S, sub_self]
  simp only [addE, add_lie, lie_add, smul_lie, lie_smul, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h.S_T,
    smul_zero, add_zero, zero_add]
  push_cast
  linear_combination (norm := module) (-hh * (3 * ε * τ)) • S 2 + (hh3 * τ) • ⁅E, S 0⁆

omit hε in
/-- `∂ [E, S^{(r)}] = [E, S^{(r)}] ∂ + [E, S^{(r+1)}]`. -/
theorem d_lie_S (r : ℕ) : d * ⁅E, S r⁆ = ⁅E, S r⁆ * d + ⁅E, S (r + 1)⁆ := by
  have e := h.lie_S_succ h.d_E r
  rw [e, Ring.lie_def d]
  abel

/-- **`[t₂,₀, t₃,₀] = 0`.** This uses the action of `t₃,₀` on the creation operators and `ε³ + σ₂ε = σ₃`. -/
theorem lie_three : ⁅addE ε τ E d S, raise R (addE ε τ E d S) (addJ ε' J x) 3 0⁆ = 0 := by
  rw [h.raise_three hε]
  have h1 : ⁅E, raise R E J 3 0⁆ = 0 := h.m2.seed.top 3
  have hd := raise_comm (R := R) (E := E) (a := d) (J := J) h.d_E.symm (fun n => (h.d_J n).symm) 3 0
  have h2 : ⁅d * d, raise R E J 3 0⁆ = 0 := by
    rw [mul_lie_eq, show ⁅d, raise R E J 3 0⁆ = 0 by rw [Ring.lie_def, hd, sub_self], mul_zero, zero_mul, add_zero]
  have h3 : ⁅E, d * (d * d)⁆ = 0 := by
    simp only [Ring.lie_def, mul_assoc, h.d_E, assoc_rule h.d_E, sub_self]
  have h4 : ⁅E, S 1 * d⁆ = ⁅E, S 1⁆ * d := by
    rw [lie_mul_eq, show ⁅E, d⁆ = 0 by rw [Ring.lie_def, h.d_E, sub_self], mul_zero, add_zero]
  have h5 : ⁅d * d, d * (d * d)⁆ = 0 := by simp only [Ring.lie_def, mul_assoc, sub_self]
  have h6 : ⁅d * d, S 1 * d⁆ = (2 : R) • (S 2 * (d * d)) + S 3 * d := by
    simp only [Ring.lie_def, mul_assoc, assoc_rule (h.d_S _), add_mul, mul_add]
    module
  have h7 : ⁅d * d, S 2⁆ = (2 : R) • (S 3 * d) + S 4 := by
    simp only [Ring.lie_def, mul_assoc, h.d_S, assoc_rule (h.d_S _), add_mul, mul_add]
    module
  have h8 : ⁅d * d, ⁅E, S 0⁆⁆ = (2 : R) • (⁅E, S 1⁆ * d) + ⁅E, S 2⁆ := by
    rw [Ring.lie_def (d * d)]
    simp only [mul_assoc, h.d_lie_S, assoc_rule (h.d_lie_S _), add_mul, mul_add]
    module
  have h9 : ⁅S 1, d * (d * d)⁆ = -((3 : R) • (S 2 * (d * d)) + (3 : R) • (S 3 * d) + S 4) := by
    simp only [Ring.lie_def, mul_assoc, h.d_S, assoc_rule (h.d_S _), add_mul, mul_add]
    module
  have h10 : ⁅S 1, S 1 * d⁆ = -(S 1 * S 2) := by
    simp only [Ring.lie_def, mul_assoc, h.d_S, mul_add]
    abel
  have h11 : ⁅S 1, S 2⁆ = 0 := by rw [Ring.lie_def, h.S_S, sub_self]
  have h12 := h.S_W
  simp only [addE, add_lie, lie_add, lie_sub, smul_lie, lie_smul, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h.S_L,
    smul_zero, add_zero, zero_add]
  -- all rational numbers as multiples of `t = 1/6`
  obtain ⟨t, ht, e6, e2, e3⟩ : ∃ t : R, 6 * t = 1 ∧ algebraMap ℚ R (1 / 6) = t ∧ algebraMap ℚ R (1 / 2) = 3 * t ∧
      algebraMap ℚ R (3 / 2) = 9 * t := by
    refine ⟨algebraMap ℚ R (1 / 6), ?_, rfl, ?_, ?_⟩
    · rw [← map_ofNat (algebraMap ℚ R) 6, ← map_mul]; norm_num
    · rw [← map_ofNat (algebraMap ℚ R) 3, ← map_mul]; norm_num
    · rw [← map_ofNat (algebraMap ℚ R) 9, ← map_mul]; norm_num
  rw [e2, e3] at h12 ⊢
  rw [e6]
  linear_combination (norm := module) τ • h12 + (ht * (2 * ε ^ 2 * τ + 3 * t * τ ^ 2)) • S 4 -
    (ht * (3 * ε * τ)) • (⁅E, S 1⁆ * d) + (ht * (3 * ε ^ 2 * τ)) • (S 3 * d)

end IsParticleData

/-! ### The cubic relations -/

section Sums

omit [Algebra ℚ R] in
/-- `6 ∑_{m ≤ p} (m+1)(p+1-m) = (p+1)(p+2)(p+3)`. -/
theorem six_mul_sum (p : ℕ) : 6 * ∑ m ∈ range (p + 1), ((m : R) + 1) * ((p : R) + 1 - m) =
    ((p : R) + 1) * (p + 2) * (p + 3) := by
  have h1 : ∀ n : ℕ, 2 * ∑ m ∈ range n, ((m : R) + 1) = (n : R) * (n + 1) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring
  induction p with
  | zero => norm_num
  | succ p ih =>
    have e : ∑ m ∈ range (p + 1 + 1), ((m : R) + 1) * (((p + 1 : ℕ) : R) + 1 - m) =
        ∑ m ∈ range (p + 1), ((m : R) + 1) * ((p : R) + 1 - m) + ∑ m ∈ range (p + 1 + 1), ((m : R) + 1) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ _ (p + 1), ← add_assoc, ← Finset.sum_add_distrib]
      push_cast
      congr 1
      · exact Finset.sum_congr rfl fun m _ => by ring
      · ring
    have h2 := h1 (p + 1 + 1)
    rw [e, mul_add, ih]
    push_cast at h2 ⊢
    linear_combination 3 * h2

end Sums

namespace IsParticleData

variable {ψ ε ε' τ : R} {E : 𝒪} {J : ℕ → 𝒪} {x d : 𝒪} {S : ℕ → 𝒪}
  (h : IsParticleData (τ - ε ^ 2) (ε * τ) ψ E J x d S) (hε : ε' * ε = 1)
include h

/-- `[[E, S], J_{n+1}] = 2(n+1) [t₁,ₙ, S]`. -/
theorem lie_lie_S_J (n : ℕ) : ⁅⁅E, S 0⁆, J (n + 1)⁆ = (2 * ((n : R) + 1)) • ⁅raise R E J 1 n, S 0⁆ := by
  have e1 : ⁅S 0, J (n + 1)⁆ = -((((n + 1 : ℕ) : R) * ψ) • x ^ n) := by
    rw [← lie_skew, h.J_S, Nat.add_sub_cancel]
  have e2 : ⁅E, J (n + 1)⁆ = (2 * ((n : R) + 1)) • raise R E J 1 n := lie_raise (R := R) (E := E) (v := J) 0 n
  rw [lie_lie, e1, e2, lie_neg, lie_smul, show ⁅E, x ^ n⁆ = 0 by rw [Ring.lie_def, comm_pow h.E_x, sub_self], smul_zero,
    neg_zero, zero_sub, lie_smul, ← lie_skew, smul_neg, neg_neg]

/-- `[∂³, xⁿ⁺³] = 3(n+3) xⁿ⁺²∂² + 3(n+3)(n+2) xⁿ⁺¹∂ + (n+3)(n+2)(n+1) xⁿ`. -/
theorem lie_ddd_pow (p : ℕ) : ⁅d * (d * d), x ^ (p + 3)⁆ = (3 * ((p : R) + 3)) • (x ^ (p + 2) * (d * d)) +
    (3 * ((p : R) + 3) * (p + 2)) • (x ^ (p + 1) * d) + (((p : R) + 3) * (p + 2) * (p + 1)) • x ^ p := by
  have e3 := h.d_pow (p + 3)
  have e2 := h.d_pow (p + 2)
  have e1 := h.d_pow (p + 1)
  simp only [show p + 3 - 1 = p + 2 by omega, show p + 2 - 1 = p + 1 by omega, Nat.add_sub_cancel] at e1 e2 e3
  simp only [Ring.lie_def, mul_assoc, e3, e2, e1, assoc_rule e3, assoc_rule e2, add_mul, mul_add, mul_smul_comm,
    smul_mul_assoc]
  push_cast
  module

/-- The bracket of `S'` with `t₁,ₙ`, for `n ≥ 3`. -/
theorem lie_S_one_D (p : ℕ) : ⁅S 1, raise R E J 1 (p + 3)⁆ = x ^ (p + 3) * S 2 +
    (2 * ((p : R) + 3)) • (x ^ (p + 2) * S 1) + (((p : R) + 3) * (p + 2)) • (x ^ (p + 1) * S 0) +
      ∑ m ∈ range (p + 1), (((m : R) + 2) * (m + 1)) • (x ^ m * J (p - m)) +
        (algebraMap ℚ R (1 / 2) * (ε * τ) * ψ ^ 2 * (((p : R) + 3) * (p + 2) * (p + 1))) • x ^ p := by
  have hd := raise_comm (R := R) (E := E) (a := d) (J := J) h.d_E.symm (fun n => (h.d_J n).symm) 1 (p + 3)
  have e := h.D_S (p + 3)
  have e3 := h.d_pow (p + 3)
  have e2 := h.d_pow (p + 2)
  have e1 := h.d_pow (p + 1)
  simp only [show p + 3 - 1 = p + 2 by omega, show p + 2 - 1 = p + 1 by omega, show p + 3 - 2 = p + 1 by omega,
    Nat.add_sub_cancel] at e e1 e2 e3
  -- the derivative of the finite sum
  have hsum : ⁅d, ∑ m ∈ range (p + 2), ((m : R) + 1) • (x ^ m * J (p + 1 - m))⁆ =
      ∑ m ∈ range (p + 1), (((m : R) + 2) * (m + 1)) • (x ^ m * J (p - m)) := by
    have e4 : ∀ m : ℕ, ⁅d, x ^ m * J (p + 1 - m)⁆ = (m : R) • (x ^ (m - 1) * J (p + 1 - m)) := fun m => by
      rw [lie_mul_eq, show ⁅d, J (p + 1 - m)⁆ = 0 by rw [Ring.lie_def, h.d_J, sub_self], mul_zero, add_zero,
        Ring.lie_def, h.d_pow, add_sub_cancel_left, smul_mul_assoc]
    rw [lie_sum, Finset.sum_range_succ']
    simp only [lie_smul, e4, Nat.cast_zero, zero_smul, smul_zero, add_zero, Nat.add_sub_cancel, smul_smul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [show p + 1 - (m + 1) = p - m by omega]
    push_cast
    congr 1
    ring
  rw [← lie_skew, h.lie_S_succ hd.symm, e]
  simp only [lie_sub, lie_neg, lie_smul, hsum]
  simp only [Ring.lie_def, mul_assoc, assoc_rule e3, assoc_rule e2, e1, h.d_S, mul_add, add_mul, smul_mul_assoc]
  push_cast
  module

include hε

/-- **The cubic relations** for the operators with one more particle. -/
theorem cubic (p : ℕ) : ⁅raise R (addE ε τ E d S) (addJ ε' J x) 3 0, addJ ε' J x (p + 3)⁆ =
    (3 * ((p : R) + 3)) • raise R (addE ε τ E d S) (addJ ε' J x) 2 (p + 2) +
      (-(((p : R) + 3) * (p + 2) * (p + 1) * algebraMap ℚ R (1 / 4) * (τ - ε ^ 2)) • addJ ε' J x p +
        (algebraMap ℚ R (3 / 2) * (ε * τ)) • ∑ m ∈ range (p + 1),
          (((m : R) + 1) * ((p : R) + 1 - m)) • (addJ ε' J x m * addJ ε' J x (p - m))) := by
  -- all rational numbers as multiples of `u = 1/12`
  obtain ⟨u, hu, e4, e2, e3⟩ : ∃ u : R, 12 * u = 1 ∧ algebraMap ℚ R (1 / 4) = 3 * u ∧ algebraMap ℚ R (1 / 2) = 6 * u ∧
      algebraMap ℚ R (3 / 2) = 18 * u := by
    refine ⟨algebraMap ℚ R (1 / 12), ?_, ?_, ?_, ?_⟩
    · rw [← map_ofNat (algebraMap ℚ R) 12, ← map_mul]; norm_num
    · rw [← map_ofNat (algebraMap ℚ R) 3, ← map_mul]; norm_num
    · rw [← map_ofNat (algebraMap ℚ R) 6, ← map_mul]; norm_num
    · rw [← map_ofNat (algebraMap ℚ R) 18, ← map_mul]; norm_num
  -- `3(p+3) u_{2,p+2}` as a bracket, for both families
  have hr : ∀ (E' : 𝒪) (J' : ℕ → 𝒪), (3 * ((p : R) + 3)) • raise R E' J' 2 (p + 2) =
      (18 * u) • ⁅E', raise R E' J' 1 (p + 3)⁆ := fun E' J' => by
    rw [show p + 3 = p + 2 + 1 by ring, lie_raise, smul_smul]
    congr 1
    push_cast
    linear_combination (-3 * ((p : R) + 3)) * hu
  have base := h.m2.cubic p
  rw [hr, e4, e3] at base
  rw [hr, h.raise_one hε, h.raise_three hε, e4, e3, e2, show p + 3 - 1 = p + 2 by omega]
  -- the brackets of the left side
  have hd := raise_comm (R := R) (E := E) (a := d) (J := J) h.d_E.symm (fun n => (h.d_J n).symm)
  have hx := raise_comm (R := R) (E := E) (a := x) (J := J) h.E_x h.J_x
  have dJ : ⁅d, J (p + 3)⁆ = 0 := by rw [Ring.lie_def, h.d_J, sub_self]
  have l1 : ⁅raise R E J 3 0, x ^ (p + 3)⁆ = 0 := by rw [Ring.lie_def, comm_pow (hx 3 0), sub_self]
  have l2 : ⁅d * (d * d), J (p + 3)⁆ = 0 := by
    rw [mul_lie_eq, mul_lie_eq, dJ, mul_zero, zero_mul, add_zero, mul_zero, zero_mul, add_zero]
  have l3 : ⁅S 1 * d, J (p + 3)⁆ = -(((((p : R) + 3) * (p + 2)) * ψ) • (x ^ (p + 1) * d)) := by
    rw [mul_lie_eq, dJ, mul_zero, zero_add, h.lie_S_one_J, show p + 3 - 1 = p + 2 by omega,
      show p + 3 - 2 = p + 1 by omega, neg_mul, smul_mul_assoc]
    push_cast
    rfl
  have l4 : ⁅S 1 * d, x ^ (p + 3)⁆ = ((p : R) + 3) • (x ^ (p + 2) * S 1) := by
    rw [mul_lie_eq, show ⁅S 1, x ^ (p + 3)⁆ = 0 by rw [Ring.lie_def, comm_pow (h.S_x 1), sub_self], zero_mul, add_zero,
      Ring.lie_def, h.d_pow, add_sub_cancel_left, mul_smul_comm, show p + 3 - 1 = p + 2 by omega, comm_pow (h.S_x 1)]
    push_cast
    rfl
  have l5 : ⁅S 2, J (p + 3)⁆ = -((((p : R) + 3) * (p + 2) * (p + 1) * ψ) • x ^ p) := by
    rw [h.lie_S_two_J, show p + 3 - 1 = p + 2 by omega, show p + 3 - 2 = p + 1 by omega, Nat.add_sub_cancel]
    push_cast
    rfl
  have l6 : ⁅S 2, x ^ (p + 3)⁆ = 0 := by rw [Ring.lie_def, comm_pow (h.S_x 2), sub_self]
  have l7 := h.lie_lie_S_J (p + 2)
  have l8 : ⁅⁅E, S 0⁆, x ^ (p + 3)⁆ = 0 := by
    have h1 : Commute (S 0) (x ^ (p + 3)) := comm_pow (h.S_x 0) _
    have h2 : Commute E (x ^ (p + 3)) := comm_pow h.E_x _
    rw [Ring.lie_def E, Ring.lie_def, ((h2.mul_left h1).sub_left (h1.mul_left h2)).eq, sub_self]
  have l9 := h.D_S (p + 2)
  rw [show p + 2 + 1 = p + 3 by ring] at l7
  simp only [show p + 2 - 1 = p + 1 by omega, Nat.add_sub_cancel, e2] at l9
  -- the brackets of the right side
  have r1 : ⁅E, x ^ (p + 3) * d⁆ = 0 := by
    rw [Ring.lie_def, ← mul_assoc, comm_pow h.E_x, mul_assoc, ← h.d_E, mul_assoc, sub_self]
  have r2 : ⁅E, x ^ (p + 2)⁆ = 0 := by rw [Ring.lie_def, comm_pow h.E_x, sub_self]
  have r3 : ⁅d * d, raise R E J 1 (p + 3)⁆ = 0 := by
    rw [mul_lie_eq, show ⁅d, raise R E J 1 (p + 3)⁆ = 0 by rw [Ring.lie_def, hd, sub_self], mul_zero, zero_mul,
      add_zero]
  have r4 : ⁅d * d, x ^ (p + 3) * d⁆ = (2 * ((p : R) + 3)) • (x ^ (p + 2) * (d * d)) +
      (((p : R) + 3) * (p + 2)) • (x ^ (p + 1) * d) := by
    have e := h.lie_dd_pow (p + 2)
    rw [show p + 2 + 1 = p + 3 by ring, show p + 2 - 1 = p + 1 by omega] at e
    rw [lie_mul_eq, e, show ⁅d * d, d⁆ = 0 by rw [Ring.lie_def, mul_assoc, sub_self], mul_zero, add_zero, add_mul,
      smul_mul_assoc, smul_mul_assoc, mul_assoc]
    push_cast
    module
  have r5 := h.lie_dd_pow (p + 1)
  rw [show p + 1 + 1 = p + 2 by ring, Nat.add_sub_cancel] at r5
  have r6 := h.lie_S_one_D p
  have r7 : ⁅S 1, x ^ (p + 3) * d⁆ = -(x ^ (p + 3) * S 2) := by
    rw [lie_mul_eq, show ⁅S 1, x ^ (p + 3)⁆ = 0 by rw [Ring.lie_def, comm_pow (h.S_x 1), sub_self], zero_mul, zero_add,
      Ring.lie_def, h.d_S, sub_add_cancel_left, mul_neg]
  have r8 : ⁅S 1, x ^ (p + 2)⁆ = 0 := by rw [Ring.lie_def, comm_pow (h.S_x 1), sub_self]
  -- the finite sums
  have sumK := six_mul_sum (R := R) p
  have reflect : ∑ m ∈ range (p + 1), (((m : R) + 1) * ((p : R) + 1 - m)) • (J m * x ^ (p - m)) =
      ∑ m ∈ range (p + 1), (((m : R) + 1) * ((p : R) + 1 - m)) • (x ^ m * J (p - m)) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' : m ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [show p + 1 - 1 - m = p - m by omega, show p - (p - m) = m by omega, comm_pow (h.J_x _)]
    push_cast [hm']
    congr 1
    ring
  have prod : ∑ m ∈ range (p + 1), (((m : R) + 1) * ((p : R) + 1 - m)) • (addJ ε' J x m * addJ ε' J x (p - m)) =
      ∑ m ∈ range (p + 1), (((m : R) + 1) * ((p : R) + 1 - m)) • (J m * J (p - m)) +
        (2 * ε') • ∑ m ∈ range (p + 1), (((m : R) + 1) * ((p : R) + 1 - m)) • (x ^ m * J (p - m)) +
          (ε' ^ 2 * ∑ m ∈ range (p + 1), ((m : R) + 1) * ((p : R) + 1 - m)) • x ^ p := by
    have e : ∀ m ∈ range (p + 1), (((m : R) + 1) * ((p : R) + 1 - m)) • (addJ ε' J x m * addJ ε' J x (p - m)) =
        (((m : R) + 1) * ((p : R) + 1 - m)) • (J m * J (p - m)) +
          ε' • ((((m : R) + 1) * ((p : R) + 1 - m)) • (x ^ m * J (p - m))) +
            ε' • ((((m : R) + 1) * ((p : R) + 1 - m)) • (J m * x ^ (p - m))) +
              (ε' ^ 2 * (((m : R) + 1) * ((p : R) + 1 - m))) • x ^ p := fun m hm => by
      have hm' : m ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      simp only [addJ, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, ← pow_add, show m + (p - m) = p by omega]
      module
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.smul_sum, ← Finset.smul_sum, reflect, ← Finset.sum_smul, ← Finset.mul_sum]
    module
  have comb : ∑ m ∈ range (p + 1), (((m : R) + 2) * (m + 1)) • (x ^ m * J (p - m)) +
      ∑ m ∈ range (p + 1), (((m : R) + 1) * ((p : R) + 1 - m)) • (x ^ m * J (p - m)) =
        ((p : R) + 3) • ∑ m ∈ range (p + 1), ((m : R) + 1) • (x ^ m * J (p - m)) := by
    rw [← Finset.sum_add_distrib, Finset.smul_sum]
    exact Finset.sum_congr rfl fun m _ => by module
  rw [prod]
  simp only [addE, addJ, add_lie, sub_lie, lie_add, smul_lie, lie_smul, l1, l2, l3, l4, l5, l6, l7, l8, l9, r1, r2, r3,
    r4, r5, r6, r7, r8, h.lie_ddd_pow, e2, smul_zero, add_zero, zero_add, base]
  generalize ∑ m ∈ range (p + 1), ((m : R) + 1) * ((p : R) + 1 - m) = K at *
  push_cast
  linear_combination (norm := module) (-(36 * u * τ)) • comb +
    (hε * (3 * ((p : R) + 3) * ε) - hu * (3 * ((p : R) + 3) * ε)) • (x ^ (p + 2) * (d * d)) +
    (hε * (3 * (((p : R) + 3) * (p + 2)) * ε) - hu * ((((p : R) + 3) * (p + 2)) * ε * (18 * u + 3 - 3 * τ * ψ))) •
      (x ^ (p + 1) * d) +
    (hε * ((((p : R) + 3) * (p + 2) * (p + 1)) * (ε * (1 - 3 * u) - 36 * u ^ 2 * τ * ε')) -
      hu * ((((p : R) + 3) * (p + 2) * (p + 1)) * (3 * u * τ * ε' + ε * (9 * u + 1))) +
      hu * (18 * u * ε * τ * ε' ^ 2 * K) - sumK * (36 * u ^ 2 * ε * τ * ε' ^ 2)) • x ^ p +
    (hε * (3 * ((p : R) + 3) * τ) - hu * (3 * ((p : R) + 3) * τ)) • (x ^ (p + 2) * S 1) -
    (hε * (36 * u * τ)) • ∑ m ∈ range (p + 1), (((m : R) + 1) * ((p : R) + 1 - m)) • (x ^ m * J (p - m))

omit hε in
/-- The bracket of `S'` with `t₁,₀`. -/
theorem lie_D_zero : ⁅raise R E J 1 0, S 1⁆ = -S 2 := by
  have hd := raise_comm (R := R) (E := E) (a := d) (J := J) h.d_E.symm (fun n => (h.d_J n).symm) 1 0
  have e := h.D_S 0
  simp only [Nat.zero_sub, Finset.range_zero, Finset.sum_empty, pow_zero, one_mul, Nat.cast_zero, zero_smul, sub_zero,
    zero_mul, mul_zero] at e
  rw [h.lie_S_succ hd.symm, e, lie_neg, Ring.lie_def, h.d_S, add_sub_cancel_left]

omit hε in
/-- The bracket of `S'` with `t₁,₁`. -/
theorem lie_D_one : ⁅raise R E J 1 1, S 1⁆ = -(x * S 2) - (2 : R) • S 1 := by
  have hd := raise_comm (R := R) (E := E) (a := d) (J := J) h.d_E.symm (fun n => (h.d_J n).symm) 1 1
  have e := h.D_S 1
  simp only [Nat.sub_self, Finset.range_zero, Finset.sum_empty, pow_zero, pow_one, one_mul, Nat.cast_one, one_smul,
    sub_zero, sub_self, mul_zero, zero_smul] at e
  rw [h.lie_S_succ hd.symm, e]
  simp only [Ring.lie_def, mul_sub, sub_mul, mul_neg, neg_mul, mul_assoc, assoc_rule h.d_x, h.d_S, add_mul, mul_add,
    one_mul]
  module

/-- **Adding a particle.** Let the algebra of M2 branes act by `E` and `J_n`, and let `x`, `∂` and `S(x)` be as in
`IsParticleData`. Then it also acts by `E + ε∂² + 2τ S'(x)` and `J_n + xⁿ/ε`, if `ε` is a root of `ε³ + σ₂ε = σ₃`, where
`τ = σ₃/ε`. The new terms are the action on a particle at `x` and its interaction with the module. -/
theorem isM2Action : IsM2Action (τ - ε ^ 2) (ε * τ) (addE ε τ E d S) (addJ ε' J x) := by
  have seed := h.m2.seed
  have hD := raise_comm (R := R) (E := E) (a := d) (J := J) h.d_E.symm (fun n => (h.d_J n).symm)
  have hX := raise_comm (R := R) (E := E) (a := x) (J := J) h.E_x h.J_x
  have dx : ∀ n : ℕ, ⁅x * d, x ^ n⁆ = (n : R) • x ^ n := fun n => by
    rw [Ring.lie_def, mul_assoc, h.d_pow]
    rcases n with _ | n
    · simp
    · rw [Nat.add_sub_cancel, mul_add, mul_smul_comm, ← pow_succ', ← mul_assoc, ← mul_assoc, ← pow_succ', ← pow_succ,
        add_sub_cancel_left]
  -- `u₁,₀` and `u₁,₁`
  have u0 := h.raise_one hε 0
  have u1 := h.raise_one hε 1
  simp only [Nat.zero_sub, pow_zero, one_mul, Nat.cast_zero, zero_mul, zero_smul, add_zero] at u0
  simp only [Nat.sub_self, pow_zero, pow_one, Nat.cast_one, one_mul] at u1
  have b1 : ⁅addE ε τ E d S, addJ ε' J x 1⁆ = (2 : R) • raise R (addE ε τ E d S) (addJ ε' J x) 1 0 := by
    have e := lie_raise (R := R) (E := addE ε τ E d S) (v := addJ ε' J x) 0 0
    rw [raise_zero] at e
    rw [e]
    norm_num
  have b2 : ⁅addE ε τ E d S, addJ ε' J x 2⁆ = (4 : R) • raise R (addE ε τ E d S) (addJ ε' J x) 1 1 := by
    have e := lie_raise (R := R) (E := addE ε τ E d S) (v := addJ ε' J x) 0 1
    rw [raise_zero] at e
    rw [e]
    norm_num
  have wE : ⁅⁅addE ε τ E d S, addJ ε' J x 2⁆, addE ε τ E d S⁆ = -((8 : R) • addE ε τ E d S) := by
    have e1 : ⁅raise R E J 1 1, d * d⁆ = 0 := by
      rw [lie_mul_eq, show ⁅raise R E J 1 1, d⁆ = 0 by rw [Ring.lie_def, hD, sub_self], zero_mul, mul_zero, add_zero]
    have e2 : ⁅x * d, E⁆ = 0 := by
      rw [Ring.lie_def, mul_assoc, h.d_E, ← mul_assoc, ← mul_assoc, h.E_x, sub_self]
    have e3 : ⁅x * d, d * d⁆ = -((2 : R) • (d * d)) := by
      simp only [Ring.lie_def, mul_assoc, assoc_rule h.d_x, add_mul, mul_add, one_mul]
      module
    have e4 : ⁅x * d, S 1⁆ = x * S 2 := by
      simp only [Ring.lie_def, mul_assoc, h.d_S, assoc_rule (h.S_x _), mul_add]
      abel
    rw [b2, smul_lie, u1]
    simp only [addE, add_lie, lie_add, smul_lie, lie_smul, seed.lie_E_one_one, e1, e2, e3, e4, h.lie_D_one,
      Ring.lie_def (1 : 𝒪), one_mul, mul_one, sub_self, smul_zero, add_zero, zero_add]
    module
  refine IsM2Action.of_low (fun q hq n => ?_) (fun q hq => ?_) wE (fun n => ?_) (fun n => ?_) (h.cubic hε)
  · have e1 : ⁅J q, x ^ n⁆ = 0 := by rw [Ring.lie_def, comm_pow (h.J_x _), sub_self]
    have e2 : ⁅x ^ q, J n⁆ = 0 := by rw [Ring.lie_def, comm_pow (h.J_x _), sub_self]
    have e3 : ⁅x ^ q, x ^ n⁆ = 0 := by rw [Ring.lie_def, ← pow_add, ← pow_add, add_comm, sub_self]
    simp only [addJ, add_lie, lie_add, smul_lie, lie_smul, seed.comm q hq n, e1, e2, e3, smul_zero, add_zero]
  · interval_cases q
    · have e1 : ⁅E, J 0⁆ = 0 := seed.top 0
      have e2 : ⁅d * d, J 0⁆ = 0 := by
        rw [mul_lie_eq, show ⁅d, J 0⁆ = 0 by rw [Ring.lie_def, h.d_J, sub_self], mul_zero, zero_mul, add_zero]
      rw [raise_zero]
      simp only [addE, addJ, pow_zero, add_lie, lie_add, smul_lie, lie_smul, e1, e2, h.lie_S_one_J, Nat.cast_zero,
        zero_mul, zero_smul, neg_zero, Ring.lie_def _ (1 : 𝒪), one_mul, mul_one, sub_self, smul_zero, add_zero]
    · have e1 : ⁅E, raise R E J 1 0⁆ = 0 := seed.top 1
      have e2 : ⁅d * d, raise R E J 1 0⁆ = 0 := by
        rw [mul_lie_eq, show ⁅d, raise R E J 1 0⁆ = 0 by rw [Ring.lie_def, hD, sub_self], mul_zero, zero_mul, add_zero]
      have e3 : ⁅E, d⁆ = 0 := by rw [Ring.lie_def, h.d_E, sub_self]
      have e4 : ⁅S 1, raise R E J 1 0⁆ = S 2 := by rw [← lie_skew, h.lie_D_zero, neg_neg]
      have e5 : ⁅S 1, d⁆ = -S 2 := by rw [Ring.lie_def, h.d_S, sub_add_cancel_left]
      have e6 : ⁅d * d, d⁆ = 0 := by rw [Ring.lie_def, mul_assoc, sub_self]
      rw [u0]
      simp only [addE, add_lie, lie_add, smul_lie, e1, e2, e3, e4, e5, e6, smul_zero, add_zero, zero_add, smul_neg,
        add_neg_cancel]
    · rw [raise_two_zero_of wE, lie_self]
    · exact h.lie_three hε
  · have e1 := seed.low_one_zero 0 (n + 1)
    rw [raise_zero, raise_zero, Nat.add_sub_cancel] at e1
    have e2 : ⁅raise R E J 1 0, x ^ (n + 1)⁆ = 0 := by rw [Ring.lie_def, comm_pow (hX _ _), sub_self]
    have e3 : ⁅d, J (n + 1)⁆ = 0 := by rw [Ring.lie_def, h.d_J, sub_self]
    have e4 : ⁅d, x ^ (n + 1)⁆ = ((n : R) + 1) • x ^ n := by
      rw [Ring.lie_def, h.d_pow, add_sub_cancel_left, Nat.add_sub_cancel]
      push_cast
      rfl
    rw [b1, smul_lie, u0]
    simp only [addJ, add_lie, lie_add, lie_smul, e1, e2, e3, e4, add_zero, zero_add]
    push_cast
    module
  · have e1 := seed.low_one_one 0 n
    rw [raise_zero] at e1
    have e2 : ⁅raise R E J 1 1, x ^ n⁆ = 0 := by rw [Ring.lie_def, comm_pow (hX _ _), sub_self]
    have e3 : ⁅x * d, J n⁆ = 0 := by
      rw [mul_lie_eq, show ⁅d, J n⁆ = 0 by rw [Ring.lie_def, h.d_J, sub_self],
        show ⁅x, J n⁆ = 0 by rw [Ring.lie_def, h.J_x, sub_self], mul_zero, zero_mul, add_zero]
    rw [b2, smul_lie, u1]
    simp only [addJ, add_lie, lie_add, smul_lie, lie_smul, e1, e2, e3, dx, Ring.lie_def (1 : 𝒪), one_mul, mul_one,
      sub_self, smul_zero, add_zero, zero_add, Nat.cast_zero, sub_zero]
    module

end IsParticleData

end W1Infinity.Yangian.Particles
