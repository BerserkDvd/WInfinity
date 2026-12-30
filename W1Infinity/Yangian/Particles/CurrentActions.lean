module

public import W1Infinity.Yangian.Particles.AddParticle

import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Actions of the algebra of M2 branes with creation operators

To add several particles one after the other, the action has to be of a kind that is preserved when a particle is
added. `IsCurrentAction σ₂ σ₃ ψ E J` is such a class: the algebra of M2 branes acts by `E` and by the modes
`J₀, J₁, …` of a current of level `ψ`, and the commutators of the creation operators `J₋₁, J₋₂, …` with `t₁,_q`,
`t₂,₀`, `t₂,₁` and `t₃,₀` are those of the modules of `W_{1+∞}`.

**Theorem** (`IsParticle.isCurrentAction`). If a particle is added to an action of this class, then the operators
`E + ε∂² + 2τ S'(x)` and `J_n + xⁿ/ε`, now for all integers `n`, are an action of this class again, with the same level.

The structure `IsParticle` contains the relations of `IsParticleData`, the negative powers of `x` and the commutators of
the series `S` with the creation operators. In the derivation of the last relation of the class all terms cancel because
of `ε³ + σ₂ε = σ₃`, up to those that are linear in the current. That these cancel is an identity between series in `x`,
the field `linear`.

The last section contains the image of these structures under a homomorphism, and the remark that only the commutators
of the derivative matter (`IsParticle.changeDeriv`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.Particles

open VertexAlgebraTools Shifted
open Finset (range)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type*} [CommRing R] [Algebra ℚ R] {𝒪 : Type*} [Ring 𝒪] [Algebra R 𝒪]

/-- **An action of the algebra of M2 branes with creation operators.** The elements `t₀,ₙ` act by the modes `J_n`,
`n ≥ 0`, of a current of level `ψ`, and `t₂,₀` acts by `E`. The other fields are the commutators of the creation
operators `J₋₁, J₋₂, …` with `t₁,_q`, `t₂,₀`, `t₂,₁` and `t₃,₀`. -/
structure IsCurrentAction (σ₂ σ₃ ψ : R) (E : 𝒪) (J : ℤ → 𝒪) : Prop where
  /-- The algebra of M2 branes acts by `E` and the `J_n`, `n ≥ 0`. -/
  m2 : IsM2Action σ₂ σ₃ E fun n : ℕ => J n
  /-- `[J_m, J_n] = mψ δ_{m+n,0}`. -/
  J_J : ∀ m n : ℤ, ⁅J m, J n⁆ = if m + n = 0 then ((m : R) * ψ) • (1 : 𝒪) else 0
  /-- `[t₁,_q, J₋ₖ₋₁] = -(k+1) J_{q-k-2}`, up to a number for `q = k + 2`. -/
  D_J : ∀ q k : ℕ, ⁅raise R E (fun n : ℕ => J n) 1 q, J (-(k : ℤ) - 1)⁆ = -(((k : R) + 1) • J ((q : ℤ) - k - 2)) -
    if q = k + 2 then (algebraMap ℚ R (1 / 2) * σ₃ * ψ ^ 2 * (q * (q - 1))) • (1 : 𝒪) else 0
  /-- `[J₋ⱼ₋₁, [t₂,₀, J₋ₖ₋₁]] = -2(j+1)(k+1) J₋ⱼ₋ₖ₋₄`. -/
  J_L : ∀ j k : ℕ, ⁅J (-(j : ℤ) - 1), ⁅E, J (-(k : ℤ) - 1)⁆⁆ =
    -((2 * ((j : R) + 1) * (k + 1)) • J (-(j : ℤ) - k - 4))
  /-- `(k+1) [t₂,₁, J₋ₖ₋₂] = (k+2) [t₂,₀, J₋ₖ₋₁] + (k+2)(k+1)σ₃ψ J₋ₖ₋₃`. -/
  T_J : ∀ k : ℕ, ((k : R) + 1) • ⁅raise R E (fun n : ℕ => J n) 2 1, J (-(k : ℤ) - 2)⁆ =
    ((k : R) + 2) • ⁅E, J (-(k : ℤ) - 1)⁆ + (((k : R) + 2) * (k + 1) * (σ₃ * ψ)) • J (-(k : ℤ) - 3)
  /-- The commutators of `t₃,₀` with the creation operators. They are the cubic relations for negative modes. -/
  W_J : ∀ k : ℕ, (2 * ((k : R) + 1)) • ⁅J (-(k : ℤ) - 2), raise R E (fun n : ℕ => J n) 3 0⁆ =
    algebraMap ℚ R (3 / 2) • ⁅E, ⁅E, J (-(k : ℤ) - 1)⁆⁆ -
      (algebraMap ℚ R (1 / 2) * σ₂ * (((k : R) + 1) * (k + 2) * (k + 3) * (k + 4))) • J (-(k : ℤ) - 5) +
        (3 * σ₃ * ((k : R) + 1)) • ∑ i ∈ range (k + 2),
          (((i : R) + 1) * ((k : R) + 2 - i)) • (J (-(i : ℤ) - 2) * J ((i : ℤ) - k - 3))

/-- **A particle in a module with creation operators.** Besides the relations of `IsParticleData` for the coordinate
`x = X 1`, this contains the negative powers `X n = xⁿ` and the commutators of the series `S` with the creation
operators. The last field is an identity between series in `x`. -/
structure IsParticle (σ₂ σ₃ ψ : R) (E : 𝒪) (J : ℤ → 𝒪) (X : ℤ → 𝒪) (d : 𝒪) (S : ℕ → 𝒪) : Prop where
  data : IsParticleData σ₂ σ₃ ψ E (fun n : ℕ => J n) (X 1) d S
  X_zero : X 0 = 1
  X_mul : ∀ m n, X m * X n = X (m + n)
  E_X : ∀ n, E * X n = X n * E
  J_X : ∀ m n, J m * X n = X n * J m
  S_X : ∀ r n, S r * X n = X n * S r
  d_X : ∀ n : ℤ, d * X n = X n * d + (n : R) • X (n - 1)
  d_J : ∀ n, d * J n = J n * d
  S_J : ∀ r k : ℕ, S r * J (-(k : ℤ) - 1) = J (-(k : ℤ) - 1) * S r
  /-- The terms of `W_J` that are linear in the modes of the current. -/
  linear : ∀ k : ℕ, ⁅S 1, ⁅E, J (-(k : ℤ) - 1)⁆⁆ + ((k : R) + 1) • ⁅J (-(k : ℤ) - 2), ⁅E, S 0⁆⁆ +
    (2 * ((k : R) + 1)) • (X (-(k : ℤ) - 2) * S 2) - (2 * ((k : R) + 1) * (k + 2)) • (X (-(k : ℤ) - 3) * S 1) +
      (2 * ((k : R) + 1)) • ∑ i ∈ range (k + 2),
        (((i : R) + 1) * ((k : R) + 2 - i)) • (X ((i : ℤ) - k - 3) * J (-(i : ℤ) - 2)) = 0

namespace IsParticle

variable {σ₂ σ₃ ψ : R} {E : 𝒪} {J : ℤ → 𝒪} {X : ℤ → 𝒪} {d : 𝒪} {S : ℕ → 𝒪} (h : IsParticle σ₂ σ₃ ψ E J X d S)
include h

/-- `X n` is the `n`-th power of the coordinate. -/
theorem X_natCast (n : ℕ) : X n = X 1 ^ n := by
  induction n with
  | zero => rw [Nat.cast_zero, h.X_zero, pow_zero]
  | succ n ih => rw [Nat.cast_succ, ← h.X_mul, ih, pow_succ]

/-- `[d, xⁿ] = n xⁿ⁻¹`. -/
theorem lie_d_X (n : ℤ) : ⁅d, X n⁆ = (n : R) • X (n - 1) := by rw [Ring.lie_def, h.d_X, add_sub_cancel_left]

/-- `[∂², xⁿ] = 2n xⁿ⁻¹∂ + n(n-1) xⁿ⁻²`. -/
theorem lie_dd_X (n : ℤ) : ⁅d * d, X n⁆ = (2 * (n : R)) • (X (n - 1) * d) + ((n : R) * (n - 1)) • X (n - 2) := by
  rw [mul_lie_eq, h.lie_d_X, mul_smul_comm, smul_mul_assoc, h.d_X, show n - 1 - 1 = n - 2 by ring]
  push_cast
  module

/-- `[xⁿ, ∂³] = -3n xⁿ⁻¹∂² - 3n(n-1) xⁿ⁻²∂ - n(n-1)(n-2) xⁿ⁻³`. -/
theorem lie_X_ddd (n : ℤ) : ⁅X n, d * (d * d)⁆ = -((3 * (n : R)) • (X (n - 1) * (d * d)) +
    (3 * (n : R) * (n - 1)) • (X (n - 2) * d) + ((n : R) * (n - 1) * (n - 2)) • X (n - 3)) := by
  rw [← lie_skew, mul_lie_eq, h.lie_dd_X, h.lie_d_X, mul_add, mul_smul_comm, mul_smul_comm, ← mul_assoc, h.d_X, h.d_X,
    show n - 1 - 1 = n - 2 by ring, show n - 2 - 1 = n - 3 by ring, smul_mul_assoc, add_mul, mul_assoc, smul_mul_assoc]
  push_cast
  module

end IsParticle

/-- The current `J_n + xⁿ/ε`. -/
def addCurrent (ε' : R) (J X : ℤ → 𝒪) (n : ℤ) : 𝒪 := J n + ε' • X n

namespace IsParticle

variable {ψ ε ε' τ : R} {E : 𝒪} {J : ℤ → 𝒪} {X : ℤ → 𝒪} {d : 𝒪} {S : ℕ → 𝒪}
  (h : IsParticle (τ - ε ^ 2) (ε * τ) ψ E J X d S)
include h

/-- The new current on the natural numbers is the one of `addJ`. -/
theorem addCurrent_natCast : (fun n : ℕ => addCurrent ε' J X n) = addJ ε' (fun n : ℕ => J n) (X 1) := by
  funext n
  rw [addCurrent, addJ, h.X_natCast]

variable (hJ : IsCurrentAction (τ - ε ^ 2) (ε * τ) ψ E J) (hε : ε' * ε = 1)
include hε

/-- `[t₂,₀, J₋ₖ₋₁]` for the operators with one more particle. -/
theorem lie_addE_addCurrent (k : ℕ) : ⁅addE ε τ E d S, addCurrent ε' J X (-(k : ℤ) - 1)⁆ = ⁅E, J (-(k : ℤ) - 1)⁆ -
    (2 * ((k : R) + 1)) • (X (-(k : ℤ) - 2) * d) + (((k : R) + 1) * (k + 2)) • X (-(k : ℤ) - 3) := by
  have e1 : ⁅d * d, J (-(k : ℤ) - 1)⁆ = 0 := by
    rw [mul_lie_eq, show ⁅d, J (-(k : ℤ) - 1)⁆ = 0 by rw [Ring.lie_def, h.d_J, sub_self], mul_zero, zero_mul, add_zero]
  have e2 : ⁅S 1, J (-(k : ℤ) - 1)⁆ = 0 := by rw [Ring.lie_def, h.S_J, sub_self]
  have e3 : ⁅E, X (-(k : ℤ) - 1)⁆ = 0 := by rw [Ring.lie_def, h.E_X, sub_self]
  have e4 : ⁅S 1, X (-(k : ℤ) - 1)⁆ = 0 := by rw [Ring.lie_def, h.S_X, sub_self]
  have e5 := h.lie_dd_X (-(k : ℤ) - 1)
  rw [show -(k : ℤ) - 1 - 1 = -k - 2 by ring, show -(k : ℤ) - 1 - 2 = -k - 3 by ring] at e5
  simp only [addE, addCurrent, add_lie, lie_add, smul_lie, lie_smul, e1, e2, e3, e4, e5, smul_zero, add_zero, zero_add]
  push_cast
  linear_combination (norm := module) (-hε * (2 * ((k : R) + 1))) • (X (-(k : ℤ) - 2) * d) +
    (hε * (((k : R) + 1) * (k + 2))) • X (-(k : ℤ) - 3)

include hJ

/-- **The class of these actions is closed under adding a particle.** -/
theorem isCurrentAction : IsCurrentAction (τ - ε ^ 2) (ε * τ) ψ (addE ε τ E d S) (addCurrent ε' J X) := by
  have hX0 : ∀ m n, ⁅X m, X n⁆ = 0 := fun m n => by rw [Ring.lie_def, h.X_mul, h.X_mul, add_comm, sub_self]
  have hJX : ∀ m n, ⁅J m, X n⁆ = 0 := fun m n => by rw [Ring.lie_def, h.J_X, sub_self]
  have hXJ : ∀ m n, ⁅X m, J n⁆ = 0 := fun m n => by rw [Ring.lie_def, h.J_X, sub_self]
  have hdJ : ∀ n, ⁅d, J n⁆ = 0 := fun n => by rw [Ring.lie_def, h.d_J, sub_self]
  have hSJ : ∀ r k : ℕ, ⁅S r, J (-(k : ℤ) - 1)⁆ = 0 := fun r k => by rw [Ring.lie_def, h.S_J, sub_self]
  have hSX : ∀ r n, ⁅S r, X n⁆ = 0 := fun r n => by rw [Ring.lie_def, h.S_X, sub_self]
  -- the operators `u_{n,m}` commute with the powers of `x`
  have hU : ∀ n m k, ⁅raise R E (fun n : ℕ => J n) n m, X k⁆ = 0 := fun n m k => by
    rw [Ring.lie_def, raise_comm (h.E_X k) (fun n => h.J_X n k), sub_self]
  refine ⟨?_, fun m n => ?_, fun q k => ?_, fun j k => ?_, fun k => ?_, fun k => ?_⟩
  · rw [h.addCurrent_natCast]
    exact h.data.isM2Action hε
  · simp only [addCurrent, add_lie, lie_add, smul_lie, lie_smul, hJ.J_J, hJX, hXJ, hX0, smul_zero, add_zero]
  · have e1 := hJ.D_J q k
    have e2 : ⁅X (q : ℤ) * d, X (-(k : ℤ) - 1)⁆ = -(((k : R) + 1) • X ((q : ℤ) - k - 2)) := by
      rw [mul_lie_eq, hX0, zero_mul, add_zero, h.lie_d_X, mul_smul_comm, h.X_mul,
        show (q : ℤ) + (-k - 1 - 1) = q - k - 2 by ring]
      push_cast
      module
    have e3 : ⁅X (q : ℤ) * d, J (-(k : ℤ) - 1)⁆ = 0 := by
      rw [mul_lie_eq, hdJ, hXJ, mul_zero, zero_mul, add_zero]
    have e4 : ∀ n : ℕ, ⁅X 1 ^ n, J (-(k : ℤ) - 1)⁆ = 0 := fun n => by rw [← h.X_natCast, hXJ]
    have e5 : ∀ n : ℕ, ⁅X 1 ^ n, X (-(k : ℤ) - 1)⁆ = 0 := fun n => by rw [← h.X_natCast, hX0]
    rw [h.addCurrent_natCast, h.data.raise_one hε, ← h.X_natCast]
    simp only [addCurrent, add_lie, lie_add, smul_lie, lie_smul, e1, e2, e3, e4, e5, hU, smul_zero, add_zero, zero_add]
    module
  · rw [h.lie_addE_addCurrent hε]
    have e1 := hJ.J_L j k
    have e2 : ⁅X (-(j : ℤ) - 1), ⁅E, J (-(k : ℤ) - 1)⁆⁆ = 0 := by
      rw [Ring.lie_def E, Ring.lie_def]
      have h1 : Commute (X (-(j : ℤ) - 1)) E := (h.E_X _).symm
      have h2 : Commute (X (-(j : ℤ) - 1)) (J (-(k : ℤ) - 1)) := (h.J_X _ _).symm
      rw [((h1.mul_right h2).sub_right (h2.mul_right h1)).eq, sub_self]
    have e3 : ⁅J (-(j : ℤ) - 1), X (-(k : ℤ) - 2) * d⁆ = 0 := by
      rw [lie_mul_eq, hJX, zero_mul, zero_add, ← lie_skew, hdJ, neg_zero, mul_zero]
    have e4 : ⁅X (-(j : ℤ) - 1), X (-(k : ℤ) - 2) * d⁆ = ((j : R) + 1) • X (-(j : ℤ) - k - 4) := by
      rw [lie_mul_eq, hX0, zero_mul, zero_add, ← lie_skew, h.lie_d_X, mul_neg, mul_smul_comm, h.X_mul,
        show -(k : ℤ) - 2 + (-j - 1 - 1) = -j - k - 4 by ring]
      push_cast
      module
    simp only [addCurrent, add_lie, lie_add, lie_sub, smul_lie, lie_smul, e1, e2, e3, e4, hJX, hX0, smul_zero, add_zero,
      zero_add]
    module
  · have e1 := hJ.T_J k
    have e2 : ⁅X 1 * (d * d), J (-(k : ℤ) - 2)⁆ = 0 := by
      simp only [mul_lie_eq, hdJ, hXJ, mul_zero, zero_mul, add_zero]
    have hSJ' : ∀ r : ℕ, ⁅S r, J (-(k : ℤ) - 2)⁆ = 0 := fun r => by
      rw [show -(k : ℤ) - 2 = -((k + 1 : ℕ) : ℤ) - 1 by push_cast; ring, hSJ]
    have e3 : ⁅X 1 * S 1, J (-(k : ℤ) - 2)⁆ = 0 := by rw [mul_lie_eq, hSJ', hXJ, mul_zero, zero_mul, add_zero]
    have e4 : ⁅X 1 * (d * d), X (-(k : ℤ) - 2)⁆ = -((2 * ((k : R) + 2)) • (X (-(k : ℤ) - 2) * d)) +
        (((k : R) + 2) * (k + 3)) • X (-(k : ℤ) - 3) := by
      rw [mul_lie_eq, hX0, zero_mul, add_zero, h.lie_dd_X, mul_add, mul_smul_comm, mul_smul_comm, ← mul_assoc, h.X_mul,
        h.X_mul, show (1 : ℤ) + (-k - 2 - 1) = -k - 2 by ring, show (1 : ℤ) + (-k - 2 - 2) = -k - 3 by ring]
      push_cast
      module
    have e5 : ⁅d, X (-(k : ℤ) - 2)⁆ = -(((k : R) + 2) • X (-(k : ℤ) - 3)) := by
      rw [h.lie_d_X, show -(k : ℤ) - 2 - 1 = -k - 3 by ring]
      push_cast
      module
    have e6 : ⁅X 1 * S 1, X (-(k : ℤ) - 2)⁆ = 0 := by rw [mul_lie_eq, hSX, hX0, mul_zero, zero_mul, add_zero]
    rw [h.addCurrent_natCast, h.data.raise_two hε, h.lie_addE_addCurrent hε]
    simp only [addCurrent, add_lie, lie_add, smul_lie, lie_smul, e2, e3, e4, e5, e6, hdJ, hSJ', hSX, hU, smul_zero,
      add_zero]
    linear_combination (norm := module) e1 - (hε * (2 * ((k : R) + 1) * (k + 2))) • (X (-(k : ℤ) - 2) * d) +
      (hε * (((k : R) + 1) * (k + 2) * (k + 2))) • X (-(k : ℤ) - 3)
  · have e1 := hJ.W_J k
    -- all rational numbers as multiples of `u = 1/2`
    obtain ⟨u, hu, a2, a3⟩ : ∃ u : R, 2 * u = 1 ∧ algebraMap ℚ R (1 / 2) = u ∧ algebraMap ℚ R (3 / 2) = 3 * u := by
      refine ⟨algebraMap ℚ R (1 / 2), ?_, rfl, ?_⟩
      · rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num
      · rw [← map_ofNat (algebraMap ℚ R) 3, ← map_mul]; norm_num
    rw [a2, a3] at e1
    have hSJ' : ∀ r : ℕ, ⁅S r, J (-(k : ℤ) - 2)⁆ = 0 := fun r => by
      rw [show -(k : ℤ) - 2 = -((k + 1 : ℕ) : ℤ) - 1 by push_cast; ring, hSJ]
    have hJS : ∀ r : ℕ, ⁅J (-(k : ℤ) - 2), S r⁆ = 0 := fun r => by rw [← lie_skew, hSJ', neg_zero]
    have hJd : ⁅J (-(k : ℤ) - 2), d⁆ = 0 := by rw [← lie_skew, hdJ, neg_zero]
    have hXS : ∀ r n, ⁅X n, S r⁆ = 0 := fun r n => by rw [← lie_skew, hSX, neg_zero]
    have hEX : ∀ n, ⁅E, X n⁆ = 0 := fun n => by rw [Ring.lie_def, h.E_X, sub_self]
    have hXE : ∀ n, ⁅X n, E⁆ = 0 := fun n => by rw [Ring.lie_def, h.E_X, sub_self]
    have hEd : ⁅E, d⁆ = 0 := by rw [Ring.lie_def, h.data.d_E, sub_self]
    have hdE : ⁅d, E⁆ = 0 := by rw [Ring.lie_def, h.data.d_E, sub_self]
    -- the left side
    have l1 : ⁅J (-(k : ℤ) - 2), d * (d * d)⁆ = 0 := by
      simp only [lie_mul_eq, hJd, mul_zero, zero_mul, add_zero]
    have l2 : ⁅J (-(k : ℤ) - 2), S 1 * d⁆ = 0 := by
      simp only [lie_mul_eq, hJd, hJS, mul_zero, zero_mul, add_zero]
    have l3 : ⁅X (-(k : ℤ) - 2), raise R E (fun n : ℕ => J n) 3 0⁆ = 0 := by rw [← lie_skew, hU, neg_zero]
    have l4 := h.lie_X_ddd (-(k : ℤ) - 2)
    have l5 : ⁅X (-(k : ℤ) - 2), S 1 * d⁆ = ((k : R) + 2) • (X (-(k : ℤ) - 3) * S 1) := by
      rw [lie_mul_eq, hXS, zero_mul, zero_add, ← lie_skew, h.lie_d_X, mul_neg, mul_smul_comm, h.S_X,
        show -(k : ℤ) - 2 - 1 = -k - 3 by ring]
      push_cast
      module
    have l6 : ⁅X (-(k : ℤ) - 2), ⁅E, S 0⁆⁆ = 0 := by
      rw [leibniz_lie, hXE, hXS, zero_lie, lie_zero, add_zero]
    -- the right side
    have r1 : ⁅d * d, ⁅E, J (-(k : ℤ) - 1)⁆⁆ = 0 := by
      simp only [leibniz_lie (d * d), mul_lie_eq d d, hdJ, hdE, mul_zero, zero_mul, add_zero, zero_lie, lie_zero]
    have r2 : ⁅E, X (-(k : ℤ) - 2) * d⁆ = 0 := by rw [lie_mul_eq, hEX, hEd, zero_mul, mul_zero, add_zero]
    have r3 : ⁅d * d, X (-(k : ℤ) - 2) * d⁆ = -((2 * ((k : R) + 2)) • (X (-(k : ℤ) - 3) * (d * d))) +
        (((k : R) + 2) * (k + 3)) • (X (-(k : ℤ) - 4) * d) := by
      rw [lie_mul_eq, show ⁅d * d, d⁆ = 0 by rw [Ring.lie_def, mul_assoc, sub_self], mul_zero, add_zero, h.lie_dd_X,
        add_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc, show -(k : ℤ) - 2 - 1 = -k - 3 by ring,
        show -(k : ℤ) - 2 - 2 = -k - 4 by ring]
      push_cast
      module
    have r4 := h.lie_dd_X (-(k : ℤ) - 3)
    have r5 : ⁅S 1, X (-(k : ℤ) - 2) * d⁆ = -(X (-(k : ℤ) - 2) * S 2) := by
      rw [lie_mul_eq, hSX, zero_mul, zero_add, Ring.lie_def, h.data.d_S, sub_add_cancel_left, mul_neg]
    -- the sum
    have r6 : ∑ i ∈ range (k + 2), (((i : R) + 1) * ((k : R) + 2 - i)) •
        (addCurrent ε' J X (-(i : ℤ) - 2) * addCurrent ε' J X ((i : ℤ) - k - 3)) =
          ∑ i ∈ range (k + 2), (((i : R) + 1) * ((k : R) + 2 - i)) • (J (-(i : ℤ) - 2) * J ((i : ℤ) - k - 3)) +
            (2 * ε') • ∑ i ∈ range (k + 2), (((i : R) + 1) * ((k : R) + 2 - i)) • (X ((i : ℤ) - k - 3) *
              J (-(i : ℤ) - 2)) +
                (ε' ^ 2 * ∑ i ∈ range (k + 1 + 1), ((i : R) + 1) * (((k + 1 : ℕ) : R) + 1 - i)) • X (-(k : ℤ) - 5) := by
      have reflect : ∑ i ∈ range (k + 2), (((i : R) + 1) * ((k : R) + 2 - i)) • (X (-(i : ℤ) - 2) *
          J ((i : ℤ) - k - 3)) = ∑ i ∈ range (k + 2), (((i : R) + 1) * ((k : R) + 2 - i)) • (X ((i : ℤ) - k - 3) *
            J (-(i : ℤ) - 2)) := by
        rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [show k + 2 - 1 - i = k + 1 - i by omega]
        push_cast [hi']
        rw [show -((k : ℤ) + 1 - i) - 2 = i - k - 3 by ring, show (k : ℤ) + 1 - i - k - 3 = -i - 2 by ring]
        congr 1
        ring
      have e : ∀ i ∈ range (k + 2), (((i : R) + 1) * ((k : R) + 2 - i)) •
          (addCurrent ε' J X (-(i : ℤ) - 2) * addCurrent ε' J X ((i : ℤ) - k - 3)) =
            (((i : R) + 1) * ((k : R) + 2 - i)) • (J (-(i : ℤ) - 2) * J ((i : ℤ) - k - 3)) +
              ε' • ((((i : R) + 1) * ((k : R) + 2 - i)) • (X ((i : ℤ) - k - 3) * J (-(i : ℤ) - 2))) +
                ε' • ((((i : R) + 1) * ((k : R) + 2 - i)) • (X (-(i : ℤ) - 2) * J ((i : ℤ) - k - 3))) +
                  (ε' ^ 2 * (((i : R) + 1) * (((k + 1 : ℕ) : R) + 1 - i))) • X (-(k : ℤ) - 5) := fun i _ => by
        simp only [addCurrent, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, h.X_mul, h.J_X,
          show -(i : ℤ) - 2 + (i - k - 3) = -k - 5 by ring]
        push_cast
        module
      rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.smul_sum, ← Finset.smul_sum, reflect, ← Finset.sum_smul, ← Finset.mul_sum]
      module
    have r7 := six_mul_sum (R := R) (k + 1)
    have r8 := h.linear k
    rw [h.addCurrent_natCast, h.data.raise_three hε, h.lie_addE_addCurrent hε, r6, a2, a3]
    generalize ∑ i ∈ range (k + 1 + 1), ((i : R) + 1) * (((k + 1 : ℕ) : R) + 1 - i) = K at *
    simp only [addE, addCurrent, add_lie, lie_add, lie_sub, smul_lie, lie_smul, l1, l2, l3, l4, l5, l6, hJS, hXS, hEX,
      r1, r2, r3, r4, r5, hSX, smul_zero, add_zero, zero_add]
    simp only [show -(k : ℤ) - 2 - 1 = -k - 3 by ring, show -(k : ℤ) - 2 - 2 = -k - 4 by ring,
      show -(k : ℤ) - 2 - 3 = -k - 5 by ring, show -(k : ℤ) - 3 - 1 = -k - 4 by ring,
      show -(k : ℤ) - 3 - 2 = -k - 5 by ring]
    push_cast at r7 ⊢
    linear_combination (norm := module) e1 - (6 * u * τ) • r8 +
      (hε * (6 * ((k : R) + 1) * (k + 2) * τ) - hu * (6 * ((k : R) + 1) * (k + 2) * τ)) • (X (-(k : ℤ) - 3) * S 1) -
      (hε * (6 * τ * ((k : R) + 1)) - hu * (6 * τ * ((k : R) + 1))) • ∑ i ∈ range (k + 2),
        (((i : R) + 1) * ((k : R) + 2 - i)) • (X ((i : ℤ) - k - 3) * J (-(i : ℤ) - 2)) +
      (hε * (6 * ((k : R) + 1) * (k + 2) * ε) - hu * (6 * ((k : R) + 1) * (k + 2) * ε)) •
        (X (-(k : ℤ) - 3) * (d * d)) -
      (hε * (6 * ((k : R) + 1) * (k + 2) * (k + 3) * ε) - hu * (6 * ((k : R) + 1) * (k + 2) * (k + 3) * ε)) •
        (X (-(k : ℤ) - 4) * d) +
      (hε * ((((k : R) + 1) * (k + 2) * (k + 3) * (k + 4)) * (2 * ε - u * ε) - 3 * ε' * τ * (k + 1) * K) +
        hu * (3 * ε' * τ * (k + 1) * K - 2 * ε * (((k : R) + 1) * (k + 2) * (k + 3) * (k + 4))) -
          r7 * (u * ε' * τ * (k + 1))) • X (-(k : ℤ) - 5)

end IsParticle

/-! ### Images under homomorphisms, and other derivatives -/

section Map

variable {𝒪' : Type*} [Ring 𝒪'] [Algebra R 𝒪']

/-- The image of an action with creation operators under a homomorphism of algebras. -/
theorem IsCurrentAction.map {σ₂ σ₃ ψ : R} {E : 𝒪} {J : ℤ → 𝒪} (h : IsCurrentAction σ₂ σ₃ ψ E J) (φ : 𝒪 →ₐ[R] 𝒪') :
    IsCurrentAction σ₂ σ₃ ψ (φ E) fun n => φ (J n) := by
  have hl : ∀ a b : 𝒪, φ ⁅a, b⁆ = ⁅φ a, φ b⁆ := fun a b => by
    rw [Ring.lie_def, Ring.lie_def, map_sub, map_mul, map_mul]
  have hr := map_raise φ E fun n : ℕ => J n
  refine ⟨h.m2.map φ, fun m n => ?_, fun q k => ?_, fun j k => ?_, fun k => ?_, fun k => ?_⟩
  · rw [← hl, h.J_J, apply_ite φ, map_smul, map_one, map_zero]
  · rw [← hr, ← hl, h.D_J, map_sub, map_neg, map_smul, apply_ite φ, map_smul, map_one, map_zero]
  · rw [← hl, ← hl, h.J_L, map_neg, map_smul]
  · rw [← hr, ← hl, ← hl, ← map_smul, h.T_J, map_add, map_smul, map_smul]
  · rw [← hr, ← hl, ← hl, ← hl, ← map_smul, h.W_J]
    simp only [map_add, map_sub, map_smul, map_sum, map_mul]

/-- The image of the relations for a particle under a homomorphism of algebras. -/
theorem IsParticle.map {σ₂ σ₃ ψ : R} {E : 𝒪} {J X : ℤ → 𝒪} {d : 𝒪} {S : ℕ → 𝒪} (h : IsParticle σ₂ σ₃ ψ E J X d S)
    (φ : 𝒪 →ₐ[R] 𝒪') : IsParticle σ₂ σ₃ ψ (φ E) (fun n => φ (J n)) (fun n => φ (X n)) (φ d) fun r => φ (S r) := by
  have hl : ∀ a b : 𝒪, φ ⁅a, b⁆ = ⁅φ a, φ b⁆ := fun a b => by
    rw [Ring.lie_def, Ring.lie_def, map_sub, map_mul, map_mul]
  have hr := map_raise φ E fun n : ℕ => J n
  have hd := h.data
  refine ⟨⟨hd.m2.map φ, ?_, fun n => ?_, fun r => ?_, ?_, ?_, fun n => ?_, fun r => ?_, fun r t => ?_, fun n => ?_,
    fun q => ?_, ?_, ?_, ?_⟩, ?_, fun m n => ?_, fun n => ?_, fun m n => ?_, fun r n => ?_, fun n => ?_, fun n => ?_,
    fun r k => ?_, fun k => ?_⟩
  · rw [← map_mul, hd.E_x, map_mul]
  · rw [← map_mul, hd.J_x, map_mul]
  · rw [← map_mul, hd.S_x, map_mul]
  · rw [← map_mul, hd.d_x, map_add, map_mul, map_one]
  · rw [← map_mul, hd.d_E, map_mul]
  · rw [← map_mul, hd.d_J, map_mul]
  · rw [← map_mul, hd.d_S, map_add, map_mul]
  · rw [← map_mul, hd.S_S, map_mul]
  · rw [← hl, hd.J_S, map_smul, map_pow]
  · rw [← hr, ← hl, hd.D_S]
    simp only [map_sub, map_neg, map_smul, map_mul, map_pow, map_sum]
  · rw [← hl, ← hl, hd.S_L, map_neg, map_smul]
  · rw [← hr, ← hl, hd.S_T]
    simp only [map_sub, map_neg, map_smul, map_mul, hl]
  · rw [← hr, ← hl, ← map_smul, hd.S_W]
    simp only [map_add, map_sub, map_smul, map_mul, hl]
  · rw [h.X_zero, map_one]
  · rw [← map_mul, h.X_mul]
  · rw [← map_mul, h.E_X, map_mul]
  · rw [← map_mul, h.J_X, map_mul]
  · rw [← map_mul, h.S_X, map_mul]
  · rw [← map_mul, h.d_X, map_add, map_mul, map_smul]
  · rw [← map_mul, h.d_J, map_mul]
  · rw [← map_mul, h.S_J, map_mul]
  · have e := congrArg φ (h.linear k)
    simpa only [map_add, map_sub, map_smul, map_mul, map_sum, map_zero, hl] using e

/-- The derivative in the relations for a particle can be replaced by any element with the same commutators. -/
theorem IsParticle.changeDeriv {σ₂ σ₃ ψ : R} {E : 𝒪} {J X : ℤ → 𝒪} {d d' : 𝒪} {S : ℕ → 𝒪}
    (h : IsParticle σ₂ σ₃ ψ E J X d S) (hE : ⁅d', E⁆ = 0) (hJ : ∀ n, ⁅d', J n⁆ = 0)
    (hX : ∀ n : ℤ, ⁅d', X n⁆ = (n : R) • X (n - 1)) (hS : ∀ r, ⁅d', S r⁆ = S (r + 1)) :
    IsParticle σ₂ σ₃ ψ E J X d' S := by
  have hc : ∀ {a b c : 𝒪}, ⁅a, b⁆ = c → a * b = b * a + c := fun {a b c} e => by
    rw [← e, Ring.lie_def, add_sub_cancel]
  have hc0 : ∀ {a b : 𝒪}, ⁅a, b⁆ = 0 → a * b = b * a := fun {a b} e => by rw [hc e, add_zero]
  exact { h with
    data := { h.data with
      d_x := by rw [hc (hX 1), sub_self, h.X_zero, Int.cast_one, one_smul]
      d_E := hc0 hE
      d_J := fun n => hc0 (hJ n)
      d_S := fun r => hc (hS r) }
    d_X := fun n => hc (hX n)
    d_J := fun n => hc0 (hJ n) }

end Map

end W1Infinity.Yangian.Particles
