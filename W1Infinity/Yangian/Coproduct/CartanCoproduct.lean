module

public import W1Infinity.Yangian.Coproduct.Coproduct

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The ordered coproduct on the first four Cartan modes

Express the tensor Hamiltonian in the original Yangian generators.
The current interaction in ψ₃ pairs indices m and −m for m > 0.
The two different level shifts in ψ₂ and ψ₃ depend on the order of
the modules. None of the formulas requires division by a level.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.Coproduct

open VertexAlgebraTools GeneratingFunctions W1Infinity.W1Inf AffineYangian
open scoped TensorProduct

attribute [local instance] tensorModule

universe v u

variable {R : Type u} [CommRing R] [Algebra ℚ R] {a b z w : R}
  (M : Weak.{v} a b z) (N : Weak.{v} a b w)

local notation "p" => sigma₃ a b
local notation "A" => yangianPsi a b z M.space
local notation "B" => yangianPsi a b w N.space

/-- The central levels add. -/
theorem delta_psi_zero :
    (delta a b z w (psi _ _ 0)).val (M, N) = (z+w) • (1 : Module.End R (Space (M, N))) := by
  exact (yangianAction_psi a b (z+w) (pair M N).space 0).trans
    (yangianPsi_zero a b (z+w) (pair M N).space)

/-- The charge is primitive. -/
theorem delta_psi_one (x : M.space) (y : N.space) :
    (delta a b z w (psi _ _ 1)).val (M, N) (x ⊗ₜ y) = (A) 1 x ⊗ₜ y + x ⊗ₜ (B) 1 y := by
  rw [yangianPsi_one, yangianPsi_one]
  exact current_pair M N 0 x y

/-- Twice the energy has a correction antisymmetric in the levels and charges. -/
theorem delta_psi_two (x : M.space) (y : N.space) :
    (delta a b z w (psi _ _ 2)).val (M, N) (x ⊗ₜ y) =
      (A) 2 x ⊗ₜ y + x ⊗ₜ (B) 2 y + (p) • (w • ((A) 1 x ⊗ₜ[R] y) - z • (x ⊗ₜ[R] (B) 1 y)) := by
  change yangianAction a b (z+w) (M.space ⊗[R] N.space) (psi _ _ 2) (x ⊗ₜ y) = _
  simp only [yangianAction_psi, yangianPsi_two, yangianPsi_one, LinearMap.smul_apply, modeL_tmul,
    TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', Int.cast_zero, zero_add]
  have h2 := two_mul_ratHalf (R := R)
  match_scalars
  all_goals first
    | ring1
    | linear_combination (-(p) * z) * h2
    | linear_combination ((p) * w) * h2

/-- The spin-three Cartan generator, including the ordered infinite sum.
Any common cutoff on the two vectors gives the same operator value. -/
theorem delta_psi_three {x : M.space} {y : N.space} {k : ℕ}
    (hx : Cut M x (k+1)) (hy : Cut N y (k+1)) :
    (delta a b z w (psi _ _ 3)).val (M, N) (x ⊗ₜ y) =
      (A) 3 x ⊗ₜ y + x ⊗ₜ (B) 3 y +
      (p) • (w • ((A) 2 x ⊗ₜ[R] y) - (2*z) • (x ⊗ₜ[R] (B) 2 y) + ((A) 1 x ⊗ₜ[R] (B) 1 y) +
        (6 : R) • ∑ m ∈ Finset.range k, ((m : R)+1) •
          (modeJ a b z M.space (m+1) x ⊗ₜ[R] modeJ a b w N.space (-((m : ℤ)+1)) y)) +
      ((p)^2*z) • (z • (x ⊗ₜ[R] (B) 1 y) - w • ((A) 1 x ⊗ₜ[R] y)) := by
  have ht := yangianT_tmul a b z w x y (K := k)
    (fun m hm => by simpa only [Nat.cast_add, Nat.cast_one] using hx (m+1) (by omega))
    (fun m hm => by simpa only [Nat.cast_add, Nat.cast_one] using hy (m+1) (by omega))
  change yangianAction a b (z+w) (M.space ⊗[R] N.space) (psi _ _ 3) (x ⊗ₜ y) = _
  simp only [yangianAction_psi, yangianPsi_three, yangianPsi_two, yangianPsi_one, LinearMap.smul_apply,
    LinearMap.add_apply, ht, modeL_tmul, TensorProduct.add_tmul, TensorProduct.tmul_add,
    TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', Int.cast_zero, zero_add]
  have h2 := two_mul_ratHalf (R := R)
  have h6 : (6 : R) * ratInv R 6 = 1 := by simpa using mul_ratInv R (n := 6) (by omega)
  match_scalars
  all_goals first
    | ring1
    | linear_combination (p) * h6
    | linear_combination ((p)^2 * z * (2*z+w)) * h6 - ((p)^2 * z * (z+w)) * h2
    | linear_combination ((p)^2 * w * (z+w)) * h2 - ((p)^2 * w * (2*z+w)) * h6

end W1Infinity.Yangian.Coproduct
