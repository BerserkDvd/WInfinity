module

public import W1Infinity.Yangian.Symmetric.SymmetricModes

/-!
# Computing the current of a weak representation

On the positive half use the bracket with the first lowering
operator, on the negative half the bracket with the first raising
operator. Both recursions divide by the distance from zero.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Sym.Recovery

open VertexAlgebraTools GeneratingFunctions W1Infinity.Yangian Yangian.AffineYangian

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M]
  {s p : R} (z : R) (ρ : AffineYangian s p →ₐ[R] Module.End R M)

/-- Divided iterates of a commutator, starting at distance one. -/
def ray (D x : Module.End R M) : ℕ → Module.End R M
  | 0 => x
  | n+1 => ratInv R (n+1) • ⁅D, ray D x n⁆

/-- All current modes, using only the first few Yangian operators. -/
def jMode : ℤ → Module.End R M
  | .ofNat 0 => ρ (psi s p 1)
  | .ofNat (n+1) => ray (ρ (f s p 1)) (-ρ (f s p 0)) n
  | .negSucc n => ray (ρ (e s p 1)) (ρ (e s p 0)) n

/-- The first creation operator. -/
theorem jMode_neg_one : jMode ρ (-1) = ρ (e s p 0) := rfl

/-- The first annihilation operator. -/
theorem jMode_one : jMode ρ 1 = -ρ (f s p 0) := rfl

variable {z ρ} [VertexModule R (W1Sym R s p z) M]

private theorem positive_ray (h : Corresponds s p z ρ) (n : ℕ) :
    ray (ρ (f s p 1)) (-ρ (f s p 0)) n = current s p z M ((n : ℤ)+1) := by
  induction n with
  | zero => rw [ray, h.f_zero, neg_neg]; rfl
  | succ n ih =>
    rw [ray, ih, h.f_one, neg_lie, h.LJ, neg_smul, neg_neg,
      show (1 : ℤ) + (n+1) = ((n+1 : ℕ) : ℤ)+1 by omega, smul_smul, mul_comm]
    rw [show ((n : ℤ)+1 : ℤ) = ((n+1 : ℕ) : ℤ) by omega, Int.cast_natCast,
      mul_ratInv R (by omega), one_smul]

private theorem negative_ray (h : Corresponds s p z ρ) (n : ℕ) :
    ray (ρ (e s p 1)) (ρ (e s p 0)) n = current s p z M (-((n : ℤ)+1)) := by
  induction n with
  | zero => rw [ray, h.e_zero]; rfl
  | succ n ih =>
    rw [ray, ih, h.e_one, h.LJ, Int.cast_neg, neg_neg,
      show (-1 : ℤ) + -(n+1) = -(((n+1 : ℕ) : ℤ)+1) by omega, smul_smul, mul_comm]
    rw [show ((n : ℤ)+1 : ℤ) = ((n+1 : ℕ) : ℤ) by omega, Int.cast_natCast,
      mul_ratInv R (by omega), one_smul]

/-- The computed series is the current of every compatible vertex module. -/
theorem jMode_eq (h : Corresponds s p z ρ) : jMode ρ = current s p z M := by
  funext n
  match n with
  | .ofNat 0 => exact h.psi_one
  | .ofNat (n+1) => exact positive_ray h n
  | .negSucc n => exact negative_ray h n

end W1Infinity.W1Sym.Recovery
