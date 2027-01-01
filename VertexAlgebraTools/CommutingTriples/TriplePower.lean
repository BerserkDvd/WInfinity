module

public import VertexAlgebraTools.CommutingTriples.NilpotentTriple

/-!
# Monomials of three commuting operators

The exponents form a nonnegative octant. Commutation makes
addition of exponents into composition, and nilpotence bounds
the support by a cube whose side is the dimension.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.Triples

open Module LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Coordinates of a monomial in three variables. -/
abbrev Exponent := Fin 3 → ℕ

/-- A unit step in one direction. -/
def step (i : Fin 3) : Exponent := Pi.single i 1

/-- A monomial is a sum of three steps with multiplicities. -/
theorem split_exponent (u : Exponent) :
    Pi.single 0 (u 0) + Pi.single 1 (u 1) + Pi.single 2 (u 2) = u := by
  funext i
  fin_cases i <;> simp

namespace Rep

variable (D : Rep K V)

/-- Evaluate a monomial on the three operators. -/
def monomial (u : Exponent) : Module.End K V :=
  D.act 0 ^ u 0 * D.act 1 ^ u 1 * D.act 2 ^ u 2

/-- The endomorphisms commute as elements of the endomorphism algebra. -/
theorem commute (i j : Fin 3) : Commute (D.act i) (D.act j) := LinearMap.ext (D.comm i j)

/-- The constant monomial acts as the identity. -/
theorem monomial_zero : D.monomial 0 = 1 := by simp [monomial]

/-- Single-variable monomials. -/
theorem monomial_single (i : Fin 3) (m : ℕ) : D.monomial (Pi.single i m) = D.act i ^ m := by
  fin_cases i <;> simp [monomial]

/-- The variables act by the original operators. -/
theorem monomial_step (i : Fin 3) : D.monomial (step i) = D.act i := by rw [step, monomial_single, pow_one]

/-- Products of monomials. -/
theorem monomial_add (u v : Exponent) : D.monomial (u+v) = D.monomial u * D.monomial v := by
  have h (i j : Fin 3) := ((D.commute i j).pow_left (u i)).pow_right (v j)
  simp only [monomial, Pi.add_apply, pow_add, mul_assoc]
  rw [(h 2 0).left_comm, (h 1 0).left_comm, (h 2 1).left_comm]

/-- Taking duals and evaluating commute. -/
theorem monomial_dual (u : Exponent) : D.dual.monomial u = (D.monomial u).dualMap := by
  have h (i j : Fin 3) := ((D.commute i j).pow_left (u i)).pow_right (u j)
  change (D.act 0).dualMap ^ u 0 * (D.act 1).dualMap ^ u 1 * (D.act 2).dualMap ^ u 2 = _
  rw [dual_pow, dual_pow, dual_pow]
  apply LinearMap.ext
  intro f
  apply LinearMap.ext
  intro v
  change f (((D.act 2 ^ u 2) * (D.act 1 ^ u 1) * (D.act 0 ^ u 0)) v) = f (D.monomial u v)
  rw [monomial, (h 2 1).eq, mul_assoc, (h 2 0).eq, ← mul_assoc, (h 1 0).eq]

/-- Powers of a nilpotent endomorphism vanish at the dimension. -/
theorem act_pow_zero [FiniteDimensional K V] (i : Fin 3) {m : ℕ} (hm : finrank K V ≤ m) :
    D.act i ^ m = 0 := by
  obtain ⟨n, hn⟩ := D.nil i
  apply LinearMap.ext
  intro v
  have h : v ∈ ker (D.act i ^ n) := by rw [hn]; exact mem_ker.mpr rfl
  have he : v ∈ ker (D.act i ^ m) := by
    rw [Module.End.ker_pow_eq_ker_pow_finrank_of_le hm]
    exact Module.End.ker_pow_le_ker_pow_finrank _ n h
  exact mem_ker.mp he

/-- A nonzero monomial has every exponent strictly smaller than the dimension. -/
theorem monomial_high [FiniteDimensional K V] (u : Exponent) (i : Fin 3) (hi : finrank K V ≤ u i) :
    D.monomial u = 0 := by
  have h : Pi.single i (u i) ≤ u := by
    intro j
    by_cases he : j = i
    · subst j; simp
    · simp [Pi.single_eq_of_ne he]
  have he : Pi.single i (u i) + (u - Pi.single i (u i)) = u := funext fun j => Nat.add_sub_of_le (h j)
  conv_lhs => rw [← he]
  rw [monomial_add, monomial_single, D.act_pow_zero i hi, zero_mul]

end Rep

end VertexAlgebraTools.Triples
