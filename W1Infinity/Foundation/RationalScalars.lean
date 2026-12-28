module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Module.Submodule.Defs

import Mathlib.Tactic.NormNum

/-!
# Rational scalars in algebras and modules

These identities commute with specialization, including maps to rings with zero divisors.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

section Map

variable {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] (σ : R →+* S)

/-- Every ring homomorphism between rational algebras preserves rational scalars. -/
theorem map_ratAlgebraMap (q : ℚ) : σ (algebraMap ℚ R q) = algebraMap ℚ S q := by
  have h : σ.comp (algebraMap ℚ R) = algebraMap ℚ S := Subsingleton.elim _ _
  exact RingHom.congr_fun h q

end Map

/-! ### The scalars `1/n` -/

section RatInv

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- `1/n` in a `ℚ`-algebra. -/
def ratInv (n : ℕ) : R := algebraMap ℚ R ((n : ℚ)⁻¹)

/-- `1/2` in a `ℚ`-algebra. -/
def half : R := algebraMap ℚ R (1 / 2)

/-- `1/3` in a `ℚ`-algebra. -/
def third : R := algebraMap ℚ R (1 / 3)

/-- The scalar one half is the inverse of two. -/
theorem half_eq_ratInv : half R = ratInv R 2 := by unfold half ratInv; norm_num

/-- The scalar one third is the inverse of three. -/
theorem third_eq_ratInv : third R = ratInv R 3 := by unfold third ratInv; norm_num

/-- A positive integer times its rational inverse is one. -/
theorem mul_ratInv {n : ℕ} (hn : 0 < n) : (n : R) * ratInv R n = 1 := by
  unfold ratInv
  rw [← map_natCast (algebraMap ℚ R), ← map_mul, mul_inv_cancel₀ (by exact_mod_cast hn.ne'), map_one]

/-- Three times one third is one. -/
theorem three_mul_third : (3 : R) * third R = 1 := by
  rw [third_eq_ratInv]
  exact mul_ratInv R (n := 3) (by omega)

variable {R}

/-- Twice one half is one. -/
theorem two_mul_half : (2 : R) * half R = 1 := by
  rw [half_eq_ratInv]
  exact mul_ratInv R (n := 2) (by omega)

/-- The rational inverse of a natural number commutes with change of scalars. -/
theorem map_ratInv {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (n : ℕ) :
    f (ratInv R n) = ratInv S n := map_ratAlgebraMap f _

/-- A change of scalars preserves one half. -/
theorem map_half {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) : f (half R) = half S :=
  map_ratAlgebraMap f _

/-- A change of scalars preserves one third. -/
theorem map_third {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) : f (third R) = third S :=
  map_ratAlgebraMap f _

/-- Positive integers are invertible in a `ℚ`-algebra. -/
theorem isUnit_natCast_of_pos {n : ℕ} (hn : 1 ≤ n) : IsUnit (n : R) :=
  .of_mul_eq_one (ratInv R n) (mul_ratInv R hn)

/-- A nonzero natural number may be cancelled in a module over a `ℚ`-algebra. -/
theorem eq_zero_of_natCast_smul {M : Type*} [AddCommGroup M] [Module R M] {n : ℕ} (hn : n ≠ 0)
    {x : M} (h : (n : R) • x = 0) : x = 0 :=
  (isUnit_natCast_of_pos (Nat.one_le_iff_ne_zero.mpr hn)).smul_eq_zero.mp h

/-- A nonzero natural number may be cancelled in the membership in a submodule. -/
theorem mem_of_natCast_smul_mem {M : Type*} [AddCommGroup M] [Module R M] {n : ℕ} (hn : n ≠ 0)
    {S : Submodule R M} {x : M} (h : (n : R) • x ∈ S) : x ∈ S :=
  (S.smul_mem_iff_of_isUnit (isUnit_natCast_of_pos (Nat.one_le_iff_ne_zero.mpr hn))).mp h

/-- A module over a `ℚ`-algebra has no elements of order two. -/
theorem eq_zero_of_eq_neg {M : Type*} [AddCommGroup M] [Module R M] {x : M} (h : x = -x) : x = 0 :=
  eq_zero_of_natCast_smul (R := R) two_ne_zero (by
    rw [Nat.cast_two, two_smul]
    exact add_eq_zero_iff_eq_neg.mpr h)

end RatInv

end W1Infinity
