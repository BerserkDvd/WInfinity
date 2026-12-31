module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Module.Submodule.Defs

import Mathlib.Tactic.NormNum

/-!
# Rational scalars in algebras and modules

Let `R` be a commutative `ℚ`-algebra. It can have zero divisors.

* `ratInv R n`: the element `1/n` of `R`, and zero for `n = 0`. The elements `1/2` and `1/3` are `ratHalf R` and
  `ratThird R`.
* `map_ratAlgebraMap`, `map_ratInv`: every homomorphism of rings between commutative `ℚ`-algebras preserves the rational
  scalars. So formulas that contain them are compatible with a change of the base ring. `map_inv_unit`: the inverse of
  a unit under a homomorphism of rings.
* `eq_zero_of_natCast_smul`, `mem_of_natCast_smul_mem`: in a module over `R` a nonzero natural number can be cancelled,
  also in the membership in a submodule.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

section Map

variable {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] (σ : R →+* S)

/-- Every ring homomorphism between rational algebras preserves rational scalars. -/
theorem map_ratAlgebraMap (q : ℚ) : σ (algebraMap ℚ R q) = algebraMap ℚ S q := by
  have h : σ.comp (algebraMap ℚ R) = algebraMap ℚ S := Subsingleton.elim _ _
  exact RingHom.congr_fun h q

end Map

/-- The inverse of a unit under a homomorphism of rings. -/
theorem map_inv_unit {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {u : Rˣ} {u' : Sˣ} (h : f u = u') :
    f (u⁻¹ : Rˣ) = (u'⁻¹ : Sˣ) := by
  rw [← Units.mul_right_inj u', Units.mul_inv, ← h, ← map_mul, Units.mul_inv, map_one]

/-! ### The scalars `1/n` -/

section RatInv

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- `1/n` in a `ℚ`-algebra. -/
def ratInv (n : ℕ) : R := algebraMap ℚ R ((n : ℚ)⁻¹)

/-- `1/2` in a `ℚ`-algebra. -/
def ratHalf : R := algebraMap ℚ R (1 / 2)

/-- `1/3` in a `ℚ`-algebra. -/
def ratThird : R := algebraMap ℚ R (1 / 3)

/-- The scalar one half is the inverse of two. -/
theorem ratHalf_eq_ratInv : ratHalf R = ratInv R 2 := by unfold ratHalf ratInv; norm_num

/-- The scalar one third is the inverse of three. -/
theorem ratThird_eq_ratInv : ratThird R = ratInv R 3 := by unfold ratThird ratInv; norm_num

/-- A positive integer times its rational inverse is one. -/
theorem mul_ratInv {n : ℕ} (hn : 0 < n) : (n : R) * ratInv R n = 1 := by
  unfold ratInv
  rw [← map_natCast (algebraMap ℚ R), ← map_mul, mul_inv_cancel₀ (by exact_mod_cast hn.ne'), map_one]

/-- Three times one third is one. -/
theorem three_mul_ratThird : (3 : R) * ratThird R = 1 := by
  rw [ratThird_eq_ratInv]
  exact mul_ratInv R (n := 3) (by omega)

variable {R}

/-- Twice one half is one. -/
theorem two_mul_ratHalf : (2 : R) * ratHalf R = 1 := by
  rw [ratHalf_eq_ratInv]
  exact mul_ratInv R (n := 2) (by omega)

/-- One half times two is one. -/
theorem ratHalf_mul_two : ratHalf R * 2 = 1 := by rw [mul_comm, two_mul_ratHalf]

/-- The sum of two halves is one. -/
theorem ratHalf_add_ratHalf : ratHalf R + ratHalf R = 1 := by rw [← two_mul, two_mul_ratHalf]

/-- The rational inverse of a natural number commutes with change of scalars. -/
theorem map_ratInv {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (n : ℕ) :
    f (ratInv R n) = ratInv S n := map_ratAlgebraMap f _

/-- A change of scalars preserves one half. -/
theorem map_ratHalf {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) : f (ratHalf R) = ratHalf S :=
  map_ratAlgebraMap f _

/-- A change of scalars preserves one third. -/
theorem map_ratThird {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) : f (ratThird R) = ratThird S :=
  map_ratAlgebraMap f _

/-- Positive integers are invertible in a `ℚ`-algebra. -/
theorem isUnit_natCast_of_pos {n : ℕ} (hn : 1 ≤ n) : IsUnit (n : R) :=
  .of_mul_eq_one (ratInv R n) (mul_ratInv R hn)

variable (R) in
/-- Integers different from zero are invertible in a `ℚ`-algebra. -/
theorem isUnit_intCast {n : ℤ} (hn : n ≠ 0) : IsUnit (n : R) :=
  map_intCast (algebraMap ℚ R) n ▸ (IsUnit.mk0 (n : ℚ) (Int.cast_ne_zero.mpr hn)).map (algebraMap ℚ R)

/-- A nonzero natural number may be cancelled in a module over a `ℚ`-algebra. -/
theorem eq_zero_of_natCast_smul {M : Type*} [AddCommGroup M] [Module R M] {n : ℕ} (hn : n ≠ 0)
    {x : M} (h : (n : R) • x = 0) : x = 0 :=
  (isUnit_natCast_of_pos (Nat.one_le_iff_ne_zero.mpr hn)).smul_eq_zero.mp h

/-- A nonzero natural number can be cancelled in a module over a `ℚ`-algebra: `nx = ny` implies `x = y`. -/
theorem eq_of_natCast_smul {M : Type*} [AddCommGroup M] [Module R M] {n : ℕ} (hn : n ≠ 0)
    {x y : M} (h : (n : R) • x = (n : R) • y) : x = y :=
  sub_eq_zero.mp (eq_zero_of_natCast_smul (R := R) hn (by rw [smul_sub, h, sub_self]))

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

end VertexAlgebraTools
