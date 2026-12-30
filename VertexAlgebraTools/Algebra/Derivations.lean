module

public import Mathlib.Algebra.Algebra.Basic

/-!
# Linear derivations of associative algebras

Let `𝕜` be a commutative ring and `R` an associative algebra with unit over `𝕜`, not necessarily commutative. A
derivation of `R` is a `𝕜`-linear map `D : R → R` with the Leibniz rule `D(ab) = D(a)b + aD(b)`. The type of the
derivations is `AlgDeriv 𝕜 R`.

* `AlgDeriv.leibniz`: the Leibniz rule. `AlgDeriv.ext`: two derivations with the same values are equal.
* `AlgDeriv.map_one`, `AlgDeriv.map_algebraMap`: `D(1) = 0`, and hence `D(c·1) = 0` for all `c ∈ 𝕜`. In particular `D`
  vanishes on the integers (`AlgDeriv.map_natCast`, `AlgDeriv.map_intCast`).
* `AlgDeriv.map_mul_of_left_eq_zero`, `AlgDeriv.map_mul_of_right_eq_zero`: if `D(a) = 0`, then `D(ab) = aD(b)`, and if
  `D(b) = 0`, then `D(ab) = D(a)b`.
* `AlgDeriv.zero`: the zero derivation.

The equation `D(1) = 0` follows from the Leibniz rule for the product `1·1`, which gives `D(1) = D(1) + D(1)`. Sums and
commutators of derivations are not defined in this file. The notion `Derivation` in
`Mathlib.RingTheory.Derivation.Basic` is for commutative algebras, with values in a module. Here `R` can be
noncommutative, and the values are in `R`.
-/

@[expose] public section

noncomputable section


namespace VertexAlgebraTools

/-- A derivation of an associative algebra `R` with unit over a commutative ring `𝕜`: a `𝕜`-linear map `D : R → R` with
the Leibniz rule `D(ab) = D(a) b + a D(b)`. The algebra `R` need not be commutative. -/
structure AlgDeriv (𝕜 : Type*) (R : Type*) [CommRing 𝕜] [Ring R] [Algebra 𝕜 R]
    extends R →ₗ[𝕜] R where
  leibniz' : ∀ a b : R, toLinearMap (a * b) = toLinearMap a * b + a * toLinearMap b

namespace AlgDeriv

section Basic

variable {𝕜 : Type*} {R : Type*} [CommRing 𝕜] [Ring R] [Algebra 𝕜 R]

instance : FunLike (AlgDeriv 𝕜 R) R R where
  coe D := D.toLinearMap
  coe_injective D₁ D₂ h := by
    cases D₁; cases D₂; congr; exact DFunLike.coe_injective h

instance : LinearMapClass (AlgDeriv 𝕜 R) 𝕜 R R where
  map_add D := D.toLinearMap.map_add'
  map_smulₛₗ D := D.toLinearMap.map_smul'

/-- Two derivations of `R` with the same values are equal: if `D₁(a) = D₂(a)` for all `a ∈ R`, then `D₁ = D₂`. -/
@[ext]
theorem ext {D₁ D₂ : AlgDeriv 𝕜 R} (h : ∀ a, D₁ a = D₂ a) : D₁ = D₂ :=
  DFunLike.ext D₁ D₂ h

@[simp]
theorem coe_toLinearMap (D : AlgDeriv 𝕜 R) : (D.toLinearMap : R → R) = D :=
  rfl

/-- The Leibniz rule for a derivation `D` of `R`: `D(ab) = D(a) b + a D(b)` for all `a, b ∈ R`. -/
theorem leibniz (D : AlgDeriv 𝕜 R) (a b : R) : D (a * b) = D a * b + a * D b :=
  D.leibniz' a b

/-- A derivation is zero on the unit of the algebra: `D(1) = 0`. This follows from the Leibniz rule for the product
`1·1`, which gives `D(1) = D(1) + D(1)`. -/
@[simp]
theorem map_one (D : AlgDeriv 𝕜 R) : D 1 = 0 := by
  have h := D.leibniz 1 1
  rw [mul_one, mul_one, one_mul] at h
  have h' : D 1 + 0 = D 1 + D 1 := by simpa using h
  exact (add_left_cancel h').symm

/-- A derivation is zero on the constants: `D(c) = 0` for all `c ∈ 𝕜`, where `c` stands for the element `c·1` of `R`. -/
@[simp]
theorem map_algebraMap (D : AlgDeriv 𝕜 R) (c : 𝕜) : D (algebraMap 𝕜 R c) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, D.map_one, smul_zero]

/-- A derivation is zero on the natural numbers: `D(n) = 0`, where `n` stands for the element `n·1` of `R`. -/
@[simp]
theorem map_natCast (D : AlgDeriv 𝕜 R) (n : ℕ) : D (n : R) = 0 := by
  rw [← _root_.map_natCast (algebraMap 𝕜 R) n, D.map_algebraMap]

/-- A derivation is zero on the integers: `D(n) = 0`, where `n` stands for the element `n·1` of `R`. -/
@[simp]
theorem map_intCast (D : AlgDeriv 𝕜 R) (n : ℤ) : D (n : R) = 0 := by
  rw [← _root_.map_intCast (algebraMap 𝕜 R) n, D.map_algebraMap]

/-- An element `a` with `D(a) = 0` can be taken out on the left: `D(ab) = a D(b)` for all `b ∈ R`. -/
theorem map_mul_of_left_eq_zero (D : AlgDeriv 𝕜 R) {a : R} (ha : D a = 0) (b : R) :
    D (a * b) = a * D b := by
  rw [D.leibniz, ha, zero_mul, zero_add]

/-- An element `b` with `D(b) = 0` can be taken out on the right: `D(ab) = D(a) b` for all `a ∈ R`. -/
theorem map_mul_of_right_eq_zero (D : AlgDeriv 𝕜 R) (a : R) {b : R} (hb : D b = 0) :
    D (a * b) = D a * b := by
  rw [D.leibniz, hb, mul_zero, add_zero]

/-- The zero derivation on `R`. -/
def zero : AlgDeriv 𝕜 R where
  toLinearMap := 0
  leibniz' _ _ := by simp

@[simp]
theorem zero_apply (a : R) : (AlgDeriv.zero (𝕜 := 𝕜) (R := R)) a = 0 :=
  rfl

end Basic

end AlgDeriv

end VertexAlgebraTools
