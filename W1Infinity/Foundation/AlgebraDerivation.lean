module

public import Mathlib.Algebra.Algebra.Basic

/-!
# Linear derivations of associative algebras
-/

@[expose] public section

noncomputable section


namespace W1Infinity.Algebra

/-- A linear derivation of an associative algebra. -/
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

@[ext]
theorem ext {D₁ D₂ : AlgDeriv 𝕜 R} (h : ∀ a, D₁ a = D₂ a) : D₁ = D₂ :=
  DFunLike.ext D₁ D₂ h

@[simp]
theorem coe_toLinearMap (D : AlgDeriv 𝕜 R) : (D.toLinearMap : R → R) = D :=
  rfl

theorem leibniz (D : AlgDeriv 𝕜 R) (a b : R) : D (a * b) = D a * b + a * D b :=
  D.leibniz' a b

@[simp]
theorem map_one (D : AlgDeriv 𝕜 R) : D 1 = 0 := by
  have h := D.leibniz 1 1
  rw [mul_one, mul_one, one_mul] at h
  have h' : D 1 + 0 = D 1 + D 1 := by simpa using h
  exact (add_left_cancel h').symm

@[simp]
theorem map_algebraMap (D : AlgDeriv 𝕜 R) (c : 𝕜) : D (algebraMap 𝕜 R c) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, D.map_one, smul_zero]

@[simp]
theorem map_natCast (D : AlgDeriv 𝕜 R) (n : ℕ) : D (n : R) = 0 := by
  rw [← _root_.map_natCast (algebraMap 𝕜 R) n, D.map_algebraMap]

@[simp]
theorem map_intCast (D : AlgDeriv 𝕜 R) (n : ℤ) : D (n : R) = 0 := by
  rw [← _root_.map_intCast (algebraMap 𝕜 R) n, D.map_algebraMap]

theorem map_mul_of_left_eq_zero (D : AlgDeriv 𝕜 R) {a : R} (ha : D a = 0) (b : R) :
    D (a * b) = a * D b := by
  rw [D.leibniz, ha, zero_mul, zero_add]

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

end W1Infinity.Algebra
