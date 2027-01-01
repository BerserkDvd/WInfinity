module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Pi

/-!
# Nullities in dual coordinates

A transpose need only be identified by its zero equations. In
particular a global sign in the adjoint does not affect the result.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open Module LinearMap

variable {K A B C : Type*} [Field K] [AddCommGroup A] [Module K A]
  [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C]

/-- A linear change of coordinates identifying two kernels preserves their dimension. -/
theorem kernel_dimension {D : Type*} [AddCommGroup D] [Module K D]
    (f : A →ₗ[K] B) (g : C →ₗ[K] D) (e : A ≃ₗ[K] C)
    (h : ∀ x, f x = 0 ↔ g (e x) = 0) :
    finrank K (ker f) = finrank K (ker g) := by
  have he : ker f = (ker g).comap e.toLinearMap := by
    ext v
    exact h v
  rw [he]
  exact (e.ofSubmodule' (ker g)).finrank_eq

variable [FiniteDimensional K A] [FiniteDimensional K B]

/-- Nullity of a transpose, allowing different numbers of rows and columns. -/
theorem paired_nullity {D : Type*} [AddCommGroup D] [Module K D]
    (f : A →ₗ[K] B) (g : C →ₗ[K] D) (e : C ≃ₗ[K] Dual K B)
    (h : ∀ x, g x = 0 ↔ ∀ y, e x (f y) = 0) :
    finrank K (ker f) + finrank K B = finrank K (ker g) + finrank K A := by
  have he : finrank K (ker g) = finrank K (ker f.dualMap) := by
    apply kernel_dimension g f.dualMap e
    intro x
    rw [h]
    exact ⟨fun hx => LinearMap.ext hx, fun hx y => LinearMap.congr_fun hx y⟩
  have hf := f.finrank_range_add_finrank_ker
  have hg := f.dualMap.finrank_range_add_finrank_ker
  rw [finrank_range_dualMap_eq_finrank_range, Subspace.dual_finrank_eq] at hg
  rw [he]
  omega

variable (K A) (ι : Type*) [Fintype ι]

/-- The sum pairing on a finite family of vectors. -/
def sumPair : (ι → Dual K A) →ₗ[K] Dual K (ι → A) where
  toFun x := {
    toFun := fun y => ∑ i, x i (y i)
    map_add' := by intros; simp [Finset.sum_add_distrib]
    map_smul' := by intros; simp [Finset.mul_sum] }
  map_add' := by intros; ext; simp [Finset.sum_add_distrib]
  map_smul' := by intros; ext; simp [Finset.mul_sum]

/-- Dual coordinates for a finite family, with the sum pairing. -/
def sumDual : (ι → Dual K A) ≃ₗ[K] Dual K (ι → A) := by
  classical
  apply LinearEquiv.ofInjectiveOfFinrankEq (sumPair K A ι)
  · intro x y he
    funext i
    apply LinearMap.ext
    intro v
    have h := LinearMap.congr_fun he (Pi.single i v)
    change ∑ j, x j ((Pi.single i v : ι → A) j) = ∑ j, y j ((Pi.single i v : ι → A) j) at h
    rw [Finset.sum_eq_single i, Finset.sum_eq_single i] at h
    · simpa using h
    · intro j _ hj; rw [Pi.single_eq_of_ne hj, map_zero]
    · simp
    · intro j _ hj; rw [Pi.single_eq_of_ne hj, map_zero]
    · simp
  · simp [finrank_pi_fintype, Subspace.dual_finrank_eq]

/-- Evaluation in sum coordinates. -/
theorem sumDual_apply (x : ι → Dual K A) (y : ι → A) : sumDual K A ι x y = ∑ i, x i (y i) := rfl

end VertexAlgebraTools
