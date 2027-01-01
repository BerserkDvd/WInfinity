module

public import W1Infinity.Yangian.Basic
public import VertexAlgebraTools.Conformal.EnergySteps

/-!
# Filtration degrees of the three fields

The recovery only uses the translation rule, the commutators with
the third zero mode and vectorwise finiteness of the quadratic sum.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.FieldSteps

open VertexAlgebraTools

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M]
  {s p z : R} {J L V : ℤ → Module.End R M} {F : ℤ → Submodule R M}

omit [Algebra ℚ R] in
/-- The two current modes in each summand have opposite degrees. -/
theorem bilocal_step (hsm : Smooth J) (hJ : ∀ n, J n ∈ energyStep F n) :
    bilocal (J) hsm ∈ energyStep F 0 := by
  intro i v hv
  rw [bilocal, locSum_apply, sub_zero]
  apply finiteSum_mem
  intro m
  have hm := energyStep_mul (hJ (-((m : ℤ)+1))) (hJ (m+1))
  rw [neg_add_cancel] at hm
  rw [LinearMap.smul_apply]
  exact (F i).smul_mem _ (by simpa only [sub_zero] using hm i v hv)

/-- First recover the currents at all integers from those at zero and at the two adjacent indices. -/
theorem current_steps (LJ : ∀ m n : ℤ, ⁅L m, J n⁆ = (-(n : R)) • J (m+n))
    (h₁ : J (-1) ∈ energyStep F (-1))
    (h₂ : J 1 ∈ energyStep F 1) (h₀ : J 0 ∈ energyStep F 0)
    (hL₁ : L (-1) ∈ energyStep F (-1)) (hL₂ : L 1 ∈ energyStep F 1) :
    ∀ n, J n ∈ energyStep F n := by
  have pos (n : ℕ) : J (n+1) ∈ energyStep F (n+1) := by
    induction n with
    | zero => simpa using h₂
    | succ n ih =>
      have e := energyStep_lie hL₂ ih
      rw [LJ, ← Int.cast_neg, show (1 : ℤ) + (n+1) = ((n+1 : ℕ) : ℤ)+1 by omega] at e
      exact energyStep_cancel (by omega) e
  have neg (n : ℕ) : J (-((n : ℤ)+1)) ∈ energyStep F (-((n : ℤ)+1)) := by
    induction n with
    | zero => simpa using h₁
    | succ n ih =>
      have e := energyStep_lie hL₁ ih
      rw [LJ, ← Int.cast_neg, show (-1 : ℤ) + -(n+1) = -(((n+1 : ℕ) : ℤ)+1) by omega] at e
      exact energyStep_cancel (by omega) e
  intro n
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · have := neg (-n-1).toNat
    rwa [show -(((-n-1).toNat : ℤ)+1) = n by omega] at this
  · exact h₀
  · have := pos (n-1).toNat
    rwa [show ((n-1).toNat : ℤ)+1 = n by omega] at this

/-- Solving for the zero mode preserves degree zero. -/
theorem modeV_zero_step (hsm : Smooth J) (hJ : ∀ n, J n ∈ energyStep F n)
    (hL₀ : L 0 ∈ energyStep F 0) (ht : hamiltonian p z J L V hsm ∈ energyStep F 0) :
    V 0 ∈ energyStep F 0 := by
  have e : V 0 = (2 : R) • hamiltonian p z J L V hsm -
      p • bilocal (J) hsm +
        (p * z) • L 0 -
          (ratInv R 6 * p) • (J 0 * J 0) := by
    rw [hamiltonian, smul_smul, two_mul_ratHalf, one_smul]
    abel
  rw [e]
  let U := energyStep F 0
  have hJ₀ := hJ 0
  have hm : J 0 * J 0 ∈ energyStep F 0 := by
    simpa only [add_zero] using energyStep_mul hJ₀ hJ₀
  exact sub_mem (add_mem (sub_mem (U.smul_mem _ ht) (U.smul_mem _ (bilocal_step hsm hJ)))
    (U.smul_mem _ hL₀)) (U.smul_mem _ hm)

/-- The remaining modes follow by dividing the commutators by their nonzero indices. -/
theorem steps_of_current
    (JV : ∀ m : ℤ, ⁅J m, V 0⁆ = (2*(m : R)) • L m)
    (LV : ∀ m : ℤ, ⁅L m, V 0⁆ = (2*(m : R)) • V m -
      (ratInv R 6 * ((m : R)^3-m) * (s+p^2*z^2)) • J m)
    (hJ : ∀ n, J n ∈ energyStep F n)
    (hL₀ : L 0 ∈ energyStep F 0) (hV₀ : V 0 ∈ energyStep F 0) :
    (∀ n, L n ∈ energyStep F n) ∧ ∀ n, V n ∈ energyStep F n := by
  have hL (n) : L n ∈ energyStep F n := by
    rcases eq_or_ne n 0 with rfl | hn
    · exact hL₀
    have e := energyStep_lie (hJ n) hV₀
    rw [JV, add_zero] at e
    exact energyStep_cancel (k := 2*n) (by omega) (by push_cast; exact e)
  refine ⟨hL, fun n => ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · exact hV₀
  have e := energyStep_lie (hL n) hV₀
  rw [LV, add_zero] at e
  refine energyStep_cancel (k := 2*n) (by omega) ?_
  push_cast
  exact (Submodule.sub_mem_iff_left (energyStep F n) ((energyStep F n).smul_mem _ (hJ n))).mp e

end W1Infinity.Yangian.FieldSteps
