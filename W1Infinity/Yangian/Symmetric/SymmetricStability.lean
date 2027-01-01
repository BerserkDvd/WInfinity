module

public import W1Infinity.Yangian.Symmetric.SymmetricModes
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# Stability can be checked on the Yangian in invariant coordinates

After restricting scalars it is essential to use submodules over
the smaller ring. Only symmetric coefficients occur in the recovery
of the field modes.
-/

@[expose] public section

namespace W1Infinity.W1Sym

open VertexAlgebraTools VertexModule Yangian.AffineYangian

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M]
  {s p z : R} [VertexModule R (W1Sym R s p z) M]

local notation "W" => W1Sym R s p z
local notation "Y" => Yangian.AffineYangian s p
local notation "J" => current s p z M
local notation "L" => stressMode s p z M
local notation "V" => thirdMode s p z M
local notation "H" => energy s p z M

open W1Inf.FullyFaithful

variable {N : Submodule R M}

private theorem stable_of_low (hJ : ∀ n, J n ∈ preserving N) (hL : ∀ n, L n ∈ preserving N)
    (hV : ∀ n, V n ∈ preserving N) : IsSubmodule R (W) N := by
  let A : Submodule R (W) :=
    ⨅ n : ℤ, (Subalgebra.toSubmodule (preserving N)).comap (act (R := R) (M := M) n)
  have e : ∀ {x : W}, x ∈ A ↔ ∀ n, act (R := R) n x ∈ preserving N := by
    simp [A, Submodule.mem_iInf]
  have ht : A = ⊤ := by
    apply eq_top_of_low
    · apply e.mpr
      intro n
      rw [act_vac]
      split
      · exact (preserving N).one_mem
      · exact (preserving N).zero_mem
    · intro k x hx y hy
      apply e.mpr
      intro n v hv
      rw [VertexModule.iterate_formula]
      exact finiteSum_mem N fun j => N.smul_mem _ (N.sub_mem (e.mp hx _ _ (e.mp hy _ _ hv))
        (N.smul_mem _ (e.mp hy _ _ (e.mp hx _ _ hv))))
    · intro i
      apply e.mpr
      intro n
      fin_cases i
      · exact hJ n
      · simpa only [stressMode, sub_add_cancel] using! hL (n-1)
      · simpa only [thirdMode, sub_add_cancel] using! hV (n-2)
  exact fun n x => e.mp (ht ▸ Submodule.mem_top : x ∈ A) n

private theorem quad_mem (hJ : ∀ n, J n ∈ preserving N) :
    Yangian.bilocal (J) (current_smooth s p z M) ∈ preserving N := fun v hv => by
  rw [Yangian.bilocal, VertexAlgebraTools.locSum_apply]
  exact finiteSum_mem N fun _ => N.smul_mem _ (hJ _ _ (hJ _ _ hv))

variable {ρ : Yangian.AffineYangian s p →ₐ[R] Module.End R M} (h : Corresponds s p z ρ)

include h in
/-- The Yangian action recovers all invariant modes on submodules. -/
theorem Corresponds.stable (hY : ∀ y, ρ y ∈ preserving N) : IsSubmodule R (W) N := by
  have h₁ : J (-1) ∈ preserving N := h.e_zero ▸ hY (e s p 0)
  have h₂ : J 1 ∈ preserving N := by
    have k := (preserving N).neg_mem (hY (f s p 0))
    rwa [h.f_zero, neg_neg] at k
  have h₃ := hY (psi s p 3)
  have hL₁ : L (-1) ∈ preserving N := h.e_one ▸ hY (e s p 1)
  have hL₂ : L 1 ∈ preserving N := by
    have k := (preserving N).neg_mem (hY (f s p 1))
    rwa [h.f_one, neg_neg] at k
  have hL₀ : L 0 ∈ preserving N :=
    mem_of_intCast_smul (n := 2) two_ne_zero (by simpa [h.psi_two] using hY (psi s p 2))
  -- the modes of `J`
  have hJ₁ : ∀ n : ℕ, J (n + 1) ∈ preserving N := fun n => by
    induction n with
    | zero => simpa using h₂
    | succ n ih =>
      have e := lie_mem hL₂ ih
      rw [h.LJ, ← Int.cast_neg] at e
      have := mem_of_intCast_smul (by omega) e
      rwa [show (1 : ℤ) + (n + 1) = ((n + 1 : ℕ) : ℤ) + 1 by push_cast; ring] at this
  have hJ₂ : ∀ n : ℕ, J (-((n : ℤ) + 1)) ∈ preserving N := fun n => by
    induction n with
    | zero => simpa using h₁
    | succ n ih =>
      have e := lie_mem hL₁ ih
      rw [h.LJ, ← Int.cast_neg] at e
      have := mem_of_intCast_smul (by omega) e
      rwa [show (-1 : ℤ) + -((n : ℤ) + 1) = -(((n + 1 : ℕ) : ℤ) + 1) by push_cast; ring] at this
  have hJ : ∀ n, J n ∈ preserving N := fun n => by
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · have := hJ₂ (-n - 1).toNat
      rwa [show -(((-n - 1).toNat : ℤ) + 1) = n by omega] at this
    · rw [← h.psi_one]; exact hY _
    · have := hJ₁ (n - 1).toNat
      rwa [show ((n - 1).toNat : ℤ) + 1 = n by omega] at this
  -- the zero mode of `V`
  have hV₀ : V 0 ∈ preserving N := by
    have ht : H ∈ preserving N := by
      refine mem_of_intCast_smul (n := 6) (by omega) ?_
      have := (preserving N).sub_mem h₃ ((preserving N).smul_mem hL₀ (2 * (p * z)))
      rw [h.psi_three, add_sub_cancel_right] at this
      exact_mod_cast this
    have e : V 0 = (2 : R) • H -
        p • Yangian.bilocal (J) (current_smooth s p z M) +
          (p * z) • L 0 -
            (ratInv R 6 * p) • (J 0 * J 0) := by
      rw [energy, Yangian.hamiltonian, smul_smul, two_mul_ratHalf, one_smul]
      abel
    rw [e]
    exact (preserving N).sub_mem ((preserving N).add_mem ((preserving N).sub_mem ((preserving N).smul_mem ht _)
      ((preserving N).smul_mem (quad_mem hJ) _)) ((preserving N).smul_mem hL₀ _))
      ((preserving N).smul_mem ((preserving N).mul_mem (hJ 0) (hJ 0)) _)
  -- the modes of `T` and `V`
  have hL : ∀ n, L n ∈ preserving N := fun n => by
    rcases eq_or_ne n 0 with rfl | hn
    · exact hL₀
    · have e := lie_mem (hJ n) hV₀
      rw [h.JV] at e
      exact mem_of_intCast_smul (n := 2 * n) (by omega) (by push_cast; exact e)
  have hV : ∀ n, V n ∈ preserving N := fun n => by
    rcases eq_or_ne n 0 with rfl | hn
    · exact hV₀
    · have e := lie_mem (hL n) hV₀
      rw [h.LV] at e
      refine mem_of_intCast_smul (n := 2 * n) (by omega) ?_
      push_cast
      exact (Submodule.sub_mem_iff_left (Subalgebra.toSubmodule (preserving N))
        ((preserving N).smul_mem (hJ n) _)).mp e
  exact stable_of_low hJ hL hV

include h in
/-- A vertex submodule is stable under every Yangian operator. -/
theorem Corresponds.preserves (hN : IsSubmodule R (W) N) (y : Y) : ρ y ∈ preserving N := by
  have e : (⊤ : Subalgebra R (Y)) ≤ (preserving N).comap ρ := by
    rw [← adjoin_eq_top]
    apply Algebra.adjoin_le
    rintro _ (rfl | rfl | rfl)
    · change ρ (e s p 0) ∈ preserving N
      rw [h.e_zero]
      exact hN _ _
    · change ρ (f s p 0) ∈ preserving N
      rw [h.f_zero]
      exact (preserving N).neg_mem (hN _ _)
    · change ρ (psi s p 3) ∈ preserving N
      rw [h.psi_three]
      have hJ : ∀ m, J m ∈ preserving N := fun _ => hN _ _
      have hL : L 0 ∈ preserving N := hN _ _
      have hV : V 0 ∈ preserving N := hN _ _
      exact (preserving N).add_mem ((preserving N).smul_mem ((preserving N).smul_mem ((preserving N).add_mem
        ((preserving N).sub_mem ((preserving N).add_mem hV ((preserving N).smul_mem (quad_mem hJ) _))
          ((preserving N).smul_mem hL _)) ((preserving N).smul_mem ((preserving N).mul_mem (hJ 0) (hJ 0)) _)) _) _)
        ((preserving N).smul_mem hL _)
  exact e Algebra.mem_top

end W1Infinity.W1Sym
