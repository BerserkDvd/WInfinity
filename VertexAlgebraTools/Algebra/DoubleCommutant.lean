module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Matrix.Mul

import Mathlib.RepresentationTheory.Maschke

/-!
# The double commutant theorem for finite groups

Let `P` be a representation of a finite group `G` by matrices over a field `K` of characteristic zero. A matrix that
commutes with every matrix that commutes with `G` is a linear combination of the matrices `P g`
(`exists_eq_sum_of_double_commutant`).

The proof uses two theorems of Mathlib. By Maschke's theorem the representation is a semisimple module over the group
algebra `K[G]`. By Jacobson's density theorem every endomorphism that commutes with all endomorphisms of this module
is the action of an element of `K[G]`.

*Source.* This is a case of the double centralizer theorem, see P. Etingof, O. Golberg, S. Hensel, T. Liu,
A. Schwendner, D. Vaintrob and E. Yudovina, *Introduction to representation theory*, arXiv:0901.0827v5, Theorem 4.54.
-/

@[expose] public section

namespace VertexAlgebraTools

/-- **The double commutant theorem for a finite group** `G` of matrices over a field of characteristic zero. If `T`
commutes with every matrix that commutes with `G`, then `T` is a linear combination of elements of `G`. -/
theorem exists_eq_sum_of_double_commutant {K G ι : Type*} [Field K] [CharZero K] [Group G] [Fintype G] [Fintype ι]
    [DecidableEq ι] (P : G →* Matrix ι ι K) (T : Matrix ι ι K)
    (hT : ∀ Y : Matrix ι ι K, (∀ g, Y * P g = P g * Y) → T * Y = Y * T) : ∃ t : G → K, T = ∑ g, t g • P g := by
  have : NeZero (Nat.card G : K) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  let e : Matrix ι ι K ≃ₐ[K] Module.End K (ι → K) := Matrix.toLinAlgEquiv'
  let ρ : Representation K G (ι → K) := (e : Matrix ι ι K →* Module.End K (ι → K)).comp P
  have hfin : Module.Finite (Module.End (MonoidAlgebra K G) ρ.asModule) ρ.asModule :=
    Module.Finite.of_restrictScalars_finite K _ ρ.asModule
  -- `T` commutes with the endomorphisms of the `K[G]`-module `K^ι`
  let f : Module.End (Module.End (MonoidAlgebra K G) ρ.asModule) ρ.asModule :=
    { toFun := fun v => ρ.asModuleEquiv.symm (e T (ρ.asModuleEquiv v))
      map_add' := fun v w => by simp
      map_smul' := fun Y v => by
        let Y' : Module.End K (ι → K) :=
          (ρ.asModuleEquiv.toLinearMap ∘ₗ (Y.restrictScalars K)) ∘ₗ ρ.asModuleEquiv.symm.toLinearMap
        have h1 : ∀ g, e.symm Y' * P g = P g * e.symm Y' := fun g => by
          apply e.injective
          rw [map_mul, map_mul, e.apply_symm_apply]
          refine LinearMap.ext fun w => ?_
          have h := Y.map_smul (MonoidAlgebra.single g (1 : K)) (ρ.asModuleEquiv.symm w)
          simp only [Representation.single_smul, one_smul] at h
          exact h
        have h2 := congrArg e (hT (e.symm Y') h1)
        rw [map_mul, map_mul, e.apply_symm_apply] at h2
        exact congrArg ρ.asModuleEquiv.symm (LinearMap.congr_fun h2 (ρ.asModuleEquiv v)) }
  -- so `T` is the action of an element of `K[G]`
  obtain ⟨a, ha⟩ := Module.Finite.toModuleEnd_moduleEnd_surjective (R := MonoidAlgebra K G) f
  refine ⟨fun g => a.coeff g, e.injective (LinearMap.ext fun v => ?_)⟩
  have h1 := congrArg (fun F => ρ.asModuleEquiv (F (ρ.asModuleEquiv.symm v))) ha
  have h2 : ρ.asAlgebraHom a v = e T v := h1
  rw [← h2, Representation.asAlgebraHom_def, MonoidAlgebra.lift_apply, Finsupp.sum_fintype]
  · simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    rfl
  · exact fun i => zero_smul _ _

end VertexAlgebraTools
