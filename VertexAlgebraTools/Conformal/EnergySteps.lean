module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import VertexAlgebraTools.Algebra.RationalScalars

/-!
# Operators shifting a filtration by a fixed amount

An operator of index n sends the i-th space into the (i-n)-th space.
The index adds under multiplication and under commutation. No splitting
of the filtration is needed.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  (F : ℤ → Submodule R M)

/-- The submodule of operators of a prescribed index. -/
def energyStep (n : ℤ) : Submodule R (Module.End R M) where
  carrier := {x | ∀ i : ℤ, ∀ v ∈ F i, x v ∈ F (i-n)}
  zero_mem' := fun i _ _ => (F (i-_)).zero_mem
  add_mem' hx hy := fun i v hv => (F _).add_mem (hx i v hv) (hy i v hv)
  smul_mem' c _ hx := fun i v hv => (F _).smul_mem c (hx i v hv)

/-- An exhaustive energy filtration, zero in negative degrees. -/
structure EnergyFiltration : Prop where
  mono : Monotone F
  negative : ∀ i : ℤ, i < 0 → F i = ⊥
  exhaustive : ∀ v, ∃ i, v ∈ F i

/-- The identity preserves every stage. -/
theorem one_mem_energyStep : (1 : Module.End R M) ∈ energyStep F 0 :=
  fun i _ hv => by rwa [one_apply_eq_self, sub_zero]

variable {F} {n m : ℤ} {x y : Module.End R M}

/-- Successive operators add their shifts. -/
theorem energyStep_mul (hx : x ∈ energyStep F n) (hy : y ∈ energyStep F m) :
    x*y ∈ energyStep F (n+m) := fun i v hv => by
  rw [show i - (n+m) = i - m - n by omega]
  exact hx _ _ (hy i v hv)

/-- A commutator has the sum of the two shifts. -/
theorem energyStep_lie (hx : x ∈ energyStep F n) (hy : y ∈ energyStep F m) :
    ⁅x, y⁆ ∈ energyStep F (n+m) := by
  rw [Ring.lie_def]
  apply sub_mem (energyStep_mul hx hy)
  rw [add_comm n m]
  exact energyStep_mul hy hx

/-- A nonzero integer factor can be cancelled over a `ℚ`-algebra. -/
theorem energyStep_cancel [Algebra ℚ R] {k : ℤ} (hk : k ≠ 0) (h : (k : R) • x ∈ energyStep F n) :
    x ∈ energyStep F n := by
  refine VertexAlgebraTools.mem_of_natCast_smul_mem (Int.natAbs_ne_zero.mpr hk) ?_
  rcases Int.natAbs_eq k with e | e
  · rwa [← Int.cast_natCast (R := R), ← e]
  · rw [← Int.cast_natCast (R := R), eq_neg_iff_add_eq_zero.mpr (by rw [e]; simp : ((k.natAbs : ℤ)) + k = 0)]
    rw [Int.cast_neg, neg_smul]
    exact neg_mem h

end VertexAlgebraTools
