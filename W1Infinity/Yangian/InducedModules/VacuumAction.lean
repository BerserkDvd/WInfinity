module

public import W1Infinity.Yangian.InducedModules.VacuumSpecialization
public import W1Infinity.Yangian.Cuts.SymmetricBasis

/-!
# The induced action and its specialization

Left multiplication on the vacuum quotient gives a representation of the
whole Yangian. The comparison with the symmetric form, when given on the
negative words, intertwines the split action and respects scalar extension.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools W1Infinity.Fock GeneratingFunctions W1Infinity.Yangian Yangian.Shifted TensorProduct

variable {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]

namespace Yangian.Shifted

variable (s p z : R)

local notation "Y" => AffineYangian s p
local notation "V" => vacuumRelations s p z
local notation "Q" => InducedVacuum s p z

/-- Left multiplication by one element on the quotient. -/
def vacuumLeft (x : Y) : Module.End R (Q) :=
  (V).mapQ (V) (LinearMap.mulLeft R x) fun _ hy => mul_vacuumRelations s p z x hy

private theorem vacuumLeft_mk (x y : Y) :
    vacuumLeft s p z x ((V).mkQ y) = (V).mkQ (x*y) := rfl

/-- Left multiplication on the induced vacuum. -/
def vacuumAction : (Y) →ₐ[R] Module.End R (Q) where
  toFun := vacuumLeft s p z
  map_zero' := by
    refine LinearMap.ext fun v => ?_
    obtain ⟨y, rfl⟩ := (V).mkQ_surjective v
    rw [vacuumLeft_mk, zero_mul, map_zero, LinearMap.zero_apply]
  map_one' := by
    refine LinearMap.ext fun v => ?_
    obtain ⟨y, rfl⟩ := (V).mkQ_surjective v
    rw [vacuumLeft_mk, one_mul, one_apply_eq_self]
  map_add' x u := by
    refine LinearMap.ext fun v => ?_
    obtain ⟨y, rfl⟩ := (V).mkQ_surjective v
    rw [vacuumLeft_mk, add_mul, map_add, LinearMap.add_apply, vacuumLeft_mk, vacuumLeft_mk]
  map_mul' x u := by
    refine LinearMap.ext fun v => ?_
    obtain ⟨y, rfl⟩ := (V).mkQ_surjective v
    rw [vacuumLeft_mk, mul_apply_eq_comp, vacuumLeft_mk, vacuumLeft_mk, mul_assoc]
  commutes' r := by
    refine LinearMap.ext fun v => ?_
    obtain ⟨y, rfl⟩ := (V).mkQ_surjective v
    rw [vacuumLeft_mk, ← Algebra.smul_def, map_smul, Algebra.algebraMap_eq_smul_one,
      LinearMap.smul_apply, one_apply_eq_self]

/-- The induced action on a class is represented by multiplication. -/
theorem vacuumAction_mk (x y : Y) : vacuumAction s p z x ((V).mkQ y) = (V).mkQ (x*y) := rfl

/-- The quotient maps intertwine the induced actions. -/
theorem specializeVacuum_action {s' p' : S} (g : R →+* S) (h : g s = s') (k : g p = p')
    (x : Y) (v : Q) :
    specializeVacuum g h k z (vacuumAction s p z x v) =
      vacuumAction s' p' (g z) (AffineYangian.specialize g h k x) (specializeVacuum g h k z v) := by
  obtain ⟨y, rfl⟩ := (V).mkQ_surjective v
  exact congrArg (vacuumRelations s' p' (g z)).mkQ (map_mul (AffineYangian.specialize g h k) x y)

end Yangian.Shifted

namespace W1Sym

variable [Algebra R S] (s p z : R)

local notation "g" => algebraMap R S

/-- Scalar extension on states of the symmetric vacuum. -/
def extendState : W1Sym R s p z →ₛₗ[g] W1Sym S (g s) (g p) (g z) where
  toFun v := extend s p z (1 ⊗ₜ[R] v)
  map_add' u v := by rw [tmul_add, map_add]
  map_smul' r v := by
    rw [tmul_smul, smul_tmul', Algebra.smul_def, mul_one, tmul_eq_smul_one_tmul, map_smul]

/-- Extension of scalars preserves evaluation of a vacuum state. -/
theorem extendState_value (m : WMonomial) :
    extendState (S := S) s p z (vacuumValue s p z m) = vacuumValue (g s) (g p) (g z) m :=
  extend_spec _ _ _ _

end W1Sym

end W1Infinity
