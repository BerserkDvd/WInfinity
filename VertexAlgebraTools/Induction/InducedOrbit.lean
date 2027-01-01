module

public import VertexAlgebraTools.Induction.Induction

/-!
# Induction from a cyclic subspace

For an action of Y on M and a subalgebra B, the vectors bv form a B-module.
The balanced map taking y tensor x to yx intertwines the Y-actions. Its image
contains the orbit of v, so it is onto whenever v is cyclic for Y.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.Induction

open TensorProduct

variable {R Y M : Type*} [CommRing R] [Ring Y] [Algebra R Y] [AddCommGroup M] [Module R M]
  (B : Subalgebra R Y) (π : Y →ₐ[R] Module.End R M) (v : M)

/-- The subspace Bv. -/
def orbit : Submodule R M :=
  LinearMap.range (LinearMap.applyₗ v ∘ₗ (π.comp B.val).toLinearMap)

/-- Each vector in the orbit is a single translate of the generator. -/
theorem mem_orbit {x : M} : x ∈ orbit B π v ↔ ∃ b : B, π b v = x := Iff.rfl

/-- The original vector regarded as a vector of the cyclic subspace. -/
def generator : orbit B π v :=
  ⟨v, (mem_orbit B π v).mpr ⟨1, by rw [Subalgebra.coe_one, map_one, one_apply_eq_self]⟩⟩

/-- The action of B on the cyclic subspace. -/
def orbitAction : B →ₐ[R] Module.End R (orbit B π v) where
  toFun b := (π b).restrict (p := orbit B π v) fun _ hx => by
    obtain ⟨c, rfl⟩ := (mem_orbit B π v).mp hx
    exact (mem_orbit B π v).mpr ⟨b*c, by rw [Subalgebra.coe_mul, map_mul, mul_apply_eq_comp]⟩
  map_one' := LinearMap.ext fun x => Subtype.ext (show π (↑(1 : B)) x = x.val by
    rw [Subalgebra.coe_one, map_one, one_apply_eq_self])
  map_mul' b c := LinearMap.ext fun x => Subtype.ext (show π (↑(b*c)) x = π b (π c x) by
    rw [Subalgebra.coe_mul, map_mul, mul_apply_eq_comp])
  map_zero' := LinearMap.ext fun x => Subtype.ext (show π (↑(0 : B)) x = 0 by
    rw [Subalgebra.coe_zero, map_zero, LinearMap.zero_apply])
  map_add' b c := LinearMap.ext fun x => Subtype.ext (show π (↑(b+c)) x = π b x + π c x by
    rw [Subalgebra.coe_add, map_add, LinearMap.add_apply])
  commutes' r := LinearMap.ext fun x => Subtype.ext (show π (↑(algebraMap R B r)) x = r • x.val by
    rw [Subalgebra.coe_algebraMap, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      LinearMap.smul_apply, one_apply_eq_self])

/-- The bilinear map given by the original action. -/
def pairing : Y →ₗ[R] orbit B π v →ₗ[R] M where
  toFun y := π y ∘ₗ (orbit B π v).subtype
  map_add' y z := by rw [map_add, LinearMap.add_comp]
  map_smul' r y := by rw [map_smul, LinearMap.smul_comp, RingHom.id_apply]

/-- Evaluation from the induced module. -/
def evaluate : Induced (orbitAction B π v) →ₗ[R] M :=
  (relations (orbitAction B π v)).liftQ (TensorProduct.lift (pairing B π v)) (by
    apply Submodule.span_le.mpr
    rintro _ ⟨y, b, m, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, TensorProduct.lift.tmul, TensorProduct.lift.tmul]
    change π (y*b) m - π y (π b m) = 0
    rw [map_mul, mul_apply_eq_comp, sub_self])

/-- Evaluation on a pure tensor is given by the original action. -/
@[simp] theorem evaluate_pure (y : Y) (x : orbit B π v) :
    evaluate B π v (pure (orbitAction B π v) y x) = π y x := rfl

/-- Evaluation commutes with left multiplication. -/
theorem evaluate_action (y : Y) (x : Induced (orbitAction B π v)) :
    evaluate B π v (action _ y x) = π y (evaluate B π v x) := by
  have h : (evaluate B π v).comp (action (orbitAction B π v) y) = (π y).comp (evaluate B π v) := by
    apply Induction.ext
    intro z m
    rw [LinearMap.comp_apply, LinearMap.comp_apply, action_pure, evaluate_pure, evaluate_pure,
      map_mul, mul_apply_eq_comp]
  exact LinearMap.congr_fun h x

/-- Evaluation is onto for a cyclic vector. -/
theorem evaluate_surjective (h : ∀ x : M, ∃ y : Y, π y v = x) : Function.Surjective (evaluate B π v) := by
  intro x
  obtain ⟨y, rfl⟩ := h x
  exact ⟨pure (orbitAction B π v) y (generator B π v), rfl⟩

end VertexAlgebraTools.Induction
