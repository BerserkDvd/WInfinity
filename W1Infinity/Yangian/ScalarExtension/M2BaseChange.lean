module

public import W1Infinity.Yangian.ScalarExtension.M2Specialization
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Scalar extension of the algebra of M2 branes

The algebra with the specialized parameters is the tensor product with the new ring
of coefficients. In particular every basis specializes to a basis, without a flatness
hypothesis. The inverse to specialization on the tensor product sends each new mode
to one tensored with the old mode.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.Shifted

open VertexAlgebraTools TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S] [Algebra R S]
  {σ₂ σ₃ : R} {τ₂ τ₃ : S} (h₂ : algebraMap R S σ₂ = τ₂) (h₃ : algebraMap R S σ₃ = τ₃)

namespace M2

local notation "Y" => M2 σ₂ σ₃
local notation "Z" => M2 τ₂ τ₃

/-- The specialized M2 algebra is the extension of scalars of the original algebra. -/
def baseChange : (S ⊗[R] Y) ≃ₐ[S] Z := by
  letI : Algebra R (Z) := Algebra.compHom (Z) (algebraMap R S)
  letI : IsScalarTower R S (Z) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let f : Y →ₐ[R] Z := { specialize (algebraMap R S) h₂ h₃ with
    commutes' := specialize_scalar (algebraMap R S) h₂ h₃ }
  let i : Y →ₐ[R] (S ⊗[R] Y) := Algebra.TensorProduct.includeRight
  have hs (r : R) (x : S ⊗[R] Y) : r • x = algebraMap R S r • x := (IsScalarTower.algebraMap_smul S r x).symm
  have h : M2Relations τ₂ τ₃ (fun n m => i (t σ₂ σ₃ n m)) := by
    constructor
    · intro p q hp n m
      simpa only [Ring.lie_def, map_sub, map_mul, map_smul, hs, map_natCast] using
        congrArg i ((relations σ₂ σ₃).low p q hp n m)
    · intro d
      simpa only [Ring.lie_def, map_sub, map_mul, map_add, map_smul, map_sum, hs, map_ofNat,
        map_natCast, map_one, map_neg, map_ratAlgebraMap, h₂, h₃] using congrArg i ((relations σ₂ σ₃).cubic d)
  let g := lift h
  let F := AlgHom.liftEquiv R S _ _ f
  have he (x : Y) : F (i x) = specialize (algebraMap R S) h₂ h₃ x := by
    change F (1 ⊗ₜ[R] x) = f x
    simp [F]
  refine AlgEquiv.ofAlgHom F g ?_ ?_
  · apply hom_ext
    intro n m
    simp [g, he]
  · apply Algebra.TensorProduct.ext_ring
    apply hom_ext
    intro n m
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
      AlgHom.id_apply, ← show i = Algebra.TensorProduct.includeRight from rfl, he, specialize_t, g, lift_t]

/-- Pure tensors are evaluated by scalar multiplication after specialization. -/
@[simp] theorem baseChange_tmul (s : S) (x : Y) :
    baseChange h₂ h₃ (s ⊗ₜ[R] x) = s • specialize (algebraMap R S) h₂ h₃ x := rfl

/-- Every basis specializes to a basis over any new coefficient ring. -/
theorem basis_specialize {ι : Type*} (v : Module.Basis ι R (Y)) :
    ∃ b : Module.Basis ι S (Z), ∀ i, b i = specialize (algebraMap R S) h₂ h₃ (v i) := by
  refine ⟨(v.baseChange S).map (baseChange h₂ h₃).toLinearEquiv, fun i => ?_⟩
  simp

end M2

end W1Infinity.Yangian.Shifted
