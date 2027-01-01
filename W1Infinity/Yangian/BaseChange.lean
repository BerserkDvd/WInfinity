module

public import W1Infinity.Yangian.Level.Specialization
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Scalar extension of the affine Yangian

The algebra with the specialized parameters is the tensor product with the new ring
of coefficients. In particular every basis specializes to a basis, without a flatness
hypothesis. The inverse to specialization on the tensor product sends each new mode
to one tensored with the old mode.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian

open VertexAlgebraTools TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
  {σ₂ σ₃ : R} {τ₂ τ₃ : S} (h₂ : algebraMap R S σ₂ = τ₂) (h₃ : algebraMap R S σ₃ = τ₃)

include h₂ h₃ in
/-- The defining relations of a family of operators pass to the larger ring of scalars. -/
theorem Relations.extend {A : Type*} [Ring A] [Algebra R A] [Algebra S A] [IsScalarTower R S A]
    {E F Ψ : ℕ → A} (h : Relations σ₂ σ₃ E F Ψ) : Relations τ₂ τ₃ E F Ψ := by
  have hs (r : R) (x : A) : r • x = algebraMap R S r • x := (IsScalarTower.algebraMap_smul S r x).symm
  exact {
    ef := h.ef
    psipsi := h.psipsi
    ee := fun i j => by simpa only [cubic, hs, map_ofNat, h₂, h₃] using h.ee i j
    ff := fun i j => by simpa only [cubic, hs, map_ofNat, h₂, h₃] using h.ff i j
    psie := fun i j => by simpa only [cubic, hs, map_ofNat, h₂, h₃] using h.psie i j
    psif := fun i j => by simpa only [cubic, hs, map_ofNat, h₂, h₃] using h.psif i j
    psi0_e := h.psi0_e
    psi0_f := h.psi0_f
    psi1_e := h.psi1_e
    psi1_f := h.psi1_f
    psi2_e := fun i => by simpa only [hs, map_ofNat] using h.psi2_e i
    psi2_f := fun i => by simpa only [hs, map_ofNat] using h.psi2_f i
    serre_e := h.serre_e
    serre_f := h.serre_f }

namespace AffineYangian

local notation "Y" => AffineYangian σ₂ σ₃
local notation "Z" => AffineYangian τ₂ τ₃

/-- The specialized Yangian is the extension of scalars of the original algebra. -/
def baseChange : (S ⊗[R] Y) ≃ₐ[S] Z := by
  letI : Algebra R (Z) := Algebra.compHom (Z) (algebraMap R S)
  letI : IsScalarTower R S (Z) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let f : Y →ₐ[R] Z := { specialize (algebraMap R S) h₂ h₃ with
    commutes' := specialize_scalar (algebraMap R S) h₂ h₃ }
  let i : Y →ₐ[R] (S ⊗[R] Y) := Algebra.TensorProduct.includeRight
  let g := lift (Relations.extend h₂ h₃ ((relations σ₂ σ₃).map i))
  let F := AlgHom.liftEquiv R S _ _ f
  have he (x : Y) : F (i x) = specialize (algebraMap R S) h₂ h₃ x := by
    change F (1 ⊗ₜ[R] x) = f x
    simp [F]
  refine AlgEquiv.ofAlgHom F g ?_ ?_
  · apply hom_ext <;> intro j <;> simp [g, he]
  · apply Algebra.TensorProduct.ext_ring
    apply hom_ext <;> intro j <;> simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
      AlgHom.id_apply, ← show i = Algebra.TensorProduct.includeRight from rfl, he,
      specialize_e, specialize_f, specialize_psi, g,
      lift_e, lift_f, lift_psi]

/-- Pure tensors are evaluated by scalar multiplication after specialization. -/
@[simp] theorem baseChange_tmul (s : S) (x : Y) :
    baseChange h₂ h₃ (s ⊗ₜ[R] x) = s • specialize (algebraMap R S) h₂ h₃ x := rfl

/-- Every basis specializes to a basis over any new coefficient ring. -/
theorem basis_specialize {ι : Type*} (v : Module.Basis ι R (Y)) :
    ∃ b : Module.Basis ι S (Z), ∀ i, b i = specialize (algebraMap R S) h₂ h₃ (v i) := by
  refine ⟨(v.baseChange S).map (baseChange h₂ h₃).toLinearEquiv, fun i => ?_⟩
  simp

end AffineYangian

end W1Infinity.Yangian
