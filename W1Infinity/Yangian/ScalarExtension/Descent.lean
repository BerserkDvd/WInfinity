module

public import W1Infinity.Yangian.ScalarExtension.Specialization
public import W1Infinity.ParameterRoots
import W1Infinity.Yangian.BaseChange
import W1Infinity.Yangian.ScalarExtension.M2BaseChange
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-!
# Transport and descent of injectivity of the M2 homomorphism

A linear left inverse suffices to obtain injectivity after any extension of scalars.
Conversely it suffices to check injectivity after adjoining roots of the parameter cubic.
The latter extension is free and faithfully flat over any nonzero coefficient ring.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.Shifted

open VertexAlgebraTools TensorProduct

universe u

variable {R : Type u} {S : Type*} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
  {σ₂ σ₃ : R} {τ₂ τ₃ : S}

local notation "Y" => AffineYangian σ₂ σ₃
local notation "M₂" => M2 σ₂ σ₃
local notation "f" => m2ToYangian σ₂ σ₃

/-- A linear retraction over the original ring suffices for injectivity at any specialization. -/
theorem injective_of_retraction (p : Y →ₗ[R] M₂) (hp : ∀ x, p (f x) = x)
    (g : R →+* S) (h₂ : g σ₂ = τ₂) (h₃ : g σ₃ = τ₃) :
    Function.Injective (m2ToYangian τ₂ τ₃) := by
  let := g.toAlgebra
  let : Algebra R (AffineYangian τ₂ τ₃) := Algebra.compHom _ g
  have : IsScalarTower R S (AffineYangian τ₂ τ₃) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let u := AffineYangian.baseChange (R := R) (S := S) h₂ h₃
  let v := M2.baseChange (R := R) (S := S) h₂ h₃
  let F := (f).toLinearMap.baseChange S
  have h : (p.baseChange S).comp F = LinearMap.id := by
    have e : p.comp (f).toLinearMap = LinearMap.id := LinearMap.ext hp
    unfold F
    rw [← LinearMap.baseChange_comp, e, LinearMap.baseChange_id]
  have eq : u.toLinearMap.comp F = (m2ToYangian τ₂ τ₃).toLinearMap.comp v.toLinearMap := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro s x
    simp [F, u, v, specialize_m2ToYangian]
  intro x y hxy
  obtain ⟨x, rfl⟩ := v.surjective x
  obtain ⟨y, rfl⟩ := v.surjective y
  have he : F x = F y := by
    apply u.injective
    change (u.toLinearMap.comp F) x = (u.toLinearMap.comp F) y
    rw [eq]
    exact hxy
  apply congrArg v
  have e : (p.baseChange S).comp F x = (p.baseChange S).comp F y := congrArg (p.baseChange S) he
  rwa [h, LinearMap.id_apply, LinearMap.id_apply] at e

/-- It suffices to prove injectivity for every pair of roots over `ℚ`-algebras. -/
theorem injective_of_all_roots
    (roots : ∀ (T : Type u) [CommRing T] [Algebra ℚ T] (a b : T),
      Function.Injective (m2ToYangian (sigma₂ a b) (sigma₃ a b))) (σ₂ σ₃ : R) :
    Function.Injective (m2ToYangian σ₂ σ₃) := by
  cases subsingleton_or_nontrivial R with
  | inl hs =>
    have := Module.subsingleton R (M2 σ₂ σ₃)
    exact fun _ _ _ => Subsingleton.elim _ _
  | inr hn =>
    obtain ⟨T, _, _, _, _, a, b, h₂, h₃⟩ := exists_free_parameter_roots σ₂ σ₃
    let : Algebra ℚ T := Algebra.compHom T (algebraMap ℚ R)
    intro x y hxy
    have e : M2.specialize (algebraMap R T) h₂ h₃ x = M2.specialize (algebraMap R T) h₂ h₃ y := by
      apply roots T a b
      rw [← specialize_m2ToYangian, ← specialize_m2ToYangian, hxy]
    apply Module.FaithfullyFlat.tensorProduct_mk_injective (A := R) (B := T) (M2 σ₂ σ₃)
    apply (M2.baseChange h₂ h₃).injective
    simpa only [TensorProduct.mk_apply, M2.baseChange_tmul, one_smul] using e

end W1Infinity.Yangian.Shifted
