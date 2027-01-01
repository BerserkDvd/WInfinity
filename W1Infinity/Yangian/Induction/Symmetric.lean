module

public import W1Infinity.Yangian.Induction.Vacuum
public import W1Infinity.Yangian.InducedModules.VacuumAction
import W1Infinity.ParameterRoots
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-!
# The induced vacuum over arbitrary symmetric parameters

The symmetric vacuum is induced even when the parameter cubic has no roots
in the ground ring. The identification commutes with scalar extension and
recovers vacuum evaluation whenever a pair of roots is given.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.YangianCharts

open VertexAlgebraTools GeneratingFunctions W1Infinity.Yangian W1Infinity.Yangian.Shifted W1Infinity.Fock

variable {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
  (s p z : R)

local notation "W" => W1Sym R s p z
local notation "Q" => InducedVacuum s p z
local notation "Y" => AffineYangian s p

/-- Negative words are bases on both sides of the vacuum comparison. -/
theorem symmetric_bases :
    (∃ u : Module.Basis WMonomial R (Q), ∀ m, u m = vacuumWord s p z m) ∧
    (∃ v : Module.Basis WMonomial R (W), ∀ m, v m = W1Sym.vacuumValue s p z m) := by
  obtain ⟨w, hw⟩ := right_basis s p
  have hspan := vacuumWord_span s p z w hw
  suffices LinearIndependent R (vacuumWord s p z) ∧
      (∃ v : Module.Basis WMonomial R (W), ∀ m, v m = W1Sym.vacuumValue s p z m) from
    ⟨⟨Module.Basis.mk this.1 hspan.ge, fun i => Module.Basis.mk_apply _ _ i⟩, this.2⟩
  cases subsingleton_or_nontrivial R with
  | inl hs =>
    have := Module.subsingleton R (W)
    exact ⟨linearIndependent_of_subsingleton, W1Sym.basis, fun _ => Subsingleton.elim _ _⟩
  | inr hn =>
    obtain ⟨T, _, _, _, _, a, b, h, k⟩ := exists_free_parameter_roots s p
    let : Algebra ℚ T := Algebra.compHom T (algebraMap ℚ R)
    obtain ⟨v, hv⟩ := right_basis (sigma₂ a b) (sigma₃ a b)
    refine ⟨?_, W1Sym.basis_of_split z h k v hv⟩
    exact independent_vacuumWord_of_injective (algebraMap R T) h k z
      (FaithfulSMul.algebraMap_injective R T) (W1Inf.vacuumBases_of_right_basis a b _ v hv).2

/-- Vacuum induction without a choice of roots. -/
def symmetricVacuumEquiv : (Q) ≃ₗ[R] (W) :=
  (symmetric_bases s p z).1.choose.equiv (symmetric_bases s p z).2.choose (Equiv.refl _)

/-- On the basis this is evaluation in symmetric coordinates. -/
theorem symmetricVacuumEquiv_word (m : WMonomial) :
    symmetricVacuumEquiv s p z (vacuumWord s p z m) = W1Sym.vacuumValue s p z m := by
  rw [symmetricVacuumEquiv, ← (symmetric_bases s p z).1.choose_spec, Module.Basis.equiv_apply,
    (symmetric_bases s p z).2.choose_spec]
  rfl

/-- The isomorphism agrees with vacuum evaluation for every splitting. -/
theorem symmetricVacuumEquiv_split (a b : R) (v : InducedVacuum (sigma₂ a b) (sigma₃ a b) z) :
    W1Sym.toW1Linear a b z (symmetricVacuumEquiv (sigma₂ a b) (sigma₃ a b) z v) =
      inducedVacuumEquiv a b z v := by
  obtain ⟨u, hu⟩ := (symmetric_bases (sigma₂ a b) (sigma₃ a b) z).1
  suffices (symmetricVacuumEquiv (sigma₂ a b) (sigma₃ a b) z).trans (W1Sym.toW1Linear a b z) =
      inducedVacuumEquiv a b z from DFunLike.congr_fun this v
  apply LinearEquiv.toLinearMap_injective
  apply u.ext
  intro i
  simp only [LinearEquiv.coe_coe, LinearEquiv.trans_apply, hu, symmetricVacuumEquiv_word,
    W1Sym.vacuumValue_split]
  rfl

/-- The symmetric Yangian action at arbitrary parameters and level. -/
def symmetricAction : (Y) →ₐ[R] Module.End R (W) :=
  ((symmetricVacuumEquiv s p z).conjAlgEquiv R).toAlgHom.comp (vacuumAction s p z)

/-- The vacuum comparison intertwines the action of the full Yangian. -/
theorem symmetricAction_equiv (x : Y) (v : Q) :
    symmetricAction s p z x (symmetricVacuumEquiv s p z v) =
      symmetricVacuumEquiv s p z (vacuumAction s p z x v) := by
  change symmetricVacuumEquiv s p z (vacuumAction s p z x
    ((symmetricVacuumEquiv s p z).symm (symmetricVacuumEquiv s p z v))) = _
  rw [LinearEquiv.symm_apply_apply]

/-- For any pair of roots the action is the adjoint Yangian action of the vertex algebra. -/
theorem symmetricAction_split (a b : R) (x : AffineYangian (sigma₂ a b) (sigma₃ a b))
    (v : W1Sym R (sigma₂ a b) (sigma₃ a b) z) :
    W1Sym.toW1Linear a b z (symmetricAction (sigma₂ a b) (sigma₃ a b) z x v) =
      W1Inf.yangianActionAdjoint a b z x (W1Sym.toW1Linear a b z v) := by
  obtain ⟨v, rfl⟩ := (symmetricVacuumEquiv (sigma₂ a b) (sigma₃ a b) z).surjective v
  rw [symmetricAction_equiv, symmetricVacuumEquiv_split, symmetricVacuumEquiv_split]
  obtain ⟨y, rfl⟩ := (vacuumRelations _ _ _).mkQ_surjective v
  rw [vacuumAction_mk]
  exact DFunLike.congr_fun (map_mul (W1Inf.yangianActionAdjoint a b z) x y) _

variable [Algebra R S]

local notation "g" => algebraMap R S

/-- The isomorphism specializes over any scalar extension. -/
theorem symmetricVacuumEquiv_extend (v : Q) :
    W1Sym.extendState (S := S) s p z (symmetricVacuumEquiv s p z v) =
      symmetricVacuumEquiv (g s) (g p) (g z) (specializeVacuum (s := s) (p := p) (g) rfl rfl z v) := by
  obtain ⟨w, hw⟩ := right_basis s p
  have hv : v ∈ Submodule.span R (Set.range (vacuumWord s p z)) := by
    rw [vacuumWord_span s p z w hw]; exact Submodule.mem_top
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, rfl⟩ := hx
    rw [symmetricVacuumEquiv_word, W1Sym.extendState_value, specializeVacuum_word, symmetricVacuumEquiv_word]
  | zero => simp only [map_zero]
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul r x _ hx => simp only [map_smul, map_smulₛₗ, hx]

/-- Changing coefficients commutes with the action, even between two nonsplit forms. -/
theorem symmetricAction_extend (x : Y) (v : W) :
    W1Sym.extendState (S := S) s p z (symmetricAction s p z x v) =
      symmetricAction (g s) (g p) (g z) (AffineYangian.specialize (g) rfl rfl x)
        (W1Sym.extendState s p z v) := by
  obtain ⟨v, rfl⟩ := (symmetricVacuumEquiv s p z).surjective v
  rw [symmetricAction_equiv, symmetricVacuumEquiv_extend, symmetricVacuumEquiv_extend,
    symmetricAction_equiv, specializeVacuum_action]

end W1Infinity.YangianCharts
