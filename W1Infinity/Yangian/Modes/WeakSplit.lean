module

public import W1Infinity.Yangian.Modes.WeakCriterion
public import W1Infinity.Yangian.Modes.ModeCriterion

/-!
# The weak criterion for the original mode action

When the roots are in the base ring the symmetric form is
isomorphic to the original vertex algebra. Its test therefore
characterizes the image of the original action on weak modules.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Inf

open VertexAlgebraTools W1Sym Yangian.AffineYangian VertexModule

variable {R M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M]
  (a b z : R)

local notation "W" => W1Sym R (sigma₂ a b) (sigma₃ a b) z
local notation "U" => W1Inf R a b z
local notation "e" => symmetricForm a b z
local notation "φ" => splitMap (S := R) (a := a) (b := b) (s := sigma₂ a b) (p := sigma₃ a b) z rfl rfl

private theorem split_self (c : W) : φ c = (e) c := by
  have he : ((φ) : (W) →ₗ[R] (U)) = (toW1Linear a b z).toLinearMap := by
    apply W1Sym.basis.ext
    intro i
    exact (splitMap_basis z rfl rfl i).trans (toW1Linear_basis a b z i).symm
  exact LinearMap.congr_fun he c

private theorem agrees [VertexModule R (W1Sym R (sigma₂ a b) (sigma₃ a b) z) M]
    [VertexModule R (W1Inf R a b z) M]
    (ha : ∀ n (c : W) (v : M), act (R := R) n c v = act (R := R) n ((e) c) v) :
    Corresponds (sigma₂ a b) (sigma₃ a b) z (yangianAction a b z M) := by
  apply corresponds_of_split (s := sigma₂ a b) (p := sigma₃ a b) (M := M)
    (S := R) (a := a) (b := b) z rfl rfl (fun _ _ => rfl)
  · intro n c v
    rw [split_self]
    exact ha n c v
  · intro y v
    exact congrArg (fun x => yangianAction a b z M x v) (specialize_id y).symm

/-- The intrinsic criterion for all weak modules, with no boundedness assumption. -/
theorem weak_criterion (ρ : Yangian.AffineYangian (sigma₂ a b) (sigma₃ a b) →ₐ[R] Module.End R M) :
    (∃! D : VertexModule R (U) M, onModule D = ρ) ↔ Recovery.Admissible z ρ := by
  constructor
  · rintro ⟨D, rfl, _⟩
    let := D
    let := VertexModule.comap (M := M) (e).hom
    exact Recovery.admissible_of_corresponds (agrees (M := M) a b z (fun _ _ _ => rfl))
  · intro h
    obtain ⟨D, k, _⟩ := Recovery.weak_criterion.mpr h
    let E := VertexModule.comap (M := M) (e).symm.hom
    have ha (n) (c : W) (v : M) : act (R := R) n c v = act (R := R) n ((e) c) v := by
      change _ = act (R := R) n ((e).symm ((e) c)) v
      rw [VertexAlgEquiv.symm_apply_apply]
    have he : onModule E = ρ := (agrees a b z ha).unique k
    exact ⟨E, he, fun _ hF => onModule_injective (hF.trans he.symm)⟩

end W1Infinity.W1Inf
