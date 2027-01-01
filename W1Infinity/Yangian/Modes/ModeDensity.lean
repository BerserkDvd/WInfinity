module

public import VertexAlgebraTools.Modules.ModeClosure
public import W1Infinity.Yangian.VertexModules.M2Action

/-!
# The completed mode algebra at a fixed level

Test on any finite list of vectors in arbitrary weak modules.
The image of the Yangian and the algebra of modes have the same
closure (`density`), since they have exactly the same submodules
and the Yangian action commutes with every module map.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.Coproduct

open VertexAlgebraTools GeneratingFunctions W1Inf ModeClosure

universe v u

variable {R : Type u} [CommRing R] [Algebra ℚ R] (a b z : R)

/-- Weak modules at a fixed level. -/
abbrev Weak := Rep.{v} R (W1Inf R a b z)

/-- Families of operators on the weak modules of this level. -/
abbrev Family := Operators.{v} R (W1Inf R a b z)

/-- The action of the affine Yangian on all modules of the given level at once. -/
def action : AffineYangian (sigma₂ a b) (sigma₃ a b) →ₐ[R] Family.{v} a b z :=
  AlgHom.pi fun M => yangianAction a b z M.space

/-- The mode algebra completed for agreement on finite lists of vectors. -/
def completed : Subalgebra R (Family.{v} a b z) :=
  operatorClosure Rep.space (modes R (W1Inf R a b z))

/-- The completed mode algebra consists of the natural families of linear operators. -/
theorem completed_eq_natural : completed.{v} a b z = natural R (W1Inf R a b z) :=
  modes_dense R (W1Inf R a b z)

/-- The separated closure of the Yangian action is the completed mode algebra. -/
theorem density :
    operatorClosure Rep.space (action.{v} a b z).range = completed.{v} a b z := by
  rw [completed_eq_natural]
  apply closure_eq_natural
  · rintro _ ⟨y, rfl⟩ M N f hf x
    exact FullyFaithful.map_yangianAction hf y x
  · intro M S hS
    apply isSubmodule_iff_yangian.mpr
    exact fun y => hS _ ⟨y, rfl⟩

/-- The mode homomorphism at this level. -/
def toModes : AffineYangian (sigma₂ a b) (sigma₃ a b) →ₐ[R] completed.{v} a b z :=
  (action a b z).codRestrict _ fun y => by
    rw [← density]
    exact mem_operatorClosure ⟨y, rfl⟩

/-- A single Yangian element can realize all values on a prescribed finite list simultaneously. -/
theorem approximate (T : completed.{v} a b z) (l : List (Σ M : Weak.{v} a b z, M.space)) :
    ∃ y, ∀ x ∈ l, yangianAction a b z x.1.space y x.2 = T.val x.1 x.2 := by
  have h := (density a b z).ge T.property
  obtain ⟨_, ⟨y, rfl⟩, k⟩ := h l
  exact ⟨y, k⟩

end W1Infinity.Yangian.Coproduct
