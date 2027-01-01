module

public import W1Infinity.Yangian.InducedModules.VacuumAction

/-!
# Specialization and the three fields of the symmetric form

The polynomial sections specialize through each extension of scalars.
Consequently the extension of states preserves the vacuum and products.
The invariant generators of spins one through three specialize to the
current, the stress tensor and the spin-three field.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Sym

open VertexAlgebraTools W1Infinity.Fock VertexSuperAlgebra

variable {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] [Algebra R S]
  (s p z : R)

local notation "g" => algebraMap R S
local notation "V" => W1Sym R s p z
local notation "F" => extendState (S := S) s p z

/-- Extending an invariant basis state keeps its label. -/
theorem extendState_basis (m : WMonomial) : F (basis m) = basis m := by
  rw [← spec_single, ← spec_single]
  exact extend_spec _ _ _ _

/-- The extended states span the symmetric form. -/
theorem span_extendState : Submodule.span S (Set.range (F)) = ⊤ := by
  apply top_unique
  rw [← basis.span_eq]
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨_, extendState_basis s p z i⟩

/-- Scalar extension is a semilinear homomorphism of vertex algebras. -/
theorem extendState_isVertexHom : IsVertexHom (F) := by
  let := W1Inf.symVertexAlgebra
  have e (x : WMonomial →₀ Par) : F (spec s p z x) = spec (g s) (g p) (g z) x := extend_spec _ _ _ _
  have h : IsVertexHom (spec s p z) := spec_isVertexHom
  have k : IsVertexHom (spec (g s) (g p) (g z)) := spec_isVertexHom
  constructor
  · rw [← h.map_vac, e, k.map_vac]
  intro n x y
  induction x using span_range_induction (span_spec (s₂ := s) (s₃ := p) (ψ := z)) with
  | h0 => simp only [map_zero, LinearMap.zero_apply]
  | hadd x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | hsmul c x hx => simp only [map_smul, LinearMap.smul_apply, map_smulₛₗ, hx]
  | hφ u =>
    induction y using span_range_induction (span_spec (s₂ := s) (s₃ := p) (ψ := z)) with
    | h0 => simp only [map_zero]
    | hadd x y hx hy => simp only [map_add, hx, hy]
    | hsmul c x hx => simp only [map_smul, map_smulₛₗ, hx]
    | hφ v => rw [← h.map_prod, e, e, e, k.map_prod]

/-- First three invariant generators. -/
def low (i : Fin 3) : V := gen s p z i.val

/-- Specialization of the invariant generators. -/
theorem extendState_low (i : Fin 3) : F (low s p z i) = low (g s) (g p) (g z) i :=
  extendState_basis s p z _

variable (a b : R)

/-- The three invariant generators give precisely the three split fields. -/
theorem toW1Linear_low (i : Fin 3) :
    toW1Linear a b z (low (sigma₂ a b) (sigma₃ a b) z i) = W1Inf.lowSpin a b z i := by
  rw [low, gen, toW1Linear_basis, W1Inf.invBasis_single]
  fin_cases i <;> rfl

end W1Infinity.W1Sym
