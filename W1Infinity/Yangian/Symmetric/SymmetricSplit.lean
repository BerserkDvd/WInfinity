module

public import W1Infinity.Yangian.Symmetric.SymmetricSpecialization

/-!
# The vertex homomorphism to a splitting algebra

The invariant basis specializes to the corresponding invariant
basis in the split presentation. In particular the three low
generators are sent to the three standard fields.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Sym

open VertexAlgebraTools W1Infinity.Fock VertexModule Yangian.AffineYangian

variable {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] [Algebra R S]
  {s p : R} {a b : S} (z : R)
  (hs : algebraMap R S s = sigma₂ a b) (hp : algebraMap R S p = sigma₃ a b)

local notation "g" => algebraMap R S
local notation "W" => W1Sym R s p z
local notation "U" => W1Inf S a b (g z)

omit [Algebra ℚ S] in
/-- Identification with the split presentation at equal symmetric parameters. -/
def identify (t q c x y : S) : W1Sym S t q c ≃ₗ[S] W1Inf S x y c :=
  basis.equiv (W1Inf.invBasis x y c) (Equiv.refl _)

private theorem identify_hom {t q c x y : S} (h : t = sigma₂ x y) (k : q = sigma₃ x y) :
    IsVertexHom (identify t q c x y).toLinearMap := by
  subst t q
  exact toW1Linear_isVertexHom x y c

private theorem identify_low {t q c x y : S} (h : t = sigma₂ x y) (k : q = sigma₃ x y) (i) :
    identify t q c x y (low t q c i) = W1Inf.lowSpin x y c i := by
  subst t q
  exact toW1Linear_low c x y i

/-- The specialization to the presentation with two roots. -/
def splitMap (_hs : g s = sigma₂ a b) (_hp : g p = sigma₃ a b) : (W) →ₛₗ[g] (U) :=
  (identify (g s) (g p) (g z) a b).toLinearMap.comp (extendState (S := S) s p z)

local notation "φ" => splitMap z hs hp

/-- Specialization respects the vacuum and all products. -/
theorem splitMap_isVertexHom : IsVertexHom (φ) :=
  (identify_hom hs hp).comp (extendState_isVertexHom s p z)

/-- The first three fields become the standard current, stress tensor and spin-three field. -/
theorem splitMap_low (i : Fin 3) : φ (low s p z i) = W1Inf.lowSpin a b (g z) i := by
  rw [splitMap, LinearMap.comp_apply, extendState_low]
  exact identify_low hs hp i

/-- Coordinates in the invariant monomial basis do not mix under extension. -/
theorem splitMap_basis (m : WMonomial) : φ (basis m) = W1Inf.invBasis a b (g z) m := by
  rw [splitMap, LinearMap.comp_apply, extendState_basis, LinearEquiv.coe_coe, identify, Module.Basis.equiv_apply]
  rfl

/-- The image spans the split vertex algebra. -/
theorem span_splitMap : Submodule.span S (Set.range (φ)) = ⊤ := by
  apply top_unique
  rw [← (W1Inf.invBasis a b (g z)).span_eq]
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨_, splitMap_basis z hs hp i⟩

end W1Infinity.W1Sym
