module

public import W1Infinity.Degenerate.Junctions
public import W1Infinity.Yangian.Particles.Adjoints

/-!
# Scalar function actions and junctions

Each new right line acts on scalar Laurent series, with the opposite
twist to the junction. The residue pairing separates the junction space.
Thus if the scalar action kills an element of the algebra, the right
action kills its transpose. The left action remains coefficientwise.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Degenerate

open VertexAlgebraTools FormalCalculus Yangian.Particles Yangian.Shifted GeneratingFunctions W1Infinity.W1Inf

universe u v

variable {R : Type v} [CommRing R] [Algebra ℚ R]

/-- A space of functions with a level zero current and energy. -/
structure PointSpace (s p : R) where
  carrier : Type v
  [addCommGroup : AddCommGroup carrier]
  [module : Module R carrier]
  energy : Module.End R carrier
  current : ℤ → Module.End R carrier
  action : IsCurrentAction s p 0 energy current

attribute [instance] PointSpace.addCommGroup PointSpace.module

variable {s p z : R}

namespace PointSpace

/-- The representation by differential operators. -/
def hom (P : PointSpace s p) : M2 s p →ₐ[R] Module.End R P.carrier := P.action.m2.hom

/-- Functions on the empty configuration are scalars. -/
def empty (s p : R) : PointSpace s p where
  carrier := R
  energy := 0
  current _ := 0
  action := isCurrentAction_zero _ _ _

/-- Add one position with exponent t. -/
def add (P : PointSpace s p) (ℓ : LineKind s p) (t : R) : PointSpace s p where
  carrier := HahnSeries ℤ P.carrier
  energy := particleEnergy ℓ.ε (p * ℓ.ε') t P.energy P.current
  current := particleCurrent ℓ.ε' P.current
  action := P.action.particle ℓ.inv ℓ.root t

end PointSpace

/-- A pairing with scalar functions that separates vectors of the junction space. -/
structure ParticlePair (X : JunctionSpace.{u} s p z 0) (P : PointSpace s p)
    (V : Type u) [AddCommGroup V] [Module R V] where
  form : X.carrier →ₗ[R] P.carrier →ₗ[R] V
  separates : ∀ x, (∀ y, form x y = 0) → x = 0
  energy : ∀ x y, form (X.rightEnergy x) y = form x (P.energy y)
  current : ∀ n x y, form (X.rightCurrent n x) y = form x (P.current n y)

namespace ParticlePair

variable {V : Type u} [AddCommGroup V] [Module R V] {X : JunctionSpace.{u} s p z 0}
  {P : PointSpace s p}

/-- Start the pairing by scalar multiplication. -/
def base (a b z : R) (V : Type u) [AddCommGroup V] [Module R V] [VertexModule R (W1Inf R a b z) V] :
    ParticlePair (JunctionSpace.ofModule a b z V) (.empty _ _) V where
  form := (LinearMap.lsmul R V).flip
  separates x hx := by simpa using (show (1 : R) • (x : V) = 0 from hx (1 : R))
  energy x y := by
    change R at y
    change V at x
    change y • (0 : V) = (0 : R) • x
    rw [smul_zero, zero_smul]
  current n x y := by
    change R at y
    change V at x
    change y • (0 : V) = (0 : R) • x
    rw [smul_zero, zero_smul]

/-- Extend by residues in one more variable. -/
def add (B : ParticlePair X P V) (ℓ : LineKind s p) (t : R) :
    ParticlePair (X.addRight ℓ t) (P.add ℓ (-t)) V where
  form := laurentPair B.form
  separates := laurentPair_separates _ B.separates
  energy := pair_particleEnergy _ B.energy B.current _ _ _
  current := pair_particleCurrent _ B.current _

/-- A relation on particles kills the paired right action. -/
theorem right_zero (B : ParticlePair X P V) {d : M2 s p} (hd : P.hom d = 0) (x : X.carrier) :
    X.rightHom (M2.transpose s p d).unop x = 0 := by
  apply B.separates
  intro y
  refine (pair_transpose B.form B.energy B.current X.right P.action d x y).trans ?_
  change B.form x (P.hom d y) = 0
  rw [hd, LinearMap.zero_apply, map_zero]

end ParticlePair

/-- Adjoining a right endpoint is compatible with the left action. -/
theorem JunctionSpace.leftHom_addRight (X : JunctionSpace.{u} s p z 0) (ℓ : LineKind s p) (t : R) :
    (X.addRight ℓ t).leftHom = (mapCoeffHom R X.carrier).comp X.leftHom := by
  apply M2.hom_ext_generators
  · intro n
    change _ = mapCoeff (X.leftHom (M2.t s p 0 n))
    rw [leftHom, leftHom, IsM2Action.hom_vertical, IsM2Action.hom_vertical]
    rfl
  · change _ = mapCoeff (X.leftHom (M2.t s p 2 0))
    rw [leftHom, leftHom, IsM2Action.hom_energy, IsM2Action.hom_energy]
    rfl

end W1Infinity.Degenerate
