module

public import W1Infinity.Yangian.Modes.WeakCriterion
public import Mathlib.CategoryTheory.Equivalence

/-!
# Weak modules and admissible Yangian modules

Both functors leave the underlying module and every linear map
unchanged. The unit and counit have identity components.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Sym.Categories

open VertexAlgebraTools CategoryTheory

universe v u

variable {R : Type u} [CommRing R] [Algebra ℚ R] (s p z : R)

/-- A module over the base ring in a fixed universe of carriers. -/
structure Space (R : Type u) [CommRing R] where
  V : Type v
  [add : AddCommGroup V]
  [mod : Module R V]

attribute [instance] Space.add Space.mod

/-- A weak module of the invariant vertex algebra. -/
structure Weak where
  space : Space.{v} R
  [action : VertexModule R (W1Sym R s p z) space.V]

attribute [instance] Weak.action

/-- A Yangian representation passing the intrinsic three-field test. -/
structure Admitted where
  space : Space.{v} R
  act : Yangian.AffineYangian s p →ₐ[R] Module.End R space.V
  admissible : Recovery.Admissible z act

/-- Arrows commute with every vertex mode. -/
instance weakCategory : Category (Weak.{v} s p z) where
  Hom X Y := {f : X.space.V →ₗ[R] Y.space.V // VertexModule.IsHom R (W1Sym R s p z) f}
  id _ := ⟨LinearMap.id, fun _ _ _ => rfl⟩
  comp f g := ⟨g.val.comp f.val, fun n c x =>
    (congrArg g.val (f.property n c x)).trans (g.property n c _)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Arrows commute with every Yangian element. -/
instance admittedCategory : Category (Admitted.{v} s p z) where
  Hom X Y := {f : X.space.V →ₗ[R] Y.space.V // ∀ y v, f (X.act y v) = Y.act y (f v)}
  id _ := ⟨LinearMap.id, fun _ _ => rfl⟩
  comp f g := ⟨g.val.comp f.val, fun y x =>
    (congrArg g.val (f.property y x)).trans (g.property y _)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

variable {s p z}

/-- The unique compatible Yangian representation, with its admissibility proof. -/
def forward (X : Weak.{v} s p z) : Admitted.{v} s p z := by
  let h := (existsUnique_yangian (M := X.space.V) (s := s) (p := p) z).exists
  exact ⟨X.space, h.choose, Recovery.admissible_of_corresponds h.choose_spec⟩

/-- The recovered weak action. -/
def backward (X : Admitted.{v} s p z) : Weak.{v} s p z :=
  { space := X.space, action := (Recovery.weak_criterion.mpr X.admissible).exists.choose }

/-- The forward correspondence retains the underlying module. -/
theorem forward_spec (X : Weak.{v} s p z) :
    @Corresponds R _ _ s p z X.space.V _ _ X.action (forward X).act :=
  (existsUnique_yangian (M := X.space.V) (s := s) (p := p) z).exists.choose_spec

/-- The weak action reconstructed from an admissible representation gives it back. -/
theorem backward_spec (X : Admitted.{v} s p z) :
    @Corresponds R _ _ s p z X.space.V X.space.add X.space.mod (backward X).action X.act :=
  (Recovery.weak_criterion.mpr X.admissible).exists.choose_spec

/-- The linear map condition for a specified pair of corresponding actions. -/
theorem intertwines (X Y : Weak.{v} s p z)
    {a : Yangian.AffineYangian s p →ₐ[R] Module.End R X.space.V}
    {b : Yangian.AffineYangian s p →ₐ[R] Module.End R Y.space.V}
    (h : @Corresponds R _ _ s p z X.space.V _ _ X.action a)
    (k : @Corresponds R _ _ s p z Y.space.V _ _ Y.action b) (f : X.space.V →ₗ[R] Y.space.V) :
    VertexModule.IsHom R (W1Sym R s p z) f ↔ ∀ y v, f (a y v) = b y (f v) :=
  @Corresponds.isHom_iff R X.space.V _ _ _ _ s p z X.action Y.space.V _ _ a b Y.action h k f

variable (s p z)

/-- The Yangian functor keeps every linear map. -/
def toYangian : Weak.{v} s p z ⥤ Admitted.{v} s p z where
  obj := forward
  map {X Y} f := ⟨f.val, (intertwines X Y (forward_spec X) (forward_spec Y) f.val).mp f.property⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Reconstruct the weak module on the same space. -/
def toVertex : Admitted.{v} s p z ⥤ Weak.{v} s p z where
  obj := backward
  map {X Y} f := ⟨f.val,
    (intertwines (backward X) (backward Y) (backward_spec X) (backward_spec Y) f.val).mpr f.property⟩
  map_id _ := rfl
  map_comp _ _ := rfl

variable {s p z}

/-- Recovering a weak action gives the identity isomorphism on the underlying space. -/
def unit (X : Weak.{v} s p z) : X ≅ backward (forward X) where
  hom := ⟨LinearMap.id, (intertwines X (backward (forward X)) (forward_spec X)
    (backward_spec (forward X)) LinearMap.id).mpr (fun _ _ => rfl)⟩
  inv := ⟨LinearMap.id, (intertwines (backward (forward X)) X (backward_spec (forward X))
    (forward_spec X) LinearMap.id).mpr (fun _ _ => rfl)⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- Returning to Yangian representations gives exactly the starting action. -/
theorem roundtrip (X : Admitted.{v} s p z) : (forward (backward X)).act = X.act :=
  @Corresponds.unique R _ _ s p z X.space.V X.space.add X.space.mod (backward X).action _ _
    (forward_spec (backward X)) (backward_spec X)

/-- Counit with identity underlying map. -/
def counit (X : Admitted.{v} s p z) : forward (backward X) ≅ X where
  hom := ⟨LinearMap.id, fun y v => congrArg (fun a => a y v) (roundtrip X)⟩
  inv := ⟨LinearMap.id, fun y v => congrArg (fun a => a y v) (roundtrip X).symm⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- Equivalence for weak modules over any `ℚ`-algebra, including nonsplit parameters. -/
def weakEquivalence (s p z : R) : Weak.{v} s p z ≌ Admitted.{v} s p z where
  functor := toYangian s p z
  inverse := toVertex s p z
  unitIso := NatIso.ofComponents unit (by intros; rfl)
  counitIso := NatIso.ofComponents counit (by intros; rfl)
  functor_unitIso_comp _ := rfl

end W1Infinity.W1Sym.Categories
