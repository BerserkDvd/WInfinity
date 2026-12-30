module

public import VertexAlgebraTools.Constructions.Commutants
public import VertexAlgebraTools.Constructions.Transfer

/-!
# Isomorphisms of vertex subalgebras

Two constructions of isomorphisms between vertex subalgebras, for even vertex algebras over a commutative `ℚ`-algebra.

## Main statements

* `VertexAlgEquiv.restrict`: an isomorphism `e : V ≃ W` that maps a subalgebra `S` of `V` onto a subalgebra `S'` of
  `W` restricts to an isomorphism `S ≃ S'`. It is `e` on the elements of `S` (`VertexAlgEquiv.restrict_apply`).
* `VertexAlgEquiv.ofInjective`: an injective homomorphism `f : V → W` whose range is a subalgebra `S'` is an
  isomorphism `V ≃ S'`. It is `f` on all elements (`VertexAlgEquiv.ofInjective_apply`).

## Proof

Both are the corresponding linear equivalences (`LinearEquiv.submoduleMap`, `LinearEquiv.ofInjective`) followed by
the identification of the image with `S'`. The vacuum and the products of a subalgebra are those of the ambient
algebra, so the linear equivalences preserve them because `e` and `f` do.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra

namespace VertexAlgEquiv

variable {R V W : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V]
  [AddCommGroup W] [Module R W] [VertexAlgebra R W]

/-- **Restriction of an isomorphism to subalgebras**: if `e` maps the subalgebra `S` onto the subalgebra `S'`, then
`e` is an isomorphism of `S` with `S'`. -/
def restrict (e : VertexAlgEquiv R V W) {S : VertexSubalgebra R V} {S' : VertexSubalgebra R W}
    (h : S.carrier.map e.toLinearEquiv.toLinearMap = S'.carrier) : VertexAlgEquiv R S.carrier S'.carrier where
  toLinearEquiv := (e.toLinearEquiv.submoduleMap S.carrier).trans (LinearEquiv.ofEq _ _ h)
  map_vac' := Subtype.ext e.map_vac'
  map_prod' n a b := Subtype.ext (e.map_prod' n a b)

/-- The restriction of `e` is `e` on the elements of `S`. -/
theorem restrict_apply (e : VertexAlgEquiv R V W) {S : VertexSubalgebra R V} {S' : VertexSubalgebra R W}
    (h : S.carrier.map e.toLinearEquiv.toLinearMap = S'.carrier) (x : S.carrier) :
    (e.restrict h x : W) = e x := rfl

/-- **An injective homomorphism is an isomorphism onto its range**: if the range of the injective homomorphism `f`
is the subalgebra `S'`, then `f` is an isomorphism of `V` with `S'`. -/
def ofInjective (f : VertexAlgHom R V W) (hf : Function.Injective f) {S' : VertexSubalgebra R W}
    (h : LinearMap.range f.toLinearMap = S'.carrier) : VertexAlgEquiv R V S'.carrier where
  toLinearEquiv := (LinearEquiv.ofInjective f.toLinearMap hf).trans (LinearEquiv.ofEq _ _ h)
  map_vac' := Subtype.ext f.map_vac
  map_prod' n a b := Subtype.ext (f.map_prod n a b)

/-- The isomorphism onto the range of `f` is `f`. -/
theorem ofInjective_apply (f : VertexAlgHom R V W) (hf : Function.Injective f) {S' : VertexSubalgebra R W}
    (h : LinearMap.range f.toLinearMap = S'.carrier) (x : V) : (ofInjective f hf h x : W) = f x := rfl

end VertexAlgEquiv

end VertexAlgebraTools
