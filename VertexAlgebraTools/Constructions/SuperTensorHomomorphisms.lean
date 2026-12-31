module

public import VertexAlgebraTools.Constructions.TensorProducts
public import VertexAlgebraTools.Constructions.SuperTensorInclusions

/-!
# Tensor products of homomorphisms of vertex superalgebras

The tensor product `f ⊗ g : V ⊗ W → V' ⊗ W'` of two homomorphisms of vertex superalgebras is a homomorphism
(`superTensorHom`). It is the homomorphism `tensorHom` of `VertexAlgebraTools.Constructions.TensorProducts`.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra
open scoped TensorProduct

section Hom

variable {R V W V' W' : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V]
  [AddCommGroup W] [Module R W] [VertexSuperAlgebra R W] [AddCommGroup V'] [Module R V'] [VertexSuperAlgebra R V']
  [AddCommGroup W'] [Module R W'] [VertexSuperAlgebra R W']

/-- The tensor product of two homomorphisms of vertex superalgebras. This is another name of `tensorHom`. -/
def superTensorHom (f : VertexAlgHom R V V') (g : VertexAlgHom R W W') : VertexAlgHom R (V ⊗[R] W) (V' ⊗[R] W') :=
  tensorHom f g

/-- The value of `f ⊗ g` on `a ⊗ b`. -/
@[simp] theorem superTensorHom_tmul (f : VertexAlgHom R V V') (g : VertexAlgHom R W W') (a : V) (b : W) :
    superTensorHom f g (a ⊗ₜ b) = f a ⊗ₜ g b := rfl

end Hom

end VertexAlgebraTools
