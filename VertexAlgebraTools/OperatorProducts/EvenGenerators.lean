module

public import VertexAlgebraTools.OperatorProducts.Basis
public import VertexAlgebraTools.Basic.EvenAlgebras

/-!
# Lists of operator products with even generators

A list `D` of operator products whose singular terms are linear in the generators (`LinearOPE`) defines a vertex
superalgebra `Voa D`. If all generators are even (`IsEven D`), then `Voa D` is a vertex algebra
(`instVertexAlgebraVoa`), so the statements on vertex algebras apply to it.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra LinearOPE

variable {R G : Type*} [CommRing R]

/-- All generators are even. -/
class LinearOPE.IsEven (D : LinearOPE R G) : Prop where
  /-- The parity of every generator is even. -/
  par_eq : ∀ a, D.par a = Parity.even

variable {D : LinearOPE R G} [IsEven D]

/-- The sign for the exchange of two even generators is one. -/
theorem sg_eq_one (a b : G) : D.sg a b = 1 := by
  rw [LinearOPE.sg, IsEven.par_eq a]; exact Parity.koszulSign_even_left R _

/-- If all generators are even, the parity automorphism is the identity. -/
theorem parInv_eq (v : D.Voa) : Voa.parInv D v = v :=
  Voa.linearMap_ext (f := Voa.parInv D) (g := LinearMap.id) (Voa.parInv_vac D)
    (fun a m w _ h => by rw [Voa.parInv_op, IsEven.par_eq, sgn_even, one_smul, h]; rfl) v

/-- If all generators are even, `Voa D` is a vertex algebra. -/
instance instVertexAlgebraVoa [Algebra ℚ R] : VertexAlgebra R D.Voa where
  odd_eq_zero v := by
    rw [Voa.proj_eq]
    change ratHalf R • (v + sgn R Parity.odd • Voa.parInv D v) = 0
    rw [parInv_eq, sgn_odd, neg_one_smul, add_neg_cancel, smul_zero]

instance [Algebra ℚ R] : AllEven R D.Voa := ⟨fun v => VertexAlgebra.odd_eq_zero v⟩

end VertexAlgebraTools
