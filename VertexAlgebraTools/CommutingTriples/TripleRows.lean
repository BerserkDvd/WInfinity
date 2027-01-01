module

public import VertexAlgebraTools.CommutingTriples.NilpotentTriple
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dual.Basis

/-!
# Counting compatible upper right blocks

An extension by a trivial space is determined by a family of
rows in the kernel of the transposed compatibility equations.
The resulting count is invariant under transposition.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.Triples

open Module LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {U W : Type*} [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]

variable (D : Rep K V)

/-- The upper right blocks making the extension commute. -/
def Rows (U : Type*) [AddCommGroup U] [Module K U] :=
  {b : Fin 3 → V →ₗ[K] U // ∀ i j v, b i (D.act j v) = b j (D.act i v)}

attribute [local instance] finite_linear

instance [Finite V] [Finite U] : Finite (Rows D U) := by unfold Rows; infer_instance

/-- Write the three maps in coordinates on the target. Each row is an independent choice. -/
def rowsEquiv {ι : Type*} (e : U ≃ₗ[K] (ι → K)) :
    Rows D U ≃ (ι → ker (curl D.dual.act)) where
  toFun b t := ⟨fun i => (LinearMap.proj t).comp (e.toLinearMap.comp (b.val i)), by
    rw [mem_ker, curl_eq_zero]
    intro i j
    apply LinearMap.ext
    intro v
    exact congrArg (fun y => e y t) (b.property j i v)⟩
  invFun f := ⟨fun i => e.symm.toLinearMap.comp (LinearMap.pi fun t => (f t).val i), by
    intro i j v
    apply congrArg e.symm
    funext t
    have ht := (curl_eq_zero _ _).mp (mem_ker.mp (f t).property) j i
    exact LinearMap.congr_fun ht v⟩
  left_inv b := by
    apply Subtype.ext
    funext i
    apply LinearMap.ext
    intro v
    exact e.symm_apply_apply _
  right_inv f := by
    funext t
    apply Subtype.ext
    funext i
    apply LinearMap.ext
    intro v
    exact congrFun (e.apply_symm_apply fun r => (f r).val i v) t

/-- Spaces of equal dimension are isomorphic. This is `LinearEquiv.ofFinrankEq` for additive groups; for kernels of
linear maps between dual spaces Lean finds the instances in this form. -/
def ofDimension {A B : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [FiniteDimensional K A] [FiniteDimensional K B] (h : finrank K A = finrank K B) : A ≃ₗ[K] B :=
  LinearEquiv.ofFinrankEq A B h

/-- Equal nullities give a bijection between upper right blocks. -/
def rowsOfNullity [FiniteDimensional K V] [FiniteDimensional K W] [FiniteDimensional K U]
    (E : Rep K W) (h : finrank K (ker (curl D.act)) = finrank K (ker (curl E.act))) :
    Rows D U ≃ Rows E U := by
  have hd : finrank K (ker (curl D.dual.act)) = finrank K (ker (curl E.dual.act)) :=
    (curl_dual D.act).symm.trans (h.trans (curl_dual E.act))
  let e := (Module.finBasis K U).equivFun
  let f := ofDimension (K := K) (A := ↥(ker (curl D.dual.act))) (B := ↥(ker (curl E.dual.act))) hd
  exact (rowsEquiv D e).trans ((Equiv.arrowCongr (Equiv.refl _) f.toEquiv).trans (rowsEquiv E e).symm)

/-- Transpose in arbitrary coordinates, without changing the space of the upper left block. -/
def mirrorRows [FiniteDimensional K V] [FiniteDimensional K U] (e : Dual K V ≃ₗ[K] V) :
    Rows D U ≃ Rows (D.dual.move e) U :=
  rowsOfNullity D _ ((curl_dual D.act).trans (D.dual.move_curl e).symm)

end VertexAlgebraTools.Triples
