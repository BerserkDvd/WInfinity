module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Algebra.Algebra.Defs
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# A free scalar extension acting on copies of a module

Write the product of copies of M as Hom over R from S to M
in an R-basis of S. Multiplication on the argument gives
an S-module without any freeness assumption on M. This is the coextension of
scalars (`ModuleCat.coextendScalars` in Mathlib), written in a basis of S.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.ScalarCopies

variable {R S ι : Type*} [CommRing R] [CommRing S] [Algebra R S]
  (b : Module.Basis ι R S) (M : Type*) [AddCommGroup M] [Module R M]

/-- Multiplication by an element on the argument of the linear map. -/
def scale (s : S) (x : ι → M) (i : ι) : M := b.constr R x (s * b i)

private theorem scale_eval (s : S) (x : ι → M) (t : S) :
    b.constr R (scale b M s x) t = b.constr R x (s*t) := by
  let m : S →ₗ[R] S := {
    toFun := (s * ·)
    map_add' := fun _ _ => mul_add _ _ _
    map_smul' := fun _ _ => mul_smul_comm _ _ _ }
  have e : b.constr R (scale b M s x) = (b.constr R x).comp m := by
    apply b.ext
    intro i
    rw [Module.Basis.constr_basis]
    rfl
  exact LinearMap.congr_fun e t

/-- Scalar multiplication on copies indexed by the basis. -/
@[reducible] def moduleOfBasis : Module S (ι → M) where
  smul := scale b M
  one_smul x := funext fun i => by
    change b.constr R x (1*b i) = x i
    rw [one_mul, Module.Basis.constr_basis]
  mul_smul s t x := by
    funext i
    change b.constr R x (s*t*b i) = b.constr R (scale b M t x) (s*b i)
    rw [scale_eval, mul_comm s t, mul_assoc]
  smul_zero s := funext fun i => by
    change b.constr R 0 (s*b i) = 0
    rw [map_zero, LinearMap.zero_apply]
  smul_add s x y := funext fun i => by
    change b.constr R (x+y) (s*b i) = b.constr R x (s*b i) + b.constr R y (s*b i)
    rw [map_add, LinearMap.add_apply]
  add_smul s t x := funext fun i => by
    change b.constr R x ((s+t)*b i) = b.constr R x (s*b i) + b.constr R x (t*b i)
    rw [add_mul, map_add]
  zero_smul x := funext fun i => by
    change b.constr R x (0*b i) = 0
    rw [zero_mul, map_zero]

/-- Compatibility with the original scalars. -/
theorem algebraMap_smul (r : R) (x : ι → M) :
    letI := moduleOfBasis b M
    algebraMap R S r • x = r • x := by
  funext i
  change b.constr R x (algebraMap R S r * b i) = r • x i
  rw [← Algebra.smul_def, map_smul, Module.Basis.constr_basis]

/-- The new scalars commute with every pointwise linear operator. -/
theorem map_smul_apply (f : M →ₗ[R] M) (s : S) (x : ι → M) (i : ι) :
    letI := moduleOfBasis b M
    f ((s • x) i) = (s • fun j => f (x j)) i := by
  have e : f.comp (b.constr R x) = b.constr R (fun j => f (x j)) := by
    apply b.ext
    intro j
    rw [LinearMap.comp_apply, Module.Basis.constr_basis, Module.Basis.constr_basis]
  exact LinearMap.congr_fun e (s*b i)

end VertexAlgebraTools.ScalarCopies
