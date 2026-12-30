module

public import VertexAlgebraTools.Algebra.Determinants
public import VertexAlgebraTools.ModeLocalization
public import VertexAlgebraTools.Modules
public import VertexAlgebraTools.OperatorProducts

/-!
# Statements of version 0.2.0 that have another form now

The library states the following facts under the same or other names, but in another form. This file contains the
statements of version 0.2.0.

* `Degenerate.onTuples_tuple`, `Degenerate.onTuples_onePoint`, `Degenerate.onTuples_twoPoint`: products of operators,
  applied to a vector. In the library they are statements on operators, for any function of the test functions.
* `Degenerate.chainOp_eq_zero`, with the test functions as an explicit argument.
* `BRST.Twisting.adOp_mul`: the adjoint action is a derivation. In the library this is `lie_mul_eq`.
* `BRST.Hook.rightContract_prod_inl`, `BRST.voaCounit_vac`, `exists_det_ne_zero`: other forms of the hypotheses or of the
  vacuum.
-/

public section

open VertexAlgebraTools VertexSuperAlgebra
open scoped TensorProduct

namespace W1Infinity.Degenerate

universe u v

variable {R : Type*} [CommRing R] {n : ℕ} {P : Fin n → Type v} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
  {M : Fin (n + 1) → Type u} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
  {O : ∀ i : Fin n, P i →ₗ[R] M i.succ →ₗ[R] M i.castSucc}

/-- The product of the operators for the test functions `f`, applied to a vector. -/
theorem onTuples_tuple (f : ∀ i, P i) (v : M (Fin.last n)) :
    onTuples (R := R) (chainOp n O) (tuple f) v = chainOp n O f v :=
  LinearMap.congr_fun (VertexAlgebraTools.onTuples_tuple (R := R) (chainOp n O) f) v

/-- The product of the operators after an action on one test function, applied to a vector. -/
theorem onTuples_onePoint (A : ∀ i, Module.End R (P i)) (f : ∀ i, P i) (v : M (Fin.last n)) :
    onTuples (R := R) (chainOp n O) (onePoint A (tuple f)) v =
      ∑ i, chainOp n O (Function.update f i (A i (f i))) v := by
  rw [VertexAlgebraTools.onTuples_onePoint, LinearMap.sum_apply]

/-- The product of the operators after an action on two test functions, applied to a vector. -/
theorem onTuples_twoPoint (A B : ∀ i, Module.End R (P i)) (f : ∀ i, P i) (v : M (Fin.last n)) :
    onTuples (R := R) (chainOp n O) (twoPoint A B (tuple f)) v = ∑ i, ∑ j, if i < j then
      chainOp n O (Function.update (Function.update f i (A i (f i))) j (B j (f j))) v else 0 := by
  rw [VertexAlgebraTools.onTuples_twoPoint]
  simp only [LinearMap.sum_apply, apply_ite (fun g : M (Fin.last n) →ₗ[R] _ => g v), LinearMap.zero_apply]

/-- The product of the operators is zero if one of the test functions is zero. -/
theorem chainOp_eq_zero (O : ∀ i : Fin n, P i →ₗ[R] M i.succ →ₗ[R] M i.castSucc) (f : ∀ i, P i) (i : Fin n)
    (h : f i = 0) : chainOp n O f = 0 := VertexAlgebraTools.chainOp_eq_zero O i h

end W1Infinity.Degenerate

/-- The adjoint action is a derivation. -/
theorem W1Infinity.BRST.Twisting.adOp_mul {R M : Type*} [Field R] [AddCommGroup M] [Module R M]
    (e x y : Module.End R M) :
    ModeLocalization.adOp e (x * y) = ModeLocalization.adOp e x * y + x * ModeLocalization.adOp e y :=
  VertexAlgebraTools.lie_mul_eq e x y

/-- A partial evaluation in the second factor commutes with the modes of `a ⊗ |0⟩`. -/
theorem W1Infinity.BRST.Hook.rightContract_prod_inl {K V W : Type*} [Field K] [Algebra ℚ K] [AddCommGroup V]
    [Module K V] [VertexSuperAlgebra K V] [AddCommGroup W] [Module K W] [VertexSuperAlgebra K W] (lam : W →ₗ[K] K)
    (a : V) (n : ℤ) (t : V ⊗[K] W) :
    evalSnd lam (prod (𝕜 := K) n (a ⊗ₜ[K] vac (𝕜 := K)) t) = prod (𝕜 := K) n a (evalSnd lam t) :=
  VertexAlgebraTools.evalSnd_prod_inl lam a n t

/-- The vacuum expectation value of the vacuum is one. -/
theorem W1Infinity.BRST.voaCounit_vac {K G : Type*} [Field K] [Algebra ℚ K] {D : LinearOPE K G} (h : D.IsLie) :
    voaVacExp h (LinearOPE.Voa.vac D) = 1 := voaVacExp_vac h

/-- If only `x = 0` is orthogonal to all vectors `F w`, some of these vectors have a nonzero determinant. -/
theorem W1Infinity.exists_det_ne_zero {K I W : Type*} [Field K] [Fintype I] [DecidableEq I] (F : W → I → K)
    (h : ∀ x : I → K, (∀ w, ∑ i, F w i * x i = 0) → x = 0) : ∃ c : I → W, (Matrix.of fun i j => F (c i) j).det ≠ 0 :=
  VertexAlgebraTools.exists_det_ne_zero F h
