module

public import Mathlib.Algebra.Algebra.Subalgebra.MulOpposite
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# Multiplication of subalgebras over their intersection

Suppose Y is free as a right B-module on a family in A containing the
unit. If the same family spans A over a common subalgebra C, taking
the unit coefficient identifies the intersection with C. Expanding in
the right basis then inverts multiplication on the balanced product.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.BalancedProduct

open TensorProduct

variable {R Y I : Type*} [CommRing R] [Ring Y] [Algebra R Y] {A B C : Subalgebra R Y}
  (hA : C ≤ A) (hB : C ≤ B)

/-- Relations balancing the two factors over their common subalgebra. -/
def relations : Submodule R (A ⊗[R] B) :=
  Submodule.span R {t | ∃ (a : A) (b : B) (c : C),
    (a * Subalgebra.inclusion hA c) ⊗ₜ[R] b - a ⊗ₜ[R] (Subalgebra.inclusion hB c * b) = t}

/-- Tensor product balanced over a possibly noncommutative subalgebra. -/
abbrev Tensor := (A ⊗[R] B) ⧸ relations hA hB

/-- Class of an elementary tensor. -/
def pair (a : A) (b : B) : Tensor hA hB := (relations hA hB).mkQ (a ⊗ₜ[R] b)

/-- A factor in C can be moved to the right. -/
theorem balance (a : A) (b : B) (c : C) :
    pair hA hB (a * Subalgebra.inclusion hA c) b = pair hA hB a (Subalgebra.inclusion hB c * b) := by
  rw [pair, pair, ← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, Submodule.ker_mkQ]
  exact Submodule.subset_span ⟨a, b, c, rfl⟩

/-- Multiplication as a bilinear map. -/
def product (A B : Subalgebra R Y) : A →ₗ[R] B →ₗ[R] Y :=
  ((LinearMap.mul R Y).comp A.val.toLinearMap).compl₂ B.val.toLinearMap

/-- Multiplication descends to the balanced product. -/
def multiply : Tensor hA hB →ₗ[R] Y :=
  (relations hA hB).liftQ (TensorProduct.lift (product A B)) (by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, b, c, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, TensorProduct.lift.tmul, TensorProduct.lift.tmul]
    exact sub_eq_zero.mpr (mul_assoc (a : Y) (c : Y) (b : Y)))

/-- Multiplication on a pure tensor. -/
@[simp] theorem multiply_pair (a : A) (b : B) : multiply hA hB (pair hA hB a b) = (a : Y) * b := rfl

variable (w : Module.Basis I B.op Y)

/-- Coordinates of a single right multiple. -/
theorem repr_mul (i : I) (b : B) :
    w.repr (w i * (b : Y)) = Finsupp.single i (B.linearEquivOp b) := by
  change w.repr (B.linearEquivOp b • w i) = _
  rw [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- The products of a family with elements of C, as a subspace. -/
def rightSpan (u : I → Y) (C : Subalgebra R Y) : Submodule R Y :=
  Submodule.span R {x | ∃ (i : I) (c : C), u i * (c : Y) = x}

include hA hB in
/-- Taking the coordinate of the unit recovers the whole intersection. -/
theorem inf_eq (i : I) (hi : w i = 1) (h : A.toSubmodule ≤ rightSpan w C) : A ⊓ B = C := by
  classical
  refine le_antisymm (fun x hx => ?_) (le_inf hA hB)
  let f : Y →ₗ[R] Y := B.val.toLinearMap ∘ₗ B.linearEquivOp.symm.toLinearMap ∘ₗ (w.coord i).restrictScalars R
  have hf (j : I) (b : B) : f (w j * b) = if j = i then (b : Y) else 0 := by
    change (B.linearEquivOp.symm (w.repr (w j * b) i) : Y) = _
    rw [repr_mul, Finsupp.single_apply]
    split <;> simp
  have hc : rightSpan w C ≤ C.toSubmodule.comap f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, c, rfl⟩
    change f (w j * (Subalgebra.inclusion hB c : Y)) ∈ C
    rw [hf]
    split
    · exact c.property
    · exact zero_mem _
  have he : f x = x := by simpa [hi] using hf i ⟨x, hx.2⟩
  exact he ▸ (show f x ∈ C from hc (h hx.1))

variable (hw : ∀ i, w i ∈ A)

/-- Lift the right coordinates to the balanced tensor product. -/
def expand (hw : ∀ i, w i ∈ A) : Y →ₗ[R] Tensor hA hB :=
  (Finsupp.lsum R fun i =>
    (relations hA hB).mkQ ∘ₗ TensorProduct.mk R A B ⟨w i, hw i⟩ ∘ₗ B.linearEquivOp.symm.toLinearMap) ∘ₗ
    w.repr.toLinearMap.restrictScalars R

/-- The expansion of an individual right multiple is an elementary tensor. -/
theorem expand_mul (i : I) (b : B) :
    expand hA hB w hw (w i * b) = pair hA hB ⟨w i, hw i⟩ b := by
  rw [expand, LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearEquiv.coe_coe, repr_mul,
    Finsupp.lsum_single]
  rfl

/-- Multiplication returns the original vector after expanding in the right basis. -/
theorem multiply_expand (x : Y) : multiply hA hB (expand hA hB w hw x) = x := by
  obtain ⟨c, rfl⟩ := w.repr.symm.surjective x
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => rw [map_add, map_add, map_add, hc, hd]
  | single i b =>
    obtain ⟨b, rfl⟩ := B.linearEquivOp.surjective b
    rw [← repr_mul, LinearEquiv.symm_apply_apply, expand_mul, multiply_pair]

/-- Moving the common coefficients across the tensor proves the other composite. -/
theorem expand_multiply (h : A.toSubmodule ≤ rightSpan w C) (t : Tensor hA hB) :
    expand hA hB w hw (multiply hA hB t) = t := by
  have sub : rightSpan w C ≤ A.toSubmodule := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, c, rfl⟩
    exact A.mul_mem (hw i) (hA c.property)
  have he (b : B) (x : Y) (hx : x ∈ rightSpan w C) :
      ∀ hxA : x ∈ A, expand hA hB w hw (x*b) = pair hA hB ⟨x, hxA⟩ b := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, c, rfl⟩ := hx
      intro hxA
      rw [mul_assoc]
      change expand hA hB w hw (w i * ((Subalgebra.inclusion hB c * b : B) : Y)) =
        pair hA hB (⟨w i, hw i⟩ * Subalgebra.inclusion hA c) b
      rw [expand_mul, balance]
    | zero =>
      intro hz
      change expand hA hB w hw (0*b) = pair hA hB 0 b
      rw [zero_mul, map_zero, pair, zero_tmul, map_zero]
    | add x y hx hy ih ik =>
      intro hxy
      rw [add_mul, map_add, ih (sub hx), ik (sub hy)]
      change _ = pair hA hB (⟨x, sub hx⟩ + ⟨y, sub hy⟩) b
      rw [pair, pair, pair, add_tmul, map_add]
    | smul r x hx ih =>
      intro hr
      rw [smul_mul_assoc, map_smul, ih (sub hx)]
      change _ = pair hA hB (r • (⟨x, sub hx⟩ : A)) b
      rw [pair, pair, ← smul_tmul', map_smul]
  obtain ⟨t, rfl⟩ := (relations hA hB).mkQ_surjective t
  induction t using TensorProduct.inductionOn with
  | tmul a b => exact he b a (h a.property) a.property
  | add s t hs ht => rw [map_add, map_add, map_add, hs, ht]

include hw in
/-- A right basis spanning the first factor over the overlap gives a bijection. -/
theorem multiply_bijective (h : A.toSubmodule ≤ rightSpan w C) : Function.Bijective (multiply hA hB) :=
  ⟨Function.LeftInverse.injective (expand_multiply hA hB w hw h),
    Function.RightInverse.surjective (multiply_expand hA hB w hw)⟩

end VertexAlgebraTools.BalancedProduct
