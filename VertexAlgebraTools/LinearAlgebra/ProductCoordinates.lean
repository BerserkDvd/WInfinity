module

public import VertexAlgebraTools.LinearAlgebra.ProductBasis
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Taking a coordinate of a product basis

If a right basis and a product basis have the same left factors, the
right factors form a basis of the subalgebra. For a polynomial extension,
a basis indexed by powers of the variable descends to the coefficient
algebra by evaluation at any scalar.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

variable {R Y I J : Type*} [CommRing R] [Ring Y] [Algebra R Y]

/-- Project a product basis onto one coordinate of a right basis. -/
theorem basis_of_right_products (A : Subalgebra R Y) (u : Module.Basis I A.op Y)
    (i₀ : I) (v : J → A) (b : Module.Basis (I × J) R Y) (h : ∀ i j, b (i, j) = u i * v j) :
    ∃ w : Module.Basis J R A, ∀ j, w j = v j := by
  classical
  let c := A.linearEquivOp.symm.toLinearMap.comp ((u.coord i₀).restrictScalars R)
  have hc (i : I) (x : A) : c (u i * x) = if i = i₀ then x else 0 := by
    change A.linearEquivOp.symm ((u.coord i₀) (A.linearEquivOp x • u i)) = _
    rw [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    split <;> simp only [smul_eq_mul, mul_one, mul_zero, LinearEquiv.symm_apply_apply, map_zero]
  have hs : ⊤ ≤ Submodule.span R (Set.range v) := by
    intro x _
    have he : c (u i₀ * x) = x := by rw [hc, ite_eq_left_iff]; simp
    rw [← he]
    have hx : u i₀ * x ∈ Submodule.span R (Set.range b) := by rw [b.span_eq]; trivial
    refine (show Submodule.map c (Submodule.span R (Set.range b)) ≤ Submodule.span R (Set.range v)
      from ?_) (Submodule.mem_map_of_mem hx)
    rw [Submodule.map_span, ← Set.range_comp]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i, j⟩, rfl⟩
    rw [Function.comp_apply, h, hc]
    split
    · exact Submodule.subset_span ⟨_, rfl⟩
    · exact zero_mem _
  have hl : LinearIndependent R v := by
    let f := (Algebra.lmul R Y (u i₀)).comp A.val.toLinearMap
    apply LinearIndependent.of_comp f
    have he : f ∘ v = b ∘ (fun j => (i₀, j)) := funext fun j => (h i₀ j).symm
    rw [he]
    exact b.linearIndependent.comp _ (fun _ _ h => congrArg Prod.snd h)
  exact ⟨Module.Basis.mk hl hs, fun j => Module.Basis.mk_apply _ _ j⟩

open Polynomial

/-- Evaluate a basis consisting of powers of X times a fixed family at any scalar. -/
theorem basis_of_polynomial_products (v : J → Polynomial Y) (b : Module.Basis (ℕ × J) R (Polynomial Y))
    (h : ∀ n j, b (n, j) = X^n * v j) (q : Polynomial Y →ₐ[R] Y)
    (hc : ∀ y, q (C y) = y) (z : R) (hx : q X = algebraMap R _ z) :
    ∃ w : Module.Basis J R Y, ∀ j, w j = q (v j) := by
  let L := b.constr R (fun i => z^i.1 • Finsupp.single i.2 (1:R))
  have hv (j : J) : L (v j) = Finsupp.single j 1 := by
    have he := b.constr_basis R (fun i => z^i.1 • Finsupp.single i.2 (1:R)) (0, j)
    simpa only [h, pow_zero, one_mul, one_smul] using he
  have hl (f : Polynomial Y) : L (X*f) = z • L f := by
    have he : L.comp (Algebra.lmul R (Polynomial Y) X) = z • L := by
      apply b.ext
      rintro ⟨n, j⟩
      rw [LinearMap.comp_apply, Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', LinearMap.smul_apply]
      rw [show X*b (n, j) = b (n+1, j) by rw [h, h, pow_succ', mul_assoc]]
      simp only [L, Module.Basis.constr_basis, pow_succ', mul_smul]
    exact LinearMap.congr_fun he f
  let D := L.comp (Polynomial.CAlgHom (R := R) (A := Y)).toLinearMap
  have hd (f : Polynomial Y) : D (q f) = L f := by
    induction f using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
    | monomial n y =>
      rw [← C_mul_X_pow_eq_monomial, (commute_X_pow _ _).symm.eq]
      induction n with
      | zero => rw [pow_zero, one_mul, hc]; rfl
      | succ n ih =>
        rw [pow_succ', mul_assoc, hl, map_mul q X, hx, ← Algebra.smul_def, map_smul, ih]
  have hi : LinearIndependent R (q ∘ v) := by
    apply LinearIndependent.of_comp D
    rw [show D ∘ (q ∘ v) = (fun i => Finsupp.single i (1:R)) by
      ext1 j; exact (hd (v j)).trans (hv j)]
    exact Finsupp.linearIndependent_single_one R J
  have hs : ⊤ ≤ Submodule.span R (Set.range (q ∘ v)) := by
    intro y _
    have hy : C y ∈ Submodule.span R (Set.range b) := by rw [b.span_eq]; trivial
    rw [← hc y]
    refine (show Submodule.map q.toLinearMap (Submodule.span R (Set.range b)) ≤
      Submodule.span R (Set.range (q ∘ v)) from ?_) (Submodule.mem_map_of_mem hy)
    rw [Submodule.map_span, ← Set.range_comp]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨n, j⟩, rfl⟩
    change q (b (n, j)) ∈ _
    rw [h, map_mul, map_pow, hx, ← map_pow, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  exact ⟨Module.Basis.mk hi hs, fun j => Module.Basis.mk_apply _ _ j⟩

end VertexAlgebraTools
