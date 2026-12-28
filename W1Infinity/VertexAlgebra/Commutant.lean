module

public import W1Infinity.VertexAlgebra.Tensor

import Mathlib.Tactic.Ring

/-!
# Commuting images of vertex algebras

A commuting pair of homomorphisms into a vertex algebra induces a homomorphism from the
tensor product by the normally ordered product. The vectors commuting with a given vector
form a vertex subalgebra.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.VOA VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact
open scoped TensorProduct

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-! ### Commuting homomorphisms -/

section Mul

variable {U W V : Type*} [AddCommGroup U] [Module R U] [VertexAlgebra R U] [AddCommGroup W]
  [Module R W] [VertexAlgebra R W] [AddCommGroup V] [Module R V] [VertexAlgebra R V]

/-- Commutativity is symmetric. -/
theorem prod_nonneg_symm {a b : V} (h : ∀ n : ℕ, prod (𝕜 := R) (n : ℤ) a b = 0) (n : ℕ) :
    prod (𝕜 := R) (n : ℤ) b a = 0 := by
  rw [skew_formula]
  refine finiteSum_eq_zero fun j => ?_
  have e : (n : ℤ) + j = ((n + j : ℕ) : ℤ) := by push_cast; rfl
  have h0 : ∀ k : ℕ, ((T (𝕜 := R))^[k]) (0 : V) = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, map_zero]
  rw [e, h, h0, smul_zero]

variable (f : VertexAlgHom R U V) (g : VertexAlgHom R W V)
  (h : ∀ (u : U) (w : W) (n : ℕ), prod (𝕜 := R) (n : ℤ) (f u) (g w) = 0)

/-- The linear map `u ⊗ w ↦ f(u)₍₋₁₎g(w)`. -/
def mulLinear : U ⊗[R] W →ₗ[R] V :=
  TensorProduct.lift (((prod (𝕜 := R) (V := V) (-1)).compl₂ g.toLinearMap).comp f.toLinearMap)

/-- On pure tensors the multiplication map takes the normally ordered product. -/
theorem mulLinear_tmul (u : U) (w : W) :
    mulLinear f g (u ⊗ₜ w) = prod (𝕜 := R) (-1) (f u) (g w) := rfl

include h in
/-- Multiplication respects every product when the two images commute. -/
theorem mulLinear_isVertexHom : IsVertexHom (mulLinear f g) := by
  refine isVertexHom_of_tensor ?_ (fun n a c d => ?_) fun n b d c => ?_
  · rw [mulLinear_tmul, VertexAlgHom.map_vac, VertexAlgHom.map_vac, vac_neg_one]
  · -- `(f a ₍ₙ₎ f c)₍₋₁₎ g d = f a ₍ₙ₎ (f c ₍₋₁₎ g d)`
    rw [mulLinear_tmul, mulLinear_tmul, mulLinear_tmul, VertexAlgHom.map_vac, prod_neg_one_vac,
      VertexAlgHom.map_prod, iterate_formula]
    have hN : ∀ j : ℕ, 1 ≤ j → ((-1 : R) ^ j * genChoose (n : R) j) •
        (prod (𝕜 := R) (n - j) (f a) (prod (𝕜 := R) (-1 + j) (f c) (g d)) -
          intSign R n • prod (𝕜 := R) (-1 + n - j) (f c) (prod (𝕜 := R) j (f a) (g d))) = 0 := by
      intro j hj
      have e : (-1 : ℤ) + j = ((j - 1 : ℕ) : ℤ) := by omega
      rw [e, h, h, map_zero, map_zero, smul_zero, sub_zero, smul_zero]
    rw [finiteSum_eq_sum_range hN, Finset.sum_range_one, h, map_zero, smul_zero, sub_zero, pow_zero,
      genChoose_zero_right, mul_one, one_smul, Nat.cast_zero, sub_zero, add_zero]
  · -- the modes of `g b` commute with those of `f c`
    rw [mulLinear_tmul, mulLinear_tmul, mulLinear_tmul, VertexAlgHom.map_vac, vac_neg_one,
      VertexAlgHom.map_prod, comm_formula (g b) (f c) (g d) n (-1), finiteSum_eq_zero fun j => ?_,
      add_zero]
    rw [prod_nonneg_symm (h c b), map_zero, LinearMap.zero_apply, smul_zero]

/-- Two homomorphisms with commuting images define a homomorphism on the tensor product. -/
def mulHom : VertexAlgHom R (U ⊗[R] W) V := (mulLinear_isVertexHom f g h).toHom

/-- The value of the induced homomorphism on a pure tensor. -/
theorem mulHom_tmul (u : U) (w : W) :
    mulHom f g h (u ⊗ₜ w) = prod (𝕜 := R) (-1) (f u) (g w) := rfl

end Mul

/-! ### The commutant of a vector -/

section Commutant

variable {V : Type*} [AddCommGroup V] [Module R V] [VertexAlgebra R V]

/-- A vertex subalgebra of an even vertex algebra is an even vertex algebra. -/
instance instVertexAlgebraSub (S : VertexSubalgebra R V) : VertexAlgebra R S.carrier where
  odd_eq_zero a := Subtype.ext (VertexAlgebra.odd_eq_zero a.1)

variable (R) in
/-- The vectors that commute with `a`. -/
def commutantOf (a : V) : VertexSubalgebra R V where
  carrier :=
    { carrier := {v | ∀ n : ℕ, prod (𝕜 := R) (n : ℤ) a v = 0}
      add_mem' := fun hx hy n => by rw [map_add, hx n, hy n, add_zero]
      zero_mem' := fun n => map_zero _
      smul_mem' := fun c x hx n => by rw [map_smul, hx n, smul_zero] }
  proj_mem' p x hx := by
    cases p
    · rw [VertexAlgebra.proj_even_eq]; exact hx
    · rw [VertexAlgebra.odd_eq_zero]; exact zero_mem _
  vac_mem' n := prod_vac_nonneg _ _ (Int.natCast_nonneg n)
  T_mem' {x} hx n := by
    rw [prod_T_right, hx n, map_zero, zero_add]
    cases n with
    | zero => rw [Nat.cast_zero, Int.cast_zero, zero_smul]
    | succ n =>
      have e : ((n + 1 : ℕ) : ℤ) - 1 = n := by push_cast; ring
      rw [e, hx n, smul_zero]
  prod_mem' m x y hx hy n := by
    rw [modes_comm (a := a) (b := x) hx, hy n, map_zero]

/-- Membership in the commutant is the vanishing of the nonnegative products. -/
theorem mem_commutantOf {a v : V} :
    v ∈ (commutantOf R a).carrier ↔ ∀ n : ℕ, prod (𝕜 := R) (n : ℤ) a v = 0 := Iff.rfl

end Commutant

end W1Infinity
