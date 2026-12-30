module

public import VertexAlgebraTools.Basic.EvenAlgebras

/-!
# The commutant of a vector

Let `V` be an even vertex algebra, and let `a ∈ V`.

* `commutantOf R a`: the vectors `v` with `a₍ₙ₎v = 0` for all `n ≥ 0` form a vertex subalgebra, the commutant of `a`
  (`mem_commutantOf`).
* `prod_nonneg_symm`: this relation between `a` and `v` is symmetric.
* `instVertexAlgebraSub`: a vertex subalgebra of `V` is again an even vertex algebra.

The commutant of a set of vectors of a vertex superalgebra is `commutantSubalgebra` in
`VertexAlgebraTools.Basic.Homomorphisms`.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-! ### Commuting vectors -/

section Mul

variable {V : Type*} [AddCommGroup V] [Module R V] [VertexAlgebra R V]

/-- Commutativity is symmetric. -/
theorem prod_nonneg_symm {a b : V} (h : ∀ n : ℕ, prod (𝕜 := R) (n : ℤ) a b = 0) (n : ℕ) :
    prod (𝕜 := R) (n : ℤ) b a = 0 := by
  rw [skew_formula]
  refine finiteSum_eq_zero fun j => ?_
  have e : (n : ℤ) + j = ((n + j : ℕ) : ℤ) := by push_cast; rfl
  rw [e, h, iterate_map_zero, smul_zero]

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
  T_mem' hx := prod_T_right_of_killed hx
  prod_mem' m x y hx hy n := by
    rw [modes_comm (a := a) (b := x) hx, hy n, map_zero]

/-- Membership in the commutant is the vanishing of the nonnegative products. -/
theorem mem_commutantOf {a v : V} :
    v ∈ (commutantOf R a).carrier ↔ ∀ n : ℕ, prod (𝕜 := R) (n : ℤ) a v = 0 := Iff.rfl

end Commutant

end VertexAlgebraTools
