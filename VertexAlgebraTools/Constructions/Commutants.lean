module

public import VertexAlgebraTools.Basic.SuperLowPoles
public import VertexAlgebraTools.Basic.EvenAlgebras

/-!
# The commutant of a vector

Two vectors `a` and `b` of a vertex superalgebra `V` commute, if `a₍ₙ₎b = 0` for all `n ≥ 0`.

For vectors that are even or odd this relation is symmetric (`super_prod_nonneg_symm` in
`VertexAlgebraTools.Basic.SuperLowPoles`), and the modes of `a` and `b` commute up to the sign `(-1)^{|a||b|}`
(`super_modes_comm` there).

* `superCommutantOf R a ha`: let `a` be even or odd. The vectors `v` with `a₍ₙ₎v = 0` for all `n ≥ 0` form a vertex
  subalgebra, the commutant of `a` (`mem_superCommutantOf`). For algebras without odd vectors this is `commutantOf R a`
  (`mem_commutantOf`).

The commutant of a set of vectors of a vertex superalgebra is `commutantSubalgebra` in
`VertexAlgebraTools.Basic.Homomorphisms`.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-! ### The commutant -/

section Super

variable {V : Type*} [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V]

/-- The modes of a vector `a` of the parity `q` map the even and the odd part of `x` to the parts of `a₍ₙ₎x` of the
corresponding parity. -/
theorem proj_prod_of_homogeneous {q : Parity} {a : V} (ha : proj (𝕜 := R) q a = a) (n : ℤ) (p : Parity) (x : V) :
    proj (𝕜 := R) (q + p) (prod (𝕜 := R) n a x) = prod (𝕜 := R) n a (proj (𝕜 := R) p x) := by
  have h : ∀ r, proj (𝕜 := R) (q + p) (prod (𝕜 := R) n a (proj (𝕜 := R) r x)) =
      if p = r then prod (𝕜 := R) n a (proj (𝕜 := R) p x) else 0 := fun r => by
    split_ifs with e
    · rw [← e, isHomog_prod n ha (proj_self p x)]
    · refine proj_eq_zero_of_homog (fun e' => e ?_) (isHomog_prod n ha (proj_self r x))
      revert e'
      cases p <;> cases q <;> cases r <;> decide
  conv_lhs => rw [← proj_add (𝕜 := R) x, map_add, map_add, h, h]
  cases p <;> simp

variable (R) in
/-- **The commutant of a vector** `a` that is even or odd: the vertex subalgebra of the vectors `v` with `a₍ₙ₎v = 0` for
all `n ≥ 0`. -/
def superCommutantOf (a : V) (ha : ∃ q, proj (𝕜 := R) q a = a) : VertexSubalgebra R V where
  carrier :=
    { carrier := {v | ∀ n : ℕ, prod (𝕜 := R) (n : ℤ) a v = 0}
      add_mem' := fun hx hy n => by rw [map_add, hx n, hy n, add_zero]
      zero_mem' := fun n => map_zero _
      smul_mem' := fun c x hx n => by rw [map_smul, hx n, smul_zero] }
  proj_mem' p x hx n := by
    obtain ⟨q, hq⟩ := ha
    rw [← proj_prod_of_homogeneous hq, hx, map_zero]
  vac_mem' n := prod_vac_nonneg _ _ (Int.natCast_nonneg n)
  T_mem' hx := prod_T_right_of_killed hx
  prod_mem' m x y hx hy n := by
    obtain ⟨q, hq⟩ := ha
    -- the even and the odd part of `x` commute with `a` as well
    have h : ∀ p, prod (𝕜 := R) (n : ℤ) a (prod (𝕜 := R) m (proj (𝕜 := R) p x) y) = 0 := fun p => by
      rw [VertexAlgebraTools.super_modes_comm hq (proj_self p x) fun k => by rw [← proj_prod_of_homogeneous hq, hx,
        map_zero], hy n, map_zero, smul_zero]
    rw [← proj_add (𝕜 := R) x, map_add, LinearMap.add_apply, map_add, h, h, add_zero]

/-- Membership in the commutant is the vanishing of the nonnegative products. -/
theorem mem_superCommutantOf {a : V} {ha : ∃ q, proj (𝕜 := R) q a = a} {v : V} :
    v ∈ (superCommutantOf R a ha).carrier ↔ ∀ n : ℕ, prod (𝕜 := R) (n : ℤ) a v = 0 := Iff.rfl

end Super

/-! ### Algebras without odd vectors -/

section Commutant

variable {V : Type*} [AddCommGroup V] [Module R V] [VertexAlgebra R V]

/-- Commutativity is symmetric. -/
theorem prod_nonneg_symm {a b : V} (h : ∀ n : ℕ, prod (𝕜 := R) (n : ℤ) a b = 0) (n : ℕ) :
    prod (𝕜 := R) (n : ℤ) b a = 0 :=
  VertexAlgebraTools.super_prod_nonneg_symm (VertexAlgebra.proj_even_eq a) (VertexAlgebra.proj_even_eq b) h n

variable (R) in
/-- The vectors that commute with `a`. -/
def commutantOf (a : V) : VertexSubalgebra R V := superCommutantOf R a ⟨.even, VertexAlgebra.proj_even_eq a⟩

/-- Membership in the commutant is the vanishing of the nonnegative products. -/
theorem mem_commutantOf {a v : V} :
    v ∈ (commutantOf R a).carrier ↔ ∀ n : ℕ, prod (𝕜 := R) (n : ℤ) a v = 0 := Iff.rfl

end Commutant

end VertexAlgebraTools
