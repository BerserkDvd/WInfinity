module

public import VertexAlgebraTools.Basic.Locality
public import VertexAlgebraTools.Basic.EvenAlgebras

/-!
# The trivial vertex algebra

The base ring `R` is a vertex algebra (`instVertexAlgebraSelf`): the vacuum is `1`, and the only product that is not
zero is `x₍₋₁₎y = xy`. It is the target of the counits, that is, of the homomorphisms that map all generators to zero,
and the unit of the tensor product. A ring homomorphism is a semilinear homomorphism of the trivial vertex algebras
(`ringHom_isVertexHom`).
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra

section Trivial

variable {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]

variable (R) in
/-- **The trivial vertex algebra** `R`: the vacuum is `1`, `x₍₋₁₎y = xy`, and all other products vanish. The Borcherds
identity follows from locality: the only modes are the multiplications, and they commute. -/
instance instVertexAlgebraSelf : VertexAlgebra R R where
  toVertexSuperAlgebra := ofLocality
    { proj := fun p => if p = .even then LinearMap.id else 0
      proj_add := fun a => by simp
      proj_comp := fun p q a => by cases p <;> cases q <;> simp
      vac := 1
      proj_vac := by simp
      T := 0
      proj_T := fun p a => by simp
      T_vac := rfl
      prod := fun n => if n = -1 then LinearMap.mul R R else 0
      proj_prod := fun n p q a b => by cases p <;> cases q <;> simp [Parity.add_self]
      truncation := fun a b => ⟨0, fun n hn => by rw [ite_eq_right (by omega)]; rfl⟩
      vac_neg_one := fun b => by simp
      vac_prod_ne := fun n b h => by simp [h]
      prod_vac_neg_one := fun a => by simp
      prod_vac_nonneg := fun n a h => by rw [ite_eq_right (by omega)]; rfl
      prod_T_left := fun n a b => by
        by_cases h : n = 0
        · subst h; simp
        · rw [ite_eq_right (show ¬n - 1 = -1 by omega)]; simp
      T_prod := fun n a b => by simp
      locality := fun {p q a b} ha hb => ⟨0, fun m n c => by
        have h : a * (b * c) = Parity.koszulSign R p q * (b * (a * c)) := by
          cases p <;> cases q <;> simp at ha hb ⊢ <;> first | (subst ha; simp) | (subst hb; simp) | ring
        by_cases h1 : m = -1 <;> by_cases h2 : n = -1 <;> simp [h1, h2, h]⟩ }
  odd_eq_zero := fun a => by change (if Parity.odd = .even then LinearMap.id else 0 : R →ₗ[R] R) a = 0; simp

/-- The vacuum of the trivial vertex algebra. -/
theorem trivial_vac : vac (𝕜 := R) = (1 : R) := rfl

/-- The products of the trivial vertex algebra. -/
theorem trivial_prod (n : ℤ) (x y : R) : prod (𝕜 := R) n x y = if n = -1 then x * y else 0 := by
  change (if n = -1 then LinearMap.mul R R else 0) x y = _
  split_ifs <;> rfl

/-- A homomorphism of rings is a semilinear homomorphism of the trivial vertex algebras. -/
theorem ringHom_isVertexHom (f : R →+* S) : IsVertexHom f.toSemilinearMap where
  map_vac := map_one f
  map_prod n x y := by
    rw [trivial_prod, trivial_prod]
    change f _ = if n = -1 then f x * f y else 0
    split_ifs
    · exact map_mul f x y
    · exact map_zero f

end Trivial

end VertexAlgebraTools
