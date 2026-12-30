module

public import VertexAlgebraTools.Constructions.Commutants

/-!
# Elementary symmetric polynomials in the fields of a list

Let `V` be an even vertex algebra over a commutative `ℚ`-algebra `R`. For a list `l` of vectors and `p ∈ R` the vector
`esymField p l s` is the elementary symmetric polynomial of degree `s` in the fields of the list, with a factor `p` for
each field. The products are normally ordered from the right, `a₍₋₁₎(b₍₋₁₎(⋯))`. So the generating function
`∑ₛ esymField p l s tˢ` is the normally ordered product of the factors `1 + p t a`, `a ∈ l`.

* `map_esymField`: homomorphisms preserve these vectors.
* `esymField_mem_commutant`: if all fields of the list commute with a field, then so do the symmetric polynomials.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V]

/-- The elementary symmetric polynomials in the fields of a list, with normally ordered products and a factor `p` for
each field. -/
def esymField (p : R) : List V → ℕ → V
  | _, 0 => vac (𝕜 := R)
  | [], _ + 1 => 0
  | a :: l, s + 1 => p • prod (𝕜 := R) (-1) a (esymField p l s) + esymField p l (s + 1)

/-- The polynomial of degree zero is the vacuum. -/
theorem esymField_zero (p : R) (l : List V) : esymField p l 0 = vac (𝕜 := R) := by cases l <;> rfl

/-- If the fields of the list commute with `a`, then so do the elementary symmetric polynomials. -/
theorem esymField_mem_commutant (p : R) {a : V} : ∀ {l : List V},
    (∀ b ∈ l, ∀ k : ℕ, prod (𝕜 := R) (k : ℤ) a b = 0) → ∀ s, esymField p l s ∈ (commutantOf R a).carrier
  | l, _, 0 => by rw [esymField_zero]; exact (commutantOf R a).vac_mem'
  | [], _, _ + 1 => zero_mem _
  | b :: l, h, s + 1 => by
    have hl := fun c hc => h c (List.mem_cons_of_mem b hc)
    exact add_mem (Submodule.smul_mem _ _ ((commutantOf R a).prod_mem' _ (h b List.mem_cons_self)
      (esymField_mem_commutant p hl s))) (esymField_mem_commutant p hl (s + 1))

/-- Homomorphisms preserve the elementary symmetric polynomials. -/
theorem map_esymField {W : Type*} [AddCommGroup W] [Module R W] [VertexAlgebra R W] (φ : VertexAlgHom R V W)
    (p : R) : ∀ (l : List V) (s : ℕ), φ (esymField p l s) = esymField p (l.map φ) s
  | l, 0 => by rw [esymField_zero, esymField_zero, VertexAlgHom.map_vac]
  | [], _ + 1 => map_zero φ
  | a :: l, s + 1 => by
    rw [List.map_cons, esymField, esymField, map_add, map_smul, VertexAlgHom.map_prod, map_esymField φ p l,
      map_esymField φ p l]

end VertexAlgebraTools
