module

public import VertexAlgebraTools.Constructions.Transfer
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# Specialization of the base ring for vertex algebras with a basis

Let `β →₀ A` carry a vertex algebra structure over `A`. For a ring homomorphism `σ : A → R` the module `β →₀ R` inherits
a vertex algebra structure over `R` (`VertexAlgebraTools.VertexAlgebra.specialize`), whose products of basis vectors are
the images of those over `A`.

*Sources.* G. Mason, arXiv:1707.00328, section 6.2; A. R. Linshaw, arXiv:1710.02275, section 4.1.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra

variable {A R β : Type*} [CommRing A] [Algebra ℚ A] [CommRing R] [Algebra ℚ R] (σ : A →+* R)

variable (β) in
omit [Algebra ℚ A] [Algebra ℚ R] in
/-- The coefficientwise map. -/
def specMap : (β →₀ A) →ₛₗ[σ] (β →₀ R) where
  toFun x := x.mapRange σ (map_zero σ)
  map_add' x y := Finsupp.mapRange_add (hf := map_zero σ) (map_add σ) x y
  map_smul' c x := by
    ext m
    exact map_mul σ c (x m)

omit [Algebra ℚ A] [Algebra ℚ R] in
@[simp] theorem specMap_apply (x : β →₀ A) (m : β) : specMap β σ x m = σ (x m) := rfl

omit [Algebra ℚ A] [Algebra ℚ R] in
@[simp] theorem specMap_single (m : β) (c : A) :
    specMap β σ (Finsupp.single m c) = Finsupp.single m (σ c) :=
  Finsupp.mapRange_single (hf := map_zero σ)

omit [Algebra ℚ A] [Algebra ℚ R] in
theorem span_specMap : Submodule.span R (Set.range (specMap β σ)) = ⊤ := by
  refine top_unique ?_
  rw [← (Finsupp.basisSingleOne (R := R) (ι := β)).span_eq]
  refine Submodule.span_mono ?_
  rintro _ ⟨m, rfl⟩
  exact ⟨Finsupp.single m 1, by rw [specMap_single, map_one, Finsupp.coe_basisSingleOne]⟩

variable [VertexAlgebra A (β →₀ A)]

/-- The products after specialization. -/
def specProd (n : ℤ) : (β →₀ R) →ₗ[R] (β →₀ R) →ₗ[R] (β →₀ R) :=
  Finsupp.basisSingleOne.constr R fun m₁ => Finsupp.basisSingleOne.constr R fun m₂ =>
    specMap β σ (prod (𝕜 := A) n (Finsupp.single m₁ 1) (Finsupp.single m₂ 1))

omit [Algebra ℚ R] in
theorem specProd_single (n : ℤ) (m₁ m₂ : β) :
    specProd σ n (Finsupp.single m₁ 1) (Finsupp.single m₂ 1) =
      specMap β σ (prod (𝕜 := A) n (Finsupp.single m₁ 1) (Finsupp.single m₂ 1)) := by
  have h : ∀ m : β, (Finsupp.single m (1 : R)) = Finsupp.basisSingleOne m := fun m => by
    rw [Finsupp.coe_basisSingleOne]
  unfold specProd
  rw [h m₁, h m₂, Module.Basis.constr_basis, Module.Basis.constr_basis]

omit [Algebra ℚ R] in
theorem specProd_specMap (n : ℤ) (x y : β →₀ A) :
    specProd σ n (specMap β σ x) (specMap β σ y) = specMap β σ (prod (𝕜 := A) n x y) := by
  have hsingle : ∀ (m : β) (c : A), Finsupp.single m c = c • Finsupp.single m (1 : A) := by
    intro m c; rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  have h1 : ∀ m : β, specMap β σ (Finsupp.single m 1) = Finsupp.single m (1 : R) := fun m => by
    rw [specMap_single, map_one]
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add f g hf hg => simp only [map_add, LinearMap.add_apply, hf, hg]
  | single m₁ c₁ =>
    induction y using Finsupp.induction_linear with
    | zero => simp only [map_zero]
    | add f g hf hg => simp only [map_add, hf, hg]
    | single m₂ c₂ =>
      rw [hsingle m₁, hsingle m₂]
      simp only [map_smulₛₗ, LinearMap.smul_apply, h1, specProd_single, RingHom.id_apply]

/-- The vertex algebra structure after specialization. -/
@[instance_reducible]
def VertexAlgebra.specialize : VertexAlgebra R (β →₀ R) :=
  VertexAlgebra.ofSpanning (specMap β σ) (span_specMap σ) (specProd σ) (specProd_specMap σ)

theorem specMap_isVertexHom :
    letI := VertexAlgebra.specialize (β := β) σ
    IsVertexHom (specMap β σ) :=
  VertexAlgebra.ofSpanning_isVertexHom (specMap β σ) (span_specMap σ) (specProd σ) (specProd_specMap σ)

end VertexAlgebraTools
