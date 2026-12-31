module

public import VertexAlgebraTools.Constructions.Transfer
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# Specialization of the base ring for vertex algebras with a basis

Let `β →₀ A` carry a vertex superalgebra structure over `A`. For a ring homomorphism `σ : A → R` the module `β →₀ R`
inherits a vertex superalgebra structure over `R`, whose products of basis vectors are the images of those over `A`.

* `VertexAlgebraTools.VertexSuperAlgebra.specialize`: the structure over `R`, if every basis vector is even or odd. The
  parities of the basis vectors are given by a function `par : β → Parity`, and they are the same over `R`.
* `VertexAlgebraTools.VertexAlgebra.specialize`: the case without odd vectors.

The coefficientwise map from `β →₀ A` to `β →₀ R` is a homomorphism (`specialize_isVertexHom`,
`specMap_isVertexHom`) and preserves the parity (`specialize_map_proj`).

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

/-! ### Products -/

section Products

variable [VertexSuperAlgebra A (β →₀ A)]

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

end Products

/-! ### Basis vectors that are even or odd -/

section Super

variable (R) in
omit [Algebra ℚ R] in
/-- The parity projections of `β →₀ R` for which the basis vector with the index `m` has the parity `par m`: the
projection to the parity `q` keeps the coefficients of the basis vectors of this parity. -/
def parityProj (par : β → Parity) (q : Parity) : (β →₀ R) →ₗ[R] (β →₀ R) where
  toFun := Finsupp.filter fun m => par m = q
  map_add' _ _ := Finsupp.filter_add
  map_smul' _ _ := Finsupp.filter_smul

omit [Algebra ℚ A] [Algebra ℚ R] in
/-- The coefficientwise map is compatible with the parity projections `parityProj`. -/
theorem specMap_parityProj (par : β → Parity) (q : Parity) (x : β →₀ A) :
    specMap β σ (parityProj A par q x) = parityProj R par q (specMap β σ x) := by
  ext m
  change σ (Finsupp.filter _ x m) = Finsupp.filter _ (specMap β σ x) m
  rw [Finsupp.filter_apply, Finsupp.filter_apply, apply_ite σ, map_zero, specMap_apply]

omit [Algebra ℚ A] in
/-- Let `φ` be a semilinear map from `β →₀ A` to a vertex superalgebra over `R`. If the image of the basis vector with
the index `m` has the parity `par m`, for every `m`, then `φ` carries the projections `parityProj` to the parity
projections. -/
theorem map_parityProj {V : Type*} [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V] {σ : A →+* R}
    {par : β → Parity} {φ : (β →₀ A) →ₛₗ[σ] V}
    (h : ∀ m, proj (𝕜 := R) (par m) (φ (Finsupp.single m 1)) = φ (Finsupp.single m 1)) (q : Parity) (x : β →₀ A) :
    φ (parityProj A par q x) = proj (𝕜 := R) q (φ x) := by
  refine LinearMap.congr_fun (f := φ.comp (parityProj A par q)) (g := (proj (𝕜 := R) q).comp φ)
    (Finsupp.basisSingleOne.ext fun m => ?_) x
  rw [Finsupp.coe_basisSingleOne]
  change φ (Finsupp.filter (fun m => par m = q) (Finsupp.single m 1)) = proj (𝕜 := R) q (φ (Finsupp.single m 1))
  by_cases hm : par m = q
  · rw [Finsupp.filter_single_of_pos (fun m => par m = q) hm, ← hm, h]
  · rw [Finsupp.filter_single_of_neg (fun m => par m = q) hm, map_zero, proj_eq_zero_of_homog (Ne.symm hm) (h m)]

variable [VertexSuperAlgebra A (β →₀ A)] {par : β → Parity}
  (hpar : ∀ m, proj (𝕜 := A) (par m) (Finsupp.single m (1 : A)) = Finsupp.single m 1)

include hpar in
/-- If the basis vector with the index `m` has the parity `par m`, for every `m`, then the parity projections are
`parityProj`. -/
theorem proj_eq_parityProj (q : Parity) : proj (𝕜 := A) q = parityProj A par q :=
  LinearMap.ext fun x => (map_parityProj (φ := .id) hpar q x).symm

/-- The vertex superalgebra structure after specialization, if the basis vector with the index `m` has the parity
`par m`, for every `m`. -/
@[instance_reducible]
def VertexSuperAlgebra.specialize : VertexSuperAlgebra R (β →₀ R) :=
  ofSpanning (specMap β σ) (span_specMap σ) (specProd σ) (parityProj R par) (specProd_specMap σ) fun q x => by
    rw [proj_eq_parityProj hpar, specMap_parityProj]

/-- The coefficientwise map is a homomorphism. -/
theorem VertexSuperAlgebra.specialize_isVertexHom :
    letI := specialize σ hpar
    IsVertexHom (specMap β σ) :=
  ofSpanning_isVertexHom (specMap β σ) (span_specMap σ) (specProd σ) (parityProj R par) (specProd_specMap σ) _

/-- The coefficientwise map preserves the parity. -/
theorem VertexSuperAlgebra.specialize_map_proj :
    letI := specialize σ hpar
    ∀ (q : Parity) (x : β →₀ A), specMap β σ (proj (𝕜 := A) q x) = proj (𝕜 := R) q (specMap β σ x) :=
  ofSpanning_map_proj (specMap β σ) (span_specMap σ) (specProd σ) (parityProj R par) (specProd_specMap σ) _

end Super

/-! ### Algebras without odd vectors -/

section Even

variable [VertexAlgebra A (β →₀ A)]

/-- The vertex algebra structure after specialization. -/
@[instance_reducible]
def VertexAlgebra.specialize : VertexAlgebra R (β →₀ R) :=
  ofSpanning (specMap β σ) (span_specMap σ) (specProd σ) (specProd_specMap σ)

theorem specMap_isVertexHom :
    letI := VertexAlgebra.specialize (β := β) σ
    IsVertexHom (specMap β σ) :=
  VertexAlgebra.ofSpanning_isVertexHom (specMap β σ) (span_specMap σ) (specProd σ) (specProd_specMap σ)

end Even

end VertexAlgebraTools
