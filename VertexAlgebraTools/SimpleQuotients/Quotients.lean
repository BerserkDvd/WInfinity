module

public import VertexAlgebraTools.Constructions.Generators
public import VertexAlgebraTools.SimpleQuotients.NullVectors

import VertexAlgebraTools.Constructions.GeneratedImages
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Quotients of vertex algebras

* `VertexIdeal`, `VertexIdeal.Quotient`: the quotient of a vertex algebra by a two-sided ideal is a vertex algebra, and
  the projection is a homomorphism (`VertexIdeal.quot`). A homomorphism that vanishes on the ideal factors through it,
  in exactly one way (`VertexIdeal.existsUnique_hom`).
* `NullQuotient`: the quotient by the radical of a vacuum functional, that is, by the null vectors
  (`VertexAlgebraTools.SimpleQuotients.NullVectors`). The functional induces a functional on the quotient
  (`nullFunctional`), and for this functional the quotient has no null vectors (`nullQuotient_rad`).
* `vertexClosure_of_surjective`: the images of generators under a surjective homomorphism are generators.
* `exists_hom_of_ker_le`: **the homomorphism theorem.** Let `φ : V → W` be a surjective homomorphism. A homomorphism
  `V → U` whose kernel contains the kernel of `φ` factors through `φ`. If it is surjective and has the same kernel, then
  `W` and `U` are isomorphic (`exists_equiv_of_ker_eq`). An isomorphism descends to the quotients by corresponding
  ideals (`VertexIdeal.quotEquiv`).

The quotient by the null vectors is determined by the correlators of generators, see
`VertexAlgebraTools.exists_nullQuotient_equiv_of_sameCorrelators` in `VertexAlgebraTools.Correlators.Quotients`.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra

/-! ### Ideals and quotients -/

section Ideal

variable (R V : Type*) [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V]

/-- A two-sided ideal of a vertex algebra. -/
structure VertexIdeal where
  carrier : Submodule R V
  left : ∀ (n : ℤ) (a x : V), x ∈ carrier → prod (𝕜 := R) n a x ∈ carrier
  right : ∀ (n : ℤ) (x a : V), x ∈ carrier → prod (𝕜 := R) n x a ∈ carrier

variable {R V}

namespace VertexIdeal

variable (I : VertexIdeal R V)

/-- The quotient of a vertex algebra by an ideal. -/
def Quotient : Type _ := V ⧸ I.carrier

instance : AddCommGroup I.Quotient := inferInstanceAs (AddCommGroup (V ⧸ I.carrier))

instance : Module R I.Quotient := inferInstanceAs (Module R (V ⧸ I.carrier))

/-- The projection to the quotient, as a linear map. -/
def proj : V →ₗ[R] I.Quotient := I.carrier.mkQ

theorem proj_surjective : Function.Surjective I.proj := I.carrier.mkQ_surjective

theorem proj_eq_zero {x : V} : I.proj x = 0 ↔ x ∈ I.carrier := Submodule.Quotient.mk_eq_zero _

/-- The products of the quotient. -/
def quotProd (n : ℤ) : I.Quotient →ₗ[R] I.Quotient →ₗ[R] I.Quotient :=
  I.carrier.liftQ
    { toFun := fun a => I.carrier.liftQ (I.proj.comp (prod (𝕜 := R) n a)) fun x hx =>
        LinearMap.mem_ker.mpr (I.proj_eq_zero.mpr (I.left n a x hx))
      map_add' := fun a b => by
        refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
        change I.proj (prod (𝕜 := R) n (a + b) x) = I.proj (prod (𝕜 := R) n a x) + I.proj (prod (𝕜 := R) n b x)
        rw [map_add, LinearMap.add_apply, map_add]
      map_smul' := fun c a => by
        refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
        change I.proj (prod (𝕜 := R) n (c • a) x) = c • I.proj (prod (𝕜 := R) n a x)
        rw [map_smul, LinearMap.smul_apply, map_smul] }
    fun a ha => LinearMap.mem_ker.mpr (Submodule.linearMap_qext _ (LinearMap.ext fun x =>
      I.proj_eq_zero.mpr (I.right n a x ha)))

theorem quotProd_proj (n : ℤ) (a b : V) :
    I.quotProd n (I.proj a) (I.proj b) = I.proj (prod (𝕜 := R) n a b) := rfl

/-- The quotient of a vertex algebra by an ideal is a vertex algebra. -/
instance : VertexAlgebra R I.Quotient :=
  VertexAlgebra.ofSpanning (σ := RingHom.id R) I.proj
    (by rw [Set.range_eq_univ.mpr I.proj_surjective, Submodule.span_univ]) I.quotProd I.quotProd_proj

theorem proj_isVertexHom : IsVertexHom I.proj := ⟨rfl, fun _ _ _ => rfl⟩

/-- The projection to the quotient. -/
def quot : VertexAlgHom R V I.Quotient := I.proj_isVertexHom.toHom

theorem quot_surjective : Function.Surjective I.quot := I.proj_surjective

theorem quot_eq_zero {x : V} : I.quot x = 0 ↔ x ∈ I.carrier := I.proj_eq_zero

end VertexIdeal

end Ideal

/-- The images of generators under a surjective homomorphism are generators. -/
theorem vertexClosure_of_surjective {R V W ι : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V]
    [VertexAlgebra R V] [AddCommGroup W] [Module R W] [VertexAlgebra R W] {φ : VertexAlgHom R V W}
    (hφ : Function.Surjective φ) {g : ι → V} (hg : vertexClosure R (Set.range g) = ⊤) :
    vertexClosure R (Set.range fun i => φ (g i)) = ⊤ :=
  (VertexAlgebraTools.range_eq_vertexClosure (isVertexHom_of_hom φ) hg).symm.trans (LinearMap.range_eq_top.mpr hφ)

/-! ### The quotient by the null vectors -/

section Null

universe u v v' w

variable {R : Type u} {V : Type v} {W : Type v'} {ι : Type w} [CommRing R] [Algebra ℚ R]
  [AddCommGroup V] [Module R V] [VertexAlgebra R V] [AddCommGroup W] [Module R W] [VertexAlgebra R W]
  {χ : V →ₗ[R] R} {ω : W →ₗ[R] R} (hχ : ∀ v, χ (T (𝕜 := R) v) = 0) (hω : ∀ w, ω (T (𝕜 := R) w) = 0)

/-- The ideal of the null vectors of a vacuum functional. -/
def nullIdeal : VertexIdeal R V where
  carrier := rad χ
  left n a _ hx := prod_mem_rad_left hx a n
  right n _ a hx := prod_mem_rad_right hχ hx a n

/-- The quotient of a vertex algebra by the null vectors of a vacuum functional. -/
abbrev NullQuotient : Type _ := (nullIdeal hχ).Quotient

/-- The vacuum functional of the quotient. -/
def nullFunctional : NullQuotient hχ →ₗ[R] R :=
  (rad χ).liftQ χ fun _ hx => LinearMap.mem_ker.mpr (apply_eq_zero_of_mem_rad hx)

theorem nullFunctional_quot (x : V) : nullFunctional hχ ((nullIdeal hχ).quot x) = χ x := rfl

theorem nullFunctional_T (y : NullQuotient hχ) : nullFunctional hχ (T (𝕜 := R) y) = 0 := by
  obtain ⟨x, rfl⟩ := (nullIdeal hχ).quot_surjective y
  rw [← VertexAlgHom.map_T, nullFunctional_quot, hχ]

/-- **The quotient has no null vectors.** -/
theorem nullQuotient_rad {y : NullQuotient hχ} (hy : y ∈ rad (nullFunctional hχ)) : y = 0 := by
  obtain ⟨x, rfl⟩ := (nullIdeal hχ).quot_surjective y
  refine (nullIdeal hχ).quot_eq_zero.mpr fun b n => ?_
  have h := hy ((nullIdeal hχ).quot b) n
  rwa [← VertexAlgHom.map_prod, nullFunctional_quot] at h

end Null

/-! ### The homomorphism theorem -/

section Homomorphisms

variable {R V W U : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V]
  [AddCommGroup W] [Module R W] [VertexAlgebra R W] [AddCommGroup U] [Module R U] [VertexAlgebra R U]
  {φ : VertexAlgHom R V W} {χ : VertexAlgHom R V U}

/-- If `φ : V → W` is surjective and its kernel is contained in the kernel of `χ : V → U`, then `χ` factors through
`φ`. -/
theorem exists_hom_of_ker_le (hφ : Function.Surjective φ)
    (h : LinearMap.ker φ.toLinearMap ≤ LinearMap.ker χ.toLinearMap) :
    ∃ χ' : VertexAlgHom R W U, ∀ x, χ' (φ x) = χ x := by
  let L : W →ₗ[R] U := (LinearMap.ker φ.toLinearMap).liftQ χ.toLinearMap h ∘ₗ
    (φ.toLinearMap.quotKerEquivOfSurjective hφ).symm.toLinearMap
  have hL : ∀ x, L (φ x) = χ x := fun x => congrArg ((LinearMap.ker φ.toLinearMap).liftQ χ.toLinearMap h)
    (φ.toLinearMap.quotKerEquivRange_symm_apply_image x ⟨x, rfl⟩)
  refine ⟨IsVertexHom.toHom (φ := L) ⟨?_, fun n a b => ?_⟩, hL⟩
  · rw [← φ.map_vac, hL, χ.map_vac]
  · obtain ⟨x, rfl⟩ := hφ a
    obtain ⟨y, rfl⟩ := hφ b
    rw [← φ.map_prod, hL, χ.map_prod, hL, hL]

/-- Two surjective homomorphisms with the same kernel have isomorphic targets. -/
theorem exists_equiv_of_ker_eq (hφ : Function.Surjective φ) (hχ : Function.Surjective χ)
    (h : LinearMap.ker φ.toLinearMap = LinearMap.ker χ.toLinearMap) :
    ∃ e : VertexAlgEquiv R W U, ∀ x, e (φ x) = χ x := by
  obtain ⟨f, hf⟩ := exists_hom_of_ker_le hφ h.le
  obtain ⟨g, hg⟩ := exists_hom_of_ker_le hχ h.ge
  refine ⟨.ofHoms f g (fun y => ?_) fun y => ?_, hf⟩
  · obtain ⟨x, rfl⟩ := hφ y
    rw [hf, hg]
  · obtain ⟨x, rfl⟩ := hχ y
    rw [hg, hf]

/-- **The universal property of the quotient by an ideal.** A homomorphism that vanishes on the ideal factors through
the quotient, in exactly one way. -/
theorem VertexIdeal.existsUnique_hom (I : VertexIdeal R V) (h : ∀ x ∈ I.carrier, χ x = 0) :
    ∃! χ' : VertexAlgHom R I.Quotient U, ∀ x, χ' (I.quot x) = χ x := by
  obtain ⟨χ', h1⟩ := exists_hom_of_ker_le (χ := χ) I.quot_surjective fun x hx => h x (I.quot_eq_zero.mp hx)
  refine ⟨χ', h1, fun χ'' h2 => VertexAlgHom.ext fun y => ?_⟩
  obtain ⟨x, rfl⟩ := I.quot_surjective y
  exact (h2 x).trans (h1 x).symm

/-- An isomorphism descends to the quotients by corresponding ideals. -/
def VertexIdeal.quotEquiv (I : VertexIdeal R V) (J : VertexIdeal R W) (e : VertexAlgEquiv R V W)
    (h : ∀ x, x ∈ I.carrier ↔ e x ∈ J.carrier) : VertexAlgEquiv R I.Quotient J.Quotient where
  toLinearEquiv := Submodule.Quotient.equiv I.carrier J.carrier e.toLinearEquiv (by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (h x).mp hx
    · intro hy
      exact ⟨e.symm y, (h _).mpr (by rw [VertexAlgEquiv.apply_symm_apply]; exact hy),
        VertexAlgEquiv.apply_symm_apply e y⟩)
  map_vac' := congrArg J.proj e.map_vac'
  map_prod' n a b := by
    obtain ⟨x, rfl⟩ := I.proj_surjective a
    obtain ⟨y, rfl⟩ := I.proj_surjective b
    exact congrArg J.proj (e.map_prod' n x y)

/-- The isomorphism of the quotients maps the class of `x` to the class of `e x`. -/
theorem VertexIdeal.quotEquiv_quot (I : VertexIdeal R V) (J : VertexIdeal R W) (e : VertexAlgEquiv R V W)
    (h : ∀ x, x ∈ I.carrier ↔ e x ∈ J.carrier) (x : V) : I.quotEquiv J e h (I.quot x) = J.quot (e x) := rfl

end Homomorphisms

end VertexAlgebraTools
