module

public import VertexAlgebraTools.Constructions.Generators
public import VertexAlgebraTools.SimpleQuotients.NullVectors

import VertexAlgebraTools.Constructions.GeneratedImages
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Quotients of vertex algebras

The statements hold for vertex superalgebras. For algebras without odd vectors the conditions on the parity are empty.

* `VertexIdeal`, `VertexIdeal.Quotient`: the quotient of a vertex superalgebra by a two-sided ideal is a vertex
  superalgebra, and the projection is a homomorphism (`VertexIdeal.quot`). It is a part of the definition of an ideal
  that it contains the even and the odd part of each of its elements. A homomorphism that vanishes on the ideal factors
  through the quotient, in exactly one way (`VertexIdeal.existsUnique_hom`).
* `NullQuotient`: the quotient by the radical of a vacuum functional, that is, by the null vectors
  (`VertexAlgebraTools.SimpleQuotients.NullVectors`). The functional has to vanish on derivatives and on the odd
  vectors. It induces a functional on the quotient with the same properties (`nullFunctional`), and for this functional
  the quotient has no null vectors (`nullQuotient_rad`).
* `vertexClosure_of_surjective`: the images of generators under a surjective homomorphism are generators.
* `exists_hom_of_ker_le`: **the homomorphism theorem.** Let `φ : V → W` be a surjective homomorphism. A homomorphism
  `V → U` whose kernel contains the kernel of `φ` factors through `φ`. If it is surjective and has the same kernel, then
  `W` and `U` are isomorphic (`exists_equiv_of_ker_eq`), and the isomorphism preserves the parity
  (`VertexAlgEquiv.map_proj_of_surjective`).
* `VertexIdeal.quotEquiv`: an isomorphism descends to the quotients by corresponding ideals. The isomorphism of the
  quotients preserves the parity if the given one does (`VertexIdeal.quotEquiv_map_proj`).

The quotient by the null vectors is determined by the correlators of generators, see
`VertexAlgebraTools.exists_nullQuotient_equiv_of_sameCorrelators` in `VertexAlgebraTools.Correlators.Quotients`.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra

/-! ### Ideals and quotients -/

section Ideal

variable (R V : Type*) [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V]

/-- **A two-sided ideal** of a vertex superalgebra: a subspace that is stable under all products from the left and from
the right, and that contains the even and the odd part of each of its elements. In an algebra without odd vectors every
subspace satisfies the last condition, so it need not be checked. -/
structure VertexIdeal where
  /-- The elements of the ideal. -/
  carrier : Submodule R V
  /-- The products `a₍ₙ₎x` with an element `x` of the ideal belong to the ideal. -/
  left : ∀ (n : ℤ) (a x : V), x ∈ carrier → prod (𝕜 := R) n a x ∈ carrier
  /-- The products `x₍ₙ₎a` with an element `x` of the ideal belong to the ideal. -/
  right : ∀ (n : ℤ) (x a : V), x ∈ carrier → prod (𝕜 := R) n x a ∈ carrier
  /-- The even and the odd part of an element of the ideal belong to the ideal. -/
  [isParityStable : IsParityStable carrier]

variable {R V}

namespace VertexIdeal

variable (I : VertexIdeal R V)

/-- The quotient of a vertex superalgebra by an ideal. -/
def Quotient : Type _ := V ⧸ I.carrier

instance : AddCommGroup I.Quotient := inferInstanceAs (AddCommGroup (V ⧸ I.carrier))

instance : Module R I.Quotient := inferInstanceAs (Module R (V ⧸ I.carrier))

/-- The projection to the quotient, as a linear map. -/
def proj : V →ₗ[R] I.Quotient := I.carrier.mkQ

/-- The projection to the quotient is surjective. -/
theorem proj_surjective : Function.Surjective I.proj := I.carrier.mkQ_surjective

/-- The class of `x` in the quotient is zero if and only if `x` belongs to the ideal. -/
theorem proj_eq_zero {x : V} : I.proj x = 0 ↔ x ∈ I.carrier := Submodule.Quotient.mk_eq_zero _

/-- The products of the quotient. -/
def quotProd (n : ℤ) : I.Quotient →ₗ[R] I.Quotient →ₗ[R] I.Quotient :=
  I.carrier.liftQ
    { toFun := fun a => I.carrier.mapQ I.carrier (prod (𝕜 := R) n a) (I.left n a)
      map_add' := fun a b => Submodule.linearMap_qext _ (LinearMap.ext fun x =>
        congrArg I.proj (LinearMap.map_add₂ (prod (𝕜 := R) n) a b x))
      map_smul' := fun c a => Submodule.linearMap_qext _ (LinearMap.ext fun x =>
        congrArg I.proj (LinearMap.map_smul₂ (prod (𝕜 := R) n) c a x)) }
    fun a ha => LinearMap.mem_ker.mpr (Submodule.linearMap_qext _ (LinearMap.ext fun x =>
      I.proj_eq_zero.mpr (I.right n a x ha)))

/-- The products of the classes of `a` and `b` are the classes of the products of `a` and `b`. -/
theorem quotProd_proj (n : ℤ) (a b : V) :
    I.quotProd n (I.proj a) (I.proj b) = I.proj (prod (𝕜 := R) n a b) := rfl

/-- The even and the odd part of an element of the quotient. -/
def quotParity (q : Parity) : I.Quotient →ₗ[R] I.Quotient :=
  I.carrier.mapQ I.carrier (VertexSuperAlgebra.proj (𝕜 := R) q) fun _ => I.isParityStable.proj_mem q

/-- **The quotient of a vertex superalgebra by an ideal** is a vertex superalgebra. -/
instance : VertexSuperAlgebra R I.Quotient :=
  ofSpanning (σ := RingHom.id R) I.proj (by rw [Set.range_eq_univ.mpr I.proj_surjective, Submodule.span_univ])
    I.quotProd I.quotParity I.quotProd_proj fun _ _ => rfl

/-- The projection to the quotient preserves the vacuum and all products. -/
theorem proj_isVertexHom : IsVertexHom I.proj := ⟨rfl, fun _ _ _ => rfl⟩

/-- The projection to the quotient, as a homomorphism of vertex superalgebras. -/
def quot : VertexAlgHom R V I.Quotient := I.proj_isVertexHom.toSuperHom fun _ _ => rfl

/-- The projection to the quotient is surjective. -/
theorem quot_surjective : Function.Surjective I.quot := I.proj_surjective

/-- The class of `x` in the quotient is zero if and only if `x` belongs to the ideal. -/
theorem quot_eq_zero {x : V} : I.quot x = 0 ↔ x ∈ I.carrier := I.proj_eq_zero

instance [AllEven R V] : AllEven R I.Quotient where
  odd_eq_zero y := by
    obtain ⟨x, rfl⟩ := I.quot_surjective y
    rw [← VertexAlgHom.map_proj, AllEven.odd_eq_zero, map_zero]

end VertexIdeal

/-- The quotient of a vertex algebra without odd vectors has no odd vectors. -/
instance {V : Type*} [AddCommGroup V] [Module R V] [VertexAlgebra R V] (I : VertexIdeal R V) :
    VertexAlgebra R I.Quotient where
  odd_eq_zero := AllEven.odd_eq_zero

end Ideal

/-- The images of generators under a surjective homomorphism are generators. -/
theorem vertexClosure_of_surjective {R V W ι : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V]
    [VertexSuperAlgebra R V] [AddCommGroup W] [Module R W] [VertexSuperAlgebra R W] {φ : VertexAlgHom R V W}
    (hφ : Function.Surjective φ) {g : ι → V} (hg : vertexClosure R (Set.range g) = ⊤) :
    vertexClosure R (Set.range fun i => φ (g i)) = ⊤ :=
  (VertexAlgebraTools.range_eq_vertexClosure (isVertexHom_of_hom φ) hg).symm.trans (LinearMap.range_eq_top.mpr hφ)

/-! ### The quotient by the null vectors -/

section Null

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V]
  {χ : V →ₗ[R] R} [IsEvenFunctional χ] (hχ : ∀ v, χ (T (𝕜 := R) v) = 0)

/-- The ideal of the null vectors of a functional that vanishes on derivatives and on the odd vectors. -/
def nullIdeal : VertexIdeal R V where
  carrier := rad χ
  left n a _ hx := prod_mem_rad_left hx a n
  right n _ a hx := prod_mem_rad_right hχ hx a n

/-- The quotient of a vertex superalgebra by the null vectors of a functional that vanishes on derivatives and on the
odd vectors. -/
abbrev NullQuotient : Type _ := (nullIdeal hχ).Quotient

/-- The functional on the quotient by the null vectors that `χ` induces. -/
def nullFunctional : NullQuotient hχ →ₗ[R] R :=
  (rad χ).liftQ χ fun _ hx => LinearMap.mem_ker.mpr (apply_eq_zero_of_mem_rad hx)

/-- The value of the induced functional on the class of `x` is `χ(x)`. -/
theorem nullFunctional_quot (x : V) : nullFunctional hχ ((nullIdeal hχ).quot x) = χ x := rfl

/-- The induced functional vanishes on derivatives. -/
theorem nullFunctional_T (y : NullQuotient hχ) : nullFunctional hχ (T (𝕜 := R) y) = 0 := by
  obtain ⟨x, rfl⟩ := (nullIdeal hχ).quot_surjective y
  rw [← VertexAlgHom.map_T, nullFunctional_quot, hχ]

/-- The induced functional vanishes on the odd vectors. -/
instance : IsEvenFunctional (nullFunctional hχ) where
  apply_odd y := by
    obtain ⟨x, rfl⟩ := (nullIdeal hχ).quot_surjective y
    rw [← VertexAlgHom.map_proj, nullFunctional_quot, IsEvenFunctional.apply_odd]

/-- **The quotient has no null vectors.** -/
theorem nullQuotient_rad {y : NullQuotient hχ} (hy : y ∈ rad (nullFunctional hχ)) : y = 0 := by
  obtain ⟨x, rfl⟩ := (nullIdeal hχ).quot_surjective y
  refine (nullIdeal hχ).quot_eq_zero.mpr fun b n => ?_
  have h := hy ((nullIdeal hχ).quot b) n
  rwa [← VertexAlgHom.map_prod, nullFunctional_quot] at h

end Null

/-! ### The homomorphism theorem -/

section Homomorphisms

variable {R V W U : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V]
  [AddCommGroup W] [Module R W] [VertexSuperAlgebra R W] [AddCommGroup U] [Module R U] [VertexSuperAlgebra R U]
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
  refine ⟨IsVertexHom.toSuperHom (φ := L) ⟨?_, fun n a b => ?_⟩ fun q a => ?_, hL⟩
  · rw [← φ.map_vac, hL, χ.map_vac]
  · obtain ⟨x, rfl⟩ := hφ a
    obtain ⟨y, rfl⟩ := hφ b
    rw [← φ.map_prod, hL, χ.map_prod, hL, hL]
  · obtain ⟨x, rfl⟩ := hφ a
    rw [← φ.map_proj, hL, χ.map_proj, hL]

/-- Two surjective homomorphisms with the same kernel have isomorphic targets. The isomorphism preserves the parity
(`VertexAlgEquiv.map_proj_of_surjective`). -/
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

/-- Let `φ : V → W` be a surjective homomorphism, and let `e : W → U` be an isomorphism whose composition with `φ` is a
homomorphism `χ : V → U` of vertex superalgebras. Then `e` preserves the parity. -/
theorem VertexAlgEquiv.map_proj_of_surjective (e : VertexAlgEquiv R W U) (hφ : Function.Surjective φ)
    (h : ∀ x, e (φ x) = χ x) (q : Parity) (y : W) : e (proj (𝕜 := R) q y) = proj (𝕜 := R) q (e y) := by
  obtain ⟨x, rfl⟩ := hφ y
  rw [← φ.map_proj, h, h, χ.map_proj]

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

/-- If an isomorphism preserves the parity, then so does the isomorphism of the quotients. -/
theorem VertexIdeal.quotEquiv_map_proj (I : VertexIdeal R V) (J : VertexIdeal R W) (e : VertexAlgEquiv R V W)
    (h : ∀ x, x ∈ I.carrier ↔ e x ∈ J.carrier)
    (hp : ∀ (q : Parity) (x : V), e (VertexSuperAlgebra.proj (𝕜 := R) q x) = VertexSuperAlgebra.proj (𝕜 := R) q (e x))
    (q : Parity) (y : I.Quotient) : I.quotEquiv J e h (VertexSuperAlgebra.proj (𝕜 := R) q y) =
      VertexSuperAlgebra.proj (𝕜 := R) q (I.quotEquiv J e h y) :=
  (I.quotEquiv J e h).map_proj_of_surjective (χ := J.quot.comp (e.superHom hp)) I.quot_surjective (fun _ => rfl) q y

end Homomorphisms

end VertexAlgebraTools
