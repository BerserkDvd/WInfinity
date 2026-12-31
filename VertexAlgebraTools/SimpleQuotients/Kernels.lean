module

public import VertexAlgebraTools.SimpleQuotients.Quotients
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# The kernel of a homomorphism, and the quotient by it

Let `f : V → W` be a homomorphism of vertex superalgebras over a commutative `ℚ`-algebra. For algebras without odd
vectors the same statements hold, and the conditions on the parity are empty.

* `VertexIdeal.ker f`: the kernel of `f` is a two-sided ideal. Every ideal is the kernel of a homomorphism, namely of
  the projection to the quotient (`VertexIdeal.ker_quot`).
* `VertexIdeal.quotKerEquivRange`: **the quotient by the kernel is isomorphic to the image**, by the map that sends the
  class of `x` to `f(x)`. The image is given by a vertex subalgebra `S` of `W` whose space is the image of `f`, for
  example by the subalgebra that the images of generators of `V` generate.
* `VertexIdeal.quotKerEquivOfSurjective`: if `f` is surjective, the quotient by the kernel is isomorphic to `W`.

Both isomorphisms preserve the parity, so they are given by homomorphisms of vertex superalgebras
(`VertexAlgEquiv.superHom`, and `VertexAlgEquiv.hom` for algebras without odd vectors). For homomorphisms from a
quotient see `VertexIdeal.existsUnique_hom` and `exists_hom_of_ker_le` in
`VertexAlgebraTools.SimpleQuotients.Quotients`.

*Proof.* The homomorphism preserves the products, the even part and the odd part of a vector. So the vectors with
`f(x) = 0` form an ideal, and the isomorphism of the modules `V/ker f` and `f(V)` preserves the products.

*Source.* For vertex algebras over any commutative ring: G. Mason, *Vertex rings and their Pierce bundles*,
arXiv:1707.00328, section 5.1.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra

variable {R V W : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V]
  [AddCommGroup W] [Module R W] [VertexSuperAlgebra R W]

/-! ### The kernel -/

/-- **The kernel of a homomorphism** of vertex superalgebras, as a two-sided ideal. -/
def VertexIdeal.ker (f : VertexAlgHom R V W) : VertexIdeal R V where
  carrier := LinearMap.ker f.toLinearMap
  left n a x hx := by
    change f x = 0 at hx
    change f _ = 0
    rw [f.map_prod, hx, map_zero]
  right n x a hx := by
    change f x = 0 at hx
    change f _ = 0
    rw [f.map_prod, hx, map_zero, LinearMap.zero_apply]
  isParityStable := ⟨fun q x hx => by
    change f x = 0 at hx
    change f _ = 0
    rw [f.map_proj, hx, map_zero]⟩

/-- A vector belongs to the kernel of `f` if and only if `f` maps it to zero. -/
theorem VertexIdeal.mem_ker {f : VertexAlgHom R V W} {x : V} : x ∈ (VertexIdeal.ker f).carrier ↔ f x = 0 := Iff.rfl

/-- **Every ideal is a kernel**, namely the kernel of the projection to the quotient by this ideal. -/
theorem VertexIdeal.ker_quot (I : VertexIdeal R V) : (VertexIdeal.ker I.quot).carrier = I.carrier :=
  Submodule.ext fun _ => I.quot_eq_zero

/-! ### The quotient by the kernel -/

section Range

variable (f : VertexAlgHom R V W) {S : VertexSubalgebra R W} (h : LinearMap.range f.toLinearMap = S.carrier)

/-- **The quotient by the kernel is isomorphic to the image.** The image of `f` is given by a vertex subalgebra `S` of
`W` whose space is the image. The isomorphism maps the class of `x` to `f(x)`. -/
def VertexIdeal.quotKerEquivRange : VertexAlgEquiv R (VertexIdeal.ker f).Quotient S.carrier where
  toLinearEquiv := f.toLinearMap.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ h)
  map_vac' := Subtype.ext f.map_vac
  map_prod' n a b := by
    obtain ⟨x, rfl⟩ := (VertexIdeal.ker f).quot_surjective a
    obtain ⟨y, rfl⟩ := (VertexIdeal.ker f).quot_surjective b
    exact Subtype.ext (f.map_prod n x y)

/-- The isomorphism from the quotient by the kernel to the image maps the class of `x` to `f(x)`. -/
@[simp] theorem VertexIdeal.quotKerEquivRange_quot (x : V) :
    (VertexIdeal.quotKerEquivRange f h ((VertexIdeal.ker f).quot x) : W) = f x := rfl

/-- The isomorphism from the quotient by the kernel to the image preserves the parity. -/
theorem VertexIdeal.quotKerEquivRange_map_proj (q : Parity) (y : (VertexIdeal.ker f).Quotient) :
    VertexIdeal.quotKerEquivRange f h (VertexSuperAlgebra.proj (𝕜 := R) q y) =
      VertexSuperAlgebra.proj (𝕜 := R) q (VertexIdeal.quotKerEquivRange f h y) := by
  obtain ⟨x, rfl⟩ := (VertexIdeal.ker f).quot_surjective y
  exact Subtype.ext (f.map_proj q x)

end Range

section Surjective

variable {f : VertexAlgHom R V W} (hf : Function.Surjective f)

/-- **The quotient by the kernel of a surjective homomorphism** `f : V → W` is isomorphic to `W`. The isomorphism maps
the class of `x` to `f(x)`. -/
def VertexIdeal.quotKerEquivOfSurjective : VertexAlgEquiv R (VertexIdeal.ker f).Quotient W where
  toLinearEquiv := f.toLinearMap.quotKerEquivOfSurjective hf
  map_vac' := f.map_vac
  map_prod' n a b := by
    obtain ⟨x, rfl⟩ := (VertexIdeal.ker f).quot_surjective a
    obtain ⟨y, rfl⟩ := (VertexIdeal.ker f).quot_surjective b
    exact f.map_prod n x y

/-- The isomorphism from the quotient by the kernel of a surjective homomorphism `f` maps the class of `x` to `f(x)`. -/
@[simp] theorem VertexIdeal.quotKerEquivOfSurjective_quot (x : V) :
    VertexIdeal.quotKerEquivOfSurjective hf ((VertexIdeal.ker f).quot x) = f x := rfl

/-- The isomorphism from the quotient by the kernel of a surjective homomorphism preserves the parity. -/
theorem VertexIdeal.quotKerEquivOfSurjective_map_proj (q : Parity) (y : (VertexIdeal.ker f).Quotient) :
    VertexIdeal.quotKerEquivOfSurjective hf (VertexSuperAlgebra.proj (𝕜 := R) q y) =
      VertexSuperAlgebra.proj (𝕜 := R) q (VertexIdeal.quotKerEquivOfSurjective hf y) := by
  obtain ⟨x, rfl⟩ := (VertexIdeal.ker f).quot_surjective y
  exact f.map_proj q x

end Surjective

end VertexAlgebraTools
