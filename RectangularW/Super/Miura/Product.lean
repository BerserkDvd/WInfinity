module

public import RectangularW.Super.Miura.Operator

/-!
# Products of Miura operators for even and odd indices

Let `p` be the parities of the elements of a finite set `I`, and let `J i` be matrices of vectors of a vertex
superalgebra `V` whose entries `(a, b)` have the parities `|a| + |b|`. The coefficients of the product of matrix-valued
differential operators

`(α∂ - J i₁)(α∂ - J i₂) ⋯ (α∂ - J iₙ) = ∑ₛ (-1)ˢ Xₛ(l) (α∂)ⁿ⁻ˢ`

for a list `l = [i₁, …, iₙ]` are the matrices `Xₛ(l) = miuraOf J α l s` of `RectangularW.Miura.OperatorProducts`. The
product formula `miuraOf_append_of_homogeneous` of that file contains no signs. For the currents
`J^{ab} = (-1)^{|b|} E_ab` and the list `L - 1, …, 1, 0` the `Xₛ(l)` are the coefficients of the Miura operator with `L`
factors (`miura_eq_miuraOf` in `RectangularW.Super.Miura.Operator`).

* `CopiesOPE p α J`: the operator products of the currents of commuting copies,

  `J^{ab}₍₀₎J^{cd} = σ(a,b,c) (δ_cb J^{ad} - δ_ad J^{cb})`,
  `J^{ab}₍₁₎J^{cd} = (α σ(a,b,c) δ_cb δ_ad + δ_ab δ_cd) |0⟩`

  with the sign `σ(a,b,c) = (-1)^{|a||b| + |b||c| + |c||a|}` (`triSign`).
* `copiesLift`: **the universal property of the copies of the affine vertex superalgebra** of `𝔤𝔩(I)`. Matrices
  `J 0, J 1, J 2, …` with these operator products define a homomorphism from `AffineCopies p α` to `V` that maps
  `cur p α i a b` to `J i a b`. It maps the coefficients of the Miura operators to the coefficients for the matrices
  `J i` (`copiesLift_miura`).
-/

@[expose] public section

noncomputable section

namespace RectangularW.Super

open VertexAlgebraTools VertexSuperAlgebra LinearOPE

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I] {p : I → Parity} {α : R}

/-! ### Homomorphisms out of the copies of the affine vertex superalgebra -/

variable {V : Type*} [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V] {ι κ : Type*}

/-- **The operator products of the currents of commuting copies** of the affine vertex superalgebra of `𝔤𝔩(I)` with the
form `α str(xy) + str(x) str(y)`, for matrices `J i` of vectors of a vertex superalgebra. The vector `J i a b` has the
operator products of the current `(-1)^{|b|} E_ab` in the copy `i`. -/
structure CopiesOPE (p : I → Parity) (α : R) (J : ι → I → I → V) : Prop where
  /-- The entry `(a, b)` of every matrix has the parity `|a| + |b|`. -/
  homog : ∀ (i : ι) (a b : I), proj (𝕜 := R) (p a + p b) (J i a b) = J i a b
  /-- The simple pole of two currents of the same copy. -/
  zero : ∀ (i : ι) (a b c d : I),
    prod (𝕜 := R) 0 (J i a b) (J i c d) = triSign R p a b c • (dl R c b • J i a d - dl R a d • J i c b)
  /-- The double pole of two currents of the same copy. -/
  one : ∀ (i : ι) (a b c d : I), prod (𝕜 := R) 1 (J i a b) (J i c d) =
    (α * (triSign R p a b c * (dl R c b * dl R a d)) + dl R a b * dl R c d) • vac (𝕜 := R)
  /-- Two currents of the same copy have no poles of higher order. -/
  ge_two : ∀ (i : ι) (a b c d : I) (n : ℕ), 2 ≤ n → prod (𝕜 := R) (n : ℤ) (J i a b) (J i c d) = 0
  /-- The currents of different copies commute. -/
  ne : ∀ {i j : ι}, i ≠ j → ∀ (a b c d : I) (n : ℕ), prod (𝕜 := R) (n : ℤ) (J i a b) (J j c d) = 0

/-- The currents of the copies of the affine vertex superalgebra have these operator products. -/
theorem cur_copiesOPE (p : I → Parity) (α : R) : CopiesOPE p α (cur p α) where
  homog := cur_homog p α
  zero := cur_zero p α
  one := cur_one p α
  ge_two i a b c d _ hn := cur_ge_two p α i i a b c d (by exact_mod_cast hn)
  ne h := cur_ne p α h

namespace CopiesOPE

/-- For an injective map `f` the matrices `J (f k)` have the same operator products: the copies are renamed, and some of
them can be left out. -/
theorem comp {J : ι → I → I → V} (h : CopiesOPE p α J) {f : κ → ι} (hf : Function.Injective f) :
    CopiesOPE p α fun k => J (f k) where
  homog k := h.homog (f k)
  zero k := h.zero (f k)
  one k := h.one (f k)
  ge_two k := h.ge_two (f k)
  ne hk := h.ne (hf.ne hk)

/-- The image under a homomorphism of vertex superalgebras that preserves the parity. The homomorphism may be semilinear
over a homomorphism of the base rings. -/
theorem map {S W : Type*} [CommRing S] [Algebra ℚ S] {σ : R →+* S} [AddCommGroup W] [Module S W]
    [VertexSuperAlgebra S W] {J : ι → I → I → V} (h : CopiesOPE p α J) {φ : V →ₛₗ[σ] W} (hφ : IsVertexHom φ)
    (hp : ∀ (q : Parity) (x : V), φ (proj (𝕜 := R) q x) = proj (𝕜 := S) q (φ x)) :
    CopiesOPE p (σ α) fun i a b => φ (J i a b) where
  homog i a b := by rw [← hp, h.homog]
  zero i a b c d := by
    rw [← hφ.map_prod, h.zero, map_smulₛₗ, map_sub, map_smulₛₗ, map_smulₛₗ, map_triSign, map_dl, map_dl]
  one i a b c d := by
    rw [← hφ.map_prod, h.one, map_smulₛₗ, hφ.map_vac]
    simp only [map_add, map_mul, map_triSign, map_dl]
  ge_two i a b c d n hn := by rw [← hφ.map_prod, h.ge_two i a b c d n hn, map_zero]
  ne hij a b c d n := by rw [← hφ.map_prod, h.ne hij, map_zero]

/-- The operator products in the form of the list that defines `AffineCopies p α`, for the vectors
`E_ab = (-1)^{|b|} J^{ab}`. -/
theorem hasOPE {J : ℕ → I → I → V} (h : CopiesOPE p α J) :
    HasOPE (copies ℕ (currentOPE p α)) fun x => sgn R (p x.2.2) • J x.1 x.2.1 x.2.2 :=
  hasOPE_of_copies (fun i => hasOPE_of_signed (h.homog i) (h.zero i) (fun a b c d => by rw [h.one, one_mul])
      fun a b c d n hn => by
        obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n)
        exact h.ge_two i a b c d n (by exact_mod_cast hn))
    fun e x y n => by rw [map_smul, map_smul, LinearMap.smul_apply, h.ne e, smul_zero, smul_zero]

end CopiesOPE

/-- **The universal property of the copies of the affine vertex superalgebra.** Matrices `J 0, J 1, J 2, …` of vectors
of a vertex superalgebra `V` with the operator products of the currents define a homomorphism of vertex superalgebras
from `AffineCopies p α` to `V` that maps the current `cur p α i a b` to `J i a b`. -/
def copiesLift {J : ℕ → I → I → V} (h : CopiesOPE p α J) : VertexAlgHom R (AffineCopies p α) V := h.hasOPE.lift

/-- The values of the homomorphism on the currents. -/
@[simp] theorem copiesLift_cur {J : ℕ → I → I → V} (h : CopiesOPE p α J) (i : ℕ) (a b : I) :
    copiesLift h (cur p α i a b) = J i a b := by
  rw [cur, signedCurrent, map_smul, copiesLift, h.hasOPE.lift_gen, smul_smul, sgn_mul_self, one_smul]

/-- A homomorphism from `AffineCopies p α` is determined by the images of the currents. -/
theorem AffineCopies.hom_ext {f g : VertexAlgHom R (AffineCopies p α) V}
    (h : ∀ i a b, f (cur p α i a b) = g (cur p α i a b)) : f = g := Voa.hom_ext fun x => by
  have e : Voa.gen (copies ℕ (currentOPE p α)) x = sgn R (p x.2.2) • cur p α x.1 x.2.1 x.2.2 := by
    rw [cur, signedCurrent, smul_smul, sgn_mul_self, one_smul]
  rw [e, map_smul, map_smul, h]

/-- The image of the coefficients of a product of operators `α∂ - cur p α i`. -/
theorem copiesLift_miuraOf [Fintype I] {J : ℕ → I → I → V} (h : CopiesOPE p α J) (l : List ℕ) (s : ℕ) (a b : I) :
    copiesLift h (miuraOf (cur p α) α l s a b) = miuraOf J α l s a b := by
  simp only [hom_miuraOf, copiesLift_cur]

/-- The coefficients of the Miura operator with `L` factors are mapped to the coefficients of the operator
`(α∂ - J (L - 1)) ⋯ (α∂ - J 1)(α∂ - J 0)`. -/
@[simp] theorem copiesLift_miura [Fintype I] {J : ℕ → I → I → V} (h : CopiesOPE p α J) (L s : ℕ) (a b : I) :
    copiesLift h (miura p α L s a b) = miuraOf J α (List.range L).reverse s a b := by
  rw [miura_eq_miuraOf, copiesLift_miuraOf]

end RectangularW.Super
