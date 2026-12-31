module

public import RectangularW.Miura.Operator

/-!
# Products of Miura operators

Let `V` be a vertex algebra, `I` a finite set, and let `J i` be matrices of vectors of `V` with rows and columns in `I`,
where `i` runs over some set of indices. For a list `l = [i₁, …, iₙ]` of indices the coefficients of the product of
matrix-valued differential operators

`(α∂ - J i₁)(α∂ - J i₂) ⋯ (α∂ - J iₙ) = ∑ₛ (-1)ˢ Xₛ(l) (α∂)ⁿ⁻ˢ`

are the matrices `Xₛ(l) = miuraOf J α l s` of `RectangularW.Miura.OperatorProducts`. For the currents `J = cur α` and
the list `L - 1, …, 1, 0` they are the coefficients of the Miura operator with `L` factors (`miura_eq_miuraOf` in
`RectangularW.Miura.Operator`).

* `prod_miuraOf_eq_zero`, `miuraOf_prod_miuraOf_eq_zero`: a vector that commutes with the entries of all factors
  commutes with the coefficients. If the factors of two products commute with each other, then so do the coefficients.
* `miuraOf_append`: **the product formula**. Let `l₁ ++ l₂` be the list `l₁` followed by the list `l₂`, and let `n` be
  the length of `l₁`. If the entries of `J i` and `J j` commute for all `i` in `l₁` and `j` in `l₂`, then

  `Xₛ(l₁ ++ l₂)^{ab} = ∑_{p+r+q=s} (-α)ʳ C(n - p, r) ∑ₑ Xₚ(l₁)^{ae}₍₋₁₎ ∂ʳX_q(l₂)^{eb}`

  with the binomial coefficients `C(x, r) = x(x - 1)⋯(x - r + 1)/r!`. In `miuraOf_append_split` the terms with `p = 0`
  or `q = 0` are written separately. `miuraOf_append_singleton` is the case of one more factor on the right.
* `copiesLift`: **the universal property of the copies of the affine vertex algebra** of `𝔤𝔩(I)`. Matrices
  `J 0, J 1, J 2, …` with the operator products of the currents (`CopiesOPE α J`) define a homomorphism from
  `AffineCopies I α` to `V` that maps `cur α i a b` to `J i a b`. It maps the coefficients of the Miura operators to the
  coefficients for the matrices `J i` (`copiesLift_miura`).
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra

section Product

variable {R : Type*} [CommRing R] [Algebra ℚ R] {ι κ I : Type*} [DecidableEq I] [Fintype I]

/-! ### Commuting factors, and the product formula -/

variable {V : Type*} [AddCommGroup V] [Module R V] [VertexAlgebra R V] {J : ι → I → I → V} {J' : κ → I → I → V}
  {α β : R}

/-- A vector `x` commutes with a vector `y` if all products `x₍ₙ₎y` with `n ≥ 0` vanish. If `x` commutes with the
entries of the matrices `J i` for all `i` in the list `l`, then `x` commutes with the coefficients `Xₛ(l)`. -/
theorem prod_miuraOf_eq_zero {x : V} {l : List ι}
    (h : ∀ i ∈ l, ∀ (a b : I) (n : ℕ), prod (𝕜 := R) (n : ℤ) x (J i a b) = 0) (s : ℕ) (a b : I) (n : ℕ) :
    prod (𝕜 := R) (n : ℤ) x (miuraOf J α l s a b) = 0 :=
  prod_miuraOf_eq_zero_of_homogeneous ⟨.even, VertexAlgebra.proj_even_eq x⟩ h s a b n

/-- If the factors of two products of operators commute with each other, then the coefficients of the two products
commute with each other. -/
theorem miuraOf_prod_miuraOf_eq_zero {l : List ι} {l' : List κ}
    (h : ∀ i ∈ l, ∀ j ∈ l', ∀ (a b c d : I) (n : ℕ), prod (𝕜 := R) (n : ℤ) (J i a b) (J' j c d) = 0) (s t : ℕ)
    (a b c d : I) (n : ℕ) : prod (𝕜 := R) (n : ℤ) (miuraOf J α l s a b) (miuraOf J' β l' t c d) = 0 :=
  miuraOf_prod_miuraOf_eq_zero_of_homogeneous (p := fun _ => .even) (fun _ _ _ _ => VertexAlgebra.proj_even_eq _)
    (fun _ _ _ _ => VertexAlgebra.proj_even_eq _) h s t a b c d n

variable {l₁ l₂ : List ι}
  (h : ∀ i ∈ l₁, ∀ j ∈ l₂, ∀ (a b c d : I) (n : ℕ), prod (𝕜 := R) (n : ℤ) (J i a b) (J j c d) = 0)

include h in
/-- **The product formula.** Let the entries of the matrices `J i` and `J j` commute for all `i` in the list `l₁` and
all `j` in the list `l₂`, and let `n` be the length of `l₁`. Then

`Xₛ(l₁ ++ l₂)^{ab} = ∑_{p+r+q=s} (-α)ʳ C(n - p, r) ∑ₑ Xₚ(l₁)^{ae}₍₋₁₎ ∂ʳX_q(l₂)^{eb}`. -/
theorem miuraOf_append (α : R) (s : ℕ) (a b : I) :
    miuraOf J α (l₁ ++ l₂) s a b = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal s,
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.2, ((-α) ^ q.1 * genChoose ((l₁.length : R) - p.1) q.1) •
        ∑ e, prod (𝕜 := R) (-1) (miuraOf J α l₁ p.1 a e) (((T (𝕜 := R))^[q.1]) (miuraOf J α l₂ q.2 e b)) :=
  miuraOf_append_of_homogeneous (p := fun _ => .even) (fun _ _ _ _ => VertexAlgebra.proj_even_eq _)
    h α s a b

include h in
/-- The product formula for the coefficients of positive weight. The terms with `X₀(l₂) = 1` are written separately. -/
theorem miuraOf_append_succ (α : R) (s : ℕ) (a b : I) :
    miuraOf J α (l₁ ++ l₂) (s + 1) a b = miuraOf J α l₁ (s + 1) a b + ∑ p ∈ Finset.HasAntidiagonal.antidiagonal s,
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.2, ((-α) ^ q.1 * genChoose ((l₁.length : R) - p.1) q.1) •
        ∑ e, prod (𝕜 := R) (-1) (miuraOf J α l₁ p.1 a e)
          (((T (𝕜 := R))^[q.1]) (miuraOf J α l₂ (q.2 + 1) e b)) :=
  miuraOf_append_succ_of_homogeneous (p := fun _ => .even) (fun _ _ _ _ => VertexAlgebra.proj_even_eq _)
    h α s a b

include h in
/-- The product formula for the coefficients of positive weight. The terms with `X₀(l₁) = 1` and with `X₀(l₂) = 1` are
written separately:

`Xₛ₊₁(l₁ ++ l₂)^{ab} = Xₛ₊₁(l₁)^{ab} + ∑_{r+q=s} (-α)ʳ C(n, r) ∂ʳX_{q+1}(l₂)^{ab}`
`  + ∑_{p+r+q+1=s} (-α)ʳ C(n - (p + 1), r) ∑ₑ Xₚ₊₁(l₁)^{ae}₍₋₁₎ ∂ʳX_{q+1}(l₂)^{eb}`. -/
theorem miuraOf_append_split (α : R) (s : ℕ) (a b : I) :
    miuraOf J α (l₁ ++ l₂) (s + 1) a b = miuraOf J α l₁ (s + 1) a b +
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal s, ((-α) ^ q.1 * genChoose (l₁.length : R) q.1) •
        ((T (𝕜 := R))^[q.1]) (miuraOf J α l₂ (q.2 + 1) a b) +
      ∑ p ∈ Finset.range s, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal (s - (p + 1)),
        ((-α) ^ q.1 * genChoose ((l₁.length : R) - ((p + 1 : ℕ) : R)) q.1) •
          ∑ e, prod (𝕜 := R) (-1) (miuraOf J α l₁ (p + 1) a e)
            (((T (𝕜 := R))^[q.1]) (miuraOf J α l₂ (q.2 + 1) e b)) :=
  miuraOf_append_split_of_homogeneous (p := fun _ => .even) (fun _ _ _ _ => VertexAlgebra.proj_even_eq _)
    h α s a b

/-- **One more factor on the right.** Let the entries of the matrix `J i` commute with those of `J j` for all `j` in the
list `l`, and let `n` be the length of `l`. Then

`Xₛ₊₁(l ++ [i])^{ab} = Xₛ₊₁(l)^{ab} + ∑_{p+r=s} (-α)ʳ C(n - p, r) ∑ₑ Xₚ(l)^{ae}₍₋₁₎ ∂ʳ(J i)^{eb}`. -/
theorem miuraOf_append_singleton {l : List ι} {i : ι}
    (h : ∀ j ∈ l, ∀ (a b c d : I) (n : ℕ), prod (𝕜 := R) (n : ℤ) (J j a b) (J i c d) = 0) (α : R) (s : ℕ) (a b : I) :
    miuraOf J α (l ++ [i]) (s + 1) a b = miuraOf J α l (s + 1) a b + ∑ p ∈ Finset.HasAntidiagonal.antidiagonal s,
      ((-α) ^ p.2 * genChoose ((l.length : R) - p.1) p.2) •
        ∑ e, prod (𝕜 := R) (-1) (miuraOf J α l p.1 a e) (((T (𝕜 := R))^[p.2]) (J i e b)) :=
  miuraOf_append_singleton_of_homogeneous (p := fun _ => .even) (fun _ _ _ _ => VertexAlgebra.proj_even_eq _)
    h α s a b

end Product

/-! ### Homomorphisms out of the copies of the affine vertex algebra -/

section Copies

open LinearOPE

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V] {ι κ I : Type*}
  [DecidableEq I] {α : R}

/-- **The operator products of the currents of commuting copies** of the affine vertex algebra of `𝔤𝔩(I)` with the form
`α tr(xy) + tr(x) tr(y)`, for matrices `J i` of vectors of a vertex algebra. The vector `J i a b` has the operator
products of the current of the matrix unit `E_ab` in the copy `i`. -/
structure CopiesOPE (α : R) (J : ι → I → I → V) : Prop where
  /-- The simple pole of two currents of the same copy. -/
  zero : ∀ (i : ι) (a b c d : I),
    prod (𝕜 := R) 0 (J i a b) (J i c d) = dl R c b • J i a d - dl R a d • J i c b
  /-- The double pole of two currents of the same copy. -/
  one : ∀ (i : ι) (a b c d : I),
    prod (𝕜 := R) 1 (J i a b) (J i c d) = (α * (dl R c b * dl R a d) + dl R a b * dl R c d) • vac (𝕜 := R)
  /-- Two currents of the same copy have no poles of higher order. -/
  ge_two : ∀ (i : ι) (a b c d : I) (n : ℕ), 2 ≤ n → prod (𝕜 := R) (n : ℤ) (J i a b) (J i c d) = 0
  /-- The currents of different copies commute. -/
  ne : ∀ {i j : ι}, i ≠ j → ∀ (a b c d : I) (n : ℕ), prod (𝕜 := R) (n : ℤ) (J i a b) (J j c d) = 0

/-- The currents of the copies of the affine vertex algebra have these operator products. -/
theorem cur_copiesOPE (α : R) : CopiesOPE (I := I) α (cur α) where
  zero := cur_zero α
  one := cur_one α
  ge_two i a b c d _ hn := cur_ge_two α i i a b c d (by exact_mod_cast hn)
  ne h := cur_ne α h

namespace CopiesOPE

/-- For an injective map `f` the matrices `J (f k)` have the same operator products: the copies are renamed, and some of
them can be left out. -/
theorem comp {J : ι → I → I → V} (h : CopiesOPE α J) {f : κ → ι} (hf : Function.Injective f) :
    CopiesOPE α fun k => J (f k) where
  zero k := h.zero (f k)
  one k := h.one (f k)
  ge_two k := h.ge_two (f k)
  ne hk := h.ne (hf.ne hk)

/-- The image under a homomorphism of vertex algebras, which may be semilinear over a homomorphism of the base rings. -/
theorem map {S W : Type*} [CommRing S] [Algebra ℚ S] {σ : R →+* S} [AddCommGroup W] [Module S W] [VertexAlgebra S W]
    {J : ι → I → I → V} (h : CopiesOPE α J) {φ : V →ₛₗ[σ] W} (hφ : IsVertexHom φ) :
    CopiesOPE (σ α) fun i a b => φ (J i a b) where
  zero i a b c d := by rw [← hφ.map_prod, h.zero, map_sub, map_smulₛₗ, map_smulₛₗ, map_dl, map_dl]
  one i a b c d := by
    rw [← hφ.map_prod, h.one, map_smulₛₗ, hφ.map_vac]
    simp only [map_add, map_mul, map_dl]
  ge_two i a b c d n hn := by rw [← hφ.map_prod, h.ge_two i a b c d n hn, map_zero]
  ne hij a b c d n := by rw [← hφ.map_prod, h.ne hij, map_zero]

/-- The operator products in the form of the list that defines `AffineCopies I α`. -/
theorem hasOPE {J : ℕ → I → I → V} (h : CopiesOPE α J) :
    HasOPE (copies ℕ (currentOPE I α)) fun x => J x.1 x.2.1 x.2.2 := by
  refine hasOPE_of_copies (fun i => ⟨fun _ => VertexAlgebra.proj_even_eq _, fun x y => ?_, fun x y => ?_,
    fun x y n hn => ?_⟩) fun e x y n => h.ne e _ _ _ _ n
  · rw [h.zero, show (currentOPE I α).simple x y = 0 from rfl, zero_smul, add_zero]
    exact (linComb_evenGlOPE _ _ (fun x : I × I => J i x.1 x.2) x.1 x.2 y.1 y.2).symm
  · rw [h.one, evenGlOPE_double, one_mul]
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n)
    exact h.ge_two i _ _ _ _ n (by exact_mod_cast hn)

end CopiesOPE

/-- **The universal property of the copies of the affine vertex algebra.** Matrices `J 0, J 1, J 2, …` of vectors of a
vertex algebra `V` with the operator products of the currents define a homomorphism of vertex algebras from
`AffineCopies I α` to `V` that maps the current `cur α i a b` to `J i a b`. -/
def copiesLift {J : ℕ → I → I → V} (h : CopiesOPE α J) : VertexAlgHom R (AffineCopies I α) V := h.hasOPE.lift

/-- The values of the homomorphism on the currents. -/
@[simp] theorem copiesLift_cur {J : ℕ → I → I → V} (h : CopiesOPE α J) (i : ℕ) (a b : I) :
    copiesLift h (cur α i a b) = J i a b := h.hasOPE.lift_gen _

/-- A homomorphism from `AffineCopies I α` is determined by the images of the currents. -/
theorem AffineCopies.hom_ext {f g : VertexAlgHom R (AffineCopies I α) V}
    (h : ∀ i a b, f (cur α i a b) = g (cur α i a b)) : f = g := Voa.hom_ext fun x => h x.1 x.2.1 x.2.2

/-- The image of the coefficients of a product of operators `α∂ - cur α i`. -/
theorem copiesLift_miuraOf [Fintype I] {J : ℕ → I → I → V} (h : CopiesOPE α J) (l : List ℕ) (s : ℕ) (a b : I) :
    copiesLift h (miuraOf (cur α) α l s a b) = miuraOf J α l s a b := by
  simp only [hom_miuraOf, copiesLift_cur]

/-- The coefficients of the Miura operator with `L` factors are mapped to the coefficients of the operator
`(α∂ - J (L - 1)) ⋯ (α∂ - J 1)(α∂ - J 0)`. -/
@[simp] theorem copiesLift_miura [Fintype I] {J : ℕ → I → I → V} (h : CopiesOPE α J) (L s : ℕ) (a b : I) :
    copiesLift h (miura α L s a b) = miuraOf J α (List.range L).reverse s a b := by
  rw [miura_eq_miuraOf, copiesLift_miuraOf]

end Copies

end RectangularW
