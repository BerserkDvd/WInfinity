module

public import RectangularW.Super.Miura.Rows

/-!
# Change of the base ring for even and odd indices

The statements are those of `RectangularW.Miura.BaseChange` for matrices of fields whose indices have the parities `p`.
The signs `σ(a,b,c)` in the operator products are `1` or `-1` over every ring, so homomorphisms of the base rings
preserve them. A homomorphism in the sense of `IsVertexHom` need not preserve the parity of vectors. The first two
statements therefore have this property as an additional hypothesis.

* `MatrixOPE.map`: a homomorphism of vertex superalgebras that is semilinear over `σ : R → S` and preserves the parity
  maps fields with the operator products `MatrixOPE p ε₁ ε₃ c` to fields with the operator products
  `MatrixOPE p (σ ε₁) (σ ε₃) (σ c)`.
* `MatrixOPE.of_family`: conversely, the operator products can be checked on the images under a family of such
  homomorphisms that separates the vectors.
* `copiesMap f h`: the homomorphism from the copies of the affine vertex superalgebra over `R` with the parameter `α` to
  those over `S` with the parameter `β`, where `h : f α = β`. It preserves the parity (`copiesMap_proj`), and it maps
  currents to currents (`copiesMap_cur`) and the coefficients of the Miura operator to those over `S`
  (`copiesMap_miura`).
-/

@[expose] public section

noncomputable section

namespace RectangularW.Super

open VertexAlgebraTools VertexSuperAlgebra LinearOPE

section Map

variable {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] {σ : R →+* S} {V W : Type*}
  [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V] [AddCommGroup W] [Module S W] [VertexSuperAlgebra S W]
  {I : Type*} [DecidableEq I]

variable {p : I → Parity} {ε₁ ε₃ c : R} {u : ℕ → I → I → V}

/-- The image of the operator products under a homomorphism that preserves the parity. -/
theorem MatrixOPE.map (H : MatrixOPE p ε₁ ε₃ c u) {φ : V →ₛₗ[σ] W} (h : IsVertexHom φ)
    (hp : ∀ (q : Parity) (x : V), φ (proj (𝕜 := R) q x) = proj (𝕜 := S) q (φ x)) :
    MatrixOPE p (σ ε₁) (σ ε₃) (σ c) fun s a b => φ (u s a b) where
  homog s a b := by rw [← hp, H.homog]
  one_zero s a b a' b' := by
    rw [← h.map_prod, H.one_zero]
    simp only [map_smulₛₗ, map_sub, map_dl, map_triSign]
  one_succ r n a b a' b' := by
    rw [← h.map_prod, H.one_succ]
    simp only [map_smulₛₗ, map_add, map_mul, map_pow, map_neg, map_descPoch, map_sub, map_natCast, map_dl, map_triSign]
  one_top s a b a' b' := by
    rw [← h.map_prod, H.one_top]
    simp only [map_smulₛₗ, map_add, map_mul, map_pow, map_neg, map_descPoch, map_sub, map_one, map_dl, map_triSign,
      h.map_vac]
  one_gt hn a b a' b' := by rw [← h.map_prod, H.one_gt hn, map_zero]
  two_zero a b hab s a' b' := by
    rw [← h.map_prod, H.two_zero a b hab]
    simp only [map_smulₛₗ, map_add, map_sub, map_mul, map_pow, map_neg, map_descPoch, map_dl, map_triSign, h.map_prod,
      h.map_vac, h.map_T, map_tail h, apply_ite σ, map_zero]

/-- The operator products can be checked on the images under homomorphisms that preserve the parity and separate the
vectors. -/
theorem MatrixOPE.of_family {J : Type*} {S : J → Type*} [∀ j, CommRing (S j)] [∀ j, Algebra ℚ (S j)]
    {σ : ∀ j, R →+* S j} {W : J → Type*} [∀ j, AddCommGroup (W j)] [∀ j, Module (S j) (W j)]
    [∀ j, VertexSuperAlgebra (S j) (W j)] {φ : ∀ j, V →ₛₗ[σ j] W j} (h : ∀ j, IsVertexHom (φ j))
    (hp : ∀ (j : J) (q : Parity) (x : V), φ j (proj (𝕜 := R) q x) = proj (𝕜 := S j) q (φ j x))
    (hφ : ∀ x y : V, (∀ j, φ j x = φ j y) → x = y)
    (H : ∀ j, MatrixOPE p (σ j ε₁) (σ j ε₃) (σ j c) fun s a b => φ j (u s a b)) : MatrixOPE p ε₁ ε₃ c u where
  homog s a b := hφ _ _ fun j => by rw [hp, (H j).homog]
  one_zero s a b a' b' := hφ _ _ fun j => by
    rw [(h j).map_prod, (H j).one_zero]
    simp only [map_smulₛₗ, map_sub, map_dl, map_triSign]
  one_succ r n a b a' b' := hφ _ _ fun j => by
    rw [(h j).map_prod, (H j).one_succ]
    simp only [map_smulₛₗ, map_add, map_mul, map_pow, map_neg, map_descPoch, map_sub, map_natCast, map_dl, map_triSign]
  one_top s a b a' b' := hφ _ _ fun j => by
    rw [(h j).map_prod, (H j).one_top]
    simp only [map_smulₛₗ, map_add, map_mul, map_pow, map_neg, map_descPoch, map_sub, map_one, map_dl, map_triSign,
      (h j).map_vac]
  one_gt hn a b a' b' := hφ _ _ fun j => by rw [(h j).map_prod, (H j).one_gt hn, map_zero]
  two_zero a b hab s a' b' := hφ _ _ fun j => by
    rw [(h j).map_prod, (H j).two_zero a b hab]
    simp only [map_smulₛₗ, map_add, map_sub, map_mul, map_pow, map_neg, map_descPoch, map_dl, map_triSign,
      (h j).map_prod, (h j).map_vac, (h j).map_T, map_tail (h j), apply_ite (σ j), map_zero]

end Map

/-! ### The copies of the affine vertex superalgebra -/

section Copies

variable {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] (f : R →+* S) {I : Type*} [DecidableEq I]
  {p : I → Parity} {α : R} {β : S}

omit [Algebra ℚ R] [Algebra ℚ S] in
/-- The copies over `S` are the base change of the copies over `R`. -/
theorem isBaseChangeOf_copies (h : f α = β) :
    IsBaseChangeOf f (copies ℕ (currentOPE p α)) (copies ℕ (currentOPE p β)) := by
  have h' := glOPE_baseChange f p α 1
  rw [h, map_one] at h'
  exact copies_baseChange h'

/-- The change of the base ring for the copies of the affine vertex superalgebra. -/
def copiesMap (h : f α = β) : AffineCopies p α →ₛₗ[f] AffineCopies p β := Voa.baseChange (isBaseChangeOf_copies f h)

/-- The change of the base ring is a homomorphism of vertex superalgebras. -/
theorem copiesMap_isVertexHom (h : f α = β) : IsVertexHom (copiesMap (p := p) f h) :=
  Voa.baseChange_isSemilinearHom (isBaseChangeOf_copies f h)

/-- The change of the base ring preserves the parity. -/
theorem copiesMap_proj (h : f α = β) (q : Parity) (x : AffineCopies p α) :
    copiesMap f h (proj (𝕜 := R) q x) = proj (𝕜 := S) q (copiesMap f h x) :=
  Voa.baseChange_proj (isBaseChangeOf_copies f h) q x

omit [Algebra ℚ R] [Algebra ℚ S] in
/-- The change of the base ring maps currents to currents. -/
@[simp] theorem copiesMap_cur (h : f α = β) (i : ℕ) (a b : I) : copiesMap f h (cur p α i a b) = cur p β i a b := by
  rw [cur, signedCurrent, map_smulₛₗ, map_sgn]
  exact congrArg _ (Voa.baseChange_gen _ _)

/-- The change of the base ring maps the coefficients of the Miura operator to those over `S`. -/
@[simp] theorem copiesMap_miura [Fintype I] (hβ : f α = β) (L s : ℕ) (a b : I) :
    copiesMap f hβ (miura p α L s a b) = miura p β L s a b := by
  simp only [miura_eq_miuraOf, miuraOf_map _ _ (copiesMap_isVertexHom f hβ), copiesMap_cur, hβ]

/-- The same for the normalized coefficients. -/
@[simp] theorem copiesMap_normMiura [Fintype I] (hβ : f α = β) (ε₁ : R) (L s : ℕ) (a b : I) :
    copiesMap f hβ (normMiura p ε₁ α L s a b) = normMiura p (f ε₁) β L s a b := by
  rw [normMiura, normMiura, map_smulₛₗ, map_pow, copiesMap_miura]

end Copies

end RectangularW.Super
