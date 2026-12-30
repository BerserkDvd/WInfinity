module

public import VertexAlgebraTools.OperatorProducts.BaseChange

/-!
# Limits of vectors in algebras that are given by operator products

Let `R` be a ring with homomorphisms `f : R → K` and `g : R → F` to fields, where `g` is injective. For example, let
`R` be the ring of power series in a parameter `s`, `F` its field of fractions, and `f` the evaluation at `s = 0`. Let
`D` be a list of operator products over `R`, let `D'` be its base change to `F`, and let `Φ` be a homomorphism from the
algebra of `D` to an algebra over `K` that is semilinear over `f`. A vector `z` over `K` is a *limit* of the vector `x`
over `F` if there is a vector over `R` whose images are `x` and `z` (`HasLimit`). Limits of numbers are defined in the
same way (`ScalarLimit`).

Limits are compatible with sums, multiples, all products and derivatives (`HasLimit.add`, `HasLimit.smul`,
`HasLimit.prod`, `HasLimit.iter_T`). The definitions do not use that `g` is injective.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.LinearOPE

open VertexSuperAlgebra

/-! ### Limits of numbers -/

section Scalars

variable {R K F : Type*} [CommRing R] [Field K] [Field F]

/-- The number `y` in `K` is a limit of the number `x` in `F`: there is an element of `R` with the images `x` and `y`.
-/
def ScalarLimit (f : R →+* K) (g : R →+* F) (x : F) (y : K) : Prop := ∃ c, g c = x ∧ f c = y

variable {f : R →+* K} {g : R →+* F} {x x' : F} {y y' : K}

/-- The limit of a product. -/
theorem ScalarLimit.mul (h : ScalarLimit f g x y) (h' : ScalarLimit f g x' y') : ScalarLimit f g (x * x') (y * y') := by
  obtain ⟨c, rfl, rfl⟩ := h
  obtain ⟨c', rfl, rfl⟩ := h'
  exact ⟨c * c', map_mul _ _ _, map_mul _ _ _⟩

/-- If one factor goes to zero, the product goes to zero. -/
theorem ScalarLimit.mul_zero (h : ScalarLimit f g x y) (h' : ScalarLimit f g x' 0) : ScalarLimit f g (x * x') 0 := by
  simpa using h.mul h'

end Scalars

/-! ### Limits of vectors -/

section Vectors

variable {R K F G V : Type*} [CommRing R] [Field K] [Field F] [AddCommGroup V] [Module K V] {f : R →+* K} {g : R →+* F}
  {D : LinearOPE R G} {D' : LinearOPE F G}

/-- The vector `z` over `K` is a limit of the vector `x` over `F`: there is a vector over `R` with the images `x` and
`z`. -/
def HasLimit (h : IsBaseChangeOf g D D') (Φ : D.Voa →ₛₗ[f] V) (x : D'.Voa) (z : V) : Prop :=
  ∃ u, Voa.baseChange h u = x ∧ Φ u = z

namespace HasLimit

variable {h : IsBaseChangeOf g D D'} {Φ : D.Voa →ₛₗ[f] V} {x x' : D'.Voa} {z z' : V}

/-- The vector zero has the limit zero. -/
theorem zero : HasLimit h Φ 0 0 := ⟨0, map_zero _, map_zero _⟩

/-- The limit of a sum of two vectors. -/
theorem add (hx : HasLimit h Φ x z) (hx' : HasLimit h Φ x' z') : HasLimit h Φ (x + x') (z + z') := by
  obtain ⟨u, rfl, rfl⟩ := hx
  obtain ⟨u', rfl, rfl⟩ := hx'
  exact ⟨u + u', map_add _ _ _, map_add _ _ _⟩

/-- The limit of a multiple of a vector. -/
theorem smul {a : F} {b : K} (ha : ScalarLimit f g a b) (hx : HasLimit h Φ x z) : HasLimit h Φ (a • x) (b • z) := by
  obtain ⟨c, rfl, rfl⟩ := ha
  obtain ⟨u, rfl, rfl⟩ := hx
  exact ⟨c • u, map_smulₛₗ _ _ _, map_smulₛₗ _ _ _⟩

/-- If the number `a` goes to zero, then `a x` goes to zero. -/
theorem smul_zero {a : F} (ha : ScalarLimit f g a 0) (hx : HasLimit h Φ x z) : HasLimit h Φ (a • x) 0 := by
  simpa using hx.smul ha

/-- The limit of a finite sum of vectors. -/
theorem sum {ι : Type*} {s : Finset ι} {x : ι → D'.Voa} {z : ι → V} (hx : ∀ i ∈ s, HasLimit h Φ (x i) (z i)) :
    HasLimit h Φ (∑ i ∈ s, x i) (∑ i ∈ s, z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (hx i (Finset.mem_insert_self _ _)).add (ih fun j hj => hx j (Finset.mem_insert_of_mem hj))

/-- A finite sum of vectors that go to zero goes to zero. -/
theorem sum_zero {ι : Type*} {s : Finset ι} {x : ι → D'.Voa} (hx : ∀ i ∈ s, HasLimit h Φ (x i) 0) :
    HasLimit h Φ (∑ i ∈ s, x i) 0 := by
  have h1 := sum hx
  rwa [Finset.sum_const_zero] at h1

variable [Algebra ℚ R] [Algebra ℚ K] [Algebra ℚ F] [VertexSuperAlgebra K V] (hΦ : IsSemilinearHom Φ)

include hΦ

/-- The limit of the vacuum. -/
theorem vac : HasLimit h Φ (vac (𝕜 := F)) (VertexSuperAlgebra.vac (𝕜 := K)) :=
  ⟨VertexSuperAlgebra.vac (𝕜 := R), Voa.baseChange_vac h, hΦ.map_vac⟩

/-- The limit of a product of two vectors. -/
theorem prod (n : ℤ) (hx : HasLimit h Φ x z) (hx' : HasLimit h Φ x' z') :
    HasLimit h Φ (prod (𝕜 := F) n x x') (VertexSuperAlgebra.prod (𝕜 := K) n z z') := by
  obtain ⟨u, rfl, rfl⟩ := hx
  obtain ⟨u', rfl, rfl⟩ := hx'
  exact ⟨_, (Voa.baseChange_isSemilinearHom h).map_prod n u u', hΦ.map_prod n u u'⟩

/-- The limit of a derivative. -/
theorem T (hx : HasLimit h Φ x z) : HasLimit h Φ (T (𝕜 := F) x) (VertexSuperAlgebra.T (𝕜 := K) z) := by
  rw [← prod_neg_two_vac, ← prod_neg_two_vac (𝕜 := K)]
  exact prod hΦ _ hx (vac hΦ)

/-- The limit of an iterated derivative. -/
theorem iter_T (m : ℕ) (hx : HasLimit h Φ x z) :
    HasLimit h Φ ((VertexSuperAlgebra.T (𝕜 := F))^[m] x) ((VertexSuperAlgebra.T (𝕜 := K))^[m] z) := by
  induction m with
  | zero => exact hx
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact T hΦ ih

end HasLimit

end Vectors

end VertexAlgebraTools.LinearOPE
