module

public import RectangularW.Miura.Rows
public import VertexAlgebraTools.OperatorProducts.BaseChange

/-!
# Change of the base ring

* `MatrixOPE.map`: a homomorphism of vertex algebras that is semilinear over `σ : R → S` maps fields with the operator
  products `MatrixOPE ε₁ ε₃ c` to fields with the operator products `MatrixOPE (σ ε₁) (σ ε₃) (σ c)`.
* `MatrixOPE.of_family`: conversely, the operator products can be checked on the images under a family of
  homomorphisms that separates the vectors.
* `copiesMap f h`: the homomorphism from the copies of the affine vertex algebra over `R` with the parameter `α` to
  those over `S` with the parameter `β`, where `h : f α = β`. It maps currents to currents (`copiesMap_cur`) and the
  coefficients of the Miura operator to those over `S` (`copiesMap_miura`).
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra LinearOPE

section Map

variable {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] {σ : R →+* S} {V W : Type*}
  [AddCommGroup V] [Module R V] [VertexAlgebra R V] [AddCommGroup W] [Module S W] [VertexAlgebra S W] {I : Type*}
  [DecidableEq I]

omit [DecidableEq I] in
/-- A homomorphism maps the sums `tail` for a family to the sums for its image. -/
theorem map_tail {φ : V →ₛₗ[σ] W} (h : IsVertexHom φ) (f : ℕ → R) (x : R) (u : ℕ → I → I → V) (s : ℕ)
    (a b a' b' : I) : φ (tail f x u s a b a' b') =
      tail (fun k => σ (f k)) (σ x) (fun s a b => φ (u s a b)) s a b a' b' := by
  simp only [tail, map_sum, map_smulₛₗ, h.map_prod, map_mul, map_descPoch, map_sub, map_natCast]

variable {ε₁ ε₃ c : R} {u : ℕ → I → I → V}

/-- The image of the operator products under a homomorphism. -/
theorem MatrixOPE.map (H : MatrixOPE ε₁ ε₃ c u) {φ : V →ₛₗ[σ] W} (h : IsVertexHom φ) :
    MatrixOPE (σ ε₁) (σ ε₃) (σ c) fun s a b => φ (u s a b) where
  one_zero s a b a' b' := by
    rw [← h.map_prod, H.one_zero, map_sub, map_smulₛₗ, map_smulₛₗ, map_dl, map_dl]
  one_succ r n a b a' b' := by
    rw [← h.map_prod, H.one_succ]
    simp only [map_smulₛₗ, map_add, map_mul, map_pow, map_neg, map_descPoch, map_sub, map_natCast, map_dl]
  one_top s a b a' b' := by
    rw [← h.map_prod, H.one_top]
    simp only [map_smulₛₗ, map_add, map_mul, map_pow, map_neg, map_descPoch, map_sub, map_one, map_dl, h.map_vac]
  one_gt hn a b a' b' := by rw [← h.map_prod, H.one_gt hn, map_zero]
  two_zero a b hab s a' b' := by
    rw [← h.map_prod, H.two_zero a b hab]
    simp only [map_smulₛₗ, map_add, map_sub, map_mul, map_pow, map_neg, map_descPoch, map_dl, h.map_prod, h.map_vac,
      h.map_T, map_tail h, apply_ite σ, map_zero]

/-- The operator products can be checked on the images under homomorphisms that separate the vectors. -/
theorem MatrixOPE.of_family {J : Type*} {S : J → Type*} [∀ j, CommRing (S j)] [∀ j, Algebra ℚ (S j)]
    {σ : ∀ j, R →+* S j} {W : J → Type*} [∀ j, AddCommGroup (W j)] [∀ j, Module (S j) (W j)]
    [∀ j, VertexAlgebra (S j) (W j)] {φ : ∀ j, V →ₛₗ[σ j] W j} (h : ∀ j, IsVertexHom (φ j))
    (hφ : ∀ x y : V, (∀ j, φ j x = φ j y) → x = y)
    (H : ∀ j, MatrixOPE (σ j ε₁) (σ j ε₃) (σ j c) fun s a b => φ j (u s a b)) : MatrixOPE ε₁ ε₃ c u where
  one_zero s a b a' b' := hφ _ _ fun j => by
    rw [(h j).map_prod, (H j).one_zero, map_sub, map_smulₛₗ, map_smulₛₗ, map_dl, map_dl]
  one_succ r n a b a' b' := hφ _ _ fun j => by
    rw [(h j).map_prod, (H j).one_succ]
    simp only [map_smulₛₗ, map_add, map_mul, map_pow, map_neg, map_descPoch, map_sub, map_natCast, map_dl]
  one_top s a b a' b' := hφ _ _ fun j => by
    rw [(h j).map_prod, (H j).one_top]
    simp only [map_smulₛₗ, map_add, map_mul, map_pow, map_neg, map_descPoch, map_sub, map_one, map_dl, (h j).map_vac]
  one_gt hn a b a' b' := hφ _ _ fun j => by rw [(h j).map_prod, (H j).one_gt hn, map_zero]
  two_zero a b hab s a' b' := hφ _ _ fun j => by
    rw [(h j).map_prod, (H j).two_zero a b hab]
    simp only [map_smulₛₗ, map_add, map_sub, map_mul, map_pow, map_neg, map_descPoch, map_dl, (h j).map_prod,
      (h j).map_vac, (h j).map_T, map_tail (h j), apply_ite (σ j), map_zero]

end Map

/-! ### The copies of the affine vertex algebra -/

section Copies

variable {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] (f : R →+* S) {I : Type*} [DecidableEq I]
  {α : R} {β : S}

omit [Algebra ℚ R] [Algebra ℚ S] in
private theorem glBracket_map (p : I → Parity) (x y : I × I) :
    (glBracket p x y : I × I →₀ S) = (glBracket p x y : I × I →₀ R).mapRange f (map_zero f) := by
  ext z
  simp only [glBracket, Finsupp.mapRange_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, map_sub, map_mul,
    map_koszulSign]
  congr 1
  · split_ifs <;> simp [Finsupp.single_apply, apply_ite f]
  · congr 1
    split_ifs <;> simp [Finsupp.single_apply, apply_ite f]

omit [Algebra ℚ R] [Algebra ℚ S] in
/-- The copies over `S` are the base change of the copies over `R`. -/
theorem isBaseChangeOf_copies (h : f α = β) :
    IsBaseChangeOf f (copies ℕ (currentOPE I α)) (copies ℕ (currentOPE I β)) where
  par := rfl
  lin x y := by
    obtain ⟨i, x⟩ := x
    obtain ⟨j, y⟩ := y
    by_cases h : i = j
    · subst h
      rw [copies_lin_self, copies_lin_self]
      change Finsupp.mapDomain _ (glBracket _ x y) = _
      rw [glBracket_map f]
      exact Finsupp.mapDomain_mapRange _ _ _ (map_zero f) (map_add f)
    · rw [copies_lin_ne h, copies_lin_ne h, Finsupp.mapRange_zero]
  simple x y := by
    obtain ⟨i, x⟩ := x
    obtain ⟨j, y⟩ := y
    by_cases h : i = j
    · subst h; rw [copies_simple_self, copies_simple_self]; exact (map_zero f).symm
    · rw [copies_simple_ne h, copies_simple_ne h, map_zero]
  double x y := by
    subst h
    obtain ⟨i, x⟩ := x
    obtain ⟨j, y⟩ := y
    by_cases h : i = j
    · subst h
      rw [copies_double_self, copies_double_self]
      simp only [currentOPE, evenGlOPE, glOPE, strForm, strace, map_add, map_mul, apply_ite f, map_sgn, map_zero,
        map_one]
    · rw [copies_double_ne h, copies_double_ne h, map_zero]

/-- The change of the base ring for the copies of the affine vertex algebra. -/
def copiesMap (h : f α = β) : AffineCopies I α →ₛₗ[f] AffineCopies I β := Voa.baseChange (isBaseChangeOf_copies f h)

/-- The change of the base ring is a homomorphism of vertex algebras. -/
theorem copiesMap_isVertexHom (h : f α = β) : IsVertexHom (copiesMap (I := I) f h) := by
  have h' := Voa.baseChange_isSemilinearHom (isBaseChangeOf_copies (I := I) f h)
  exact ⟨h'.map_vac, h'.map_prod⟩

omit [Algebra ℚ R] [Algebra ℚ S] in
/-- The change of the base ring maps currents to currents. -/
@[simp] theorem copiesMap_cur (h : f α = β) (i : ℕ) (a b : I) : copiesMap f h (cur α i a b) = cur β i a b :=
  Voa.baseChange_gen _ _

/-- The change of the base ring maps the coefficients of the Miura operator to those over `S`. -/
@[simp] theorem copiesMap_miura [Fintype I] (hβ : f α = β) (L s : ℕ) (a b : I) :
    copiesMap f hβ (miura α L s a b) = miura β L s a b := by
  have h := copiesMap_isVertexHom (I := I) f hβ
  induction L generalizing s a b with
  | zero =>
    cases s with
    | zero => rw [miura_zero, miura_zero, map_smulₛₗ, h.map_vac, map_dl]
    | succ s => rw [miura_zero_succ, miura_zero_succ, map_zero]
  | succ L ih =>
    cases s with
    | zero => rw [miura_zero, miura_zero, map_smulₛₗ, h.map_vac, map_dl]
    | succ s =>
      rw [miura_succ, miura_succ, map_sub, map_add, map_sum, map_smulₛₗ, h.map_T, ih, ih, hβ]
      simp only [h.map_prod, copiesMap_cur, ih]

/-- The same for the normalized coefficients. -/
@[simp] theorem copiesMap_normMiura [Fintype I] (hβ : f α = β) (ε₁ : R) (L s : ℕ) (a b : I) :
    copiesMap f hβ (normMiura ε₁ α L s a b) = normMiura (f ε₁) β L s a b := by
  rw [normMiura, normMiura, map_smulₛₗ, map_pow, copiesMap_miura]

end Copies

end RectangularW
