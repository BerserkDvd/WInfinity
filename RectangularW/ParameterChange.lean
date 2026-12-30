module

public import RectangularW.Presentation

/-!
# Change of the base ring and of the parameters

Let `f : R → R'` be a homomorphism of commutative `ℚ`-algebras that maps the parameters `ε₁, ε₃, c` to `ε₁', ε₃', c'`.

* `MatW1Inf.map f`: the homomorphism from the algebra over `R` to the algebra over `R'` that maps generators to
  generators, and the basis to the basis.
* `MatW1Inf.eval_isVertexHom_of_map`: a homomorphism `φ` from the algebra over `R` to a vertex algebra `W` over `R'`,
  which is semilinear over `f`, extends to a homomorphism from the algebra over `R'` to `W`. So the algebra over `R'`
  is the base change of the algebra over `R`.
* `MatW1Inf.toPoints`: over the polynomial ring `ℚ[ε₁, ε₃, c]` the algebra is a subalgebra of the algebra of sequences
  `PointSeq I`.

Together with the universal property over the polynomial ring, where `ε₃` is not a zero divisor, the second point gives
homomorphisms for arbitrary parameters.
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra

namespace MatW1Inf

variable {I : Type*} {R R' : Type*} [CommRing R] [Algebra ℚ R] [CommRing R'] [Algebra ℚ R'] {ε₁ ε₃ c : R}
  {ε₁' ε₃' c' : R'}

/-- The map induced by a ring homomorphism that carries the parameters to the parameters. -/
def map (f : R →+* R') (_h₁ : f ε₁ = ε₁') (_h₃ : f ε₃ = ε₃') (_hc : f c = c') :
    MatW1Inf I R ε₁ ε₃ c →ₛₗ[f] MatW1Inf I R' ε₁' ε₃' c' where
  toFun x := ⟨x.coeff.mapRange f (map_zero f)⟩
  map_add' x y := MatW1Inf.ext (Finsupp.mapRange_add (hf := map_zero f) (map_add f) x.coeff y.coeff)
  map_smul' r x := MatW1Inf.ext (by
    ext m
    change f (r * x.coeff m) = f r * f (x.coeff m)
    exact map_mul _ _ _)

variable (f : R →+* R') (h₁ : f ε₁ = ε₁') (h₃ : f ε₃ = ε₃') (hc : f c = c')

/-- The coordinates of the image of a vector. -/
theorem map_coeff (x : MatW1Inf I R ε₁ ε₃ c) (m : MatMonomial I) : (map f h₁ h₃ hc x).coeff m = f (x.coeff m) := rfl

/-- The change of the parameters maps basis vectors to basis vectors. -/
@[simp] theorem map_basis (m : MatMonomial I) : map f h₁ h₃ hc (basis m) = basis m := by
  apply MatW1Inf.ext
  change (Finsupp.single m 1).mapRange f (map_zero f) = _
  rw [Finsupp.mapRange_single, map_one]; rfl

/-- The change of the parameters maps generators to generators. -/
@[simp] theorem map_gen (s : ℕ) (a b : I) : map f h₁ h₃ hc (gen ε₁ ε₃ c s a b) = gen ε₁' ε₃' c' s a b :=
  map_basis f h₁ h₃ hc _

/-- The image of the map induced by a ring homomorphism spans the algebra. -/
theorem span_range_map : Submodule.span R' (Set.range (map (I := I) f h₁ h₃ hc)) = ⊤ := by
  refine top_unique ?_
  rw [← basis.span_eq]
  refine Submodule.span_mono ?_
  rintro _ ⟨m, rfl⟩
  exact ⟨basis m, map_basis f h₁ h₃ hc m⟩

/-- The change of the parameters is compatible with the specialization from the polynomial ring. -/
theorem map_spec (x : MatMonomial I →₀ MatPar) : map f h₁ h₃ hc (spec ε₁ ε₃ c x) = spec ε₁' ε₃' c' x := by
  apply MatW1Inf.ext
  ext m
  subst h₁ h₃ hc
  change f (matParHom ε₁ ε₃ c (x m)) = matParHom (f ε₁) (f ε₃) (f c) (x m)
  rw [← ringHom_comp_matParHom]; rfl

variable [DecidableEq I] [Fintype I] [Nontrivial I]

/-- **Change of the parameters** is a homomorphism of vertex algebras. -/
theorem map_isVertexHom : IsVertexHom (map (I := I) f h₁ h₃ hc) := by
  refine ⟨by rw [vac_eq_basis, map_basis, ← vac_eq_basis], fun n a b => ?_⟩
  induction a using span_range_induction span_spec with
  | h0 => simp only [map_zero, LinearMap.zero_apply]
  | hadd x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | hsmul r x hx => simp only [map_smulₛₗ, LinearMap.smul_apply, hx, RingHom.id_apply]
  | hφ x =>
    induction b using span_range_induction span_spec with
    | h0 => simp only [map_zero]
    | hadd y z hy hz => simp only [map_add, hy, hz]
    | hsmul r y hy => simp only [map_smulₛₗ, hy, RingHom.id_apply]
    | hφ y =>
      let _ := univVertexAlgebra I
      rw [← (spec_isVertexHom (I := I)).map_prod, map_spec, map_spec, map_spec, (spec_isVertexHom (I := I)).map_prod]

variable {f h₁ h₃ hc}

/-- **Extension of homomorphisms.** A homomorphism from the algebra over `R` that is semilinear over `f : R → R'`
extends to the algebra over `R'`. -/
theorem eval_isVertexHom_of_map {W : Type*} [AddCommGroup W] [Module R' W] [VertexAlgebra R' W] (h₁ : f ε₁ = ε₁')
    (h₃ : f ε₃ = ε₃') (hc : f c = c') {φ : MatW1Inf I R ε₁ ε₃ c →ₛₗ[f] W} (hφ : IsVertexHom φ) :
    IsVertexHom (eval (fun s a b => φ (gen ε₁ ε₃ c s a b)) : MatW1Inf I R' ε₁' ε₃' c' →ₗ[R'] W) := by
  let χ : MatW1Inf I R' ε₁' ε₃' c' →ₗ[R'] W := eval fun s a b => φ (gen ε₁ ε₃ c s a b)
  have h0 : (χ.comp (map f h₁ h₃ hc) : MatW1Inf I R ε₁ ε₃ c →ₛₗ[f] W) = φ := basis.ext fun m => by
    rw [LinearMap.comp_apply, map_basis, eval_basis, basis_eq_modeWord, hφ.map_modeWord]
    rfl
  have h : ∀ x, χ (map f h₁ h₃ hc x) = φ x := LinearMap.congr_fun h0
  refine isVertexHom_of_spanning (χ := χ) (span_range_map f h₁ h₃ hc) (map_isVertexHom f h₁ h₃ hc) ?_ fun n a b => ?_
  · rw [h, hφ.map_vac]
  · rw [h, h, h, hφ.map_prod]

end MatW1Inf

/-! ### The algebra over the polynomial ring as an algebra of sequences -/

section Points

variable (I : Type*) [DecidableEq I] [Fintype I] [Nontrivial I]

namespace MatW1Inf

/-- The algebra over the polynomial ring of the parameters as an algebra of sequences. -/
def toPoints : MatW1Inf I MatPar MatPar.e₁ MatPar.e₃ MatPar.c →ₗ[MatPar] PointSeq I := eval PointSeq.gen

omit [Nontrivial I] in
/-- The sequence of a generator consists of the normalized Miura fields. -/
@[simp] theorem toPoints_gen (s : ℕ) (a b : I) : toPoints I (gen _ _ _ s a b) = PointSeq.gen s a b := eval_gen _ _ _ _

omit [Nontrivial I] in
/-- A vector is determined by its sequence. -/
theorem toPoints_injective : Function.Injective (toPoints I) := fun x y h => by
  refine MatW1Inf.ext (wordMap_injective I ?_)
  rwa [toPoints, eval_eq_linearCombination, eval_eq_linearCombination] at h

/-- `ε₃` is not a zero divisor in the polynomial ring. -/
theorem _root_.RectangularW.MatPar.isSMulRegular_e₃ : IsSMulRegular MatPar MatPar.e₃ :=
  fun _ _ h => mul_left_cancel₀ (MvPolynomial.X_ne_zero _) h

/-- The map to the sequences is a homomorphism of vertex algebras. -/
theorem toPoints_isVertexHom : IsVertexHom (toPoints I) := by
  refine eval_isVertexHom MatPar.isSMulRegular_e₃ (fun x y h => ?_) PointSeq.gen_matrixOPE
  refine sub_eq_zero.mp (PointSeq.eq_zero_of_e₃_smul ?_)
  rw [smul_sub, sub_eq_zero]
  exact h

end MatW1Inf

end Points

end RectangularW
