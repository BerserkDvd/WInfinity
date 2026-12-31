module

public import RectangularW.Super.Presentation

/-!
# Change of the base ring and of the parameters for even and odd indices

Let `p` be the parities of the matrix indices, and let `f : R → R'` be a homomorphism of commutative `ℚ`-algebras that
maps the parameters `ε₁, ε₃, c` to `ε₁', ε₃', c'`. As for even indices (`RectangularW.ParameterChange`) there are the
following maps.

* `MatW1Inf.map f`: the homomorphism from the algebra over `R` to the algebra over `R'` that maps generators to
  generators, and the basis to the basis. It preserves the parity (`MatW1Inf.map_proj`).
* `MatW1Inf.eval_isVertexHom_of_map`: a homomorphism `φ` from the algebra over `R` to a vertex superalgebra `W` over
  `R'`, which is semilinear over `f`, extends to a homomorphism from the algebra over `R'` to `W`. So the algebra over
  `R'` is the base change of the algebra over `R`.
* `MatW1Inf.toPoints`: over the polynomial ring `ℚ[ε₁, ε₃, c]` the algebra is a subalgebra of the algebra of sequences
  `PointSeq p`.

Together with the universal property over the polynomial ring, where `ε₃` is not a zero divisor, the second point gives
homomorphisms for arbitrary parameters. They preserve the parity by `MatW1Inf.eval_proj`, if the images of the
generators `uₛ^{ab}` have the parities `|a| + |b|`.
-/

@[expose] public section

noncomputable section

namespace RectangularW.Super

open VertexAlgebraTools VertexSuperAlgebra

namespace MatW1Inf

variable {I : Type*} {p : I → Parity} {R R' : Type*} [CommRing R] [Algebra ℚ R] [CommRing R'] [Algebra ℚ R']
  {ε₁ ε₃ c : R} {ε₁' ε₃' c' : R'}

/-- The map induced by a ring homomorphism that carries the parameters to the parameters. -/
def map (f : R →+* R') (_h₁ : f ε₁ = ε₁') (_h₃ : f ε₃ = ε₃') (_hc : f c = c') :
    MatW1Inf p R ε₁ ε₃ c →ₛₗ[f] MatW1Inf p R' ε₁' ε₃' c' :=
  coeffLinear.symm.toLinearMap.comp ((specMap _ f).comp coeffLinear.toLinearMap)

variable (f : R →+* R') (h₁ : f ε₁ = ε₁') (h₃ : f ε₃ = ε₃') (hc : f c = c')

/-- The coordinates of the image of a vector. -/
theorem map_coeff (x : MatW1Inf p R ε₁ ε₃ c) (m : MatMonomial p) : (map f h₁ h₃ hc x).coeff m = f (x.coeff m) := rfl

/-- The change of the parameters maps basis vectors to basis vectors. -/
@[simp] theorem map_basis (m : MatMonomial p) : map f h₁ h₃ hc (basis m) = basis m :=
  MatW1Inf.ext ((specMap_single f m 1).trans (congrArg _ (map_one f)))

/-- The change of the parameters maps generators to generators. -/
@[simp] theorem map_gen (s : ℕ) (a b : I) : map f h₁ h₃ hc (gen p ε₁ ε₃ c s a b) = gen p ε₁' ε₃' c' s a b :=
  map_basis f h₁ h₃ hc _

/-- The image of the map induced by a ring homomorphism spans the algebra. -/
theorem span_range_map : Submodule.span R' (Set.range (map (p := p) f h₁ h₃ hc)) = ⊤ := by
  refine top_unique ?_
  rw [← basis.span_eq]
  refine Submodule.span_mono ?_
  rintro _ ⟨m, rfl⟩
  exact ⟨basis m, map_basis f h₁ h₃ hc m⟩

/-- The change of the parameters is compatible with the specialization from the polynomial ring. -/
theorem map_spec (x : MatMonomial p →₀ MatPar) : map f h₁ h₃ hc (spec ε₁ ε₃ c x) = spec ε₁' ε₃' c' x := by
  subst h₁ h₃ hc
  refine MatW1Inf.ext (Finsupp.ext fun m => ?_)
  change f (matParHom ε₁ ε₃ c (x m)) = matParHom (f ε₁) (f ε₃) (f c) (x m)
  rw [← ringHom_comp_matParHom]; rfl

variable [DecidableEq I] [Fintype I] [Nontrivial I]

/-- **Change of the parameters** is a homomorphism of vertex superalgebras. -/
theorem map_isVertexHom : IsVertexHom (map (p := p) f h₁ h₃ hc) := by
  refine ⟨by rw [vac_eq_basis, map_basis, ← vac_eq_basis], fun n x y => ?_⟩
  -- it is enough to consider the products of basis vectors, which are the images of those over the polynomial ring
  refine LinearMap.congr_fun (f := (map f h₁ h₃ hc).comp ((prod (𝕜 := R) n).flip y))
    (g := ((prod (𝕜 := R') n).flip (map f h₁ h₃ hc y)).comp (map f h₁ h₃ hc)) (basis.ext fun m₁ => ?_) x
  refine LinearMap.congr_fun (f := (map f h₁ h₃ hc).comp (prod (𝕜 := R) n (basis m₁)))
    (g := (prod (𝕜 := R') n (map f h₁ h₃ hc (basis m₁))).comp (map f h₁ h₃ hc)) (basis.ext fun m₂ => ?_) y
  let _ := univVertexSuperAlgebra p
  simp only [LinearMap.comp_apply, ← spec_single, ← spec_isVertexHom.map_prod, map_spec]

/-- The change of the parameters preserves the parity. -/
theorem map_proj (q : Parity) (x : MatW1Inf p R ε₁ ε₃ c) :
    map f h₁ h₃ hc (proj (𝕜 := R) q x) = proj (𝕜 := R') q (map f h₁ h₃ hc x) := by
  rw [proj_eq, proj_eq]
  exact MatW1Inf.ext (specMap_parityProj f monParity q x.coeff)

variable {f}

/-- **Extension of homomorphisms.** A homomorphism from the algebra over `R` that is semilinear over `f : R → R'`
extends to the algebra over `R'`. -/
theorem eval_isVertexHom_of_map {W : Type*} [AddCommGroup W] [Module R' W] [VertexSuperAlgebra R' W] (h₁ : f ε₁ = ε₁')
    (h₃ : f ε₃ = ε₃') (hc : f c = c') {φ : MatW1Inf p R ε₁ ε₃ c →ₛₗ[f] W} (hφ : IsVertexHom φ) :
    IsVertexHom (eval (fun s a b => φ (gen p ε₁ ε₃ c s a b)) : MatW1Inf p R' ε₁' ε₃' c' →ₗ[R'] W) := by
  have h (x) : eval (fun s a b => φ (gen p ε₁ ε₃ c s a b)) (map f h₁ h₃ hc x) = φ x := by
    refine LinearMap.congr_fun (f := (eval _).comp (map f h₁ h₃ hc)) (basis.ext fun m => ?_) x
    rw [LinearMap.comp_apply, map_basis, eval_basis, basis_eq_modeWord, hφ.map_modeWord]
    rfl
  refine isVertexHom_of_spanning (span_range_map f h₁ h₃ hc) (map_isVertexHom f h₁ h₃ hc) ?_ fun n a b => ?_
  · rw [h, hφ.map_vac]
  · rw [h, h, h, hφ.map_prod]

end MatW1Inf

/-! ### The algebra over the polynomial ring as an algebra of sequences -/

section Points

variable {I : Type*} [DecidableEq I] [Fintype I] (p : I → Parity)

namespace MatW1Inf

/-- The algebra over the polynomial ring of the parameters as an algebra of sequences. -/
def toPoints : MatW1Inf p MatPar MatPar.e₁ MatPar.e₃ MatPar.c →ₗ[MatPar] PointSeq p := eval (PointSeq.gen p)

/-- The sequence of a generator consists of the normalized Miura fields. -/
@[simp] theorem toPoints_gen (s : ℕ) (a b : I) : toPoints p (gen p _ _ _ s a b) = PointSeq.gen p s a b :=
  eval_gen _ _ _ _

/-- A vector is determined by its sequence. -/
theorem toPoints_injective : Function.Injective (toPoints p) := fun x y h => by
  refine MatW1Inf.ext (wordMap_injective p ?_)
  rwa [toPoints, eval_eq_linearCombination, eval_eq_linearCombination] at h

variable [Nontrivial I]

/-- The map to the sequences is a homomorphism of vertex superalgebras. -/
theorem toPoints_isVertexHom : IsVertexHom (toPoints p) := by
  refine eval_isVertexHom MatPar.isSMulRegular_e₃ (fun x y h => ?_) PointSeq.gen_matrixOPE
  refine sub_eq_zero.mp (PointSeq.eq_zero_of_e₃_smul ?_)
  rw [smul_sub, sub_eq_zero]
  exact h

/-- The map to the sequences preserves the parity. -/
theorem toPoints_proj (q : Parity) (x : MatW1Inf p MatPar MatPar.e₁ MatPar.e₃ MatPar.c) :
    toPoints p (proj (𝕜 := MatPar) q x) = proj (𝕜 := MatPar) q (toPoints p x) :=
  eval_proj PointSeq.gen_matrixOPE.homog q x

end MatW1Inf

end Points

end RectangularW.Super
