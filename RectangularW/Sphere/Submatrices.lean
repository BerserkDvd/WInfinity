module

public import RectangularW.IndexMap
public import RectangularW.Vacuum
public import VertexAlgebraTools.Correlators.Definition

/-!
# Correlators do not depend on the size of the matrices

An embedding `ι : J ↪ I` of the sets of matrix indices gives an injective homomorphism `indexMap ι` between the algebras
`W_{1+∞}` with matrix coefficients at the same parameters `ε₁, ε₃, c`. It maps `uₛ^{ab}` to `uₛ^{ι(a)ι(b)}`, and it
preserves the vacuum expectation value (`MatW1Inf.vacExp_indexMap`). So the correlators of fields that belong to a
submatrix are those of the algebra for this submatrix:

the correlator of the fields `u_{sᵢ}^{ι(aᵢ)ι(bᵢ)}(xᵢ)` for the index set `I` is equal to the correlator of the fields
`u_{sᵢ}^{aᵢbᵢ}(xᵢ)` for the index set `J` (`MatW1Inf.cor_indexMap`, and `MatW1Inf.cor_miuraSeq_embedding` for the
coefficients of the Miura operator). The base ring is a commutative `ℚ`-algebra, and both index sets have at least two
elements.
-/

@[expose] public section

noncomputable section

namespace RectangularW

namespace MatW1Inf

open VertexAlgebraTools VertexSuperAlgebra

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I J : Type*} [DecidableEq I] [Fintype I] [Nontrivial I]
  [DecidableEq J] [Fintype J] [Nontrivial J] {ε₁ ε₃ c : R}

/-- The homomorphism for an embedding of the index sets preserves the vacuum expectation value. -/
theorem vacExp_indexMap (ι : J ↪ I) (x : MatW1Inf J R ε₁ ε₃ c) :
    vacExp I ε₁ ε₃ c (indexMap ι x) = vacExp J ε₁ ε₃ c x := by
  have hι := isVertexHom_of_hom (indexMap (R := R) (ε₁ := ε₁) (ε₃ := ε₃) (c := c) ι)
  have h : (vacExp I ε₁ ε₃ c).comp (indexMap ι).toLinearMap = vacExp J ε₁ ε₃ c :=
    vacExp_unique ((congrArg _ hι.map_vac).trans vacExp_vac) fun s a b r x => by
      refine (congrArg _ ((hι.map_prod _ _ _).trans ?_)).trans (vacExp_gen s (ι a) (ι b) r (indexMap ι x))
      exact congrArg (fun y => prod (𝕜 := R) _ y _) (indexMap_gen ι s a b)
  exact LinearMap.congr_fun h x

variable {n : ℕ}

/-- **Correlators of submatrices.** The correlators of the images of fields under the homomorphism for an embedding of
the index sets are the correlators of these fields. -/
theorem cor_indexMap (ι : J ↪ I) (b : Fin n → MatW1Inf J R ε₁ ε₃ c) :
    cor (vacExp I ε₁ ε₃ c) (fun i => indexMap ι (b i)) (vac (𝕜 := R)) =
      cor (vacExp J ε₁ ε₃ c) b (vac (𝕜 := R)) :=
  (congrArg _ (isVertexHom_of_hom (indexMap ι)).map_vac.symm).trans
    (cor_hom (indexMap ι) (vacExp_indexMap ι) b (vac (𝕜 := R)))

/-- **The correlators of the coefficients of the Miura operator do not depend on the size of the matrices.** -/
theorem cor_miuraSeq_embedding (ι : J ↪ I) (s : Fin n → ℕ) (a b : Fin n → J) :
    cor (vacExp I ε₁ ε₃ c) (fun i => miuraSeq ε₁ (gen ε₁ ε₃ c) (s i) (ι (a i)) (ι (b i))) (vac (𝕜 := R)) =
      cor (vacExp J ε₁ ε₃ c) (fun i => miuraSeq ε₁ (gen ε₁ ε₃ c) (s i) (a i) (b i)) (vac (𝕜 := R)) := by
  rw [← cor_indexMap ι]
  refine congrArg (fun f => cor _ f _) (funext fun i => ?_)
  rcases s i with _ | s
  · exact (congrArg (· • _) (dl_embedding ι _ _)).trans
      ((congrArg _ (isVertexHom_of_hom (indexMap ι)).map_vac.symm).trans (map_smul (indexMap ι) _ _).symm)
  · exact (congrArg _ (indexMap_gen ι s _ _).symm).trans (map_smul (indexMap ι) _ _).symm

end MatW1Inf

end RectangularW
