module

public import RectangularW.Coproduct
public import VertexAlgebraTools.Constructions.TrivialAlgebra

import RectangularW.Points

/-!
# The counit, and the injectivity of the coproduct

* `MatW1Inf.counit`: at `c = 0` there is a homomorphism from the algebra `MatW1Inf I R ε₁ ε₃ 0` to the trivial vertex
  algebra `R` (`VertexAlgebraTools.Constructions.TrivialAlgebra`) that maps all generators to zero. It maps a vector to
  its coefficient at the empty word (`MatW1Inf.counit_apply`).
* `MatW1Inf.counit_left`, `MatW1Inf.counit_right`: it is a counit for the coproduct. Together with the coassociativity
  `MatW1Inf.coprod_coassoc` this says that for fixed `ε₁`, `ε₃` the algebras `MatW1Inf I R ε₁ ε₃ c`, for all `c` in
  `R`, form a coassociative and counital coalgebra in vertex algebras, graded by the additive group of `R`.
* `MatW1Inf.coprod_injective`: the coproduct is injective, for all parameters in every commutative `ℚ`-algebra.

*Proof of the injectivity.* Let the degree of a word in the generators be the sum of the weights `s + 1` of the
generators `uₛ` in it; the derivatives are not counted. In `Δuₛ^{ab} - uₛ^{ab} ⊗ 1` all vectors in the first factor have
a degree less than `s + 1`. The degree of a product is at most the sum of the degrees. So for every word `w` the
difference `Δw - w ⊗ 1` is a combination of vectors `x ⊗ y`, where the degree of `x` is less than the degree of `w`.
Such a map is injective (`injective_of_leading` in `VertexAlgebraTools.Constructions.Coproducts`).

The counit is the augmentation of Gaiotto, Rapčák and Zhou, arXiv:2309.16929, §4.6.
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra
open scoped TensorProduct

/-! ### Families of zero vectors -/

section Zero

variable {R V W I : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V]
  [AddCommGroup W] [Module R W] [VertexAlgebra R W]

/-- At `c = 0` the zero vectors of every vertex algebra have the operator products of the generators. -/
theorem matrixOPE_zero [DecidableEq I] (ε₁ ε₃ : R) : MatrixOPE ε₁ ε₃ 0 fun (_ : ℕ) (_ _ : I) => (0 : V) where
  one_zero s a b a' b' := by simp
  one_succ r n a b a' b' := by simp
  one_top s a b a' b' := by simp
  one_gt _ a b a' b' := by simp
  two_zero a b _ s a' b' := by simp [tail]

variable [Fintype I]

/-- The formula for the coproduct, if the vectors in the first factor and the first parameter are zero. -/
private theorem deltaOf_zero_left (ε₁ ε₃ : R) (v : ℕ → I → I → W) (s : ℕ) (a b : I) :
    deltaOf ε₁ ε₃ 0 (fun _ _ _ => (0 : V)) v s a b = vac (𝕜 := R) ⊗ₜ v s a b := by
  rw [deltaOf, Finset.sum_eq_single (0, s)]
  · simp
  · rintro ⟨_ | r, q⟩ hq hne
    · rw [Finset.HasAntidiagonal.mem_antidiagonal, zero_add] at hq
      exact absurd (congrArg (Prod.mk 0) hq) hne
    · rw [genChoose_zero_succ, mul_zero, zero_smul]
  · simp

/-- The formula for the coproduct, if the vectors in the second factor are zero. -/
private theorem deltaOf_zero_right (ε₁ ε₃ x : R) (u : ℕ → I → I → V) (s : ℕ) (a b : I) :
    deltaOf ε₁ ε₃ x u (fun _ _ _ => (0 : W)) s a b = u s a b ⊗ₜ vac (𝕜 := R) := by
  simp only [deltaOf, iterate_map_zero, TensorProduct.tmul_zero, smul_zero, Finset.sum_const_zero, add_zero]

end Zero

/-! ### The counit -/

namespace MatW1Inf

variable {R I : Type*} [CommRing R] [Algebra ℚ R] [DecidableEq I] [Fintype I] [Nontrivial I] (ε₁ ε₃ c : R)

/-- At `c = 0` the linear map that maps all nonempty words in the generators to zero is a homomorphism. -/
theorem eval_zero_isVertexHom : IsVertexHom (eval (fun _ _ _ => 0) : MatW1Inf I R ε₁ ε₃ 0 →ₗ[R] R) := by
  -- the universal property over the polynomial ring of the parameters, where `ε₃` is not a zero divisor
  have h := eval_isVertexHom (I := I) MatPar.isSMulRegular_e₃ MatPar.isSMulRegular_e₃
    (matrixOPE_zero (V := MatPar) MatPar.e₁ MatPar.e₃)
  have h' := eval_isVertexHom_of_map (matParHom_e₁ ε₁ ε₃ 0) (matParHom_e₃ ε₁ ε₃ 0) (map_zero (matParHom ε₁ ε₃ 0))
    ((ringHom_isVertexHom (matParHom ε₁ ε₃ 0)).comp h)
  simpa only [LinearMap.comp_apply, eval_gen, map_zero] using h'

/-- **The counit**: at `c = 0`, the homomorphism to the trivial vertex algebra `R` that maps all generators to zero. -/
def counit : VertexAlgHom R (MatW1Inf I R ε₁ ε₃ 0) R := (eval_zero_isVertexHom ε₁ ε₃).toHom

/-- The counit maps the generators to zero. -/
@[simp] theorem counit_gen (s : ℕ) (a b : I) : counit ε₁ ε₃ (gen ε₁ ε₃ 0 s a b) = 0 := eval_gen _ s a b

/-- The value of the counit is the coefficient of the empty word. -/
theorem counit_apply (x : MatW1Inf I R ε₁ ε₃ 0) : counit ε₁ ε₃ x = x.coeff 0 := by
  have h : (counit ε₁ ε₃).toLinearMap = Finsupp.lapply 0 ∘ₗ
      (coeffLinear : MatW1Inf I R ε₁ ε₃ 0 ≃ₗ[R] MatMonomial I →₀ R).toLinearMap := by
    refine basis.ext fun m => (eval_basis _ m).trans ?_
    change _ = Finsupp.single m 1 0
    by_cases hm : m = 0
    · rw [hm, Finsupp.single_eq_same, ordered, Multiset.toList_zero]; rfl
    · obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero hm
      rw [Finsupp.single_eq_of_ne (Ne.symm hm)]
      exact modeWord_eq_zero (by rwa [← Multiset.mem_coe, coe_ordered]) rfl
  exact LinearMap.congr_fun h x

/-- **The counit on the left factor**: `(counit ⊗ id)(Δx) = 1 ⊗ x`, where the vector `x` of the algebra with the
parameter `0 + c` is regarded as a vector of the algebra with the parameter `c`. -/
theorem counit_left : (tensorHom (counit ε₁ ε₃) (VertexAlgHom.id (𝕜 := R) (MatW1Inf I R ε₁ ε₃ c))).comp
    (coprod ε₁ ε₃ 0 c) = (tensorInr R R (MatW1Inf I R ε₁ ε₃ c)).comp (castC ε₁ ε₃ (zero_add c)) := by
  refine hom_ext fun s a b => ?_
  rw [hom_comp_apply, hom_comp_apply, coprod_gen, castC_gen, deltaGen, tensorHom_deltaOf, mul_zero]
  simp only [counit_gen]
  exact deltaOf_zero_left ε₁ ε₃ _ s a b

/-- **The counit on the right factor**: `(id ⊗ counit)(Δx) = x ⊗ 1`, where the vector `x` of the algebra with the
parameter `c + 0` is regarded as a vector of the algebra with the parameter `c`. -/
theorem counit_right : (tensorHom (VertexAlgHom.id (𝕜 := R) (MatW1Inf I R ε₁ ε₃ c)) (counit ε₁ ε₃)).comp
    (coprod ε₁ ε₃ c 0) = (tensorInl R (MatW1Inf I R ε₁ ε₃ c) R).comp (castC ε₁ ε₃ (add_zero c)) := by
  refine hom_ext fun s a b => ?_
  rw [hom_comp_apply, hom_comp_apply, coprod_gen, castC_gen, deltaGen, tensorHom_deltaOf]
  simp only [counit_gen]
  exact deltaOf_zero_right ε₁ ε₃ _ _ s a b

end MatW1Inf

/-! ### Injectivity of the coproduct -/

namespace MatW1Inf

variable {R I : Type*} [CommRing R] [Algebra ℚ R] [DecidableEq I] [Fintype I] [Nontrivial I] (ε₁ ε₃ c₁ c₂ : R)

/-- In `Δuₛ^{ab} - uₛ^{ab} ⊗ 1` the vectors in the first factor have a degree less than `s + 1`. -/
private theorem deltaGen_sub_mem (s : ℕ) (a b : I) :
    deltaGen ε₁ ε₃ c₁ c₂ s a b - gen ε₁ ε₃ c₁ s a b ⊗ₜ vac (𝕜 := R) ∈
      lowTensor (MatW1Inf I R ε₁ ε₃ c₂) (matGen (gen ε₁ ε₃ c₁)) matWt (s + 1) := by
  rw [deltaGen, deltaOf, add_assoc, add_sub_cancel_left]
  refine add_mem (sum_mem fun q _ => Submodule.smul_mem _ _ ?_) (sum_mem fun p hp => sum_mem fun q _ =>
    Submodule.smul_mem _ _ (sum_mem fun e _ => ?_))
  · exact tmul_mem_lowTensor (Nat.succ_pos s) vac_mem_wordSpan _
  · exact tmul_mem_lowTensor (Nat.succ_lt_succ (Finset.mem_range.mp hp))
      (gen_mem_wordSpan (g := matGen (gen ε₁ ε₃ c₁)) (deg := matWt) (p, a, e) le_rfl) _

/-- **The coproduct is injective**, for all parameters in every commutative `ℚ`-algebra. -/
theorem coprod_injective : Function.Injective (coprod (I := I) ε₁ ε₃ c₁ c₂) := by
  refine injective_of_leading (g := matGen (gen ε₁ ε₃ c₁)) (h := matGen (gen ε₁ ε₃ (c₁ + c₂)))
    (φ := (coprod (I := I) ε₁ ε₃ c₁ c₂).toLinearMap) (WtBound.poleBound gen_wtBound) (isVertexHom_of_hom _)
    (fun i => ?_) ordered coe_ordered ?_ ?_ (χ := Finsupp.lapply 0 ∘ₗ coeffLinear.toLinearMap) ?_
  · have h := deltaGen_sub_mem ε₁ ε₃ c₁ c₂ i.1 i.2.1 i.2.2
    rwa [← coprod_gen] at h
  · simpa only [← basis_eq_modeWord] using (basis (I := I) (ε₁ := ε₁) (ε₃ := ε₃) (c := c₁ + c₂)).span_eq
  · simpa only [← basis_eq_modeWord] using (basis (I := I) (ε₁ := ε₁) (ε₃ := ε₃) (c := c₁)).linearIndependent
  · change (vac (𝕜 := R) : MatW1Inf I R ε₁ ε₃ c₂).coeff 0 = 1
    rw [vac_eq_basis, coeff_basis, Finsupp.single_eq_same]

end MatW1Inf

end RectangularW
