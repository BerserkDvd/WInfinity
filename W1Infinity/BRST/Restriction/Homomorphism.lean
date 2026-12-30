module

public import VertexAlgebraTools.Constructions.SuperQuotients
public import W1Infinity.BRST.Restriction.BlockMap
public import VertexAlgebraTools.FreePairs.Projection

/-!
# The restriction homomorphism

Let the set of indices `I` be the union of two blocks `I₁`, `I₂`, and let `C` be a vertex superalgebra with two
systems of currents and pairs that commute with each other, one for each block. Let `a_ib = x_(i,b)`, `s_bi = y_(i,b)`
be free pairs, where `i ∈ I₂` and `b ∈ I₁`.

* `matterHom`: a system of currents and pairs in a vertex superalgebra defines a homomorphism from the algebra
  `V^Ψ(𝔤𝔩(I)) ⊗ Sb(I)`.
* `blockHom : V^Ψ(𝔤𝔩(I)) ⊗ Sb(I) → FreePairs ⊗ C` is the homomorphism that belongs to the free field realization for two
  blocks. It maps the total current `D_ib` to `(-1)^{|i|} a_ib` (`blockHom_total`).
* `restrict` is the composition of `blockHom` with the projection `FreePairs ⊗ C → C` that annihilates the creation
  operators of the pairs (`killPairs`). It is a linear map.
* `restrictHom`: on the coset this linear map is a homomorphism of vertex superalgebras.

*Proof of the last statement.* A vector of the coset is annihilated by the modes `D_ib₍ₙ₎`, `n ≥ 0`, so its image in
`FreePairs ⊗ C` is annihilated by the modes `a_ib₍ₙ₎` (`blockHom_commute`). The projection respects the products of such
vectors (`killPairs_prod`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Restriction

open VertexAlgebraTools FreePairs VertexSuperAlgebra LinearOPE IndexCalculus W1Infinity.Calc MatterFields
open scoped TensorProduct

/-! ### Homomorphisms from the matter algebra -/

section Hom

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {W : Type*} [AddCommGroup W]
  [Module K W] [VertexSuperAlgebra K W] {p : I → Parity} {Ψ : K} {φ : (I × I) ⊕ (I ⊕ I) → W}

/-- **The universal property of `V^Ψ(𝔤𝔩(N|L)) ⊗ Sb`**: a family of currents and pairs defines a homomorphism. -/
def matterHom (h : HasOPE (matterOPE p Ψ) φ) : VertexAlgHom K (Matter p Ψ) W :=
  h.lift.comp (VertexAlgebraTools.inverseHom (toTensor _ _) (tensorEquiv _ _).bijective)

/-- The homomorphism maps the generators to the given vectors. -/
theorem matterHom_gen (h : HasOPE (matterOPE p Ψ) φ) (x : (I × I) ⊕ (I ⊕ I)) :
    matterHom h (Sum.elim (matterCurr p Ψ) (matterPair p Ψ) x) = φ x := by
  have e : Sum.elim (matterCurr p Ψ) (matterPair p Ψ) x = toTensor _ _ (Voa.gen (matterOPE p Ψ) x) := by
    rcases x with x | x
    · exact (toTensor_inl _ _ x).symm
    · exact (toTensor_inr _ _ x).symm
  have h1 := VertexAlgebraTools.inverseHom_apply (toTensor (glOPE p (Ψ - sdim K p) 1) (pairOPE K p))
    (tensorEquiv _ _).bijective
    (Voa.gen _ x)
  exact (congrArg h.lift ((congrArg _ e).trans h1)).trans (h.lift_gen x)

end Hom

/-! ### The homomorphism to the free fields -/

section Block

variable {K : Type*} [Field K] [Algebra ℚ K] {I I₁ I₂ : Type*} [Fintype I] [DecidableEq I] [Fintype I₁] [DecidableEq I₁]
  [Fintype I₂] [DecidableEq I₂] {p : I → Parity} {p₁ : I₁ → Parity} {p₂ : I₂ → Parity} {Ψ : K} {C : Type*}
  [AddCommGroup C] [Module K C] [VertexSuperAlgebra K C] {τ : BlockGen I₁ I₂ → C}

variable (K p₁ p₂) in
/-- The free fields in `FreePairs ⊗ C`: the pairs `a_ib = x_(i,b)`, `s_bi = y_(i,b)` in the first factor, and the
currents and pairs of the two blocks in the second factor. -/
def freeFields (τ : BlockGen I₁ I₂ → C) : FreeGen I₁ I₂ → FreePairs K (pairPar p₁ p₂) ⊗[K] C :=
  Sum.elim (fun g => Voa.gen (pairOPE K (pairPar p₁ p₂)) g ⊗ₜ vac (𝕜 := K)) fun g => vac (𝕜 := K) ⊗ₜ τ g

/-- The operator products of the free fields. -/
theorem freeFields_hasOPE (hτ : HasOPE (blockOPE p₁ p₂ Ψ) τ) : HasOPE (freeOPE p₁ p₂ Ψ) (freeFields K p₁ p₂ τ) :=
  ((gen_hasOPE (pairOPE K (pairPar p₁ p₂))).map VertexAlgebraTools.tensorInlHom).sum
    (hτ.map VertexAlgebraTools.tensorInrHom)
    fun _ _ n => VertexAlgebraTools.tensor_prod_left_right_nonneg (Int.natCast_nonneg n) _ _

variable (hτ : HasOPE (blockOPE p₁ p₂ Ψ) τ) (e : I ≃ I₁ ⊕ I₂) (hp : ∀ a, p a = Sum.elim p₁ p₂ (e a))

/-- **The homomorphism to the free fields** for a decomposition `e : I ≃ I₁ ⊕ I₂` of the set of indices in two blocks.
-/
def blockHom : VertexAlgHom K (Matter p Ψ) (FreePairs K (pairPar p₁ p₂) ⊗[K] C) :=
  matterHom (blockImage_hasOPE (freeFields_hasOPE hτ) e hp)

/-- The images of the currents and pairs. -/
theorem blockHom_gen (x : (I × I) ⊕ (I ⊕ I)) :
    blockHom hτ e hp (Sum.elim (matterCurr p Ψ) (matterPair p Ψ) x) =
      blockImage p₁ p₂ Ψ (freeFields K p₁ p₂ τ) (splitLab e x).1 (splitLab e x).2.1 (splitLab e x).2.2 :=
  matterHom_gen _ x

/-- **The total current `D_ib` is mapped to `(-1)^{|i|} a_ib`.** -/
theorem blockHom_total (i : I₂) (b : I₁) :
    blockHom hτ e hp (totalCurrent p Ψ (e.symm (.inr i), e.symm (.inl b))) =
      sg K p₂ i i • (Voa.gen (pairOPE K (pairPar p₁ p₂)) (.inl (i, b)) ⊗ₜ vac (𝕜 := K)) := by
  have h1 := blockHom_gen hτ e hp (.inl (e.symm (.inr i), e.symm (.inl b)))
  have h2 := blockHom_gen hτ e hp (.inr (.inr (e.symm (.inr i))))
  have h3 := blockHom_gen hτ e hp (.inr (.inl (e.symm (.inl b))))
  simp only [splitLab, Sum.elim_inl, Sum.elim_inr, Equiv.apply_symm_apply] at h1 h2 h3
  rw [totalCurrent_eq, map_add, VertexAlgHom.map_prod, h1, h2, h3]
  exact sub_add_cancel _ _

/-! ### The restriction -/

/-- **The restriction** `V^Ψ(𝔤𝔩(I)) ⊗ Sb(I) → C`: the homomorphism to the free fields, followed by the projection that
annihilates the pairs `a`, `s`. It is a linear map. -/
def restrict : Matter p Ψ →ₗ[K] C := killPairs (pairPar p₁ p₂) ∘ₗ (blockHom hτ e hp).toLinearMap

/-- The images of the elements of the coset commute with the fields `a_ib`. -/
private theorem blockHom_commute {x : Matter p Ψ} (hx : x ∈ (cornerCoset p Ψ).carrier) (j : I₂ × I₁) (n : ℕ) :
    prod (𝕜 := K) (n : ℤ) (Voa.gen (pairOPE K (pairPar p₁ p₂)) (.inl j) ⊗ₜ[K] vac (𝕜 := K))
      (blockHom hτ e hp x) = 0 := by
  have h := congrArg (blockHom hτ e hp) (mem_commutant.mp hx (e.symm (.inr j.1), e.symm (.inl j.2)) n)
  rw [VertexAlgHom.map_prod, blockHom_total, map_zero, map_smul, LinearMap.smul_apply] at h
  have h2 := congrArg (sg K p₂ j.1 j.1 • ·) h
  simpa only [smul_smul, sg, Parity.koszulSign_mul_self, one_smul, smul_zero] using h2

/-- **The restriction is a homomorphism on the coset.** -/
def restrictHom : VertexAlgHom K (cornerCoset p Ψ).carrier C where
  toLinearMap := restrict hτ e hp ∘ₗ (cornerCoset p Ψ).carrier.subtype
  map_proj' r x := by
    change killPairs _ (blockHom hτ e hp (proj (𝕜 := K) r x.1)) = proj (𝕜 := K) r (killPairs _ (blockHom hτ e hp x.1))
    rw [VertexAlgHom.map_proj, killPairs_proj]
  map_vac' := by
    change killPairs _ (blockHom hτ e hp (vac (𝕜 := K))) = _
    rw [VertexAlgHom.map_vac]
    exact killPairs_inr _ _
  map_T' x := by
    have h := killPairs_prod (pairPar p₁ p₂) (blockHom_commute hτ e hp x.2)
      (fun j n => prod_vac_nonneg (n : ℤ) _ (Int.natCast_nonneg n)) (-2)
    rw [prod_neg_two_vac, VertexAlgebraTools.tensor_vac_eq, killPairs_inr, prod_neg_two_vac] at h
    change killPairs _ (blockHom hτ e hp (T (𝕜 := K) x.1)) = T (𝕜 := K) (killPairs _ (blockHom hτ e hp x.1))
    rw [VertexAlgHom.map_T, h]
  map_prod' n x y := by
    change killPairs _ (blockHom hτ e hp (prod (𝕜 := K) n x.1 y.1)) = _
    rw [VertexAlgHom.map_prod]
    exact killPairs_prod _ (blockHom_commute hτ e hp x.2) (blockHom_commute hτ e hp y.2) n

/-- The values of the restriction homomorphism. -/
theorem restrictHom_apply (x : (cornerCoset p Ψ).carrier) : restrictHom hτ e hp x = restrict hτ e hp x.1 := rfl

end Block

end W1Infinity.BRST.Restriction
