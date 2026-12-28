module

public import W1Infinity.BRST.Weyl.Letters
public import W1Infinity.BRST.Weyl.TensorLetters
public import W1Infinity.BRST.TensorHom

/-!
# Pairs of letters

Let `A₁`, `A₂` be the vertex superalgebras of two lists of linear operator products with the letters of two
representations `τ₁`, `τ₂`. The tensor product `A₁ ⊗ A₂` contains the vectors `u ⊗ v`, where `u` is a combination of
letters of `τ₁`, and `v` is a combination of letters of `τ₂`.

* `letterPair τ₁ τ₂`: the linear map `u ⊗ v ↦ u ⊗ v` from the tensor product of the two representations to `A₁ ⊗ A₂`.
  It is the case of the map `tmulMap` (`TensorLetters`) for the letters of the two representations.
* `letterPair_homog`: the map preserves the parity.
* `letterPair_prod`: the operator products of two vectors in the image are regular.
* `prod_inl_letterPair_zero`, `prod_inr_letterPair_zero`: **the zero modes of the fields `a ⊗ 1` and `1 ⊗ b` act on the
  image by the two representations**, with the usual sign for `1 ⊗ b`. The positive modes annihilate the image
  (`prod_inl_letterPair_pos`, `prod_inr_letterPair_pos`).
* `letterPair_mem_weyl`: the image is contained in the tensor product of the two Weyl modules.

So the vectors in the image have the operator products of letters for the tensor product of the two representations.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE
open W1Infinity.VOA.CosetInvariants
open Cohomology (tmulSpan tmul_mem_tmulSpan)
open scoped TensorProduct

variable {K G₁ G₂ J₁ J₂ : Type*} [Field K] {D₁ : LinearOPE K G₁} {D₂ : LinearOPE K G₂} (τ₁ : LetterRep D₁ J₁)
  (τ₂ : LetterRep D₂ J₂)

/-- **Pairs of letters**: the linear map `u ⊗ v ↦ u ⊗ v` from the tensor product of two representations to the tensor
product of the algebras with letters. -/
abbrev letterPair : (J₁ × J₂ →₀ K) →ₗ[K] (D₁.extend τ₁).Voa ⊗[K] (D₂.extend τ₂).Voa :=
  tmulMap (letterMap τ₁) (letterMap τ₂)

/-- The pair of two letters. -/
theorem letterPair_single (j : J₁ × J₂) :
    letterPair τ₁ τ₂ (Finsupp.single j 1) = letterVec τ₁ j.1 ⊗ₜ[K] letterVec τ₂ j.2 := by
  rw [← letterMap_single, ← letterMap_single, ← tmulMap_pair, pair_single, mul_one]

variable [Algebra ℚ K]

/-- **The parity.** Let `|i| + |j| = r` for all pairs `m_i ⊗ m_j` of basis vectors that occur in the vector `u`. Then
the pair of letters that belongs to `u` has the parity `r`. -/
theorem letterPair_homog {r : Parity} {u : J₁ × J₂ →₀ K} (h : ∀ j ∈ u.support, τ₁.par j.1 + τ₂.par j.2 = r) :
    proj (𝕜 := K) r (letterPair τ₁ τ₂ u) = letterPair τ₁ τ₂ u := by
  have h1 : ∀ j ∈ u.support, proj (𝕜 := K) r (letterPair τ₁ τ₂ (Finsupp.single j (u j))) =
      letterPair τ₁ τ₂ (Finsupp.single j (u j)) := fun j hj => by
    rw [← mul_one (u j), ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul, letterPair_single, ← h j hj]
    exact congrArg _ (tensorProj_tmul_homog (𝕜 := K) (Voa.gen_homog (D₁.extend τ₁) (.inr j.1))
      (Voa.gen_homog (D₂.extend τ₂) (.inr j.2)))
  conv_lhs => rw [← Finsupp.sum_single u]
  conv_rhs => rw [← Finsupp.sum_single u]
  rw [Finsupp.sum, map_sum, map_sum]
  exact Finset.sum_congr rfl h1

/-- The operator products of two pairs of letters are regular. -/
theorem letterPair_prod (u v : J₁ × J₂ →₀ K) (n : ℕ) :
    prod (𝕜 := K) (n : ℤ) (letterPair τ₁ τ₂ u) (letterPair τ₁ τ₂ v) = 0 := by
  -- the letters in one factor have regular products
  have h₁ : ∀ i j (r : ℤ), 0 ≤ r → prod (𝕜 := K) r (letterVec τ₁ i) (letterVec τ₁ j) = 0 := fun i j r hr => by
    obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le hr
    exact (gen_hasOPE (D₁.extend τ₁)).comm_of_eq_zero (extend_lin_inr_inr τ₁ i j) rfl rfl r
  have h₂ : ∀ i j (r : ℤ), 0 ≤ r → prod (𝕜 := K) r (letterVec τ₂ i) (letterVec τ₂ j) = 0 := fun i j r hr => by
    obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le hr
    exact (gen_hasOPE (D₂.extend τ₂)).comm_of_eq_zero (extend_lin_inr_inr τ₂ i j) rfl rfl r
  -- in every term of the product in the tensor product one of the two factors is a nonnegative mode
  have h : ∀ i j, prod (𝕜 := K) (n : ℤ) (letterPair τ₁ τ₂ (Finsupp.single i 1))
      (letterPair τ₁ τ₂ (Finsupp.single j 1)) = 0 := fun i j => by
    have h3 : ∀ r : ℤ, tensorProdTerm (𝕜 := K) n r (letterVec τ₁ i.1) (letterVec τ₂ i.2) (letterVec τ₁ j.1)
        (letterVec τ₂ j.2) = 0 := fun r => by
      rw [tensorProdTerm_homog (𝕜 := K) n r (Voa.gen_homog (D₂.extend τ₂) (.inr i.2))
        (Voa.gen_homog (D₁.extend τ₁) (.inr j.1))]
      rcases le_or_gt 0 r with hr | hr
      · rw [h₁ _ _ r hr, TensorProduct.zero_tmul, smul_zero]
      · rw [h₂ _ _ _ (by omega), TensorProduct.tmul_zero, smul_zero]
    rw [letterPair_single, letterPair_single, tensor_prod_tmul,
      tensorProdPure_eq_sum_Icc (A := 0) (B := 0) _ _ _ _ _ (fun r _ => h3 r) fun r _ => h3 r]
    exact Finset.sum_eq_zero fun r _ => h3 r
  have h4 : ∀ i, (prod (𝕜 := K) (n : ℤ) (letterPair τ₁ τ₂ (Finsupp.single i 1))) ∘ₗ letterPair τ₁ τ₂ = 0 := fun i =>
    Finsupp.lhom_ext' fun j => LinearMap.ext_ring (h i j)
  have h5 : (prod (𝕜 := K) (V := (D₁.extend τ₁).Voa ⊗[K] (D₂.extend τ₂).Voa) (n : ℤ)).flip (letterPair τ₁ τ₂ v) ∘ₗ
      letterPair τ₁ τ₂ = 0 := Finsupp.lhom_ext' fun i => LinearMap.ext_ring (LinearMap.congr_fun (h4 i) v)
  exact LinearMap.congr_fun h5 u

/-! ### The action of the fields -/

/-- The zero modes of the fields `a ⊗ 1` act on the pairs of letters by the first representation. -/
theorem prod_inl_letterPair_zero (a : G₁) (u : J₁ × J₂ →₀ K) :
    prod (𝕜 := K) 0 (tensorInlHom (𝕜 := K) (W := (D₂.extend τ₂).Voa) (Voa.gen (D₁.extend τ₁) (.inl a)))
      (letterPair τ₁ τ₂ u) = letterPair τ₁ τ₂ (mapPair (Finsupp.linearCombination K (τ₁.act a)) LinearMap.id u) :=
  prod_tmulMap_inl (fun u => by rw [Voa.prod_gen, op_letterMap_zero]) u

/-- The positive modes of the fields `a ⊗ 1` annihilate the pairs of letters. -/
theorem prod_inl_letterPair_pos (a : G₁) {n : ℤ} (hn : 1 ≤ n) (u : J₁ × J₂ →₀ K) :
    prod (𝕜 := K) n (tensorInlHom (𝕜 := K) (W := (D₂.extend τ₂).Voa) (Voa.gen (D₁.extend τ₁) (.inl a)))
      (letterPair τ₁ τ₂ u) = 0 :=
  (prod_tmulMap_inl (A := 0) (fun u => by rw [Voa.prod_gen, op_letterMap_pos _ _ hn, LinearMap.zero_apply, map_zero])
    u).trans (by simp [mapPair])

variable {τ₁} {I₁ : Type*} [DecidableEq I₁] {p₁ : I₁ → Parity} {ρ₁ : GlRep K p₁ J₁} (hp : ∀ j, τ₁.par j = ρ₁.par j)
include hp

/-- The letters of the first representation have the parities of the basis vectors. -/
private theorem letterMap_single_homog (j : J₁) :
    proj (𝕜 := K) (ρ₁.par j) (letterMap τ₁ (Finsupp.single j 1)) = letterMap τ₁ (Finsupp.single j 1) := by
  rw [letterMap_single, ← hp]
  exact Voa.gen_homog (D₁.extend τ₁) (.inr j)

/-- The zero modes of the fields `1 ⊗ b` act on the pairs of letters by the second representation, with the sign
`(-1)^{|b||u|}` for `u ⊗ v`. The representation `ρ₁` of a general linear superalgebra enters only through the parities
of its basis vectors. They have to agree with the parities of the letters of `τ₁`. -/
theorem prod_inr_letterPair_zero (b : G₂) (u : J₁ × J₂ →₀ K) :
    prod (𝕜 := K) 0 (tensorInrHom (𝕜 := K) (V := (D₁.extend τ₁).Voa) (Voa.gen (D₂.extend τ₂) (.inl b)))
      (letterPair τ₁ τ₂ u) =
        letterPair τ₁ τ₂ (mapPair (ρ₁.signOp (D₂.par b)) (Finsupp.linearCombination K (τ₂.act b)) u) :=
  prod_tmulMap_inr (letterMap_single_homog hp) (Voa.gen_homog (D₂.extend τ₂) (.inl b))
    (fun u => by rw [Voa.prod_gen, op_letterMap_zero]) u

/-- The positive modes of the fields `1 ⊗ b` annihilate the pairs of letters. -/
theorem prod_inr_letterPair_pos (b : G₂) {n : ℤ} (hn : 1 ≤ n) (u : J₁ × J₂ →₀ K) :
    prod (𝕜 := K) n (tensorInrHom (𝕜 := K) (V := (D₁.extend τ₁).Voa) (Voa.gen (D₂.extend τ₂) (.inl b)))
      (letterPair τ₁ τ₂ u) = 0 :=
  (prod_tmulMap_inr (A := 0) (letterMap_single_homog hp) (Voa.gen_homog (D₂.extend τ₂) (.inl b))
    (fun u => by rw [Voa.prod_gen, op_letterMap_pos _ _ hn, LinearMap.zero_apply, map_zero]) u).trans
      (by simp [mapPair])

omit hp in
omit [Algebra ℚ K] in
/-- The pairs of letters belong to the tensor product of the two Weyl modules. -/
theorem letterPair_mem_weyl (u : J₁ × J₂ →₀ K) : letterPair τ₁ τ₂ u ∈ tmulSpan (weyl τ₁) (weyl τ₂) := by
  induction u using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact zero_mem _
  | add u v hu hv => rw [map_add]; exact add_mem hu hv
  | single j c =>
    rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, letterPair_single]
    exact Submodule.smul_mem _ _ (tmul_mem_tmulSpan (letterVec_mem_weyl τ₁ j.1) (letterVec_mem_weyl τ₂ j.2))

end W1Infinity.BRST
