module

public import VertexAlgebraTools.Representations.BlockTypes
public import W1Infinity.BRST.LineOperators.Blocks.MatterModules
public import W1Infinity.BRST.Restriction.BlockTotals
public import W1Infinity.BRST.Restriction.Coproduct

import W1Infinity.BRST.LineOperators.Blocks.BlockImages

/-!
# The free field realization for two blocks, with letters

Let `e : I ≃ I₁ ⊕ I₂` be a decomposition of the set of indices in two blocks. The free field realization of
`W1Infinity.BRST.Restriction` is a homomorphism `r` from the matter algebra of `𝔤𝔩(I)` to the tensor product of the free
pairs `a_ib`, `s_bi`, `i ∈ I₂`, `b ∈ I₁`, and of the matter algebras of the two blocks. This file extends it to the
matter modules of representations `ρ`, `ρ₁`, `ρ₂` of `𝔤𝔩(I)`, `𝔤𝔩(I₁)`, `𝔤𝔩(I₂)` that belong together
(`GlRep.IsBlockPair`) and have finite bases.

* `BlockExt Ψ ρ₁ ρ₂`: the free pairs times the matter algebras with the letters of `ρ₁` and `ρ₂`. `blockModule Ψ ρ₁ ρ₂`
  is the subspace of the free pairs times the matter modules of `ρ₁` and `ρ₂`.
* `blockExtHom`: the homomorphism `r` with values in this algebra. The images of the total currents are
  `D_ib ↦ (-1)^{|i|} a_ib` (`blockExtHom_total`), `D_bc ↦ D¹_bc + ∑ s_bi a_ic` (`blockExtHom_total₁`) and
  `D_ij ↦ D²_ij - ∑ (-1)^{|i|+|b|} a_ib s_bj` (`blockExtHom_total₂`).
* `exists_blockLift`: **the free field realization of the matter module.** There is a linear map `f` from the matter
  algebra with the letters of `ρ` to `BlockExt Ψ ρ₁ ρ₂` with `f(a₍ₙ₎v) = r(a)₍ₙ₎f(v)`. It maps the matter module of `ρ`
  to `blockModule Ψ ρ₁ ρ₂`, and for irrational `Ψ` it is injective on the matter module.

*Proof.* Give the conformal weight one to `a_ib` and to the currents, the weight `1/2` to the pairs `x`, `y`, and the
weight zero to `s_bi` and to the letters (`blockEnergy`). The homomorphism `r` preserves the weights (`blockImage_mem`).
So the vectors of the weight zero in `blockModule`, the lowest vectors, form a module over the zero modes of the
currents of `𝔤𝔩(I)` (`blockLowest`). They are the polynomials in the letters `s_bi₍₋₁₎` with coefficients in `ρ₁ ⊗ ρ₂`.
On the constants, that is on the vectors of `ρ₁ ⊗ ρ₂`, the zero modes of the currents of the two blocks act by the two
representations, and the zero modes of `A_ib` annihilate them. On all lowest vectors the zero mode of `A_ib` is, up to a
sign, the derivative with respect to `s_bi₍₋₁₎`. So every nonzero submodule contains a nonzero vector of `ρ₁ ⊗ ρ₂`
(`exists_blockTop_mem`), and therefore the lowest vectors contain a copy of `ρ` (`GlRep.IsBlockPair.exists_map`). By the
universal property of the matter module its inclusion extends to `f` (`exists_matterLift`). The kernel of `f` in the
matter module is a submodule, and the matter module is irreducible for irrational `Ψ`.

The map `f` is not a homomorphism of vertex superalgebras in general, because the copy of `ρ` can have the opposite
parity. In exchange there is no assumption about the parities of `ρ`, `ρ₁`, `ρ₂`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open VertexAlgebraTools VertexSuperAlgebra LinearOPE MatterFields FreePairs W1Infinity.BRST.Restriction
open Module.End (eigenspace mem_eigenspace_iff)
open scoped TensorProduct

/-! ### The homomorphism from the matter algebra -/

section Block

variable {K : Type*} [Field K] [Algebra ℚ K] {I I₁ I₂ J J₁ J₂ : Type*} [Fintype I] [DecidableEq I] [Fintype I₁]
  [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂] {p : I → Parity} {p₁ : I₁ → Parity} {p₂ : I₂ → Parity} (Ψ : K)
  (ρ₁ : GlRep K p₁ J₁) (ρ₂ : GlRep K p₂ J₂)

/-- **The free pairs `a_ib`, `s_bi` times the matter algebras with letters of the two blocks.** -/
abbrev BlockExt : Type _ := FreePairs K (pairPar p₁ p₂) ⊗[K] (MatterExt Ψ ρ₁ ⊗[K] MatterExt Ψ ρ₂)

/-- The inclusion of the algebra without letters. -/
def blockIncl : VertexAlgHom K (FreePairs K (pairPar p₁ p₂) ⊗[K] (Matter p₁ Ψ ⊗[K] Matter p₂ Ψ)) (BlockExt Ψ ρ₁ ρ₂) :=
  superTensorHom (VertexAlgHom.id _) (superTensorHom (matterIncl Ψ ρ₁) (matterIncl Ψ ρ₂))

/-- **The module for the two blocks**: the free pairs times the matter modules of `ρ₁` and `ρ₂`. -/
def blockModule : Submodule K (BlockExt Ψ ρ₁ ρ₂) := tmulSpan ⊤ (tmulSpan (matterModule Ψ ρ₁) (matterModule Ψ ρ₂))

/-- The modes of the elements of the algebra without letters preserve this module. -/
private theorem blockIncl_mem_stab (u : FreePairs K (pairPar p₁ p₂) ⊗[K] (Matter p₁ Ψ ⊗[K] Matter p₂ Ψ)) :
    blockIncl Ψ ρ₁ ρ₂ u ∈ stab (blockModule Ψ ρ₁ ρ₂) := by
  have h : ∀ u : Matter p₁ Ψ ⊗[K] Matter p₂ Ψ, superTensorHom (matterIncl Ψ ρ₁) (matterIncl Ψ ρ₂) u ∈
      stab (tmulSpan (matterModule Ψ ρ₁) (matterModule Ψ ρ₂)) := fun u => by
    induction u using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | tmul u v =>
      exact tmul_mem_stab (matterModule_graded Ψ ρ₁) (matterModule_graded Ψ ρ₂)
        (matterIncl_mem_stab Ψ ρ₁ u) (matterIncl_mem_stab Ψ ρ₂ v)
  induction u using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add]; exact add_mem hx hy
  | tmul u v =>
    exact tmul_mem_stab VertexAlgebraTools.isSuperSubspace_top
      (VertexAlgebraTools.tmulSpan_graded (matterModule_graded Ψ ρ₁)
      (matterModule_graded Ψ ρ₂)) (fun _ _ _ => Submodule.mem_top) (h v)

variable (e : I ≃ I₁ ⊕ I₂) (hp : ∀ a, p a = Sum.elim p₁ p₂ (e a))

/-- **The free field realization** of the matter algebra for two blocks, as a homomorphism to the algebra with letters.
-/
def blockExtHom : VertexAlgHom K (Matter p Ψ) (BlockExt Ψ ρ₁ ρ₂) :=
  (blockIncl Ψ ρ₁ ρ₂).comp (blockHom (twoMatter_hasOPE p₁ p₂ Ψ) e hp)

/-- The modes of its values preserve the module for the two blocks. -/
private theorem blockExtHom_mem_stab (a : Matter p Ψ) : blockExtHom Ψ ρ₁ ρ₂ e hp a ∈ stab (blockModule Ψ ρ₁ ρ₂) :=
  blockIncl_mem_stab Ψ ρ₁ ρ₂ _

/-! ### The images of the total currents -/

variable (p₁ p₂) in
/-- The total current of the first block, formed from the currents and pairs in the first factor. -/
theorem blockTotal₁_twoMatter (b c : I₁) :
    blockTotal₁ K (twoMatter p₁ p₂ Ψ) b c = totalCurrent p₁ Ψ (b, c) ⊗ₜ[K] vac (𝕜 := K) := by
  rw [totalCurrent_eq]
  refine Eq.trans ?_ (map_add (VertexAlgebraTools.tensorInlHom (𝕜 := K) (V := Matter p₁ Ψ) (W := Matter p₂ Ψ)) _ _).symm
  rw [VertexAlgHom.map_prod]
  rfl

variable (p₁ p₂) in
/-- The total current of the second block, formed from the currents and pairs in the second factor. -/
theorem blockTotal₂_twoMatter (i j : I₂) :
    blockTotal₂ K (twoMatter p₁ p₂ Ψ) i j = vac (𝕜 := K) ⊗ₜ[K] totalCurrent p₂ Ψ (i, j) := by
  rw [totalCurrent_eq]
  refine Eq.trans ?_ (map_add (VertexAlgebraTools.tensorInrHom (𝕜 := K) (V := Matter p₁ Ψ) (W := Matter p₂ Ψ)) _ _).symm
  rw [VertexAlgHom.map_prod]
  rfl

/-- The inclusion on the free pairs. -/
private theorem blockIncl_inl (a : FreePairs K (pairPar p₁ p₂)) :
    blockIncl Ψ ρ₁ ρ₂ (a ⊗ₜ vac (𝕜 := K)) = a ⊗ₜ vac (𝕜 := K) := by
  change a ⊗ₜ superTensorHom (matterIncl Ψ ρ₁) (matterIncl Ψ ρ₂) (vac (𝕜 := K)) = _
  rw [VertexAlgHom.map_vac]

/-- **The total current `D_ib` is mapped to `(-1)^{|i|} a_ib`.** -/
theorem blockExtHom_total (i : I₂) (b : I₁) :
    blockExtHom Ψ ρ₁ ρ₂ e hp (totalCurrent p Ψ (e.symm (.inr i), e.symm (.inl b))) =
      sg K p₂ i i • (Voa.gen (pairOPE K (pairPar p₁ p₂)) (.inl (i, b)) ⊗ₜ vac (𝕜 := K)) := by
  change blockIncl Ψ ρ₁ ρ₂ (blockHom _ e hp _) = _
  rw [blockHom_total, map_smul, blockIncl_inl]

/-- **The total current `D_bc` is mapped to the total current `D¹_bc` of the first block plus `∑ s_bi a_ic`.** -/
theorem blockExtHom_total₁ (b c : I₁) :
    blockExtHom Ψ ρ₁ ρ₂ e hp (totalCurrent p Ψ (e.symm (.inl b), e.symm (.inl c))) =
      vac (𝕜 := K) ⊗ₜ[K] ((matterExtCurrents Ψ ρ₁).X (b, c) ⊗ₜ[K] vac (𝕜 := K)) +
        ∑ i, prod (𝕜 := K) (-1) (Voa.gen (pairOPE K (pairPar p₁ p₂)) (.inr (i, b)) ⊗ₜ vac (𝕜 := K))
          (Voa.gen (pairOPE K (pairPar p₁ p₂)) (.inl (i, c)) ⊗ₜ vac (𝕜 := K)) := by
  have h : blockIncl Ψ ρ₁ ρ₂ (vac (𝕜 := K) ⊗ₜ[K] blockTotal₁ K (twoMatter p₁ p₂ Ψ) b c) =
      vac (𝕜 := K) ⊗ₜ[K] ((matterExtCurrents Ψ ρ₁).X (b, c) ⊗ₜ[K] vac (𝕜 := K)) := by
    rw [blockTotal₁_twoMatter]
    change vac (𝕜 := K) ⊗ₜ[K] (matterIncl Ψ ρ₁ (totalCurrent p₁ Ψ (b, c)) ⊗ₜ[K] matterIncl Ψ ρ₂ (vac (𝕜 := K))) = _
    rw [VertexAlgHom.map_vac]
    rfl
  change blockIncl Ψ ρ₁ ρ₂ (blockHom _ e hp _) = _
  rw [blockHom_total₁, map_add, h, map_sum]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [VertexAlgHom.map_prod, blockIncl_inl, blockIncl_inl])

/-- **The total current `D_ij` is mapped to the total current `D²_ij` of the second block minus
`∑ (-1)^{|i|+|b|} a_ib s_bj`.** -/
theorem blockExtHom_total₂ (i j : I₂) :
    blockExtHom Ψ ρ₁ ρ₂ e hp (totalCurrent p Ψ (e.symm (.inr i), e.symm (.inr j))) =
      vac (𝕜 := K) ⊗ₜ[K] (vac (𝕜 := K) ⊗ₜ[K] (matterExtCurrents Ψ ρ₂).X (i, j)) -
        ∑ b, (sg K p₂ i i * sg K p₁ b b) • prod (𝕜 := K) (-1)
          (Voa.gen (pairOPE K (pairPar p₁ p₂)) (.inl (i, b)) ⊗ₜ vac (𝕜 := K))
          (Voa.gen (pairOPE K (pairPar p₁ p₂)) (.inr (j, b)) ⊗ₜ vac (𝕜 := K)) := by
  have h : blockIncl Ψ ρ₁ ρ₂ (vac (𝕜 := K) ⊗ₜ[K] blockTotal₂ K (twoMatter p₁ p₂ Ψ) i j) =
      vac (𝕜 := K) ⊗ₜ[K] (vac (𝕜 := K) ⊗ₜ[K] (matterExtCurrents Ψ ρ₂).X (i, j)) := by
    rw [blockTotal₂_twoMatter]
    change vac (𝕜 := K) ⊗ₜ[K] (matterIncl Ψ ρ₁ (vac (𝕜 := K)) ⊗ₜ[K] matterIncl Ψ ρ₂ (totalCurrent p₂ Ψ (i, j))) = _
    rw [VertexAlgHom.map_vac]
    rfl
  change blockIncl Ψ ρ₁ ρ₂ (blockHom _ e hp _) = _
  rw [blockHom_total₂, map_sub, h, map_sum]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by
    rw [map_smul, VertexAlgHom.map_prod, blockIncl_inl, blockIncl_inl])

/-! ### The energy -/

/-- The energy on the tensor product of the two matter algebras with letters: twice the conformal weight for which the
currents have the weight one, the pairs the weight `1/2`, and the letters of the representations the weight zero. -/
private def twoEnergy : Module.End K (MatterExt Ψ ρ₁ ⊗[K] MatterExt Ψ ρ₂) :=
  tensorSum (matterEnergy Ψ ρ₁ (pairWeight p₁)) (matterEnergy Ψ ρ₂ (pairWeight p₂))

/-- This operator is an energy operator. -/
private theorem isEnergy_twoEnergy : IsEnergy (twoEnergy Ψ ρ₁ ρ₂) :=
  (isEnergy_matterEnergy Ψ ρ₁ _ rfl).tensor (isEnergy_matterEnergy Ψ ρ₂ _ rfl)

/-- **The energy for two blocks**: twice the conformal weight for which `a_ib` and the currents have the weight one, the
pairs `x`, `y` the weight `1/2`, and `s_bi` and the letters of the representations the weight zero. -/
private def blockEnergy : Module.End K (BlockExt Ψ ρ₁ ρ₂) :=
  tensorSum (pairWeightX K (pairPar p₁ p₂)).energy (twoEnergy Ψ ρ₁ ρ₂)

/-- This operator is an energy operator. -/
private theorem isEnergy_blockEnergy : IsEnergy (blockEnergy Ψ ρ₁ ρ₂) :=
  ((pairWeightX K _).isEnergy rfl).tensor (isEnergy_twoEnergy Ψ ρ₁ ρ₂)

/-- The energy of a vector of the free pairs. -/
private theorem blockEnergy_inl (a : FreePairs K (pairPar p₁ p₂)) : blockEnergy Ψ ρ₁ ρ₂ (a ⊗ₜ vac (𝕜 := K)) =
    (pairWeightX K (pairPar p₁ p₂)).energy a ⊗ₜ vac (𝕜 := K) := by
  rw [blockEnergy, tensorSum_tmul, (isEnergy_twoEnergy Ψ ρ₁ ρ₂).map_vac, TensorProduct.tmul_zero, add_zero]

/-- The energy of a vector of the matter algebras of the blocks. -/
private theorem blockEnergy_inr (c : MatterExt Ψ ρ₁ ⊗[K] MatterExt Ψ ρ₂) : blockEnergy Ψ ρ₁ ρ₂ (vac (𝕜 := K) ⊗ₜ c) =
    vac (𝕜 := K) ⊗ₜ twoEnergy Ψ ρ₁ ρ₂ c := by
  rw [blockEnergy, tensorSum_tmul, Voa.vac_eq, Weight.energy_vac, TensorProduct.zero_tmul, zero_add]

/-- The energies of the images of the currents and pairs with indices in `I`. -/
private theorem blockEnergy_gen (x : (I × I) ⊕ (I ⊕ I)) :
    blockEnergy Ψ ρ₁ ρ₂ (blockExtHom Ψ ρ₁ ρ₂ e hp (Sum.elim (matterCurr p Ψ) (matterPair p Ψ) x)) =
      ((Sum.elim (fun _ => 2) (fun _ => 1) x : ℕ) : K) •
        blockExtHom Ψ ρ₁ ρ₂ e hp (Sum.elim (matterCurr p Ψ) (matterPair p Ψ) x) := by
  -- the energies of the free fields
  have h0 : ∀ a, blockIncl Ψ ρ₁ ρ₂ (freeFields K p₁ p₂ (twoMatter p₁ p₂ Ψ) (.inl a)) ∈
      eigenspace (blockEnergy Ψ ρ₁ ρ₂) (((pairWeightX K (pairPar p₁ p₂)).wt a : ℕ) : K) := fun a => by
    have h : blockIncl Ψ ρ₁ ρ₂ (freeFields K p₁ p₂ (twoMatter p₁ p₂ Ψ) (.inl a)) =
        Voa.gen (pairOPE K (pairPar p₁ p₂)) a ⊗ₜ vac (𝕜 := K) := blockIncl_inl Ψ ρ₁ ρ₂ _
    rw [h, mem_eigenspace_iff, blockEnergy_inl, Weight.energy_gen, TensorProduct.smul_tmul']
  have h1 : ∀ (u : Matter p₁ Ψ) (n : ℕ),
      matterEnergy Ψ ρ₁ (pairWeight p₁) (matterIncl Ψ ρ₁ u) = (n : K) • matterIncl Ψ ρ₁ u →
        blockIncl Ψ ρ₁ ρ₂ (vac (𝕜 := K) ⊗ₜ (u ⊗ₜ vac (𝕜 := K))) ∈ eigenspace (blockEnergy Ψ ρ₁ ρ₂) (n : K) :=
    fun u n hu => by
      have h : blockIncl Ψ ρ₁ ρ₂ (vac (𝕜 := K) ⊗ₜ (u ⊗ₜ vac (𝕜 := K))) =
          vac (𝕜 := K) ⊗ₜ (matterIncl Ψ ρ₁ u ⊗ₜ vac (𝕜 := K)) := by
        change vac (𝕜 := K) ⊗ₜ (matterIncl Ψ ρ₁ u ⊗ₜ matterIncl Ψ ρ₂ (vac (𝕜 := K))) = _
        rw [VertexAlgHom.map_vac]
      rw [h, mem_eigenspace_iff, blockEnergy_inr, twoEnergy, tensorSum_tmul, hu,
        (isEnergy_matterEnergy Ψ ρ₂ (pairWeight p₂) rfl).map_vac, TensorProduct.tmul_zero, add_zero,
        ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  have h2 : ∀ (u : Matter p₂ Ψ) (n : ℕ),
      matterEnergy Ψ ρ₂ (pairWeight p₂) (matterIncl Ψ ρ₂ u) = (n : K) • matterIncl Ψ ρ₂ u →
        blockIncl Ψ ρ₁ ρ₂ (vac (𝕜 := K) ⊗ₜ (vac (𝕜 := K) ⊗ₜ u)) ∈ eigenspace (blockEnergy Ψ ρ₁ ρ₂) (n : K) :=
    fun u n hu => by
      have h : blockIncl Ψ ρ₁ ρ₂ (vac (𝕜 := K) ⊗ₜ (vac (𝕜 := K) ⊗ₜ u)) =
          vac (𝕜 := K) ⊗ₜ (vac (𝕜 := K) ⊗ₜ matterIncl Ψ ρ₂ u) := by
        change vac (𝕜 := K) ⊗ₜ (matterIncl Ψ ρ₁ (vac (𝕜 := K)) ⊗ₜ matterIncl Ψ ρ₂ u) = _
        rw [VertexAlgHom.map_vac]
      rw [h, mem_eigenspace_iff, blockEnergy_inr, twoEnergy, tensorSum_tmul, hu,
        (isEnergy_matterEnergy Ψ ρ₁ (pairWeight p₁) rfl).map_vac, TensorProduct.zero_tmul, zero_add,
        TensorProduct.tmul_smul, TensorProduct.tmul_smul]
  have h3 := blockImage_mem (p₁ := p₁) (p₂ := p₂) (Ψ := Ψ) (isEnergy_blockEnergy Ψ ρ₁ ρ₂).isWeightFamily
    (φ := fun g => blockIncl Ψ ρ₁ ρ₂ (freeFields K p₁ p₂ (twoMatter p₁ p₂ Ψ) g)) (fun x => h0 (.inl x))
    (fun x => h0 (.inr x)) (fun x => h1 (matterCurr p₁ Ψ x) 2 (by rw [matterEnergy_curr, Nat.cast_ofNat]))
    (fun x => h1 (matterPair p₁ Ψ x) 1 (matterEnergy_pair ..))
    (fun x => h2 (matterCurr p₂ Ψ x) 2 (by rw [matterEnergy_curr, Nat.cast_ofNat]))
    (fun x => h2 (matterPair p₂ Ψ x) 1 (matterEnergy_pair ..)) e x
  rw [← map_blockImage, ← blockHom_gen (twoMatter_hasOPE p₁ p₂ Ψ) e hp x] at h3
  exact mem_eigenspace_iff.mp h3

/-- The images of the currents have the energy two. -/
private theorem blockEnergy_curr (x : I × I) : blockEnergy Ψ ρ₁ ρ₂ (blockExtHom Ψ ρ₁ ρ₂ e hp (matterCurr p Ψ x)) =
    (2 : K) • blockExtHom Ψ ρ₁ ρ₂ e hp (matterCurr p Ψ x) :=
  (blockEnergy_gen Ψ ρ₁ ρ₂ e hp (.inl x)).trans (congrArg (· • _) (Nat.cast_ofNat (R := K)))

/-- The images of the pairs have the energy one. -/
private theorem blockEnergy_pair (a : I ⊕ I) : blockEnergy Ψ ρ₁ ρ₂ (blockExtHom Ψ ρ₁ ρ₂ e hp (matterPair p Ψ a)) =
    blockExtHom Ψ ρ₁ ρ₂ e hp (matterPair p Ψ a) :=
  (blockEnergy_gen Ψ ρ₁ ρ₂ e hp (.inr a)).trans ((congrArg (· • _) (Nat.cast_one (R := K))).trans (one_smul K _))

/-! ### The copy of `ρ₁ ⊗ ρ₂` -/

/-- The copy of `ρ₁ ⊗ ρ₂` in the tensor product of the two matter modules. -/
private def twoTop : (J₁ × J₂ →₀ K) →ₗ[K] MatterExt Ψ ρ₁ ⊗[K] MatterExt Ψ ρ₂ :=
  tmulMap (matterLetter Ψ ρ₁) (matterLetter Ψ ρ₂)

/-- The value of the embedding on `u₁ ⊗ u₂`. -/
private theorem twoTop_pair (u₁ : J₁ →₀ K) (u₂ : J₂ →₀ K) :
    twoTop Ψ ρ₁ ρ₂ (coordTensor u₁ u₂) = matterLetter Ψ ρ₁ u₁ ⊗ₜ matterLetter Ψ ρ₂ u₂ := tmulMap_coordTensor ..

/-- The embedding is injective. -/
private theorem twoTop_injective : Function.Injective (twoTop Ψ ρ₁ ρ₂) :=
  tmulMap_injective (matterLetter_injective Ψ ρ₁) (matterLetter_injective Ψ ρ₂)

/-- The values of the embedding belong to the tensor product of the matter modules, and they have the energy zero. -/
private theorem twoTop_mem (u : J₁ × J₂ →₀ K) : twoTop Ψ ρ₁ ρ₂ u ∈ tmulSpan (matterModule Ψ ρ₁) (matterModule Ψ ρ₂) ∧
    twoEnergy Ψ ρ₁ ρ₂ (twoTop Ψ ρ₁ ρ₂ u) = 0 := by
  induction u using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero]; exact ⟨zero_mem _, rfl⟩
  | add u v hu hv => rw [map_add, map_add, hu.2, hv.2, add_zero]; exact ⟨add_mem hu.1 hv.1, rfl⟩
  | single j c =>
    rw [show Finsupp.single j c = coordTensor (Finsupp.single j.1 c) (Finsupp.single j.2 1) by rw [coordTensor_single,
      mul_one], twoTop_pair, twoEnergy, tensorSum_tmul, matterEnergy_matterLetter, matterEnergy_matterLetter,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]
    exact ⟨tmul_mem_tmulSpan (matterLetter_mem _ _ _) (matterLetter_mem _ _ _), rfl⟩

/-- **The copy of `ρ₁ ⊗ ρ₂` in the module for the two blocks**: the vectors `|0⟩ ⊗ u₁ ⊗ u₂`. -/
private def blockTop : (J₁ × J₂ →₀ K) →ₗ[K] BlockExt Ψ ρ₁ ρ₂ := vacMap (FreePairs K (pairPar p₁ p₂)) (twoTop Ψ ρ₁ ρ₂)

/-- The values of the embedding. -/
private theorem blockTop_apply (u : J₁ × J₂ →₀ K) : blockTop Ψ ρ₁ ρ₂ u = vac (𝕜 := K) ⊗ₜ twoTop Ψ ρ₁ ρ₂ u :=
  vacMap_apply _ u

/-- The embedding is injective. -/
private theorem blockTop_injective : Function.Injective (blockTop Ψ ρ₁ ρ₂) :=
  vacMap_injective (pairOPE_isLie (pairPar p₁ p₂)).vac_ne_zero (twoTop_injective Ψ ρ₁ ρ₂)

/-- The lowest vectors: the vectors of the module for the two blocks that have the energy zero. -/
private def blockLowest : Submodule K (BlockExt Ψ ρ₁ ρ₂) := blockModule Ψ ρ₁ ρ₂ ⊓ LinearMap.ker (blockEnergy Ψ ρ₁ ρ₂)

variable {Ψ ρ₁ ρ₂} in
/-- A vector of the module for the two blocks is a lowest vector if and only if its energy is zero. -/
private theorem mem_blockLowest {t : BlockExt Ψ ρ₁ ρ₂} :
    t ∈ blockLowest Ψ ρ₁ ρ₂ ↔ t ∈ blockModule Ψ ρ₁ ρ₂ ∧ blockEnergy Ψ ρ₁ ρ₂ t = 0 := Iff.rfl

/-- The values of the embedding are lowest vectors. -/
private theorem blockTop_mem (u : J₁ × J₂ →₀ K) : blockTop Ψ ρ₁ ρ₂ u ∈ blockLowest Ψ ρ₁ ρ₂ := by
  refine mem_blockLowest.mpr ⟨tmul_mem_tmulSpan trivial (twoTop_mem Ψ ρ₁ ρ₂ u).1, ?_⟩
  rw [blockTop_apply, blockEnergy_inr, (twoTop_mem Ψ ρ₁ ρ₂ u).2, TensorProduct.tmul_zero]

variable {Ψ ρ₁ ρ₂}

/-- **Modes that annihilate the lowest vectors.** Let `a` be a vector of the energy `m`. Then the modes `a₍ₙ₎` with
`2(n + 1) > m` annihilate all lowest vectors. -/
private theorem prod_blockLowest_eq_zero {a t : BlockExt Ψ ρ₁ ρ₂} {m : ℤ} (ha : blockEnergy Ψ ρ₁ ρ₂ a = (m : K) • a)
    (ht : t ∈ blockLowest Ψ ρ₁ ρ₂) {n : ℤ} (hn : m < 2 * (n + 1)) : prod (𝕜 := K) n a t = 0 :=
  (isEnergy_blockEnergy Ψ ρ₁ ρ₂).prod_eq_zero ha (b := 0) (by
    rw [Int.cast_zero, zero_smul]; exact (mem_blockLowest.mp ht).2) (by omega)

/-- The nonnegative modes of the images of the pairs annihilate the lowest vectors. -/
private theorem blockPair_lowest {t : BlockExt Ψ ρ₁ ρ₂} (ht : t ∈ blockLowest Ψ ρ₁ ρ₂) (a : I ⊕ I) (n : ℕ) :
    prod (𝕜 := K) (n : ℤ) (blockExtHom Ψ ρ₁ ρ₂ e hp (matterPair p Ψ a)) t = 0 :=
  prod_blockLowest_eq_zero (m := 1) (by rw [blockEnergy_pair, Int.cast_one, one_smul]) ht (by omega)

/-- On the lowest vectors the zero modes of the currents agree with the zero modes of the total currents. -/
private theorem blockTotal_lowest {t : BlockExt Ψ ρ₁ ρ₂} (ht : t ∈ blockLowest Ψ ρ₁ ρ₂) (x : I × I) :
    prod (𝕜 := K) 0 (blockExtHom Ψ ρ₁ ρ₂ e hp (totalCurrent p Ψ x)) t =
      prod (𝕜 := K) 0 (blockExtHom Ψ ρ₁ ρ₂ e hp (matterCurr p Ψ x)) t := by
  have h : ∀ a, proj (𝕜 := K) ((pairOPE K p).par a) (blockExtHom Ψ ρ₁ ρ₂ e hp (matterPair p Ψ a)) =
      blockExtHom Ψ ρ₁ ρ₂ e hp (matterPair p Ψ a) := fun a => by
    rw [← VertexAlgHom.map_proj]
    exact congrArg _
      (((VertexAlgebraTools.tensorInrHom (𝕜 := K) (V := VGl p Ψ) (W := FreePairs K p)).map_proj _ _).symm.trans
      (congrArg _ ((gen_hasOPE (pairOPE K p)).homog a)))
  have h1 := VertexAlgebraTools.normal_of_killed (h (.inr x.1)) (h (.inl x.2)) (blockPair_lowest e hp ht _)
    (blockPair_lowest e hp ht _) 0
  rw [totalCurrent_eq, map_add, map_add, LinearMap.add_apply, VertexAlgHom.map_prod]
  exact (congrArg (_ + ·) h1).trans (add_zero _)

/-- The lowest vectors are stable under the zero modes of the currents. -/
private theorem blockLowest_invariant : IsInvariantUnder (fun x : I × I => prod (𝕜 := K) 0
    (blockExtHom Ψ ρ₁ ρ₂ e hp (matterCurr p Ψ x))) (blockLowest Ψ ρ₁ ρ₂) := fun x t ht => by
  refine mem_blockLowest.mpr ⟨blockExtHom_mem_stab Ψ ρ₁ ρ₂ e hp _ 0 t (mem_blockLowest.mp ht).1, ?_⟩
  have h := (isEnergy_blockEnergy Ψ ρ₁ ρ₂).prod_eq (a := 2) (b := 0) (by
    rw [blockEnergy_curr, Int.cast_ofNat]) (y := t) (by
      rw [Int.cast_zero, zero_smul]; exact (mem_blockLowest.mp ht).2)
        (x := blockExtHom Ψ ρ₁ ρ₂ e hp (matterCurr p Ψ x)) 0
  exact h.trans (by norm_num)

/-! ### The action of the zero modes on the copy of `ρ₁ ⊗ ρ₂` -/

/-- The nonnegative modes of the free pairs annihilate the vectors `|0⟩ ⊗ c`. -/
private theorem pairs_prod_vac (a : (I₂ × I₁) ⊕ (I₂ × I₁)) (n : ℕ) (c : MatterExt Ψ ρ₁ ⊗[K] MatterExt Ψ ρ₂) :
    prod (𝕜 := K) (n : ℤ) (Voa.gen (pairOPE K (pairPar p₁ p₂)) a ⊗ₜ[K] vac (𝕜 := K)) (vac (𝕜 := K) ⊗ₜ[K] c) = 0 := by
  rw [VertexAlgebraTools.tensor_prod_vac_right_tmul, prod_vac_nonneg _ _ (Int.natCast_nonneg n),
    TensorProduct.zero_tmul]

/-- The zero modes of normal ordered products of two of the free pairs annihilate the vectors `|0⟩ ⊗ c`. -/
private theorem pairs_normal_vac (a b : (I₂ × I₁) ⊕ (I₂ × I₁)) (c : MatterExt Ψ ρ₁ ⊗[K] MatterExt Ψ ρ₂) :
    prod (𝕜 := K) 0 (prod (𝕜 := K) (-1) (Voa.gen (pairOPE K (pairPar p₁ p₂)) a ⊗ₜ[K] vac (𝕜 := K))
      (Voa.gen (pairOPE K (pairPar p₁ p₂)) b ⊗ₜ[K] vac (𝕜 := K))) (vac (𝕜 := K) ⊗ₜ[K] c) = 0 := by
  have h := (gen_hasOPE (pairOPE K (pairPar p₁ p₂))).map
    (VertexAlgebraTools.tensorInlHom (𝕜 := K) (W := MatterExt Ψ ρ₁ ⊗[K] MatterExt Ψ ρ₂))
  exact VertexAlgebraTools.normal_of_killed (h.homog a) (h.homog b) (fun n => pairs_prod_vac a n c)
    (fun n => pairs_prod_vac b n c) 0

/-- **The zero modes of the currents of the two blocks** act on the copy of `ρ₁ ⊗ ρ₂` by the two representations. -/
private theorem blockTop_levi (x : (I₁ × I₁) ⊕ (I₂ × I₂)) (u : J₁ × J₂ →₀ K) :
    prod (𝕜 := K) 0 (blockExtHom Ψ ρ₁ ρ₂ e hp (matterCurr p Ψ (leviUnit e x))) (blockTop Ψ ρ₁ ρ₂ u) =
      blockTop Ψ ρ₁ ρ₂ (ρ₁.outerOp ρ₂ x u) := by
  have hr : ∀ c c' : MatterExt Ψ ρ₁ ⊗[K] MatterExt Ψ ρ₂,
      prod (𝕜 := K) 0 (vac (𝕜 := K) (V := FreePairs K (pairPar p₁ p₂)) ⊗ₜ[K] c) (vac (𝕜 := K) ⊗ₜ[K] c') =
        vac (𝕜 := K) ⊗ₜ[K] prod (𝕜 := K) 0 c c' := fun c c' =>
    ((VertexAlgebraTools.tensorInrHom (𝕜 := K) (V := FreePairs K (pairPar p₁ p₂))).map_prod 0 c c').symm
  rw [← blockTotal_lowest e hp (blockTop_mem Ψ ρ₁ ρ₂ u)]
  rcases x with ⟨b, c⟩ | ⟨i, j⟩
  · rw [leviUnit, Sum.elim_inl, blockExtHom_total₁, map_add, LinearMap.add_apply, map_sum, LinearMap.sum_apply,
      blockTop_apply, Finset.sum_eq_zero fun i _ => pairs_normal_vac _ _ _, add_zero, hr]
    exact congrArg (vac (𝕜 := K) ⊗ₜ ·) (prod_tmulMap_inl (total_matterLetter Ψ ρ₁ (b, c)) u)
  · rw [leviUnit, Sum.elim_inr, blockExtHom_total₂, map_sub, LinearMap.sub_apply, map_sum, LinearMap.sum_apply,
      blockTop_apply, Finset.sum_eq_zero fun b _ => by
        rw [map_smul, LinearMap.smul_apply, pairs_normal_vac, smul_zero], sub_zero, hr]
    exact congrArg (vac (𝕜 := K) ⊗ₜ ·) (prod_tmulMap_inr (matterLetter_homog Ψ ρ₁) ((matterExtCurrents Ψ ρ₂).par (i, j))
      (total_matterLetter Ψ ρ₂ (i, j)) u)

/-- The zero modes of the currents `A_ib`, `i ∈ I₂`, `b ∈ I₁`, annihilate the copy of `ρ₁ ⊗ ρ₂`. -/
private theorem blockTop_lower (i : I₂) (b : I₁) (u : J₁ × J₂ →₀ K) :
    prod (𝕜 := K) 0 (blockExtHom Ψ ρ₁ ρ₂ e hp (matterCurr p Ψ (e.symm (.inr i), e.symm (.inl b))))
      (blockTop Ψ ρ₁ ρ₂ u) = 0 := by
  rw [← blockTotal_lowest e hp (blockTop_mem Ψ ρ₁ ρ₂ u), blockExtHom_total, map_smul, LinearMap.smul_apply]
  exact (congrArg _ (pairs_prod_vac (.inl (i, b)) 0 (twoTop Ψ ρ₁ ρ₂ u))).trans (smul_zero _)

/-- **Every nonzero submodule of the space of the lowest vectors contains a nonzero vector of `ρ₁ ⊗ ρ₂`.** The zero
modes of the currents `A_ib` act on the lowest vectors, up to a sign, as derivatives with respect to the letters
`s_bi₍₋₁₎`. -/
private theorem exists_blockTop_mem {S : Submodule K (BlockExt Ψ ρ₁ ρ₂)} (hS : S ≤ blockLowest Ψ ρ₁ ρ₂)
    (hinv : IsInvariantUnder (fun x : I × I => prod (𝕜 := K) 0 (blockExtHom Ψ ρ₁ ρ₂ e hp (matterCurr p Ψ x))) S)
      (h0 : S ≠ ⊥) :
    ∃ u, u ≠ 0 ∧ blockTop Ψ ρ₁ ρ₂ u ∈ S := by
  have : CharZero K := algebraRat.charZero K
  have h := (gen_hasOPE (pairOPE K (pairPar p₁ p₂))).map
    (VertexAlgebraTools.tensorInlHom (𝕜 := K) (W := MatterExt Ψ ρ₁ ⊗[K] MatterExt Ψ ρ₂))
  -- the space `S` is stable under all annihilation operators of the free pairs
  have hstab : ∀ a : ((I₂ × I₁) ⊕ (I₂ × I₁)) × ℕ, a ∈ Set.univ → ∀ t ∈ S,
      prod (𝕜 := K) (a.2 : ℤ) (Voa.gen (pairOPE K (pairPar p₁ p₂)) a.1 ⊗ₜ[K] vac (𝕜 := K)) t ∈ S := by
    rintro ⟨⟨i, b⟩ | j, n⟩ - t ht
    · have h1 : blockEnergy Ψ ρ₁ ρ₂ (Voa.gen (pairOPE K (pairPar p₁ p₂)) (.inl (i, b)) ⊗ₜ vac (𝕜 := K)) =
          (((2 : ℕ) : ℤ) : K) • (Voa.gen (pairOPE K (pairPar p₁ p₂)) (.inl (i, b)) ⊗ₜ vac (𝕜 := K)) := by
        rw [blockEnergy_inl, Weight.energy_gen, TensorProduct.smul_tmul', Int.cast_natCast]
        rfl
      rcases n with _ | n
      · -- the zero mode of `a_ib` is the zero mode of `A_ib`
        have h2 := hinv (e.symm (.inr i), e.symm (.inl b)) t ht
        dsimp only at h2
        rw [← blockTotal_lowest e hp (hS ht), blockExtHom_total, map_smul, LinearMap.smul_apply] at h2
        have h3 := S.smul_mem (sg K p₂ i i) h2
        rwa [smul_smul, sg, Parity.koszulSign_mul_self, one_smul] at h3
      · rw [prod_blockLowest_eq_zero h1 (hS ht) (by push_cast; omega)]
        exact zero_mem _
    · have h1 : blockEnergy Ψ ρ₁ ρ₂ (Voa.gen (pairOPE K (pairPar p₁ p₂)) (.inr j) ⊗ₜ vac (𝕜 := K)) =
          (((0 : ℕ) : ℤ) : K) • (Voa.gen (pairOPE K (pairPar p₁ p₂)) (.inr j) ⊗ₜ vac (𝕜 := K)) := by
        rw [blockEnergy_inl, Weight.energy_gen, TensorProduct.smul_tmul', Int.cast_natCast]
        rfl
      rw [prod_blockLowest_eq_zero h1 (hS ht) (by omega)]
      exact zero_mem _
  obtain ⟨t, ht, ht0, h1⟩ := exists_killed_pairs h (by
    rw [show pairEnergy K (pairPar p₁ p₂) (fun a => VertexAlgebraTools.tensorInlHom (𝕜 := K)
      (W := MatterExt Ψ ρ₁ ⊗[K] MatterExt Ψ ρ₂) (Voa.gen (pairOPE K (pairPar p₁ p₂)) a)) = _ from pairEnergy_inl,
      pairEnergy_gen]
    exact iSup_eigenspace_tensorSum (pairWeight _).iSup_wtSpace iSup_eigenspace_zero) Set.univ hstab h0
  obtain ⟨c, rfl⟩ : ∃ c, t = vac (𝕜 := K) ⊗ₜ[K] c := ⟨_, eq_vac_tmul_of_killed fun a n => h1 (a, n) trivial⟩
  -- the vector `c` belongs to the tensor product of the matter modules and has the energy zero
  obtain ⟨h3, h4⟩ := mem_blockLowest.mp (hS ht)
  have h5 := mem_of_tmul_mem_right (pairOPE_isLie (pairPar p₁ p₂)).vac_ne_zero h3
  have h6 : twoEnergy Ψ ρ₁ ρ₂ c = 0 := by
    have h7 := congrArg (killPairs (pairPar p₁ p₂)) h4
    rwa [blockEnergy_inr, killPairs_inr, map_zero] at h7
  have h7 := (hasEnergies_matterModule Ψ ρ₁ _).mem_tmulSpan_zero (hasEnergies_matterModule Ψ ρ₂ _) h5 h6
  obtain ⟨u, rfl⟩ := exists_tmulMap_eq (f := matterLetter Ψ ρ₁) (g := matterLetter Ψ ρ₂)
    (fun v (hv : v ∈ matterModule Ψ ρ₁ ⊓ LinearMap.ker (matterEnergy Ψ ρ₁ _)) => exists_matterLetter_eq hv.1 hv.2)
    (fun v (hv : v ∈ matterModule Ψ ρ₂ ⊓ LinearMap.ker (matterEnergy Ψ ρ₂ _)) => exists_matterLetter_eq hv.1 hv.2) h7
  exact ⟨u, fun hu => ht0 (by rw [hu, map_zero, TensorProduct.tmul_zero]), ht⟩

/-! ### The free field realization of the matter module -/

/-- **The free field realization with letters.** Let `ρ`, `ρ₁`, `ρ₂` be representations of `𝔤𝔩(I)`, `𝔤𝔩(I₁)`, `𝔤𝔩(I₂)`
that belong together, and let `ρ₁` and `ρ₂` have finite bases. There is a linear map `f` from the matter algebra with
the letters of `ρ` to the free pairs times the matter algebras with the letters of `ρ₁` and `ρ₂`, such that

* `f(a₍ₙ₎v) = r(a)₍ₙ₎f(v)` for all elements `a` of the matter algebra, where `r` is the free field realization for two
  blocks;
* `f` maps the matter module of `ρ` to the free pairs times the matter modules of `ρ₁` and `ρ₂`;
* if `Ψ` is irrational and `ρ` has a finite basis, then `f` is injective on the matter module of `ρ`.

*Proof.* The lowest vectors of the module on the right side form a module over the zero modes of the currents. Its
nonzero submodules contain nonzero vectors of `ρ₁ ⊗ ρ₂`, so it contains a copy of `ρ`. By the universal property the
inclusion of `ρ` extends to `f`. The kernel of `f` in the matter module is a submodule, and the matter module is
irreducible. -/
theorem exists_blockLift [Finite J₁] [Finite J₂] {ρ : GlRep K p J} (h : ρ.IsBlockPair e ρ₁ ρ₂) :
    ∃ f : MatterExt Ψ ρ →ₗ[K] BlockExt Ψ ρ₁ ρ₂,
      (∀ (a : Matter p Ψ) (n : ℤ) v,
        f (prod (𝕜 := K) n (matterIncl Ψ ρ a) v) = prod (𝕜 := K) n (blockExtHom Ψ ρ₁ ρ₂ e hp a) (f v)) ∧
      (∀ v ∈ matterModule Ψ ρ, f v ∈ blockModule Ψ ρ₁ ρ₂) ∧
      (Finite J → (∀ q : ℚ, algebraMap ℚ K q ≠ Ψ) → ∀ v ∈ matterModule Ψ ρ, f v = 0 → v = 0) := by
  have : CharZero K := algebraRat.charZero K
  -- the currents of `𝔤𝔩(I)`
  have hφ : HasOPE (glOPE p (Ψ - sdim K p) 1) fun x => blockExtHom Ψ ρ₁ ρ₂ e hp (matterCurr p Ψ x) :=
    (matter_hasOPE p Ψ).inl.map (blockExtHom Ψ ρ₁ ρ₂ e hp)
  -- the copy of `ρ`
  obtain ⟨F, hF, h1, h2⟩ := h.exists_map hφ.satisfies_zeroMode (blockTop_injective Ψ ρ₁ ρ₂) (blockTop_levi e hp)
    (blockTop_lower e hp) (blockLowest_invariant e hp) (blockTop_mem Ψ ρ₁ ρ₂) fun S => exists_blockTop_mem e hp
  obtain ⟨f, hf, hf'⟩ := exists_matterLift (ρ := ρ) (blockExtHom Ψ ρ₁ ρ₂ e hp) (F := F) (fun x u => (h1 x u).symm)
    (fun x n u => prod_blockLowest_eq_zero (m := 2) (by rw [blockEnergy_curr, Int.cast_ofNat]) (h2 u) (by omega))
    fun a n u => blockPair_lowest e hp (h2 u) a n
  refine ⟨f, hf', fun v hv => ?_, fun _ hΨ => ?_⟩
  · -- the image of the matter module
    refine matterModule_le (S := (blockModule Ψ ρ₁ ρ₂).comap f) (fun j => ?_) (fun a n v hv => ?_) hv
    · have h3 := (mem_blockLowest.mp (h2 (Finsupp.single j 1))).1
      rwa [← hf, matterLetter_apply, GlRep.top, letterMap_single] at h3
    · rw [Submodule.mem_comap, hf']
      exact blockExtHom_mem_stab Ψ ρ₁ ρ₂ e hp a n _ hv
  · -- the kernel
    by_contra hne
    push Not at hne
    obtain ⟨v, hv, hv0, hne⟩ := hne
    have h3 := h.irreducible.eq_matterModule hΨ (N := matterModule Ψ ρ ⊓ LinearMap.ker f) inf_le_left
      ((Submodule.ne_bot_iff _).mpr ⟨v, ⟨hv, hv0⟩, hne⟩) fun a n v hv =>
        ⟨matterIncl_mem_stab Ψ ρ a n v hv.1, by
          have h4 : f v = 0 := hv.2
          change f _ = 0
          rw [hf', h4, map_zero]⟩
    obtain ⟨j⟩ := h.irreducible.1
    have h4 : f (matterLetter Ψ ρ (Finsupp.single j 1)) = 0 := (h3.ge (matterLetter_mem Ψ ρ _)).2
    rw [hf] at h4
    exact one_ne_zero (Finsupp.single_eq_zero.mp (hF (h4.trans (map_zero F).symm)))

end Block

end W1Infinity.BRST
