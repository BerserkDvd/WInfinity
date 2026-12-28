module

public import W1Infinity.BRST.LineOperators.Spaces.InducedMaps
public import W1Infinity.BRST.LineOperators.Spaces.MatterSpaces
public import W1Infinity.BRST.LineOperators.Weights.MatterWeights
public import W1Infinity.BRST.LineOperators.Blocks.PairVacuum
public import W1Infinity.BRST.Weyl.TensorLetters

import W1Infinity.BRST.Weyl.LettersElimination
import Mathlib.Tactic.Ring

/-!
# The matter module of a representation

Let `ρ` be a representation of `𝔤𝔩(I)`. The matter module `V^Ψ_ρ ⊗ Sb` is a module over the matter algebra
`V^Ψ(𝔤𝔩(I)) ⊗ Sb`. It is the span of the vectors that are obtained from the letters `m_j ⊗ |0⟩` by the modes of the
currents and of the free pairs `x_a`, `y_a`.

* `matterLetter`: the embedding `m_j ↦ m_j ⊗ |0⟩` of `ρ` in the matter module. The zero modes of the currents, and also
  the zero modes of the total currents, act on its image by `ρ` (`matterCurr_matterLetter`, `total_matterLetter`).
* `exists_matterLift`: **the universal property.** Let `g` be a homomorphism from the matter algebra to a vertex
  superalgebra `B`, and let `F` be a linear map from the space of `ρ` to `B`. Suppose that the zero modes of the
  currents act on the vectors `F(u)` by `ρ`, and that the positive modes of the currents and the nonnegative modes of
  the pairs annihilate them. Then there is a linear map from the matter algebra with letters to `B` that extends `F`
  and commutes with the modes of the elements of the matter algebra.
* `GlRep.IsIrreducible.eq_matterModule`: **the matter module is irreducible** for irrational `Ψ`, if `ρ` is irreducible
  and has a finite basis.
* `isEnergy_matterEnergy`: the operator `matterEnergy Ψ ρ w` of `MatterWeights`, for which the currents have the
  conformal weight one, the letters the weight zero and the pairs the weights `w`, is an energy operator. The matter
  module is spanned by eigenvectors of this operator (`hasEnergies_matterModule`). If the pairs have the weight `1/2`,
  then the vectors of the energy zero in the matter module are the combinations of the letters
  (`exists_matterLetter_eq`). The corresponding statements for all modules with letters are `hasEnergies_weyl` and
  `exists_letterMap_eq`.

*Proof of irreducibility.* A submodule `N` that is not zero contains a vector `v ⊗ |0⟩` with `v ≠ 0`, because it is
stable under the annihilation operators of the pairs (`exists_tmul_vac_mem`). The vectors `v` of the Weyl module with
`v ⊗ |0⟩ ∈ N` form a module over the currents, and the Weyl module is irreducible at irrational level. So `N` contains
all vectors `v ⊗ |0⟩`. Then it contains all vectors `v ⊗ w`, because up to a sign this is the product
`(|0⟩ ⊗ w)₍₋₁₎(v ⊗ |0⟩)` for homogeneous `v` and `w`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE MatterFields
open Cohomology (tmulSpan tmul_mem_tmulSpan)
open Module.End (eigenspace mem_eigenspace_iff)
open scoped TensorProduct

/-! ### The energy of the vectors of a module with letters -/

section Weyl

variable {K G J : Type*} [Field K] [Algebra ℚ K] {D : LinearOPE K G} (ρ : LetterRep D J) (w : Weight D)
  (hw : ∀ a j i, i ∈ (ρ.act a j).support → 0 + w.scale = w.wt a + 0)

/-- The vectors of a module with letters, sorted by the energy, if the letters have the energy zero. -/
private def weylPart (n : ℕ) : Submodule K (D.extend ρ).Voa :=
  if n = 0 then LinearMap.range (letterMap ρ) else weyl ρ ⊓ eigenspace (w.extend ρ (fun _ => 0) hw).energy (n : K)

omit [Algebra ℚ K] in
/-- The letters have the energy zero. -/
theorem energy_letterMap (u : J →₀ K) : (w.extend ρ (fun _ => 0) hw).energy (letterMap ρ u) = 0 := by
  refine LinearMap.congr_fun (Finsupp.lhom_ext' fun j => LinearMap.ext_ring ?_ :
    (w.extend ρ (fun _ => 0) hw).energy ∘ₗ letterMap ρ = 0) u
  change (w.extend ρ (fun _ => 0) hw).energy (letterMap ρ (Finsupp.single j 1)) = 0
  rw [letterMap_single, letterVec, Weight.energy_gen]
  exact (congrArg (· • _) (Nat.cast_zero (R := K))).trans (zero_smul K _)

omit [Algebra ℚ K] in
private theorem weylPart_le (n : ℕ) :
    weylPart ρ w hw n ≤ weyl ρ ⊓ eigenspace (w.extend ρ (fun _ => 0) hw).energy (n : K) := by
  rw [weylPart]
  split_ifs with hn
  · rintro _ ⟨u, rfl⟩
    refine ⟨letterMap_mem_weyl ρ u, mem_eigenspace_iff.mpr ?_⟩
    rw [energy_letterMap, hn, Nat.cast_zero, zero_smul]
  · exact le_rfl

variable (hs : w.scale = 2) (hpos : ∀ a, 0 < w.wt a)
include hs hpos

private theorem weyl_le_iSup : weyl ρ ≤ ⨆ n, weylPart ρ w hw n := by
  refine weyl_le ρ (fun j => Submodule.mem_iSup_of_mem 0 ?_) fun a m v hm hv => ?_
  · rw [weylPart, ite_eq_left rfl, ← letterMap_single]
    exact ⟨_, rfl⟩
  · refine (iSup_le fun n v hv => ?_ : ⨆ n, weylPart ρ w hw n ≤ (⨆ n, weylPart ρ w hw n).comap (Voa.op _ (.inl a) m)) hv
    obtain ⟨h1, h2⟩ := weylPart_le ρ w hw n hv
    -- the energy grows
    obtain ⟨k, hk⟩ : ∃ k : ℕ, ((w.extend ρ (fun _ => 0) hw).deg (.inl a) m : ℤ) = k + 1 := by
      have h3 : (w.extend ρ (fun _ => 0) hw).deg (.inl a) m = (w.wt a : ℤ) - 2 * (m + 1) := by
        rw [Weight.deg, show (w.extend ρ (fun _ => 0) hw).scale = 2 from hs]
        rfl
      have h4 := hpos a
      exact ⟨((w.wt a : ℤ) - 2 * (m + 1) - 1).toNat, by omega⟩
    refine Submodule.mem_iSup_of_mem (n + k + 1) ?_
    rw [weylPart, ite_eq_right (Nat.succ_ne_zero _)]
    refine ⟨op_mem_weyl ρ a m h1, mem_eigenspace_iff.mpr ?_⟩
    rw [Weight.energy_op, mem_eigenspace_iff.mp h2, map_smul, hk, ← add_smul]
    push_cast
    congr 1
    ring

/-- **The module with letters is spanned by eigenvectors of the energy**, if the letters have the energy zero and the
generators of the algebra have positive weights. -/
theorem hasEnergies_weyl : HasEnergies (w.extend ρ (fun _ => 0) hw).energy (weyl ρ) :=
  (weyl_le_iSup ρ w hw hs hpos).trans (iSup_mono (weylPart_le ρ w hw))

/-- **The vectors of the energy zero** in the module with letters are the combinations of the letters, if the letters
have the energy zero and the generators of the algebra have positive weights. -/
theorem exists_letterMap_eq {v : (D.extend ρ).Voa} (hv : v ∈ weyl ρ)
    (h0 : (w.extend ρ (fun _ => 0) hw).energy v = 0) : ∃ u, letterMap ρ u = v := by
  have : CharZero K := algebraRat.charZero K
  have h := mem_of_mem_iSup_of_le (P := fun k : ℕ => eigenspace (w.extend ρ (fun _ => 0) hw).energy (k : K))
    ((Module.End.eigenspaces_iSupIndep _).comp Nat.cast_injective) (fun n => (weylPart_le ρ w hw n).trans inf_le_right)
    (weyl_le_iSup ρ w hw hs hpos hv) (i := 0) (mem_eigenspace_iff.mpr (by rw [h0, Nat.cast_zero, zero_smul]))
  rwa [weylPart, ite_eq_left rfl] at h

end Weyl

variable {K : Type*} [Field K] [Algebra ℚ K] {I J : Type*} [Fintype I] [DecidableEq I] {p : I → Parity} (Ψ : K)
  (ρ : GlRep K p J)

/-! ### The letters in the matter module -/

/-- **The embedding of the representation in the matter module**, `m_j ↦ m_j ⊗ |0⟩`. -/
def matterLetter : (J →₀ K) →ₗ[K] MatterExt Ψ ρ :=
  (TensorProduct.mk K (ρ.Ext (Ψ - sdim K p) 1) (Pairs K p)).flip (vac (𝕜 := K)) ∘ₗ ρ.top Ψ

/-- The value of the embedding on `u` is `u ⊗ |0⟩`, where `u` is regarded as a combination of the letters. -/
theorem matterLetter_apply (u : J →₀ K) : matterLetter Ψ ρ u = ρ.top Ψ u ⊗ₜ vac (𝕜 := K) := rfl

/-- The embedding is injective. -/
theorem matterLetter_injective : Function.Injective (matterLetter Ψ ρ) :=
  (tmul_left_injective (pairOPE_isLie p).vac_ne_zero).comp (ρ.top_injective Ψ)

/-- The values of the embedding belong to the matter module. -/
theorem matterLetter_mem (u : J →₀ K) : matterLetter Ψ ρ u ∈ matterModule Ψ ρ :=
  tmul_mem_tmulSpan (ρ.top_mem_weylModule Ψ u) trivial

/-- The embedding preserves the parity of the basis vectors. -/
theorem matterLetter_homog (j : J) : proj (𝕜 := K) (ρ.par j) (matterLetter Ψ ρ (Finsupp.single j 1)) =
    matterLetter Ψ ρ (Finsupp.single j 1) := by
  have h1 : proj (𝕜 := K) (ρ.par j) (letterVec (ρ.letters (Ψ - sdim K p) 1) j) =
      letterVec (ρ.letters (Ψ - sdim K p) 1) j :=
    Voa.gen_homog ((glOPE p (Ψ - sdim K p) 1).extend (ρ.letters (Ψ - sdim K p) 1)) (.inr j)
  have h2 := VertexAlgHom.map_proj (CosetInvariants.tensorInlHom (𝕜 := K) (V := ρ.Ext (Ψ - sdim K p) 1)
    (W := Pairs K p)) (ρ.par j) (letterVec (ρ.letters (Ψ - sdim K p) 1) j)
  rw [h1] at h2
  rw [matterLetter_apply, GlRep.top, letterMap_single]
  exact h2.symm

/-- The modes of the currents on `v ⊗ w`. -/
theorem matterCurr_prod (x : I × I) (n : ℤ) (v : ρ.Ext (Ψ - sdim K p) 1) (w : Pairs K p) :
    prod (𝕜 := K) n (matterIncl Ψ ρ (matterCurr p Ψ x)) (v ⊗ₜ w) =
      prod (𝕜 := K) n ((ρ.currents (Ψ - sdim K p) 1).X x) v ⊗ₜ[K] w := by
  change prod (𝕜 := K) n (extendHom _ (Voa.gen _ x) ⊗ₜ[K] vac (𝕜 := K)) (v ⊗ₜ w) = _
  rw [extendHom_gen, CosetInvariants.tensor_prod_vac_right_tmul]
  rfl

/-- The fields `x_a`, `y_a` in the matter algebra with letters. -/
theorem matterIncl_pair (a : I ⊕ I) :
    matterIncl Ψ ρ (matterPair p Ψ a) = vac (𝕜 := K) ⊗ₜ[K] Voa.gen (pairOPE K p) a := by
  change extendHom _ (vac (𝕜 := K)) ⊗ₜ[K] _ = _
  rw [VertexAlgHom.map_vac]
  rfl

/-- The zero modes of the currents act on the letters by the representation. -/
theorem matterCurr_matterLetter (x : I × I) (u : J →₀ K) :
    prod (𝕜 := K) 0 (matterIncl Ψ ρ (matterCurr p Ψ x)) (matterLetter Ψ ρ u) = matterLetter Ψ ρ (ρ.op x u) := by
  rw [matterLetter_apply, matterCurr_prod, GlRep.currents_zero_top]
  rfl

/-- The positive modes of the currents annihilate the letters. -/
theorem matterCurr_pos_matterLetter (x : I × I) (n : ℕ) (u : J →₀ K) :
    prod (𝕜 := K) ((n : ℤ) + 1) (matterIncl Ψ ρ (matterCurr p Ψ x)) (matterLetter Ψ ρ u) = 0 := by
  rw [matterLetter_apply, matterCurr_prod, GlRep.currents_pos_top, TensorProduct.zero_tmul]

/-- The nonnegative modes of the pairs annihilate the letters. -/
theorem matterPair_matterLetter (a : I ⊕ I) (n : ℕ) (u : J →₀ K) :
    prod (𝕜 := K) (n : ℤ) (matterIncl Ψ ρ (matterPair p Ψ a)) (matterLetter Ψ ρ u) = 0 := by
  rw [matterLetter_apply, matterIncl_pair]
  exact Cohomology.prod_inr_inl ((gen_hasOPE (pairOPE K p)).homog a) _ n

/-- The nonnegative modes of the bilinears `y_a x_b` annihilate a vector that is annihilated by the nonnegative modes of
the pairs. So the nonnegative modes of the total currents act on such a vector as those of the currents. -/
theorem total_of_killed {v : MatterExt Ψ ρ} (hv : ∀ a (n : ℕ),
    prod (𝕜 := K) (n : ℤ) (matterIncl Ψ ρ (matterPair p Ψ a)) v = 0) (x : I × I) (n : ℕ) :
    prod (𝕜 := K) (n : ℤ) ((matterExtCurrents Ψ ρ).X x) v =
      prod (𝕜 := K) (n : ℤ) (matterIncl Ψ ρ (matterCurr p Ψ x)) v := by
  have h : ∀ a, proj (𝕜 := K) ((pairOPE K p).par a) (matterIncl Ψ ρ (matterPair p Ψ a)) =
      matterIncl Ψ ρ (matterPair p Ψ a) := fun a => by
    rw [← VertexAlgHom.map_proj]
    exact congrArg _ (((CosetInvariants.tensorInrHom (𝕜 := K) (V := VGl p Ψ) (W := Pairs K p)).map_proj _ _).symm.trans
      (congrArg _ ((gen_hasOPE (pairOPE K p)).homog a)))
  change prod (𝕜 := K) (n : ℤ) (matterIncl Ψ ρ (totalCurrent p Ψ x)) v = _
  rw [totalCurrent_eq, map_add, map_add, LinearMap.add_apply, VertexAlgHom.map_prod,
    Cohomology.normal_of_killed (h _) (h _) (hv _) (hv _), add_zero]

/-- **The zero modes of the total currents act on the letters by the representation.** -/
theorem total_matterLetter (x : I × I) (u : J →₀ K) :
    prod (𝕜 := K) 0 ((matterExtCurrents Ψ ρ).X x) (matterLetter Ψ ρ u) = matterLetter Ψ ρ (ρ.op x u) :=
  (total_of_killed Ψ ρ (fun a n => matterPair_matterLetter Ψ ρ a n u) x 0).trans (matterCurr_matterLetter Ψ ρ x u)

/-! ### The universal property -/

variable {Ψ ρ}

/-- **The universal property of the matter module.** Let `g` be a homomorphism from the matter algebra to `B`, and let
`F` be a linear map from the space of the representation `ρ` to `B`. Suppose that the zero modes of the currents act on
the vectors `F(u)` by `ρ`, and that the positive modes of the currents and the nonnegative modes of the pairs annihilate
them. Then there is a linear map `L` from the matter algebra with letters to `B` with `L(u ⊗ |0⟩) = F(u)` that commutes
with the modes of all elements of the matter algebra. -/
theorem exists_matterLift {B : Type*} [AddCommGroup B] [Module K B] [VertexSuperAlgebra K B]
    (g : VertexAlgHom K (Matter p Ψ) B) {F : (J →₀ K) →ₗ[K] B}
    (h0 : ∀ x u, prod (𝕜 := K) 0 (g (matterCurr p Ψ x)) (F u) = F (ρ.op x u))
    (h1 : ∀ x (n : ℕ) u, prod (𝕜 := K) ((n : ℤ) + 1) (g (matterCurr p Ψ x)) (F u) = 0)
    (h2 : ∀ a (n : ℕ) u, prod (𝕜 := K) (n : ℤ) (g (matterPair p Ψ a)) (F u) = 0) :
    ∃ L : MatterExt Ψ ρ →ₗ[K] B, (∀ u, L (matterLetter Ψ ρ u) = F u) ∧
      ∀ (a : Matter p Ψ) (n : ℤ) v, L (prod (𝕜 := K) n (matterIncl Ψ ρ a) v) = prod (𝕜 := K) n (g a) (L v) :=
  exists_letterLift_tensor g (ρ.letters (Ψ - sdim K p) 1) h0 h1 h2

/-! ### Irreducibility -/

/-- **The matter module of an irreducible representation with a finite basis is irreducible** for irrational `Ψ`: a
nonzero subspace of the matter module that is stable under the modes of the elements of the matter algebra is the whole
matter module. -/
theorem GlRep.IsIrreducible.eq_matterModule [Finite J] (hρ : ρ.IsIrreducible) (hΨ : ∀ q : ℚ, algebraMap ℚ K q ≠ Ψ)
    {N : Submodule K (MatterExt Ψ ρ)} (hN : N ≤ matterModule Ψ ρ) (h0 : N ≠ ⊥) (hs : ∀ (a : Matter p Ψ) (n : ℤ),
      ∀ v ∈ N, prod (𝕜 := K) n (matterIncl Ψ ρ a) v ∈ N) : N = matterModule Ψ ρ := by
  -- the vectors `v` with `v ⊗ |0⟩ ∈ N`
  obtain ⟨v, hv0, hv⟩ := exists_tmul_vac_mem (fun a n t ht => by
    have h := hs (matterPair p Ψ a) n t ht
    rwa [matterIncl_pair] at h) h0
  let P : Submodule K (ρ.Ext (Ψ - sdim K p) 1) :=
    ρ.weylModule Ψ ⊓ N.comap ((TensorProduct.mk K _ _).flip (vac (𝕜 := K)))
  have hvW : v ∈ ρ.weylModule Ψ := mem_of_tmul_mem (pairOPE_isLie p).vac_ne_zero (hN hv)
  have hP : P = ρ.weylModule Ψ := hρ.eq_weylModule hΨ inf_le_left
    ((Submodule.ne_bot_iff _).mpr ⟨v, ⟨hvW, hv⟩, hv0⟩) fun x n u hu => ⟨ρ.currents_mem_weylModule Ψ x n hu.1, by
      have h := hs (matterCurr p Ψ x) n _ hu.2
      rwa [LinearMap.flip_apply, TensorProduct.mk_apply, matterCurr_prod] at h⟩
  refine le_antisymm hN (Cohomology.tmulSpan_le (fun q v hv => ρ.proj_mem_weylModule Ψ q hv) fun q v hv hq w _ => ?_)
  -- `v ⊗ w` is the product of `1 ⊗ w` and `v ⊗ |0⟩`, up to a sign
  have h1 : v ⊗ₜ vac (𝕜 := K) ∈ N := (hP.ge hv).2
  have h2 : ∀ r, v ⊗ₜ[K] proj (𝕜 := K) r w ∈ N := fun r => by
    have h3 := N.smul_mem (Parity.koszulSign K r q) (hs (vac (𝕜 := K) ⊗ₜ proj (𝕜 := K) r w) (-1) _ h1)
    rw [matterIncl_tmul, VertexAlgHom.map_vac, CosetInvariants.tensor_prod_vac_left_homog_tmul _ (proj_self _ _) hq,
      smul_smul, Parity.koszulSign_mul_self, one_smul, prod_vac_neg_one] at h3
    exact h3
  rw [← proj_add (𝕜 := K) w, TensorProduct.tmul_add]
  exact add_mem (h2 _) (h2 _)

/-! ### The energy -/

section Energy

variable (Ψ ρ) (w : Weight (pairOPE K p))

/-- **The operator `matterEnergy Ψ ρ w` is an energy operator**, if the weights `w` of the pairs are counted in units of
`1/2`. -/
theorem isEnergy_matterEnergy (hw : w.scale = 2) : IsEnergy (matterEnergy Ψ ρ w) :=
  ((ρ.weightAbove (Ψ - sdim K p) 1).isEnergy rfl).tensor (w.isEnergy hw)

/-- The letters of the representation have the energy zero. -/
theorem matterEnergy_matterLetter (u : J →₀ K) : matterEnergy Ψ ρ w (matterLetter Ψ ρ u) = 0 := by
  rw [matterLetter_apply, matterEnergy, tensorEnergy_tmul, GlRep.weightAbove_top, TensorProduct.zero_tmul, zero_add,
    Voa.vac_eq, Weight.energy_vac, TensorProduct.tmul_zero]

/-- The currents have the energy two. -/
theorem matterEnergy_curr (x : I × I) : matterEnergy Ψ ρ w (matterIncl Ψ ρ (matterCurr p Ψ x)) =
    (2 : K) • matterIncl Ψ ρ (matterCurr p Ψ x) := by
  change matterEnergy Ψ ρ w (extendHom _ (Voa.gen _ x) ⊗ₜ vac (𝕜 := K)) =
    (2 : K) • (extendHom _ (Voa.gen _ x) ⊗ₜ[K] vac (𝕜 := K))
  rw [extendHom_gen, matterEnergy, tensorEnergy_tmul, Weight.energy_gen, Voa.vac_eq, Weight.energy_vac,
    TensorProduct.tmul_zero, add_zero, TensorProduct.smul_tmul']
  exact congrArg (· • Voa.gen _ (Sum.inl x) ⊗ₜ[K] _) (Nat.cast_ofNat (R := K))

/-- The energies of the free pairs are the numbers `w`. -/
theorem matterEnergy_pair (a : I ⊕ I) : matterEnergy Ψ ρ w (matterIncl Ψ ρ (matterPair p Ψ a)) =
    (w.wt a : K) • matterIncl Ψ ρ (matterPair p Ψ a) := by
  rw [matterIncl_pair, matterEnergy, tensorEnergy_tmul, Voa.vac_eq, Weight.energy_vac, TensorProduct.zero_tmul,
    zero_add, Weight.energy_gen, TensorProduct.tmul_smul]

/-- **The matter module is spanned by eigenvectors of the energy.** -/
theorem hasEnergies_matterModule : HasEnergies (matterEnergy Ψ ρ w) (matterModule Ψ ρ) :=
  (hasEnergies_weyl (ρ.letters _ _) (glWeight p _ _) (fun _ _ _ _ => rfl) rfl fun _ => Nat.zero_lt_two).tensor
    (hasEnergies_top w.iSup_wtSpace)

end Energy

/-- **The vectors of the energy zero in the matter module** are the combinations of the letters, if the pairs have the
weight `1/2`. -/
theorem exists_matterLetter_eq {v : MatterExt Ψ ρ} (hv : v ∈ matterModule Ψ ρ)
    (h0 : matterEnergy Ψ ρ (pairWeight p) v = 0) : ∃ u, matterLetter Ψ ρ u = v := by
  have : CharZero K := algebraRat.charZero K
  have h := (hasEnergies_weyl (ρ.letters _ _) (glWeight p _ _) (fun _ _ _ _ => rfl) rfl
    fun _ => Nat.zero_lt_two).mem_tmulSpan_zero hasEnergies_pairWeight hv h0
  rw [top_inf_eq, ker_pairWeight_energy] at h
  refine (Submodule.span_le (p := LinearMap.range (matterLetter Ψ ρ))).mpr ?_ h
  rintro _ ⟨v, ⟨hv, hv0⟩, w, hw, rfl⟩
  obtain ⟨u, rfl⟩ := exists_letterMap_eq _ _ _ rfl (fun _ => Nat.zero_lt_two) hv hv0
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
  exact ⟨c • u, by rw [map_smul, matterLetter_apply, TensorProduct.tmul_smul]; rfl⟩

end W1Infinity.BRST
