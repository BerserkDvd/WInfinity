module

public import W1Infinity.BRST.SpectralFlow.Count.BlockProducts

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The steps of the lower bound for the equivariant maps with letters

The upper bounds of `RowSteps` and `SourceSteps` bound the equivariant maps for a representation of type `l` by those
for the representations of the types of the summands of a Pieri or branching decomposition. This file contains the
statements in the other direction: **a nonzero equivariant map for one summand gives a nonzero equivariant map for the
representation of type `l`**. The summand exists by the existence halves of the Pieri and the branching rules
(`GlPieriExists`, `GlBranchingExists`).

* `untransposeMap`: **the inverse of the transposition** `transposeMap` of `SourceSteps`: a linear map
  `h : S^* ⊗ σ → τ ⊗ F` gives the linear map `σ → (τ ⊗ S) ⊗ F` whose component `s` at `u` is `h(s^* ⊗ u)`.
  `transposeMap_untransposeMap`: the transposition of this map is `h`. `untransposeMap_mem_srcWeightMaps`: if `h` is an
  equivariant map of the weight `w`, then so is the new map.
* `weightMaps_ne_bot_of_summand`: a nonzero equivariant map to `X_ν ⊗ F` for a summand `X_ν` of `τ` gives a nonzero
  equivariant map to `τ ⊗ F`, with the weight shifted by the number by which the weights of `τ` and `X_ν` differ.
* `ne_bot_rowStep`: **the step for the letters `x_a`, `t_s` of one mode.** Let `X` be a representation of `𝔤𝔩(S)` of
  contravariant type `l`, and let `ν/l` be a horizontal strip, with `ν` in the hook. If for every representation `X'`
  of type `ν` there is a nonzero equivariant map to `X' ⊗ F'` of the weight `w - D(|ν| - |l|)` without the letters of
  the block, then there is a nonzero equivariant map to `X ⊗ F` of the weight `w`.
* `ne_bot_branchStep`: **the step for a row `s` of the block.** The same for representations `X'` of `𝔤𝔩(S ∖ s)` of
  the type `ν`, where `l/ν` is a horizontal strip, and the weight `w + Γ(s)(|l| - |ν|)`.
* `ne_bot_colStep`: **the step for the letters `y_a` of one mode on the side of the source.** Let `Y` be a
  representation of `𝔤𝔩(I)` of contravariant type `m`, and let `ν/m` be a horizontal strip, with `ν` in the hook. If for
  every representation `Y'` of type `ν` there is a nonzero equivariant map from `Y'` of the weight `w - D(|ν| - |m|)`
  without the letters `y_a` of the mode, then there is a nonzero equivariant map from `Y` of the weight `w`.
* `ne_bot_base`: **Schur's lemma**: for two representations of the same contravariant type there is a nonzero
  equivariant map without letters.

*Proofs.* For the rows: `X ⊗ Sym^b(V_S^*)` contains a summand of type `ν` (`IsContravariant.mem_of_tensor_sym`); compose
the given map with the inclusion of the summand, and multiply by the letters of the block (`weightMaps_ne_bot_of_rows`).
For the gaps: the restriction of `X` to `𝔤𝔩(S ∖ s)` contains a summand of type `ν` (`IsContravariant.mem_of_restrict`).
For the source: `Sym^b(V)^* ⊗ Y` contains a summand of type `ν` (`IsContravariant.mem_of_tensor_row`); compose the given
map with the projection to the summand, take the inverse of the transposition, and multiply by the letters `y_a`
(`weightMaps_ne_bot_of_y`). The inverse of the transposition is equivariant because the transposition of a map is
injective and the equivariance of the transposed map is the equivariance of the components.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE GlRep
open scoped TensorProduct

/-! ### The inverse of the transposition -/

section Untranspose

variable {K : Type*} [Field K] {I : Type*} [DecidableEq I] {p : I → Parity} {J J' B F : Type*} [AddCommGroup F]
  [Module K F] (τ : GlRep K p J) (S : GlRep K p B)

/-- **The vector `z` of `τ ⊗ F` at the basis vector `s` of `S`**: `u ⊗ f ↦ (-1)^(|s||u|) (u ⊗ s) ⊗ f`, with the sign
of `signComponent`. -/
def insertComponent (s : B) : (J →₀ K) ⊗[K] F →ₗ[K] ((J × B) →₀ K) ⊗[K] F :=
  TensorProduct.map ((finsuppTensorFinsupp' K J B).toLinearMap ∘ₗ
    (TensorProduct.mk K (J →₀ K) (B →₀ K)).flip (Finsupp.single s 1) ∘ₗ τ.signOp (S.par s)) LinearMap.id

/-- The value on a pure tensor. -/
theorem insertComponent_tmul (s : B) (v : J →₀ K) (f : F) :
    insertComponent τ S s (v ⊗ₜ f) = pair (τ.signOp (S.par s) v) (Finsupp.single s 1) ⊗ₜ f := rfl

/-- The component `s'` of the vector at the basis vector `s` is the vector itself if `s' = s`, and zero otherwise. -/
theorem signComponent_insertComponent [DecidableEq B] (s s' : B) (z : (J →₀ K) ⊗[K] F) :
    signComponent τ S s' (insertComponent τ S s z) = if s = s' then z else 0 := by
  induction z using TensorProduct.inductionOn with
  | tmul v f =>
    rw [insertComponent_tmul, signComponent_tmul]
    by_cases h : s = s'
    · subst h
      rw [Finsupp.single_eq_same, one_smul, signOp_self, ite_eq_left rfl]
    · rw [Finsupp.single_eq_of_ne (Ne.symm h), zero_smul, ite_eq_right h]
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy]
    split_ifs
    · rfl
    · rw [add_zero]

variable [Fintype B]

/-- **The inverse of the transposition.** A linear map `h : S^* ⊗ σ → τ ⊗ F` defines the linear map
`σ → (τ ⊗ S) ⊗ F` whose component `s` at `u` is `h(s^* ⊗ u)`. -/
def untransposeMap (h : ((B × J') →₀ K) →ₗ[K] (J →₀ K) ⊗[K] F) : (J' →₀ K) →ₗ[K] ((J × B) →₀ K) ⊗[K] F :=
  ∑ s, insertComponent τ S s ∘ₗ h ∘ₗ
    ((finsuppTensorFinsupp' K B J').toLinearMap ∘ₗ TensorProduct.mk K (B →₀ K) (J' →₀ K) (Finsupp.single s 1))

variable {τ S}

/-- The components of the inverse of the transposition. -/
theorem signComponent_untransposeMap [DecidableEq B] (h : ((B × J') →₀ K) →ₗ[K] (J →₀ K) ⊗[K] F) (s : B)
    (u : J' →₀ K) : signComponent τ S s (untransposeMap τ S h u) = h (pair (Finsupp.single s 1) u) := by
  rw [untransposeMap, LinearMap.sum_apply, map_sum]
  simp only [LinearMap.comp_apply, signComponent_insertComponent]
  rw [Finset.sum_ite_eq' Finset.univ s, ite_eq_left (Finset.mem_univ s)]
  rfl

/-- **The transposition of the inverse of the transposition** of `h` is `h`. -/
theorem transposeMap_untransposeMap (h : ((B × J') →₀ K) →ₗ[K] (J →₀ K) ⊗[K] F) :
    transposeMap τ S (untransposeMap τ S h) = h := by
  classical
  refine Finsupp.lhom_ext fun x a => ?_
  have h1 : Finsupp.single x a = pair (Finsupp.single x.1 a) (Finsupp.single x.2 1) := by rw [pair_single, mul_one]
  rw [h1, transposeMap_pair, signComponent_untransposeMap, ← map_smul, ← pair_smul_left, Finsupp.smul_single_one]

/-- The inverse of the transposition of a nonzero map is not zero. -/
theorem untransposeMap_ne_zero {h : ((B × J') →₀ K) →ₗ[K] (J →₀ K) ⊗[K] F} (h0 : h ≠ 0) :
    untransposeMap τ S h ≠ 0 := fun h1 => h0 (by rw [← transposeMap_untransposeMap (τ := τ) (S := S) h, h1, map_zero])

/-- **The values of the inverse of the transposition** belong to `(τ ⊗ S) ⊗ Q` if the values of `h` belong to
`τ ⊗ Q`. -/
theorem untransposeMap_mem {Q : Submodule K F} {h : ((B × J') →₀ K) →ₗ[K] (J →₀ K) ⊗[K] F}
    (hh : ∀ v, h v ∈ tensorIn (J →₀ K) Q) (u : J' →₀ K) : untransposeMap τ S h u ∈ tensorIn ((J × B) →₀ K) Q := by
  classical
  refine mem_tensorIn_iff.mpr fun x => ?_
  obtain ⟨j, s⟩ := x
  have h1 := tensorCoord_signComponent τ S s j (untransposeMap τ S h u)
  have h2 : tensorCoord (j, s) (untransposeMap τ S h u) =
      Parity.koszulSign K (S.par s) (τ.par j) • tensorCoord j (signComponent τ S s (untransposeMap τ S h u)) := by
    rw [h1, smul_smul, Parity.koszulSign_mul_self, one_smul]
  rw [h2, signComponent_untransposeMap]
  exact Q.smul_mem _ (mem_tensorIn_iff.mp (hh _) j)

end Untranspose

section UntransposeLine

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [DecidableEq I] {n : ℕ} {p : I → Parity} {J J' B : Type*}
  [Fintype B] [DecidableEq B] {τ : GlRep K p J} {S : GlRep K p B} {σ : GlRep K p J'}

/-- **The inverse of the transposition commutes with `𝔤𝔩(M|L)`**, if `h` commutes with `𝔤𝔩(M|L)`. -/
theorem untransposeMap_op {h : ((B × J') →₀ K) →ₗ[K] (J →₀ K) ⊗[K] LineFree K n p} {x : I × I}
    (hh : ∀ v, h ((S.dual.tensor σ).op x v) = lineOp n τ x (h v)) (u : J' →₀ K) :
    untransposeMap τ S h (σ.op x u) = lineOp n (τ.tensor S) x (untransposeMap τ S h u) := by
  refine sub_eq_zero.mp (eq_zero_of_signComponent τ S fun s => ?_)
  rw [map_sub, sub_eq_zero, signComponent_lineOp]
  simp only [signComponent_untransposeMap]
  -- the matrix unit on `s^* ⊗ u`
  have h2 : S.dual.op x (Finsupp.single s 1) =
      ∑ i, Finsupp.single i (-Parity.koszulSign K (p x.1 + p x.2) (S.par s) * S.act x i s) := by
    rw [op_single, one_smul]
    ext i
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i (fun i' _ h => Finsupp.single_eq_of_ne (Ne.symm h))
      (fun h => absurd (Finset.mem_univ i) h), Finsupp.single_eq_same]
    rfl
  have h3 : pair (∑ i, Finsupp.single i (-Parity.koszulSign K (p x.1 + p x.2) (S.par s) * S.act x i s)) u =
      ∑ i, pair (Finsupp.single i (-Parity.koszulSign K (p x.1 + p x.2) (S.par s) * S.act x i s)) u := by
    rw [pair, TensorProduct.sum_tmul, map_sum]
    rfl
  have h4 : S.dual.signOp (p x.1 + p x.2) (Finsupp.single s (1 : K)) =
      Parity.koszulSign K (p x.1 + p x.2) (S.par s) • Finsupp.single s 1 := by
    rw [signOp_single, mul_one, Finsupp.smul_single_one]
    rfl
  have h5 : ∀ (c : K) (i : B), h (pair (Finsupp.single i c) u) = c • h (pair (Finsupp.single i 1) u) := fun c i => by
    rw [← map_smul, ← pair_smul_left, Finsupp.smul_single_one]
  -- the equivariance of `h` on `s^* ⊗ u`
  have E1 := hh (pair (Finsupp.single s 1) u)
  rw [tensor_op, h2, h4, pair_smul_left, map_add, map_smul, h3, map_sum,
    Finset.sum_congr rfl fun i _ => h5 (-Parity.koszulSign K (p x.1 + p x.2) (S.par s) * S.act x i s) i] at E1
  -- the terms with the other basis vectors of `S` cancel
  have h6 : Parity.koszulSign K (p x.1 + p x.2) (S.par s) •
      ∑ i, (-Parity.koszulSign K (p x.1 + p x.2) (S.par s) * S.act x i s) • h (pair (Finsupp.single i 1) u) +
        ∑ i, S.act x i s • h (pair (Finsupp.single i 1) u) = 0 := by
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h7 := Parity.koszulSign_mul_self K (p x.1 + p x.2) (S.par s)
    have h8 : Parity.koszulSign K (p x.1 + p x.2) (S.par s) *
        (-Parity.koszulSign K (p x.1 + p x.2) (S.par s) * S.act x i s) + S.act x i s = 0 := by
      linear_combination -(S.act x i s) * h7
    rw [smul_smul, ← add_smul, h8, zero_smul]
  rw [← E1, smul_add, smul_smul, Parity.koszulSign_mul_self, one_smul, add_right_comm, h6, zero_add]

/-- **The inverse of the transposition preserves the weights.** If `h` maps `s^* ⊗ u_j` to a vector of the weight
`w + κ j - κS s`, then the new map maps `u_j` to a vector of the weight `w + κ j`, where the basis vector `j ⊗ s` of
`τ ⊗ S` has the weight `k j + κS s`. -/
theorem untransposeMap_modeEnergy {δ : Fin n ⊕ (I ⊕ I) → ℤ → ℤ} {k : J → ℤ} {κ : J' → ℤ} {κS : B → ℤ} {w : ℤ}
    {h : ((B × J') →₀ K) →ₗ[K] (J →₀ K) ⊗[K] LineFree K n p}
    (hh : ∀ v, modeEnergy n p δ k (h v) = h (wtOp K (fun x : B × J' => κ x.2 - κS x.1) v) + (w : K) • h v)
    (u : J' →₀ K) :
    modeEnergy n p δ (fun x : J × B => k x.1 + κS x.2) (untransposeMap τ S h u) =
      untransposeMap τ S h (wtOp K κ u) + (w : K) • untransposeMap τ S h u := by
  refine sub_eq_zero.mp (eq_zero_of_signComponent τ S fun s => ?_)
  -- the weight of `s^* ⊗ u`
  have h1 : wtOp K (fun x : B × J' => κ x.2 - κS x.1) (pair (Finsupp.single s 1) u) =
      pair (Finsupp.single s 1) (wtOp K κ u) - (κS s : K) • pair (Finsupp.single s 1) u := by
    ext ⟨s', j⟩
    rw [wtOp_apply, Finsupp.sub_apply, Finsupp.smul_apply, pair_apply, pair_apply, wtOp_apply,
      Finsupp.single_apply, smul_eq_mul]
    split_ifs with h2
    · subst h2
      push_cast
      ring
    · simp
  rw [map_sub, signComponent_modeEnergy, map_add, map_smul, signComponent_untransposeMap,
    signComponent_untransposeMap, hh, h1, map_sub, map_smul]
  abel

/-- **The inverse of the transposition of an equivariant map is an equivariant map of the same weight.** The weights
of the basis vectors are `κ j - κS s` on `s^* ⊗ u_j` and `k j + κS s` on `j ⊗ s`. -/
theorem untransposeMap_mem_srcWeightMaps {δ : Fin n ⊕ (I ⊕ I) → ℤ → ℤ} {k : J → ℤ} {κ : J' → ℤ} {κS : B → ℤ}
    {w : ℤ} {Q : Submodule K (LineFree K n p)} {h : ((B × J') →₀ K) →ₗ[K] (J →₀ K) ⊗[K] LineFree K n p}
    (hh : h ∈ srcWeightMaps (lineOp n τ) (modeEnergy n p δ k) (tensorIn (J →₀ K) Q) (S.dual.tensor σ)
      (fun x => κ x.2 - κS x.1) w) :
    untransposeMap τ S h ∈ srcWeightMaps (lineOp n (τ.tensor S)) (modeEnergy n p δ fun x : J × B => k x.1 + κS x.2)
      (tensorIn ((J × B) →₀ K) Q) σ κ w :=
  ⟨fun x u => untransposeMap_op (hh.1 x) u, fun u => untransposeMap_modeEnergy hh.2.1 u,
    fun u => untransposeMap_mem hh.2.2 u⟩

end UntransposeLine

/-! ### A summand of the first factor -/

section Summand

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [DecidableEq I] {n : ℕ} {p : I → Parity} {J J' : Type*}
  {δ : Fin n ⊕ (I ⊕ I) → ℤ → ℤ} {P : Set ((Fin n ⊕ (I ⊕ I)) × ℤ)} {τ : GlRep K p J} {k : J → ℤ} {σ : GlRep K p J'}
  {w : ℤ}

/-- **A summand of the first factor.** Let `τ` be isomorphic to the direct sum of the representations `X ν`, and let the
operator of the weights `k` be the operator of the weights `k' ν` plus the number `c ν` on the summand `X ν`. A nonzero
equivariant map of the weight `w - c ν` to `X ν ⊗ F` gives a nonzero equivariant map of the weight `w` to `τ ⊗ F`: the
composition with the inclusion of the summand. -/
theorem weightMaps_ne_bot_of_summand {N : Type*} {L : N → Type*} {X : ∀ ν, GlRep K p (L ν)}
    (g : (J →₀ K) ≃ₗ[K] ((Σ ν, L ν) →₀ K)) (hg : τ.IsHom (sigma X) g) {k' : ∀ ν, L ν → ℤ} {c : N → ℤ}
    (hk : ∀ u s, g (wtOp K k u) s = (k' s.1 s.2 + c s.1 : ℤ) * g u s) (ν : N)
    (h : weightMaps (lineOp n (X ν)) (modeEnergy n p δ (k' ν)) (tensorIn _ (letterSpan (commOPE K (linePar n p)) P))
      σ (w - c ν) ≠ ⊥) :
    weightMaps (lineOp n τ) (modeEnergy n p δ k) (tensorIn _ (letterSpan (commOPE K (linePar n p)) P)) σ w ≠ ⊥ := by
  obtain ⟨f, hf, hf0⟩ := (Submodule.ne_bot_iff _).mp h
  let ι : (L ν →₀ K) →ₗ[K] (J →₀ K) := g.symm.toLinearMap ∘ₗ sigmaIncl K L ν
  have hι : (X ν).IsHom τ ι := hg.symm.comp (isHom_sigmaIncl X ν)
  -- the inclusion of the summand changes the weights by `c ν`
  have hκι : ∀ v, ι (wtOp K (k' ν) v) = wtOp K k (ι v) + ((-c ν : ℤ) : K) • ι v := fun v => by
    refine g.injective (Finsupp.ext fun s => ?_)
    simp only [ι, LinearMap.comp_apply, LinearEquiv.coe_coe, map_add, map_smul, LinearEquiv.apply_symm_apply,
      Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    rw [hk, LinearEquiv.apply_symm_apply]
    obtain ⟨ν', j⟩ := s
    by_cases hν : ν = ν'
    · subst hν
      rw [sigmaIncl_apply, sigmaIncl_apply, wtOp_apply]
      push_cast
      ring
    · rw [sigmaIncl_apply_of_ne hν, sigmaIncl_apply_of_ne hν, mul_zero, mul_zero, add_zero]
  refine (Submodule.ne_bot_iff _).mpr ⟨TensorProduct.map ι LinearMap.id ∘ₗ f, ?_, fun h0 => hf0 ?_⟩
  · have h1 := comp_mem_weightMaps (g := TensorProduct.map ι LinearMap.id) (c := -c ν) (O' := lineOp n τ)
      (E' := modeEnergy n p δ k) (P' := tensorIn _ (letterSpan (commOPE K (linePar n p)) P))
      (fun x t _ => map_lineOp hι x t) (fun t _ => map_modeEnergy hκι t)
      (fun t ht => map_mem_tensorIn _ (fun f hf => hf) ht) hf
    rwa [sub_neg_eq_add, sub_add_cancel] at h1
  · -- the projection to the summand is a left inverse of the inclusion
    have h2 : (sigmaProj K L ν ∘ₗ g.toLinearMap) ∘ₗ ι = LinearMap.id := LinearMap.ext fun v => by
      simp only [ι, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, sigmaProj_sigmaIncl,
        LinearMap.id_apply]
    refine LinearMap.ext fun u => ?_
    have h3 := congrArg (TensorProduct.map (sigmaProj K L ν ∘ₗ g.toLinearMap) LinearMap.id)
      (LinearMap.congr_fun h0 u)
    rwa [LinearMap.comp_apply, ← LinearMap.comp_apply (TensorProduct.map _ _), ← TensorProduct.map_comp, h2,
      LinearMap.id_comp, TensorProduct.map_id, LinearMap.id_apply, LinearMap.zero_apply, map_zero] at h3

end Summand

/-! ### The steps -/

namespace Hook

section Steps

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [DecidableEq I] [Fintype I] {n : ℕ} {p : I → Parity}
  {J J' : Type*} {δ : Fin n ⊕ (I ⊕ I) → ℤ → ℤ} {P Q : Set ((Fin n ⊕ (I ⊕ I)) × ℤ)} {σ : GlRep K p J'} {w : ℤ}

omit [Fintype I] in
/-- **The step for the letters `x_a`, `t_s` of one mode, for the lower bound.** Let `X` be a representation of `𝔤𝔩(S)`
of contravariant type `l`, let the letter of every row `i ∈ S` with the mode `m₀` have the weight `D - Γ(i)`, and let
`ν/l` be a horizontal strip with `ν` in the hook of `S`. If for every representation `X'` of `𝔤𝔩(S)` of the type `ν`
there is a nonzero equivariant map of the weight `w - D (|ν| - |l|)` from `σ` to `X' ⊗ F` with letters in `Q`, then
there is a nonzero equivariant map of the weight `w` from `σ` to `X ⊗ F` with letters in `P`. Here the letters of `Q`
belong to `P` and not to the block, and the letters of the block belong to `P`. -/
theorem ne_bot_rowStep {S : Finset (Row n I)} (hS : ∀ a, (.inr a : Row n I) ∈ S) {X : GlRep K (setPar p S) J}
    {l : YoungDiagram} (hX : X.IsContravariant l) (Γ : Row n I → ℤ) {D m₀ : ℤ} (hm₀ : m₀ < 0)
    (hδ : ∀ i ∈ S, δ (rowLetter i) m₀ = D - Γ i)
    (hQ : ∀ x ∈ Q, x.2 < 0 ∧ (x.2 = m₀ → ∀ i ∈ S, x.1 ≠ rowLetter i)) (hQP : Q ⊆ P)
    (hP : ∀ i ∈ S, (rowLetter i, m₀) ∈ P) {ν : YoungDiagram} (hlν : IsHorizontalStrip l ν)
    (hν : InHook (setPar p S) ν)
    (h : ∀ (d : ℕ) (X' : GlRep K (setPar p S) (Fin d)), X'.IsContravariant ν →
      weightMaps (lineOp n (setInner hS X')) (modeEnergy n p δ (gapWeight (fun i => Γ i.1) X'))
        (tensorIn _ (letterSpan (commOPE K (linePar n p)) Q)) σ (w - D * ((ν.card : ℤ) - l.card)) ≠ ⊥) :
    weightMaps (lineOp n (setInner hS X)) (modeEnergy n p δ (gapWeight (fun i => Γ i.1) X))
      (tensorIn _ (letterSpan (commOPE K (linePar n p)) P)) σ w ≠ ⊥ := by
  have : CharZero K := algebraRat.charZero K
  obtain ⟨b, hb⟩ : ∃ b, ν.card = l.card + b := ⟨ν.card - l.card, by have := hlν.card_le; omega⟩
  -- the existence half of the Pieri rule: `X ⊗ Sym^b(V_S^*)` has a summand of the type `ν`
  obtain ⟨T, -, hT⟩ := hX.tensor_sym b
  have hνT : ν ∈ T := hX.mem_of_tensor_sym hT hlν hb hν
  obtain ⟨d, X', hX', g, hg⟩ := hT
  refine weightMaps_ne_bot_of_rows hS hm₀ hQ hQP hP (b := b) ?_
  refine weightMaps_ne_bot_of_summand (X := fun ν : T => setInner hS (X' ν)) g
    ⟨fun x v => hg.map_op (innerRow hS x.1, innerRow hS x.2) v, hg.map_sign⟩
    (k' := fun ν => gapWeight (fun i => Γ i.1) (X' ν)) (c := fun _ => D * b) (fun u s => ?_) ⟨ν, hνT⟩ ?_
  · -- the letter of the row `r` contributes `D - Γ(r)`, its variable `-1` for the index `r`
    have h1 : (fun x : J × SymIndex (setPar p S) b => gapWeight (fun i : S => Γ i.1) X x.1 +
        ∑ i, (x.2.1 i : ℤ) * δ (rowLetter i.1) m₀) =
          fun x => gapWeight (fun i : S => Γ i.1) (X.tensor (sym K (setPar p S) b).twist) x + D * b := by
      funext ⟨j, s⟩
      have h2 : ∀ i, (X.tensor (sym K (setPar p S) b).twist).wt (j, s) i = X.wt j i - s.1 i := fun i => by
        change X.wt j i + -(sym K (setPar p S) b).wt s i = _
        rw [sym_wt, sub_eq_add_neg]
      have h3 : (b : ℤ) = ∑ i, (s.1 i : ℤ) := by rw [← Nat.cast_sum, s.2.2]
      dsimp only
      rw [gapWeight, gapWeight, h3, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [h2, hδ i.1 i.2]
      ring
    have h2 : wtOp K (fun x => gapWeight (fun i : S => Γ i.1) (X.tensor (sym K (setPar p S) b).twist) x + D * b) u =
        wtOp K (gapWeight (fun i : S => Γ i.1) (X.tensor (sym K (setPar p S) b).twist)) u +
          ((D * b : ℤ) : K) • u := by
      ext x
      rw [wtOp_apply, Finsupp.add_apply, wtOp_apply, Finsupp.smul_apply, smul_eq_mul, ← add_mul, ← Int.cast_add]
    rw [h1, h2, map_add, map_smul]
    have h3 := map_wtOp_gapWeight (fun i : S => Γ i.1) hg.map_op u
    rw [LinearEquiv.coe_coe] at h3
    rw [h3, Finsupp.add_apply, wtOp_apply, Finsupp.smul_apply, smul_eq_mul, ← add_mul, ← Int.cast_add]
    rfl
  · have h1 : ((ν.card : ℤ) - l.card) = b := by rw [hb]; push_cast; ring
    have h2 := h _ (X' ⟨ν, hνT⟩) (hX' ⟨ν, hνT⟩)
    rwa [h1] at h2

omit [Fintype I] in
/-- **The step for a row `s` of the block, for the lower bound.** Let `S` consist of the row `s` and of the rows in
`S'`, let `X` be a representation of `𝔤𝔩(S)` of contravariant type `l`, and let `l/ν` be a horizontal strip with `ν`
in the hook of `S'`. If for every representation `X'` of `𝔤𝔩(S')` of the type `ν` there is a nonzero equivariant map
of the weight `w + Γ(s) (|l| - |ν|)` from `σ` to `X' ⊗ F`, then there is a nonzero equivariant map of the weight `w`
from `σ` to `X ⊗ F`. -/
theorem ne_bot_branchStep {S S' : Finset (Row n I)} (hS : ∀ a, (.inr a : Row n I) ∈ S)
    (hS' : ∀ a, (.inr a : Row n I) ∈ S') {X : GlRep K (setPar p S) J} {l : YoungDiagram} (hX : X.IsContravariant l)
    (Γ : Row n I → ℤ) {s : Fin n} (hs : (.inl s : Row n I) ∈ S) (hSS' : ∀ i, i ∈ S' ↔ i ≠ .inl s ∧ i ∈ S)
    {ν : YoungDiagram} (hνl : IsHorizontalStrip ν l) (hν : InHook (setPar p S') ν)
    (h : ∀ (d : ℕ) (X' : GlRep K (setPar p S') (Fin d)), X'.IsContravariant ν →
      weightMaps (lineOp n (setInner hS' X')) (modeEnergy n p δ (gapWeight (fun i => Γ i.1) X'))
        (tensorIn _ (letterSpan (commOPE K (linePar n p)) P)) σ (w + Γ (.inl s) * ((l.card : ℤ) - ν.card)) ≠ ⊥) :
    weightMaps (lineOp n (setInner hS X)) (modeEnergy n p δ (gapWeight (fun i => Γ i.1) X))
      (tensorIn _ (letterSpan (commOPE K (linePar n p)) P)) σ w ≠ ⊥ := by
  have : CharZero K := algebraRat.charZero K
  -- the inclusion of the smaller set of rows
  let e₀ : S' → S := fun i => ⟨i.1, ((hSS' i.1).mp i.2).2⟩
  have he₀ : Function.Injective e₀ := fun i j hij => Subtype.ext (congrArg (fun x : S => x.1) hij)
  let z : S := ⟨.inl s, hs⟩
  have hz : ∀ i, i ≠ z ↔ i ∈ Set.range e₀ := fun i => by
    refine ⟨fun hi => ⟨⟨i.1, (hSS' i.1).mpr ⟨fun h => hi (Subtype.ext h), i.2⟩⟩, rfl⟩, ?_⟩
    rintro ⟨i, rfl⟩ h1
    exact ((hSS' i.1).mp i.2).1 (congrArg Subtype.val h1)
  -- the existence half of the branching rule: the restriction has a summand of the type `ν`
  obtain ⟨T, -, d, X', Φ, hX', hΦ, hE⟩ := hX.restrict he₀ hz rfl
  have hνT : ν ∈ T := hX.mem_of_restrict he₀ hz rfl hX' hΦ hνl hν
  refine weightMaps_ne_bot_of_summand (X := fun ν : T => setInner hS' (X' ν)) Φ
    ⟨fun x v => hΦ.map_op (innerRow hS' x.1, innerRow hS' x.2) v, hΦ.map_sign⟩
    (k' := fun ν => gapWeight (fun i => Γ i.1) (X' ν))
    (c := fun ν => -(Γ (.inl s) * ((l.card : ℤ) - (ν : YoungDiagram).card))) (fun u x => ?_) ⟨ν, hνT⟩ ?_
  · -- the operator of the weight is the sum of the part for the row `s` and of the part for the other rows
    have h1 : wtOp K (gapWeight (fun i : S => Γ i.1) X) u = (Γ (.inl s) : K) • X.op (z, z) u +
        ∑ i : S', (Γ i.1 : K) • X.op (e₀ i, e₀ i) u := by
      have h2 : (Finset.univ : Finset S) = insert z (Finset.univ.image e₀) := by
        refine Finset.ext fun i => ⟨fun _ => ?_, fun _ => Finset.mem_univ i⟩
        by_cases hi : i = z
        · exact Finset.mem_insert.mpr (Or.inl hi)
        · obtain ⟨j, hj⟩ := (hz i).mp hi
          exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)
      have h3 : z ∉ Finset.univ.image e₀ := fun h => by
        obtain ⟨j, -, hj⟩ := Finset.mem_image.mp h
        exact (hz z).mpr ⟨j, hj⟩ rfl
      rw [wtOp_gapWeight, h2, Finset.sum_insert h3, Finset.sum_image fun i _ j _ h => he₀ h]
    have h2 : Φ (∑ i : S', (Γ i.1 : K) • X.op (e₀ i, e₀ i) u) =
        wtOp K (gapWeight (fun i : S' => Γ i.1) (sigma X')) (Φ u) := by
      rw [wtOp_gapWeight, map_sum]
      exact Finset.sum_congr rfl fun i _ => (map_smul Φ _ _).trans (congrArg _ (hΦ.map_op (i, i) u))
    rw [h1, map_add, map_smul, h2, Finsupp.add_apply, Finsupp.smul_apply, wtOp_apply, hE, smul_eq_mul]
    change _ + (gapWeight (fun i : S' => Γ i.1) (X' x.1) x.2 : K) * _ = _
    push_cast
    ring
  · rw [sub_neg_eq_add]
    exact h _ (X' ⟨ν, hνT⟩) (hX' ⟨ν, hνT⟩)

/-- **The step for the letters `y_a` of one mode on the side of the source, for the lower bound.** Let the letters
`y_a₍ₘ₀₎` have the weight `D`, let `Y` be a representation of `𝔤𝔩(I)` of contravariant type `m`, and let `ν/m` be a
horizontal strip with `ν` in the hook. If for every representation `Y'` of the type `ν` there is a nonzero equivariant
map of the weight `w - D (|ν| - |m|)` from `Y'` to `τ ⊗ F` with letters in `Q`, then there is a nonzero equivariant map
of the weight `w` from `Y` to `τ ⊗ F` with letters in `P`. Here the letters of `Q` belong to `P` and are not letters
`y_a₍ₘ₀₎`, and the letters `y_a₍ₘ₀₎` belong to `P`. -/
theorem ne_bot_colStep {τ : GlRep K p J} {k : J → ℤ} {D m₀ : ℤ} (hm₀ : m₀ < 0)
    (hδ : ∀ a, δ (.inr (.inr a)) m₀ = D) (hQ : ∀ x ∈ Q, x.2 < 0 ∧ (x.2 = m₀ → ∀ a, x.1 ≠ .inr (.inr a)))
    (hQP : Q ⊆ P) (hP : ∀ a, ((.inr (.inr a) : Fin n ⊕ (I ⊕ I)), m₀) ∈ P) {Y : GlRep K p J'} {m : YoungDiagram}
    (hY : Y.IsContravariant m) {ν : YoungDiagram} (hmν : IsHorizontalStrip m ν) (hν : InHook p ν)
    (h : ∀ (d : ℕ) (Y' : GlRep K p (Fin d)), Y'.IsContravariant ν →
      weightMaps (lineOp n τ) (modeEnergy n p δ k) (tensorIn _ (letterSpan (commOPE K (linePar n p)) Q)) Y'
        (w - D * ((ν.card : ℤ) - m.card)) ≠ ⊥) :
    weightMaps (lineOp n τ) (modeEnergy n p δ k) (tensorIn _ (letterSpan (commOPE K (linePar n p)) P)) Y w ≠ ⊥ := by
  have : CharZero K := algebraRat.charZero K
  obtain ⟨b, hb⟩ : ∃ b, ν.card = m.card + b := ⟨ν.card - m.card, by have := hmν.card_le; omega⟩
  have : Fintype (SymIndex p b) := Fintype.ofFinite _
  -- the strip has `b` cells in different columns, so the first row of `ν` has at least `b` cells
  have hrow : rowDiagram b ≤ ν := fun x hx => by
    obtain ⟨i, j⟩ := x
    obtain ⟨rfl, h1⟩ := mem_rowDiagram.mp hx
    have := IsHorizontalStrip.card_le_add hmν
    exact YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
  -- the existence half of the Pieri rule: `Sym^b(V)^* ⊗ Y` has a summand of the type `ν`
  have hsym : (sym K p b).dual.IsContravariant (rowDiagram b) := (isCovariant_sym (InHook.of_le hν hrow)).dual
  obtain ⟨T, -, hT⟩ := hY.tensor_row hsym
  have hνT : ν ∈ T := hY.mem_of_tensor_row hsym hT hmν hb hν
  obtain ⟨d, Y', hY', g, hg⟩ := hT.of_equivalent (tensor_comm _ _)
  obtain ⟨f, hf, hf0⟩ := (Submodule.ne_bot_iff _).mp (h _ (Y' ⟨ν, hνT⟩) (hY' ⟨ν, hνT⟩))
  -- the map from `Sym^b(V)^* ⊗ Y` through the projection to the summand
  let π : ((SymIndex p b × J') →₀ K) →ₗ[K] (Fin (d ⟨ν, hνT⟩) →₀ K) :=
    sigmaProj K (fun ν => Fin (d ν)) ⟨ν, hνT⟩ ∘ₗ g.toLinearMap
  have hπ : ((sym K p b).dual.tensor Y).IsHom (Y' ⟨ν, hνT⟩) π := (isHom_sigmaProj Y' ⟨ν, hνT⟩).comp hg
  -- a monomial of degree `b` in the letters `y_a₍ₘ₀₎` has the weight `D b`
  have hκ : (fun x : SymIndex p b × J' => (fun _ : J' => (0 : ℤ)) x.2 -
      (fun s : SymIndex p b => ∑ i, (s.1 i : ℤ) * δ (.inr (.inr i)) m₀) x.1) = fun _ => -(D * b) := by
    funext x
    have h1 : (b : ℤ) = ∑ i, (x.1.1 i : ℤ) := by rw [← Nat.cast_sum, x.1.2.2]
    simp only [hδ]
    rw [h1, Finset.mul_sum, zero_sub]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ => mul_comm _ _)
  have h1 : f ∘ₗ π ∈ srcWeightMaps (lineOp n τ) (modeEnergy n p δ k)
      (tensorIn (J →₀ K) (letterSpan (commOPE K (linePar n p)) Q)) ((sym K p b).dual.tensor Y)
      (fun x : SymIndex p b × J' => (fun _ : J' => (0 : ℤ)) x.2 -
        (fun s : SymIndex p b => ∑ i, (s.1 i : ℤ) * δ (.inr (.inr i)) m₀) x.1) w := by
    rw [hκ, srcWeightMaps_const]
    have h2 := comp_mem_weightMaps' hπ.map_op hf
    have h3 : w + -(D * b) = w - D * ((ν.card : ℤ) - m.card) := by rw [hb]; push_cast; ring
    rwa [h3]
  -- the inverse of the transposition, and the multiplication by the letters `y_a₍ₘ₀₎`
  have h2 := untransposeMap_mem_srcWeightMaps (τ := τ) (S := sym K p b) (σ := Y) (δ := δ) (k := k)
    (κ := fun _ => 0) (κS := fun s => ∑ i, (s.1 i : ℤ) * δ (.inr (.inr i)) m₀) (w := w)
    (Q := letterSpan (commOPE K (linePar n p)) Q) (h := f ∘ₗ π) h1
  rw [srcWeightMaps_const, add_zero] at h2
  refine weightMaps_ne_bot_of_y hm₀ hQ hQP hP (b := b) ((Submodule.ne_bot_iff _).mpr
    ⟨_, h2, untransposeMap_ne_zero fun h3 => hf0 (LinearMap.ext fun v => ?_)⟩)
  have h4 := LinearMap.congr_fun h3 (g.symm (sigmaIncl K (fun ν => Fin (d ν)) ⟨ν, hνT⟩ v))
  simpa [π, sigmaProj_sigmaIncl] using h4

/-- **Schur's lemma, for the lower bound.** For two representations `τ` and `σ` of `𝔤𝔩(I)` of the same contravariant
type there is a nonzero equivariant map of the weight zero from `σ` to `τ ⊗ F` without letters, if the basis vectors of
`τ` have the weight zero. -/
theorem ne_bot_base {τ : GlRep K p J} {l : YoungDiagram} (hτ : τ.IsContravariant l) (hσ : σ.IsContravariant l)
    {k : J → ℤ} (hk : ∀ j, k j = 0) (P : Set ((Fin n ⊕ (I ⊕ I)) × ℤ)) :
    weightMaps (lineOp n τ) (modeEnergy n p δ k) (tensorIn _ (letterSpan (commOPE K (linePar n p)) P)) σ 0 ≠ ⊥ := by
  have : CharZero K := algebraRat.charZero K
  obtain ⟨q, e, he⟩ := hσ.exists_equivalent hτ
  have hk0 : ∀ u, wtOp K k u = 0 := fun u => by
    ext j
    rw [wtOp_apply, hk, Int.cast_zero, zero_mul, Finsupp.zero_apply]
  refine (Submodule.ne_bot_iff _).mpr ⟨(TensorProduct.mk K (J →₀ K) (LineFree K n p)).flip (Voa.vac _) ∘ₗ
    e.toLinearMap, ⟨fun x u => ?_, fun u => ?_, fun u => tmul_mem_tensorIn _ vac_mem_letterSpan⟩, fun h0 => ?_⟩
  · -- the matrix units annihilate the polynomial `1`
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.flip_apply, TensorProduct.mk_apply]
    rw [lineOp_tmul, lineDer_vac, TensorProduct.tmul_zero, add_zero]
    exact congrArg (· ⊗ₜ[K] Voa.vac (commOPE K (linePar n p))) (he.map_op x u)
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.flip_apply, TensorProduct.mk_apply]
    rw [modeEnergy_tmul, degOp_vac, TensorProduct.tmul_zero, add_zero, hk0, TensorProduct.zero_tmul, Int.cast_zero,
      zero_smul]
  · -- the vacuum is not zero
    obtain ⟨j⟩ := hσ.1.1
    have h1 : e (Finsupp.single j 1) ≠ 0 := fun h2 =>
      Finsupp.single_ne_zero.mpr one_ne_zero (e.map_eq_zero_iff.mp h2)
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp h1
    have h2 := congrArg (tensorCoord i) (LinearMap.congr_fun h0 (Finsupp.single j 1))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.flip_apply, TensorProduct.mk_apply,
      LinearMap.zero_apply, map_zero, tensorCoord_tmul] at h2
    exact smul_ne_zero hi (commOPE_isLie (R := K) (linePar n p)).vac_ne_zero h2

end Steps

end Hook

end W1Infinity.BRST
