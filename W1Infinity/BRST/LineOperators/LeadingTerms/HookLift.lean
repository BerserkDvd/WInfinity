module

public import W1Infinity.BRST.LineOperators.LeadingTerms.HookLineBound
public import W1Infinity.BRST.LineOperators.LeadingTerms.HookLineRanks
public import W1Infinity.BRST.LineOperators.LeadingTerms.LineLift

import Mathlib.Tactic.Module

/-!
# Every equivariant map is a leading part, `N = M + n`

Let `n ≥ 1`, let `Ψ` be irrational, let `ρ` be a representation of `𝔤𝔩(M+n|L)` with a finite basis, and let `σ` be a
representation of `𝔤𝔩(M|L)`. The map `θ = hookLeading q Ψ ρ` embeds the line space `hookLine q Ψ ρ σ` in the space of
the equivariant maps from `σ` to `ρ ⊗ F`, where `F` is the free supercommutative algebra of the letters `t_k₍₋ᵢ₎`,
`x_a₍₋ᵢ₎`, `y_a₍₋ᵢ₎` (`HookLeading`). This file shows that this embedding is bijective.

* `exists_closedWeyl_hookLeading_eq`: **every element of `ρ ⊗ F` is the leading part `θ(v)` of a closed vector `v` of
  the Weyl module of `𝔭`.** This holds for every `Ψ`.
* `hookLeading_of_mem_creationImage`: the map `θ` annihilates the images of the creation modes of the currents of
  `𝔤𝔩(M|L)`.
* `exists_singular_hookLeading_eq`: for irrational `Ψ` one can choose a closed vector that is singular for the
  currents of `𝔤𝔩(M|L)`, that is, annihilated by their positive modes.
* `hookLine_homMap_bijective`: **the map `Φ ↦ θ ∘ Φ` is a bijection from the line space to the space of the
  equivariant maps from `σ` to `ρ ⊗ F`.** `exists_hookLine_hookLeading_eq`: for every equivariant map `Φ₀` there is an
  element `Φ` of the line space with `θ(Φ_j) = (Φ₀)_j`.
* `hookLineLeading_bijective`: the same statement for the elements of the line weight `w` of the line space
  (`hookLineWeight`) and the equivariant maps of the weight `w`. So these spaces have the same dimension
  (`finrank_hookLineWeight`). It is finite, if the basis of `σ` is finite, too (`finrank_hookLineWeight_le`).

*Proof.* Let `s = m_j ⊗ g₁₍₋ᵢ₁₎ ⋯ gᵣ₍₋ᵢᵣ₎` be a monomial of the rank `k`, and let `b_g` be the combination of hatted
currents that belongs to the letter `g` (`HookLineRanks`). The vector `v = b_{g₁}₍₋ᵢ₁₎ ⋯ b_{gᵣ}₍₋ᵢᵣ₎ m_j` of the Weyl
module has the leading part `s`, up to a sign and up to lower rank. The rank of `dv` is smaller than `k`, because the
ranks of `d b_g` and of `d m_j` are smaller than the ranks of `b_g` and `m_j`. The vector `dv` is closed and has the
ghost number one. So `dv = du` with an element `u` of the Weyl module without ghosts whose rank is smaller than `k`
(`exists_weyl_apply_eq_rankLT`). The vector `v - u` is closed, and it has the same leading part up to lower rank. So
the first statement follows by induction on the rank.

For irrational `Ψ` the projection to the singular vectors maps closed vectors to closed vectors, and it does not
change the leading part, because `θ` annihilates the images of the creation modes. This gives the third statement.
The fourth one follows by `IsLeadingMap.homMap_bijective`: the map `θ` is equivariant and injective on the singular
closed vectors, so its inverse is equivariant, too.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE CosetBound
open Cohomology.GlSuper (isShift_glForm)
open scoped TensorProduct

variable {K : Type*} [Field K] [Algebra ℚ K] {I J J' : Type*} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  (q : Fin n) (Ψ : K) (ρ : GlRep K (rowParity (n := n) p) J)

/-! ### The leading map and the creation modes -/

/-- The leading map annihilates the images of the creation modes of the currents of `𝔤𝔩(M|L)`. -/
theorem hookLeading_of_mem_creationImage {v : NegExt q Ψ ρ} (hv : v ∈ creationImage (hookExtCurrents q Ψ ρ)) :
    hookLeading q Ψ ρ v = 0 := by
  refine (Submodule.span_le (p := LinearMap.ker (hookLeading q Ψ ρ))).mpr ?_ hv
  rintro _ ⟨x, m, u, hm, rfl⟩
  let X : Neg I q := ⟨(.inr x.1, .inr x.2), (sub_self _).le⟩
  have h0 : negKind q X = 0 := (negKind_eq_zero q).mpr ⟨rfl, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, hookExtCurrents_prod, hookLeading_apply,
    leading_op_zero (isLeading_hookPoly q Ψ ρ) (a := .inl X) h0 hm, map_zero]
  rfl

variable [Finite J]

/-- The leading map does not raise the rank. -/
private theorem hookLeading_mem_tensorRankLT {k : ℕ} {v : NegExt q Ψ ρ}
    (hv : v ∈ rankLT ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (Sum.elim (negRank I q) (letterRank q ρ)) k) :
    hookLeading q Ψ ρ v ∈ tensorRankLT K p (lineRank q) (letterRank q ρ) k :=
  (polySubst_mem_rankLT q Ψ ρ (leading_mem_rankLT (isLeading_hookPoly q Ψ ρ) (negExt_isRank q Ψ ρ) hv)).2

/-- **The leading map and the combinations of hatted currents that belong to the letters**: up to lower rank the leading
part of `(b_g)₍ₘ₎v` is `g₍ₘ₎` applied to the leading part of `v`. -/
private theorem hookLeading_letterCurr (g : Fin n ⊕ (I ⊕ I)) {m : ℤ} (hm : m < 0) {k : ℕ} {v : NegExt q Ψ ρ}
    (hv : v ∈ rankLT ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (Sum.elim (negRank I q) (letterRank q ρ)) (k + 1)) :
    hookLeading q Ψ ρ (prod (𝕜 := K) m (letterCurr q Ψ ρ g) v) -
      letterOp (innerRep ρ) g m (hookLeading q Ψ ρ v) ∈
        tensorRankLT K p (lineRank q) (letterRank q ρ) (lineRank q g + k) := by
  have h1 := leading_prod_mod (isLeading_hookPoly q Ψ ρ) (negExt_isRank q Ψ ρ) (r := lineRank q g)
    (l := (backLetter K q g).mapDomain .inl) (x := letterCurr q Ψ ρ g) (fun c hc => by
      classical
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hc)
      exact ⟨(backLetter_rank q p g y hy).2, backLetter_kind q g y hy⟩)
    (by rw [letterCurr, sub_self]; exact zero_mem _) hm hv
  have h2 := (polySubst_mem_rankLT q Ψ ρ h1).2
  rw [map_sub, polySubst_backLetter q Ψ ρ g hm] at h2
  exact h2

omit [Finite J] in
/-- The leading part of a letter `m_j` is `m_j ⊗ 1`. -/
private theorem hookLeading_letterVec (j : J) :
    hookLeading q Ψ ρ (letterVec (negRep q Ψ ρ) j) = Finsupp.single j 1 ⊗ₜ Voa.vac _ := by
  have h1 : IsBlockWord (lettersKind q) ([(.inr j, -1)] : List ((Neg I q ⊕ J) × ℤ)) :=
    ⟨fun x hx => by
      rw [List.mem_singleton.mp hx]
      exact ⟨by norm_num, (pow_pos (Nat.succ_pos n) 2).ne'⟩, by simp⟩
  have h2 : hookPoly q Ψ ρ (letterVec (negRep q Ψ ρ) j) = Voa.op _ (.inr j) (-1) (Voa.vac _) :=
    leading_block (isLeading_hookPoly q Ψ ρ) h1
  rw [hookLeading_apply, h2, polySubst_op _ _ _ _ (by norm_num), letterSubst_inr, ite_eq_left rfl, polySubst_vac]

/-- **Vectors of the Weyl module with a given leading term.** Let `w` be a word in the letters, and let `k` be the
rank of `m_j ⊗ w`. There is an element `v` of the Weyl module of rank at most `k` such that the leading part of `v` is
`m_j ⊗ w` up to lower rank and such that the rank of `dv` is smaller than `k`. -/
private theorem exists_weyl_word (j : J) (l : List ((Fin n ⊕ (I ⊕ I)) × ℤ)) (hl : ∀ x ∈ l, x.2 < 0) :
    ∃ v ∈ weyl (negRep q Ψ ρ), v ∈ rankLT ((negOPE p q Ψ).extend (negRep q Ψ ρ))
        (Sum.elim (negRank I q) (letterRank q ρ)) (wordRank (lineRank q) l + letterRank q ρ j + 1) ∧
      extExtDiff q Ψ ρ (negToExtExt q Ψ ρ v) ∈ rankLT ((extOPE p q Ψ).extend (extRep q Ψ ρ))
        (Sum.elim (extRank I q) (letterRank q ρ)) (wordRank (lineRank q) l + letterRank q ρ j) ∧
      hookLeading q Ψ ρ v - Finsupp.single j 1 ⊗ₜ Voa.word (commOPE K (linePar n p)) l ∈
        tensorRankLT K p (lineRank q) (letterRank q ρ) (wordRank (lineRank q) l + letterRank q ρ j) := by
  induction l with
  | nil =>
    refine ⟨letterVec _ j, letterVec_mem_weyl _ j,
      word_mem_rankLT (l := ([(.inr j, -1)] : List ((Neg I q ⊕ J) × ℤ))) (by simp) (by simp), ?_, ?_⟩
    · have h1 : negToExtExt q Ψ ρ (letterVec (negRep q Ψ ρ) j) = letterVec (extRep q Ψ ρ) j :=
        negToExtExt_gen q Ψ ρ (.inr j)
      rw [h1, wordRank_nil, zero_add]
      exact (hookExactnessLetters q Ψ ρ).lower j
    · rw [hookLeading_letterVec, Voa.word_nil, sub_self]
      exact zero_mem _
  | cons x l ih =>
    obtain ⟨g, m⟩ := x
    obtain ⟨hm, hl'⟩ := List.forall_mem_cons.mp hl
    obtain ⟨v, h1, h2, h3, h4⟩ := ih hl'
    set k := wordRank (lineRank q) l + letterRank q ρ j with hk
    have hk' : wordRank (lineRank q) ((g, m) :: l) + letterRank q ρ j = lineRank q g + k := by
      rw [wordRank_cons, add_assoc]
    set ε := Parity.koszulSign K (linePar n p g) (ρ.par j) with hε
    have hr := negExt_isRank q Ψ ρ
    -- the rank of the combination of hatted currents
    have h5 : letterCurr q Ψ ρ g ∈ rankLT ((negOPE p q Ψ).extend (negRep q Ψ ρ))
        (Sum.elim (negRank I q) (letterRank q ρ)) (lineRank q g + 1) := linComb_mem_rankLT fun c hc => by
      classical
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hc)
      exact (backLetter_rank q p g y hy).2
    rw [hk']
    refine ⟨ε • prod (𝕜 := K) m (letterCurr q Ψ ρ g) v, Submodule.smul_mem _ _ ?_, Submodule.smul_mem _ _ ?_, ?_, ?_⟩
    · rw [letterCurr_eq]; exact prod_mem_weyl _ _ m h1
    · have h6 := prod_mem_rankLT hr h5 h2 m
      rwa [show lineRank q g + 1 + k = lineRank q g + k + 1 by omega] at h6
    · have h6 : proj (𝕜 := K) (linePar n p g) (negToExtExt q Ψ ρ (letterCurr q Ψ ρ g)) =
          negToExtExt q Ψ ρ (letterCurr q Ψ ρ g) := by rw [← VertexAlgHom.map_proj, letterCurr_homog]
      have hr' := (hookExactnessLetters q Ψ ρ).extend.rank
      rw [map_smul, map_smul, VertexAlgHom.map_prod, extExtDiff_prod q Ψ ρ h6]
      refine Submodule.smul_mem _ _ (add_mem ?_ (Submodule.smul_mem _ _ ?_))
      · exact prod_mem_rankLT hr' (extExtDiff_letterCurr q Ψ ρ g) ((negToExtExt_mem_rankLT q Ψ ρ).mpr h2) m
      · exact prod_mem_rankLT_of_le hr' ((negToExtExt_mem_rankLT q Ψ ρ).mpr h5) h3 m
    · have h6 := add_mem (hookLeading_letterCurr q Ψ ρ g hm h2) (letterOp_mem_tensorRankLT (innerRep ρ) g hm h4)
      rw [map_sub, letterOp_single, sub_add_sub_cancel] at h6
      have h7 := Submodule.smul_mem _ ε h6
      rw [smul_sub, smul_smul, show Parity.koszulSign K (linePar n p g) ((innerRep ρ).par j) = ε from rfl,
        show ε * ε = 1 from Parity.koszulSign_mul_self K _ _, one_smul] at h7
      rw [map_smul]
      exact h7

/-! ### Closed vectors with a given leading part -/

/-- An identity in a vector space. -/
private theorem cancel_term (K : Type*) [Field K] {M : Type*} [AddCommGroup M] [Module K M] (a b s : M) :
    a - b + ((-1 : K) • (a - s) + b) = s := by module

/-- **Every element of `ρ ⊗ F` is the leading part of a closed vector of the Weyl module of `𝔭`**, if the basis of `ρ`
is finite. This holds for every `Ψ`. -/
theorem exists_closedWeyl_hookLeading_eq (z : (J →₀ K) ⊗[K] LineFree K n p) :
    ∃ v ∈ closedWeyl q Ψ ρ, hookLeading q Ψ ρ v = z := by
  suffices H : ∀ k, tensorRankLT K p (lineRank q) (letterRank q ρ) k ≤ (closedWeyl q Ψ ρ).map (hookLeading q Ψ ρ) by
    obtain ⟨k, hz⟩ := exists_mem_tensorRankLT (lineRank q) (letterRank q ρ) z
    exact H k hz
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, l, hl, hk, rfl⟩
    obtain ⟨v, h1, h2, h3, h4⟩ := exists_weyl_word q Ψ ρ j l hl
    set L := hookExactnessLetters q Ψ ρ
    -- the vector `dv` is exact, with a bound for the rank
    obtain ⟨u, hu1, hu2, hu3, hu4⟩ := L.exists_weyl_apply_eq_rankLT (e := 1) one_ne_zero
      (L.diff.mem_weyl (negToExtExt_mem_weyl q Ψ ρ h1)) h3
      (L.extend.der.mem_degSpan L.extend.degree L.extend.degree_Q (negToExtExt_mem_degSpan q Ψ ρ v))
      (extExtDiff_extExtDiff q Ψ ρ _)
    obtain ⟨u, hu5, rfl⟩ := exists_negToExtExt_eq q Ψ ρ hu1 hu3
    -- so one can change `v` by a vector of lower rank such that it is closed
    have h5 : v - u ∈ closedWeyl q Ψ ρ := (mem_closedWeyl_iff_extExtDiff q Ψ ρ).mpr
      ⟨sub_mem h1 hu5, by rw [map_sub, map_sub, hu4, sub_self]⟩
    have h6 := add_mem (Submodule.smul_mem _ (-1 : K) h4)
      (hookLeading_mem_tensorRankLT q Ψ ρ ((negToExtExt_mem_rankLT q Ψ ρ).mp hu2))
    have h7 := add_mem (Submodule.mem_map_of_mem (f := hookLeading q Ψ ρ) h5) (ih _ hk h6)
    rw [map_sub] at h7
    have h8 := cancel_term K (M := (J →₀ K) ⊗[K] LineFree K n p) (hookLeading q Ψ ρ v) (hookLeading q Ψ ρ u)
      (Finsupp.single j 1 ⊗ₜ Voa.word (commOPE K (linePar n p)) l)
    exact (congrArg (· ∈ (closedWeyl q Ψ ρ).map (hookLeading q Ψ ρ)) h8).mp h7

omit [Finite J] in
/-- The currents of `𝔤𝔩(M|L)` preserve the space of the closed vectors of the Weyl module. -/
private theorem hookExtCurrents_mem_stab (x : I × I) :
    (hookExtCurrents q Ψ ρ).X x ∈ Cohomology.stab (closedWeyl q Ψ ρ) :=
  negIncl_mem_stab q Ψ ρ (innerCurr_mem p q Ψ x)

variable {Ψ}

/-- **Every element of `ρ ⊗ F` is the leading part of a closed vector of the Weyl module of `𝔭` that is singular** for
the currents of `𝔤𝔩(M|L)`, if `Ψ` is irrational and the basis of `ρ` is finite. -/
theorem exists_singular_hookLeading_eq (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) (z : (J →₀ K) ⊗[K] LineFree K n p) :
    ∃ v ∈ closedWeyl q Ψ ρ, v ∈ singularVectors (hookExtCurrents q Ψ ρ) ∧ hookLeading q Ψ ρ v = z := by
  obtain ⟨v, hv, rfl⟩ := exists_closedWeyl_hookLeading_eq q Ψ ρ z
  have hs := isShift_glForm K p (Ψ - 1)
  have G := (nonempty_hookExtGraded q Ψ ρ).some
  have hc := isCompl_singularVectors (sub_one_irrational hΨ) hs G
  refine ⟨singularProj (hookExtCurrents q Ψ ρ) v, singularProj_mem (sub_one_irrational hΨ) hs G
    (hookExtCurrents_mem_stab q Ψ ρ) hv, singularProj_mem_singularVectors hc v, ?_⟩
  have h1 := hookLeading_of_mem_creationImage q Ψ ρ (sub_singularProj_mem hc v)
  rw [map_sub, sub_eq_zero] at h1
  exact h1.symm

/-! ### The theorem -/

variable (σ : GlRep K p J') (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ)
include hΨ

/-- **Every equivariant map is a leading part, `N = M + n`.** Let `Ψ` be irrational, and let the basis of the
representation `ρ` of `𝔤𝔩(M+n|L)` be finite. The map `Φ ↦ θ ∘ Φ` from the line space to the space of the equivariant
maps from `σ` to `ρ ⊗ F` is bijective. Here `θ` is the map `hookLeading q Ψ ρ`. -/
theorem hookLine_homMap_bijective : Function.Bijective ((isLeadingMap_hookLeading q Ψ ρ hΨ).homMap σ) :=
  (isLeadingMap_hookLeading q Ψ ρ hΨ).homMap_bijective σ (hookExtCurrents_mem_stab q Ψ ρ)
    (exists_singular_hookLeading_eq q ρ hΨ)

/-- **Elements of the line space with a given leading part**, `N = M + n`: for every equivariant map `Φ₀` from `σ` to
`ρ ⊗ F` there is an element `Φ` of the line space with `θ(Φ_j) = (Φ₀)_j` for all `j`. -/
theorem exists_hookLine_hookLeading_eq {Φ₀ : J' → (J →₀ K) ⊗[K] LineFree K n p}
    (hΦ₀ : Φ₀ ∈ lineFamilies n (innerRep ρ) σ) : ∃ Φ ∈ hookLine q Ψ ρ σ, ∀ j, hookLeading q Ψ ρ (Φ j) = Φ₀ j :=
  (isLeadingMap_hookLeading q Ψ ρ hΨ).exists_mem_homSpace σ (hookLine_homMap_bijective q ρ σ hΨ).2 hΦ₀

/-- **Every equivariant map of the weight `w` is a leading part, `N = M + n`.** Let `Ψ` be irrational, and let the basis
of `ρ` be finite. The map `Φ ↦ θ ∘ Φ` from the elements of the line weight `w` of the line space to the equivariant maps
of the weight `w` from `σ` to `ρ ⊗ F` is bijective. -/
theorem hookLineLeading_bijective (w : ℤ) : Function.Bijective (hookLineLeading q ρ σ hΨ w) :=
  (isLeadingMap_hookLeading q Ψ ρ hΨ).homLeading_bijective_of_homMap σ (isWeightOperator_hookLineEnergy q Ψ ρ)
    (hookLine_homMap_bijective q ρ σ hΨ) w

/-- **The dimensions of the spaces of given weight**, `N = M + n`: the space of the elements of the line weight `w` of
the line space has the dimension of the space of the equivariant maps of the weight `w` from `σ` to `ρ ⊗ F`. If the
basis of `σ` is finite, then this dimension is finite (`finite_lineInv`). -/
theorem finrank_hookLineWeight (w : ℤ) : Module.finrank K (hookLineWeight q Ψ ρ σ w) =
    Module.finrank K (lineInv n (innerRep ρ) (blockWeight ρ) σ w) :=
  (LinearEquiv.ofBijective _ (hookLineLeading_bijective q ρ σ hΨ w)).finrank_eq

end W1Infinity.BRST.Hook
