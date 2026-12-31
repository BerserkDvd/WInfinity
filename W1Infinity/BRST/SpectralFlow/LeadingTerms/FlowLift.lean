module

public import W1Infinity.BRST.SpectralFlow.LeadingTerms.FlowLeading
public import W1Infinity.BRST.SpectralFlow.LeadingTerms.FlowLineEnergy

import W1Infinity.BRST.LineOperators.Spaces.HookWeyl
import W1Infinity.BRST.SpectralFlow.LeadingTerms.LeadingEquivalence

/-!
# The line spaces with a flow and the equivariant maps

Let `ρ` be a representation of `𝔤𝔩(M+n|L)` with a finite weight basis `m_j`, let `F` be the free supercommutative
algebra of the letters `t_k₍₋ᵢ₎`, `x_a₍₋ᵢ₎`, `y_a₍₋ᵢ₎`, and let `F'` consist of the polynomials in the letters
`flowModes`. The map `θ = flowLeading q g Ψ ρ` maps the closed vectors of the Weyl module of `𝔭`, for the BRST operator
with a flow, to `ρ ⊗ F'` (`FlowLeading`). This file shows that it is surjective, and it contains the main theorems on
the line spaces.

* `exists_closedFlow_flowLeading_eq`: **every element of `ρ ⊗ F'` is the leading part `θ(v)` of a closed vector `v`.**
  This holds for every `Ψ`.
* `exists_singular_flowLeading_eq`: for irrational `Ψ` one can choose a closed vector that is singular for the currents
  of `𝔤𝔩(M|L)`.
* `exists_flowLeading`: **the properties of the leading map.** For irrational `Ψ` it is a bijection from the closed
  singular vectors to `ρ ⊗ F'`, it commutes with the action of `𝔤𝔩(M|L)`, and it preserves the weights.
* `nonempty_flowLineWeight_equiv`: **for irrational `Ψ` the elements of the line weight `w` of the line space
  `flowLine q g Ψ ρ σ` correspond to the equivariant maps of the weight `w` from `σ` to `ρ ⊗ F'`.**
* `iSup_flowLineWeight`: the line space is the sum of the spaces of the elements of the line weights `w ∈ ℤ`, if the
  bases of `ρ` and `σ` are finite.

*Proof of the first statement.* It is convenient to use the ranks of the creation operators `Ê_x₍ₘ₎` to which the
letters belong (`flowRankLT`). Let `s = m_j ⊗ w` be a monomial of the rank `k` in the letters `flowModes`. Let `v` be
the corresponding word in the creation operators `Ê_x₍ₘ₎`, applied to the letter `m_j`. It is an element of the Weyl
module. Its leading part is `s` up to lower rank and a sign. These creation operators do not have a partner, so the
vector `Qv` has a rank smaller than `k` (`exists_weyl_word`). It is closed and contains one ghost. Such a vector is
exact, with a bound for the ranks (`exists_weyl_apply_eq_flow`): there is an element `u` of the Weyl module of a rank
smaller than `k` with `Qu = Qv`. So `v - u` is a closed vector with the leading part `s` up to lower rank. The statement
follows by induction on the rank.

For irrational `Ψ` the projection to the singular vectors maps closed vectors to closed vectors, and it does not change
the leading part, because `θ` annihilates the images of the creation modes. The theorem on the line spaces follows with
`nonempty_homWeight_equiv`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open VertexAlgebraTools VertexSuperAlgebra LinearOPE CosetBound
open scoped TensorProduct

variable {K : Type*} [Field K] [Algebra ℚ K] {I J : Type*} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}

/-! ### Words in the free letters -/

section Words

omit [Fintype I] [DecidableEq I] in
/-- The word with an additional letter. -/
private theorem flowWord_cons {q : Fin n} {g : Fin n → ℕ} (x : Neg I q × ℤ) (l : List (Neg I q × ℤ)) :
    flowWord K p g (x :: l) = flowOp K p g x.1.1 x.2 (flowWord K p g l) := rfl

omit [Fintype I] [DecidableEq I] in
/-- Every word in the letters `flowModes` belongs to a word in the creation operators of the hatted currents. -/
private theorem exists_flowWord {q : Fin n} {g : Fin n → ℕ} (l : List ((Fin n ⊕ (I ⊕ I)) × ℤ))
    (hl : ∀ y ∈ l, y ∈ flowModes I g q) : ∃ l' : List (Neg I q × ℤ), (∀ x ∈ l', x.2 < 0) ∧
      flowWord K p g l' = Voa.word (commOPE K (linePar n p)) l := by
  induction l with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons y l ih =>
    obtain ⟨hy, hl'⟩ := List.forall_mem_cons.mp hl
    obtain ⟨l', h1, h2⟩ := ih hl'
    obtain ⟨x, m, h3⟩ := exists_flowFree hy
    refine ⟨(x, m) :: l', List.forall_mem_cons.mpr ⟨(flowFree_spec (p := p) h3).1, h1⟩, ?_⟩
    rw [flowWord_cons, h2, flowOp_apply, h3]
    rfl

variable [Finite J] (q : Fin n) (g : Fin n → ℕ) (ρ : GlRep K (rowParity (n := n) p) J)

variable {q g ρ}

/-- The spaces `flowRankLT` increase with `k`. -/
private theorem flowRankLT_mono : Monotone (flowRankLT q g ρ) := fun _ _ hkl => Submodule.span_mono
  fun _ ⟨j, l, hl, h, e⟩ => ⟨j, l, hl, h.trans_le hkl, e⟩

/-- The operator that belongs to `Ê_x₍ₘ₎`, `m < 0`, raises the rank by the rank of `Ê_x`. -/
theorem flowTensorOp_mem_flowRankLT (x : Neg I q) {m : ℤ} (hm : m < 0) {k : ℕ}
    {z : (J →₀ K) ⊗[K] LineFree K n p} (hz : z ∈ flowRankLT q g ρ k) :
    flowTensorOp g (innerRep ρ) x.1 m z ∈ flowRankLT q g ρ (flowRank I q (.inl x) + k) := by
  refine (Submodule.span_le (p := (flowRankLT q g ρ (flowRank I q (.inl x) + k)).comap
    (flowTensorOp g (innerRep ρ) x.1 m))).mpr ?_ hz
  rintro _ ⟨j, l, hl, h, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, flowTensorOp_single]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, (x, m) :: l, List.forall_mem_cons.mpr ⟨hm, hl⟩, ?_, rfl⟩)
  rw [wordRank_cons]
  dsimp only
  omega

/-- **The substitution does not raise the rank.** -/
theorem flowPoly_mem_flowRankLT (Ψ : K) {k : ℕ} {s : LettersPoly q Ψ ρ}
    (hs : s ∈ rankLT (commOPE K ((negOPE p q Ψ).extend (negRep q Ψ ρ)).par) (negFlowRank q ρ) k) :
    (flowPoly q g Ψ ρ s).2 ∈ flowRankLT q g ρ k := by
  -- the polynomials without a letter `m_j`
  let F : ℕ → Submodule K (LineFree K n p) := fun k => Submodule.span K {f | ∃ l : List (Neg I q × ℤ),
    (∀ x ∈ l, x.2 < 0) ∧ wordRank (fun x => flowRank I q (.inl x)) l < k ∧ f = flowWord K p g l}
  suffices h : ∀ l : List ((Neg I q ⊕ J) × ℤ), (∀ x ∈ l, x.2 < 0) →
      (flowPoly q g Ψ ρ (Voa.word _ l)).1 ∈ F (wordRank (negFlowRank q ρ) l + 1) ∧
        (flowPoly q g Ψ ρ (Voa.word _ l)).2 ∈ flowRankLT q g ρ (wordRank (negFlowRank q ρ) l + 1) by
    refine (Submodule.span_le (p := (flowRankLT q g ρ k).comap
      (LinearMap.snd K _ _ ∘ₗ flowPoly q g Ψ ρ))).mpr ?_ hs
    rintro _ ⟨l, hl, hk, rfl⟩
    exact flowRankLT_mono hk (h l hl).2
  intro l
  induction l with
  | nil =>
    intro _
    rw [Voa.word_nil, flowPoly_vac]
    exact ⟨Submodule.subset_span ⟨[], by simp, by simp, rfl⟩, zero_mem _⟩
  | cons x l ih =>
    intro hl
    obtain ⟨hx, hl'⟩ := List.forall_mem_cons.mp hl
    obtain ⟨h1, h2⟩ := ih hl'
    obtain ⟨x | j, m⟩ := x
    · rw [Voa.word_cons, flowPoly_op _ _ _ _ _ hx, flowLetter_inl, wordRank_cons, add_assoc]
      refine ⟨?_, flowTensorOp_mem_flowRankLT x hx h2⟩
      refine (Submodule.span_le (p := (F _).comap (flowOp K p g x.1 m))).mpr ?_ h1
      rintro _ ⟨l', hl1, h, rfl⟩
      refine Submodule.subset_span ⟨(x, m) :: l', List.forall_mem_cons.mpr ⟨hx, hl1⟩, ?_, rfl⟩
      rw [wordRank_cons]
      exact Nat.add_lt_add_left h _
    · rw [Voa.word_cons, flowPoly_op _ _ _ _ _ hx, flowLetter_inr, wordRank_cons, add_assoc]
      split_ifs
      · refine ⟨zero_mem _, ?_⟩
        refine (Submodule.span_le (p := (flowRankLT q g ρ _).comap
          (TensorProduct.mk K (J →₀ K) (LineFree K n p) (Finsupp.single j 1)))).mpr ?_ h1
        rintro _ ⟨l', hl1, h, rfl⟩
        refine Submodule.subset_span ⟨j, l', hl1, ?_, rfl⟩
        change _ < flowLetterRank q ρ j + _
        omega
      · exact ⟨zero_mem _, zero_mem _⟩

end Words

/-! ### Closed vectors with a given leading part -/

omit [Algebra ℚ K] in
/-- If a subspace contains `a - b`, `a - s` and `b`, then it contains `s`. -/
private theorem mem_of_sub_mem {M : Type*} [AddCommGroup M] [Module K M] {S : Submodule K M} {a b s : M}
    (h1 : a - b ∈ S) (h2 : a - s ∈ S) (h3 : b ∈ S) : s ∈ S := by
  have h := S.sub_mem (S.add_mem h1 h3) h2
  rwa [sub_add_cancel, sub_sub_cancel] at h

section Lift

variable (q : Fin n) {g : Fin n → ℕ} (Ψ : K) (ρ : GlRep K (rowParity (n := n) p) J) [Finite J]

/-- The leading map does not raise the rank. -/
theorem flowLeading_mem_flowRankLT {k : ℕ} {v : NegExt q Ψ ρ}
    (hv : v ∈ rankLT ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (negFlowRank q ρ) k) :
    flowLeading q g Ψ ρ v ∈ flowRankLT q g ρ k :=
  flowPoly_mem_flowRankLT Ψ (leading_mem_rankLT (isLeading_hookPoly q Ψ ρ) (isRank_negFlowRank q Ψ ρ) hv)

/-- **The leading map and the creation operators**: up to lower rank the leading part of `Ê_x₍ₘ₎v` is the image of the
leading part of `v` under the operator that belongs to `Ê_x₍ₘ₎`. -/
theorem flowLeading_op (x : Neg I q) (hx : negKind q x ≠ 0) {m : ℤ} (hm : m < 0) {k : ℕ} {v : NegExt q Ψ ρ}
    (hv : v ∈ rankLT ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (negFlowRank q ρ) (k + 1)) :
    flowLeading q g Ψ ρ (Voa.op _ (.inl x) m v) - flowTensorOp g (innerRep ρ) x.1 m (flowLeading q g Ψ ρ v) ∈
      flowRankLT q g ρ (flowRank I q (.inl x) + k) := by
  have h1 := flowPoly_mem_flowRankLT (g := g) Ψ
    (leading_op_mod (isLeading_hookPoly q Ψ ρ) (isRank_negFlowRank q Ψ ρ) (a := .inl x) hx hm hv)
  rw [map_sub, flowPoly_op _ _ _ _ _ hm] at h1
  exact h1

omit [Finite J] in
/-- The leading part of a letter `m_j` is `m_j ⊗ 1`. -/
theorem flowLeading_letterVec (j : J) :
    flowLeading q g Ψ ρ (letterVec (negRep q Ψ ρ) j) = Finsupp.single j 1 ⊗ₜ Voa.vac _ := by
  have h1 : IsBlockWord (lettersKind q) ([(.inr j, -1)] : List ((Neg I q ⊕ J) × ℤ)) :=
    ⟨fun x hx => by
      rw [List.mem_singleton.mp hx]
      exact ⟨by norm_num, (pow_pos (Nat.succ_pos n) 2).ne'⟩, by simp⟩
  have h2 : hookPoly q Ψ ρ (letterVec (negRep q Ψ ρ) j) = Voa.op _ (.inr j) (-1) (Voa.vac _) :=
    leading_block (isLeading_hookPoly q Ψ ρ) h1
  rw [flowLeading_apply, h2, flowPoly_op _ _ _ _ _ (by norm_num), flowLetter_inr, ite_eq_left rfl, flowPoly_vac]

variable (hg : IsFlow p q g)
include hg

/-- **Vectors of the Weyl module with a given leading term.** Let `w` be the polynomial in the free letters that belongs
to a word `l`, and let `k` be the rank of `m_j ⊗ w`. There is an element `v` of the Weyl module of rank at most `k` such
that the leading part of `v` is `m_j ⊗ w` up to lower rank and such that the rank of `Qv` is smaller than `k`. -/
private theorem exists_weyl_word (j : J) (l : List (Neg I q × ℤ)) (hl : ∀ x ∈ l, x.2 < 0) :
    ∃ v ∈ weyl (negRep q Ψ ρ), v ∈ rankLT ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (negFlowRank q ρ)
        (wordRank (fun x => flowRank I q (.inl x)) l + flowLetterRank q ρ j + 1) ∧
      extFlowQ q g Ψ ρ (negToExtExt q Ψ ρ v) ∈ rankLT ((extOPE p q Ψ).extend (extRep q Ψ ρ)) (extFlowRank q ρ)
        (wordRank (fun x => flowRank I q (.inl x)) l + flowLetterRank q ρ j) ∧
      flowLeading q g Ψ ρ v - Finsupp.single j 1 ⊗ₜ flowWord K p g l ∈
        flowRankLT q g ρ (wordRank (fun x => flowRank I q (.inl x)) l + flowLetterRank q ρ j) := by
  induction l with
  | nil =>
    refine ⟨letterVec _ j, letterVec_mem_weyl _ j,
      word_mem_rankLT (l := ([(.inr j, -1)] : List ((Neg I q ⊕ J) × ℤ))) (by simp) (by simp), ?_, ?_⟩
    · have h1 : negToExtExt q Ψ ρ (letterVec (negRep q Ψ ρ) j) = Voa.op _ (.inr j) (-1) (Voa.vac _) :=
        negToExtExt_gen q Ψ ρ (.inr j)
      have h2 := extFlowQ_op_letter q g Ψ ρ j (-1) (k := 0) (v := Voa.vac _)
        (word_mem_rankLT (l := []) (by simp) (by simp))
      rw [extFlowQ_vac _ _ _ _ hg, map_zero, smul_zero, sub_zero] at h2
      rw [h1, wordRank_nil, zero_add]
      exact h2
    · rw [flowLeading_letterVec]
      change Finsupp.single j 1 ⊗ₜ Voa.vac _ - Finsupp.single j 1 ⊗ₜ Voa.vac _ ∈ _
      rw [sub_self]
      exact zero_mem _
  | cons x l ih =>
    obtain ⟨x, m⟩ := x
    obtain ⟨hm, hl'⟩ := List.forall_mem_cons.mp hl
    obtain ⟨v, h1, h2, h3, h4⟩ := ih hl'
    set k := wordRank (fun x => flowRank I q (.inl x)) l + flowLetterRank q ρ j with hk
    have hk' : wordRank (fun x => flowRank I q (.inl x)) ((x, m) :: l) + flowLetterRank q ρ j =
        flowRank I q (.inl x) + k := by
      rw [wordRank_cons, add_assoc]
    rw [hk']
    rcases hy : flowFree g x.1 m with _ | y
    · -- there is no free letter
      refine ⟨0, zero_mem _, zero_mem _, by rw [map_zero, map_zero]; exact zero_mem _, ?_⟩
      have h5 : Finsupp.single j (1 : K) ⊗ₜ[K] flowWord K p g ((x, m) :: l) = flowLeading q g Ψ ρ 0 := by
        rw [map_zero, flowWord_cons, flowOp_apply, hy, Option.elim_none, TensorProduct.tmul_zero]
      rw [h5, sub_self]
      exact zero_mem _
    · obtain ⟨h5, h6⟩ := (flowFree_ne_none_iff J hm).mp (by rw [hy]; exact Option.some_ne_none y)
      set ε := Parity.koszulSign K (rowParity p x.1.1 + rowParity p x.1.2) (ρ.par j) with hε
      have h0 : Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl x) m v ∈ weyl (negRep q Ψ ρ) := op_mem_weyl _ x m h1
      refine ⟨ε • Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl x) m v, Submodule.smul_mem _ _ h0,
        Submodule.smul_mem _ _ ?_, ?_, ?_⟩
      · have h7 := creation_mem_rankLT (.inl x : Neg I q ⊕ J) hm h2
        rw [← add_assoc] at h7
        exact h7
      · have h7 := extFlowQ_op_of_modePartner q Ψ ρ hg h5 hm h6 ((negToExtExt_mem_flowRankLT q Ψ ρ).mpr h2)
        have h9 := creation_mem_rankLT (.inl (.inl x) : (Neg I q ⊕ Pos I q) ⊕ J) hm h3
        rw [show extFlowRank q ρ (.inl (.inl x)) = flowRank I q (.inl x) from rfl] at h9
        have h8 := add_mem h7 (Submodule.smul_mem _ (sgn K (rowParity (n := n) p x.1.1 + rowParity p x.1.2)) h9)
        rw [sub_add_cancel] at h8
        rw [map_smul, map_smul, Voa.hom_op (negToExtExt_gen q Ψ ρ)]
        exact Submodule.smul_mem _ _ h8
      · have h7 := add_mem (flowLeading_op (g := g) q Ψ ρ x h5 hm h2) (flowTensorOp_mem_flowRankLT x hm h4)
        rw [map_sub, flowTensorOp_single, sub_add_sub_cancel] at h7
        have h8 := Submodule.smul_mem _ ε h7
        rw [smul_sub, smul_smul, show ε * ε = 1 from Parity.koszulSign_mul_self K _ _, one_smul] at h8
        rw [map_smul]
        exact h8

/-- The elements of `ρ ⊗ F` of rank smaller than `k` are leading parts of closed vectors. -/
theorem flowRankLT_le (k : ℕ) :
    flowRankLT q g ρ k ≤ (closedFlow q g Ψ ρ).map (flowLeading q g Ψ ρ) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, l, hl, hk, rfl⟩
    obtain ⟨v, h1, h2, h3, h4⟩ := exists_weyl_word q Ψ ρ hg j l hl
    -- the vector `Qv` is exact, with a bound for the rank
    obtain ⟨u, hu1, hu2, hu3, hu4⟩ := exists_weyl_apply_eq_flow q Ψ ρ hg (e := 0 + 1) (by norm_num) _
      (extFlowQ_mem_weyl q g Ψ ρ (negToExtExt_mem_weyl q Ψ ρ h1)) h3
      (extFlowQ_mem_degSpan q g Ψ ρ (negToExtExt_mem_degSpan q Ψ ρ v)) (extFlowQ_extFlowQ q g Ψ ρ _)
    rw [add_sub_cancel_right] at hu3
    obtain ⟨u, hu5, rfl⟩ := exists_negToExtExt_eq q Ψ ρ hu1 hu3
    -- so one can change `v` by a vector of lower rank such that it is closed
    have h5 : v - u ∈ closedFlow q g Ψ ρ := (mem_closedFlow_iff_extFlowQ q g Ψ ρ).mpr
      ⟨sub_mem h1 hu5, by rw [map_sub, map_sub, hu4, sub_self]⟩
    have h6 := Submodule.mem_map_of_mem (f := flowLeading q g Ψ ρ) h5
    rw [map_sub] at h6
    exact mem_of_sub_mem (M := (J →₀ K) ⊗[K] LineFree K n p) h6 (ih _ hk h4)
      (ih _ hk (flowLeading_mem_flowRankLT (g := g) q Ψ ρ ((negToExtExt_mem_flowRankLT q Ψ ρ).mp hu2)))

/-- **Every element of `ρ ⊗ F'` is the leading part of a closed vector**, where `F'` consists of the polynomials in the
letters `flowModes`. This holds for every `Ψ`. -/
theorem exists_closedFlow_flowLeading_eq {z : (J →₀ K) ⊗[K] LineFree K n p}
    (hz : z ∈ tensorIn (J →₀ K) (letterSpan (commOPE K (linePar n p)) (flowModes I g q))) :
    ∃ v ∈ closedFlow q g Ψ ρ, flowLeading q g Ψ ρ v = z := by
  refine tensorIn_le (S := (closedFlow q g Ψ ρ).map (flowLeading q g Ψ ρ)) (fun u f hf => ?_) hz
  induction u using Finsupp.induction_linear with
  | zero => rw [TensorProduct.zero_tmul]; exact zero_mem _
  | add u u' h h' => rw [TensorProduct.add_tmul]; exact add_mem h h'
  | single j c =>
    refine (Submodule.span_le (p := ((closedFlow q g Ψ ρ).map (flowLeading q g Ψ ρ)).comap
      (TensorProduct.mk K (J →₀ K) (LineFree K n p) (Finsupp.single j c)))).mpr ?_ hf
    rintro _ ⟨l, hl, rfl⟩
    obtain ⟨l', h1, h2⟩ := exists_flowWord (K := K) (p := p) l hl
    have h3 : Finsupp.single j (1 : K) ⊗ₜ[K] flowWord K p g l' ∈ flowRankLT q g ρ _ :=
      Submodule.subset_span ⟨j, l', h1, Nat.lt_succ_self _, rfl⟩
    have h4 := Submodule.smul_mem _ c (flowRankLT_le q Ψ ρ hg _ h3)
    rwa [h2, TensorProduct.smul_tmul', Finsupp.smul_single, smul_eq_mul, mul_one] at h4

omit hg in
/-- The currents of `𝔤𝔩(M|L)` preserve the space of the closed vectors. -/
theorem hookExtCurrents_mem_stab_closedFlow (x : I × I) :
    (hookExtCurrents q Ψ ρ).X x ∈ VertexAlgebraTools.stab (closedFlow q g Ψ ρ) := fun m v hv => by
  obtain ⟨h1, h2⟩ := (mem_closedFlow_iff_extFlowQ q g Ψ ρ).mp hv
  rw [hookExtCurrents_prod]
  refine (mem_closedFlow_iff_extFlowQ q g Ψ ρ).mpr ⟨op_mem_weyl _ _ m h1, ?_⟩
  rw [Voa.hom_op (negToExtExt_gen q Ψ ρ)]
  refine (extFlowQ_op_inner q Ψ ρ x.1 x.2 m _).trans ?_
  rw [h2, map_zero, smul_zero]

variable {Ψ}

/-- **Every element of `ρ ⊗ F'` is the leading part of a closed vector that is singular** for the currents of `𝔤𝔩(M|L)`,
if `Ψ` is irrational. -/
theorem exists_singular_flowLeading_eq (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) {z : (J →₀ K) ⊗[K] LineFree K n p}
    (hz : z ∈ tensorIn (J →₀ K) (letterSpan (commOPE K (linePar n p)) (flowModes I g q))) :
    ∃ v ∈ closedFlow q g Ψ ρ, v ∈ singularVectors (hookExtCurrents q Ψ ρ) ∧ flowLeading q g Ψ ρ v = z := by
  obtain ⟨v, hv, rfl⟩ := exists_closedFlow_flowLeading_eq q Ψ ρ hg hz
  have hs := GeneralLinear.isSugawaraForm_glForm K p (Ψ - 1)
  have G := (nonempty_hookExtGraded q Ψ ρ).some
  have hc := isCompl_singularVectors (sub_one_irrational hΨ) hs G
  refine ⟨singularProj (hookExtCurrents q Ψ ρ) v, singularProj_mem (sub_one_irrational hΨ) hs G
    (hookExtCurrents_mem_stab_closedFlow q Ψ ρ) hv, singularProj_mem_singularVectors hc v, ?_⟩
  have h1 := flowLeading_of_mem_creationImage q g Ψ ρ (sub_singularProj_mem hc v)
  rw [map_sub, sub_eq_zero] at h1
  exact h1.symm

end Lift

/-! ### The line spaces -/

section LineSpaces

variable {J' : Type*} (q : Fin n) {g : Fin n → ℕ} (Ψ : K) (ρ : GlRep K (rowParity (n := n) p) J) [Finite J]
  (hg : IsFlow p q g)
include hg

/-- **The leading map for the line spaces with a flow.** Let `Ψ` be irrational. There is a linear map `θ` from the
affine algebra of `𝔭` with the letters of `ρ` to `ρ ⊗ F'`, where `F'` consists of the polynomials in the letters
`flowModes`, with the following properties. It commutes with the action of `𝔤𝔩(M|L)` and preserves the weights. The
restriction of `θ` to the closed vectors that are singular for the currents of `𝔤𝔩(M|L)` is a bijection onto `ρ ⊗ F'`.
-/
theorem exists_flowLeading (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) :
    ∃ θ : NegExt q Ψ ρ →ₗ[K] (J →₀ K) ⊗[K] LineFree K n p,
      (∀ v, θ v ∈ tensorIn (J →₀ K) (letterSpan (commOPE K (linePar n p)) (flowModes I g q))) ∧
      (∀ x v, θ (prod (𝕜 := K) 0 ((hookExtCurrents q Ψ ρ).X x) v) = lineOp n (innerRep ρ) x (θ v)) ∧
      (∀ v, θ (flowLineEnergy q g Ψ ρ v) = flowFreeEnergy p g q (flowBlockWeight g ρ) (θ v)) ∧
      (∀ v ∈ closedFlow q g Ψ ρ, v ∈ singularVectors (hookExtCurrents q Ψ ρ) → θ v = 0 → v = 0) ∧
      ∀ z ∈ tensorIn (J →₀ K) (letterSpan (commOPE K (linePar n p)) (flowModes I g q)),
        ∃ v ∈ closedFlow q g Ψ ρ, v ∈ singularVectors (hookExtCurrents q Ψ ρ) ∧ θ v = z :=
  ⟨flowLeading q g Ψ ρ, flowLeading_mem q Ψ ρ hg.isFlowShape, flowLeading_zeroMode q g Ψ ρ,
    flowLeading_energy q Ψ ρ hg.isFlowShape, fun _ hv hs h0 => eq_zero_of_flowLeading q Ψ ρ hg hΨ hv hs h0,
    fun _ hz => exists_singular_flowLeading_eq q ρ hg hΨ hz⟩

/-- **The elements of the line weight `w` of the line space correspond to the equivariant maps of the weight `w`** from
`σ` to `ρ ⊗ F'`, where `F'` consists of the polynomials in the letters `flowModes`. The number `Ψ` is irrational, and
the basis of `ρ` is finite. -/
theorem nonempty_flowLineWeight_equiv (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) (σ : GlRep K p J') (w : ℤ) :
    Nonempty (flowLineWeight q g Ψ ρ σ w ≃ₗ[K] flowMaps q g ρ σ w) := by
  obtain ⟨θ, h1, h2, h3, h4, h5⟩ := exists_flowLeading q Ψ ρ hg hΨ
  exact nonempty_homWeight_equiv (T := (J →₀ K) ⊗[K] LineFree K n p) (θ := θ)
    (isWeightOperator_flowLineEnergy q g Ψ ρ) (hookExtCurrents_mem_stab_closedFlow q Ψ ρ) (fun v _ => h1 v)
    (fun x v _ => h2 x v) (fun v _ => h3 v) h4 h5 σ w

omit hg in
/-- **The line space is the sum of the spaces of the elements of the line weights** `w ∈ ℤ`, if the bases of `ρ` and `σ`
are finite. -/
theorem iSup_flowLineWeight [Finite J'] (σ : GlRep K p J') : ⨆ w : ℤ, flowLineWeight q g Ψ ρ σ w = ⊤ :=
  iSup_homWeight (isWeightOperator_flowLineEnergy q g Ψ ρ)

end LineSpaces

end W1Infinity.BRST.Hook
