module

public import W1Infinity.BRST.SpectralFlow.Twist.ClosedLifts

import W1Infinity.BRST.LineOperators.Columns.WeylWeights

/-!
# The closed vectors are free over the enveloping algebra of `𝔟`

Let `q = 0` be the column of the indices `I` of `𝔤𝔩(M|L)`, let `g` be a flow with `IsFlowShape q g`, `Ψ` irrational and
`ρ` finite dimensional. The space `A = closedFlow q g Ψ ρ` of the closed vectors of the Weyl module of the parabolic
subalgebra is the Drinfeld–Sokolov reduction with the flow. Let `𝔟 = 𝔤̂₋ ⋉ 𝔞` be the span of the creation modes
`Ê_ab(-k)` of the currents of `𝔤𝔩(M|L)` and `Ê_{a,r₀}(-k)`, `a ∈ I`, `k ≥ 1` (`borelLetters`). These letters are closed
under the brackets (`isLetterSubalgebra_borelLetters`), the letters of `𝔞` supercommute, and `𝔞` is an ideal. Every
letter of `𝔟` is closed, so the words in the letters of `𝔟` act on `A` (`negWordOp_mem_closedFlow`).

* `IsFlowShape.exists_flowLift`: **lifts with rank control**, the content of `flowRankLT_le` for every flow with
  `IsFlowShape`: every element of `ρ ⊗ F'` of rank smaller than `k` is the leading part of a closed vector, for the flow
  `g' = g - g q`, which has the same closed vectors.
* `exists_closedFlow_basis_eigen`: **`A` is free over `U(𝔟)`.** There are closed vectors `v_ω`, indexed by words
  `ω = (s, j)` in the creation letters outside `𝔟` with free letters (`freeWords`), such that `v_ω` is an eigenvector of
  the energy `flowLineEnergy` and of the charge `chargeExt` (the zero mode of `∑_{a ∈ I} Ê_aa`) with the eigenvalues of
  the word `s m_j₍₋₁₎|0⟩`, the difference `v_ω - s m_j₍₋₁₎|0⟩` has a smaller rank than the word, and for every strict
  linear order of the letters the vectors `b · v_ω`, `b` a word in the letters of `𝔟` in PBW order, form a basis of `A`.
* `exists_closedFlow_basis`: a weaker form, without the charge and the value of the energy, with a sign `ε_ω = ±1`.

*Proof.* Write `g = g' + c` with `IsFlow g'` (`IsFlowShape.exists_add`); the closed vectors are the same
(`closedFlow_add`).

(a) Lifts (`exists_closed_lift`). For a word `ω = (s, j)` in free letters the image of `s m_j₍₋₁₎|0⟩` under the
differential has a smaller rank (`word_free_lift`), and `exists_weyl_apply_eq_flow` gives a correction of smaller rank
with the same image. The difference is closed; its components for the eigenvalues of the word (`eigenComp`, for the
energy and the charge, which commute and preserve the closed vectors and the ranks) give `v_ω`.

(b) Straightening (`negWordOp_mem_span_pbw`). By the diamond lemma for the subalgebra of the letters of `𝔟`
(`lwordOn_good`), every word in these letters is a combination of words in PBW order.

(c) Independence (`linearIndependent_negWordOp`). For an order of the letters in which the letters of `𝔟` come first
(`pbwOrder`), the symbol of `b · v_ω` is the normal word `b s m_j` (`isNormal_weylLetters_iff`), and different pairs
give different normal words (`linearIndependent_of_symbols`).

(d) Spanning (`closedFlow_le_span`). Every element of `ρ ⊗ F` of rank smaller than `k` is the leading part of a
combination of the vectors `b · v_ω` (`flowRankLT_le_map_span`, by induction on the rank: the letters of a word are
sorted, the letters of `𝔟` to the left, which changes the polynomial only by a sign, `flowWord_perm`). Hence every
closed vector is such a combination plus an element of the image of the creation modes of the currents of `𝔤𝔩(M|L)`
(`mem_creationImage_of_flowLeading`, `inf_creationImage`). The grading `E + α C` (`gradingOp`) is at least one on every
creation letter (`one_le_letterDeg`) and bounded below on the Weyl module, so a graded form of Nakayama's lemma
(`le_of_le_sup_raise`) gives the claim.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE CosetBound
open scoped TensorProduct

variable {K : Type*} [Field K] [Algebra ℚ K] {I J : Type*} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  (q : Fin n) (Ψ : K) (ρ : GlRep K (rowParity (n := n) p) J)

/-! ### Straightening of words of operators -/

section Straightening

variable {R' G' : Type*} [CommRing R'] [Algebra ℚ R'] {D' : LinearOPE R' G'}

omit [Fintype I] [DecidableEq I] [Algebra ℚ K] in
variable (D') in
/-- **A word of letters applied to a vector `v`**: the product of the operators of the letters, applied to `v`. -/
def lwordOn (v : D'.Voa) (l : List (Letter G')) : D'.Voa := l.foldr (fun x w => lop x w) v

omit [Fintype I] [DecidableEq I] [Algebra ℚ K] [Algebra ℚ R'] in
/-- The words of letters applied to a vector satisfy the commutation relations at every place. -/
theorem lwordOn_pair (v : D'.Voa) (p' q' : List (Letter G')) (x y : Letter G') : lwordOn D' v (p' ++ x :: y :: q') =
    D'.sg (ofLex x).2 (ofLex y).2 • lwordOn D' v (p' ++ y :: x :: q') +
      LieData.put (lwordOn D' v) p' q' (modeBr D' x y) := by
  rw [LieData.put_apply, modeBr, Finsupp.linearCombination_mapDomain]
  induction p' with
  | nil => exact (Voa.op_op D' _ _ _ _ _).trans (add_assoc _ _ _)
  | cons a p' ih =>
    refine (congrArg (lop a) ih).trans ?_
    rw [map_add, map_smul, map_add, map_smul, map_linComb]
    rfl

omit [Fintype I] [DecidableEq I] [Algebra ℚ K] in
/-- The words of letters applied to a vector are compatible with all reductions. -/
theorem lwordOn_good [LinearOrder (Letter G')] (hD' : IsLie D') (v : D'.Voa) (w : List (Letter G')) :
    hD'.modes.rules.Good (lwordOn D' v) w := by
  rintro p' x y q' hr rfl
  have e := lwordOn_pair v p' q' x y
  by_cases hxy : x = y
  · subst hxy
    have hx := (hr.resolve_left (lt_irrefl _)).2
    refine Eq.trans ?_ (hD'.modes.ev_red_self (lwordOn D' v) p' q' x).symm
    change lwordOn D' v _ = oneHalf R' • LieData.put (lwordOn D' v) p' q' (modeBr D' x x)
    rw [show D'.sg (ofLex x).2 (ofLex x).2 = -1 from
      (congrArg₂ _ hx hx).trans (Parity.koszulSign_odd_odd R')] at e
    linear_combination (norm := module) oneHalf R' • e -
      oneHalf_add_oneHalf (R := R') • lwordOn D' v (p' ++ x :: x :: q')
  · exact e.trans (hD'.modes.ev_red_ne (lwordOn D' v) p' q' hxy).symm

end Straightening

omit [Algebra ℚ K] in
/-- The word of operators of a list of creation letters is the word of their letters, applied to the vector. -/
theorem negWordOp_eq_lwordOn (l : List (Neg I q × ℤ)) (v : NegExt q Ψ ρ) :
    negWordOp q Ψ ρ l v = lwordOn _ v (l.map fun y => LinearOPE.letter (.inl y.1) y.2) := by
  induction l with
  | nil => simp [negWordOp, lwordOn]
  | cons x l ih =>
    rw [negWordOp, List.map_cons, List.prod_cons, mul_apply_eq_comp, ← negWordOp, ih]
    rfl

/-- **Straightening in `U(𝔟)`.** For every strict linear order of the letters, a word in the letters of `𝔟`, applied
to a vector `v`, is a combination of the words in PBW order, applied to `v`. -/
theorem negWordOp_mem_span_pbw (lt : Neg I q × ℤ → Neg I q × ℤ → Prop) [IsStrictTotalOrder (Neg I q × ℤ) lt]
    (v : NegExt q Ψ ρ) {l : List (Neg I q × ℤ)} (hl : ∀ y ∈ l, y ∈ borelLetters q) :
    negWordOp q Ψ ρ l v ∈ Submodule.span K (Set.range fun b : {b : List (Neg I q × ℤ) //
      (∀ y ∈ b, y ∈ borelLetters q) ∧ IsPBWWord (negOPE p q Ψ) lt b} => negWordOp q Ψ ρ b.1 v) := by
  obtain ⟨γ, _, g₀, hg₀⟩ : ∃ (γ : Type _) (_ : LinearOrder γ) (g₀ : Letter (Neg I q ⊕ J) → γ),
      Function.Injective g₀ :=
    ⟨Letter (Neg I q ⊕ J), WellOrderingRel.isWellOrder.linearOrder, id, Function.injective_id⟩
  let := pbwOrder g₀ hg₀ (borelLetters q) lt
  have hS : IsSplitOrder (borelLetters q) lt g₀ := isSplitOrder_pbwOrder g₀ hg₀ _ lt fun y hy => hy.1
  have h' := (negOPE_isLie p q Ψ).extend (negRep q Ψ ρ)
  have hB := isLetterSubalgebra_borelLetters (p := p) q Ψ
  -- the words in the letters of `𝔟` are stable under the reductions
  have hst : h'.modes.rules.Stable fun w => ∃ l : List (Neg I q × ℤ), (∀ y ∈ l, y ∈ borelLetters q) ∧
      w = l.map fun y => LinearOPE.letter (.inl y.1) y.2 := by
    rintro p' x y q' t hr ⟨l, hl, e⟩ ht
    obtain ⟨l₁, l₂, rfl, rfl, e4⟩ := List.map_eq_append_iff.mp e.symm
    obtain ⟨⟨a, m⟩, l₃, rfl, rfl, e5⟩ := List.map_eq_cons_iff.mp e4
    obtain ⟨⟨b, k⟩, l₄, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp e5
    have ha : (a, m) ∈ borelLetters q := hl (a, m) (by simp)
    have hb : (b, k) ∈ borelLetters q := hl (b, k) (by simp)
    rcases h'.modes.mem_support_reduct ht with ⟨rfl, -⟩ | ⟨c, hc, rfl⟩ | ⟨-, hc⟩
    · refine ⟨l₁ ++ (b, k) :: (a, m) :: l₄, fun z hz => hl z ?_, by simp⟩
      simp only [List.mem_append, List.mem_cons] at hz ⊢
      tauto
    · classical
      obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hc)
      obtain ⟨c'', hc'', rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hc')
      refine ⟨l₁ ++ (c'', m + k) :: l₄, fun z hz => ?_, by simp⟩
      simp only [List.mem_append, List.mem_cons] at hz
      rcases hz with hz | rfl | hz
      · exact hl z (by simp [hz])
      · exact hB.lin (a, m) ha (b, k) hb c'' hc''
      · exact hl z (by simp [hz])
    · exact absurd ((negOPE p q Ψ).extend (negRep q Ψ ρ) |>.const_eq_zero_of_neg _ _ ha.1 hb.1) hc
  have h := h'.modes.rules.mem_span_of_good (lwordOn_good h' v) hst _ ⟨l, hl, rfl⟩
  rw [negWordOp_eq_lwordOn]
  refine Submodule.span_mono ?_ h
  rintro _ ⟨w, ⟨⟨l', hl', rfl⟩, hn⟩, rfl⟩
  -- an irreducible word is a word in PBW order
  have : Trans (NormalRel (D := negOPE p q Ψ) (J := J)) (NormalRel (D := negOPE p q Ψ) (J := J))
      (NormalRel (D := negOPE p q Ψ) (J := J)) := ⟨normalRel_trans⟩
  have hn' : IsNormal h' (l'.map fun y => LinearOPE.letter (.inl y.1) y.2) := hn
  rw [isNormal_iff, List.isChain_map] at hn'
  have hpbw : IsPBWWord (negOPE p q Ψ) lt l' :=
    (List.Pairwise.iff_of_mem fun hy hy' => normalRel_iff_of_mem hS (hl' _ hy) (hl' _ hy')).mp
      (List.isChain_iff_pairwise.mp hn')
  exact ⟨⟨l', hl', hpbw⟩, negWordOp_eq_lwordOn q Ψ ρ l' v⟩

/-! ### Linear independence -/

omit [Fintype I] [DecidableEq I] [Algebra ℚ K] in
/-- The word `a₁₍ₘ₁₎ ⋯ aᵣ₍ₘᵣ₎ m_j` of operators is the word of its letters, for every list of operator products
with letters. -/
theorem word_weylList_eq {D₀ : LinearOPE K (Neg I q ⊕ J)} (l : List (Neg I q × ℤ)) (j : J) :
    Voa.word D₀ (weylList l j) = lword D₀ (weylLetters l j) := by
  rw [word_eq_lword]
  simp [weylList, weylLetters, Function.comp_def]

omit [Fintype I] [DecidableEq I] [Algebra ℚ K] in
/-- A list of letters of a set followed by a list of letters outside of the set determines both parts. -/
theorem append_eq_append_of_mem {α : Type*} {B : Set α} {b b' c c' : List α} (hb : ∀ y ∈ b, y ∈ B)
    (hb' : ∀ y ∈ b', y ∈ B) (hc : ∀ y ∈ c, y ∉ B) (hc' : ∀ y ∈ c', y ∉ B) (h : b ++ c = b' ++ c') :
    b = b' ∧ c = c' := by
  classical
  have h3 := congrArg (List.filter fun y => decide (y ∈ B)) h
  have h4 := congrArg (List.filter fun y => !decide (y ∈ B)) h
  simp only [List.filter_append] at h3 h4
  have e1 : b.filter (fun y => decide (y ∈ B)) = b := List.filter_eq_self.mpr fun y hy => by simpa using hb y hy
  have e2 : b'.filter (fun y => decide (y ∈ B)) = b' := List.filter_eq_self.mpr fun y hy => by simpa using hb' y hy
  have e3 : c.filter (fun y => decide (y ∈ B)) = [] := List.filter_eq_nil_iff.mpr fun y hy => by simpa using hc y hy
  have e4 : c'.filter (fun y => decide (y ∈ B)) = [] := List.filter_eq_nil_iff.mpr fun y hy => by simpa using hc' y hy
  have e5 : b.filter (fun y => !decide (y ∈ B)) = [] := List.filter_eq_nil_iff.mpr fun y hy => by simpa using hb y hy
  have e6 : b'.filter (fun y => !decide (y ∈ B)) = [] := List.filter_eq_nil_iff.mpr fun y hy => by simpa using hb' y hy
  have e7 : c.filter (fun y => !decide (y ∈ B)) = c := List.filter_eq_self.mpr fun y hy => by simpa using hc y hy
  have e8 : c'.filter (fun y => !decide (y ∈ B)) = c' := List.filter_eq_self.mpr fun y hy => by simpa using hc' y hy
  rw [e1, e2, e3, e4, List.append_nil, List.append_nil] at h3
  rw [e5, e6, e7, e8, List.nil_append, List.nil_append] at h4
  exact ⟨h3, h4⟩

/-- **The vectors `b · v_ω` are linearly independent.** Let `v_ω` be vectors such that `v_ω - s m_j` has a smaller rank
than the word, for words `ω = (s, j)` in creation letters outside `𝔟` whose letters are ordered by `g₀`. For every
strict linear order of the letters, the vectors `b · v_ω`, `b` a word in the letters of `𝔟` in PBW order, are linearly
independent: their symbols are different ordered words in the algebra of symbols. -/
theorem linearIndependent_negWordOp [Finite J] {γ : Type*} [LinearOrder γ] {g₀ : Letter (Neg I q ⊕ J) → γ}
    (hg₀ : Function.Injective g₀) {Ω : Set (List (Neg I q × ℤ) × J)}
    (hΩ : ∀ ω ∈ Ω, (∀ y ∈ ω.1, y.2 < 0 ∧ y ∉ borelLetters q) ∧ ω.1.IsChain (OutsideRel (negOPE p q Ψ) g₀))
    {v : Ω → NegExt q Ψ ρ} (hv : ∀ ω : Ω, v ω - Voa.word ((negOPE p q Ψ).extend (negRep q Ψ ρ))
      (weylList ω.1.1 ω.1.2) ∈ rankLT ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (negFlowRank q ρ)
        (wordRank (fun x => flowRank I q (.inl x)) ω.1.1 + flowLetterRank q ρ ω.1.2))
    (lt : Neg I q × ℤ → Neg I q × ℤ → Prop) [IsStrictTotalOrder (Neg I q × ℤ) lt] :
    LinearIndependent K (fun bω : {l : List (Neg I q × ℤ) // (∀ y ∈ l, y ∈ borelLetters q) ∧
      IsPBWWord (negOPE p q Ψ) lt l} × Ω => negWordOp q Ψ ρ bω.1.1 (v bω.2)) := by
  classical
  have h' := (negOPE_isLie p q Ψ).extend (negRep q Ψ ρ)
  obtain ⟨σ, hσ⟩ := exists_isSymbol h' (isRank_negFlowRank q Ψ ρ)
  -- the symbol of `b · v_ω` is the word `b s m_j`
  have key : ∀ (ω : Ω) (b : List (Neg I q × ℤ)), (∀ y ∈ b, y.2 < 0) →
      negWordOp q Ψ ρ b (v ω) ∈ rankLT ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (negFlowRank q ρ)
        (wordRank (fun x => flowRank I q (.inl x)) (b ++ ω.1.1) + flowLetterRank q ρ ω.1.2 + 1) ∧
      σ (wordRank (fun x => flowRank I q (.inl x)) (b ++ ω.1.1) + flowLetterRank q ρ ω.1.2)
        (negWordOp q Ψ ρ b (v ω)) = Voa.word (commOPE K _) (weylList (b ++ ω.1.1) ω.1.2) := by
    intro ω b hb
    induction b with
    | nil =>
      have hneg := weylList_neg (fun y hy => ((hΩ _ ω.2).1 y hy).1) ω.1.2
      have hw := word_mem_rankLT (D := (negOPE p q Ψ).extend (negRep q Ψ ρ)) (ρ := negFlowRank q ρ) hneg
        (k := wordRank (fun x => flowRank I q (.inl x)) ω.1.1 + flowLetterRank q ρ ω.1.2 + 1)
        (by rw [wordRank_weylList]; omega)
      have h1 : negWordOp q Ψ ρ [] (v ω) = v ω := by simp [negWordOp]
      rw [h1, List.nil_append]
      refine ⟨by simpa using add_mem hw (rankLT_mono (Nat.le_succ _) (hv ω)), ?_⟩
      have h2 := hσ.low _ _ (hv ω)
      rw [map_sub, sub_eq_zero] at h2
      rw [h2, ← wordRank_weylList, hσ.word _ hneg]
    | cons x b ih =>
      obtain ⟨hx, hb'⟩ := List.forall_mem_cons.mp hb
      obtain ⟨h1, h2⟩ := ih hb'
      rw [negWordOp, List.map_cons, List.prod_cons, mul_apply_eq_comp, ← negWordOp]
      have e : wordRank (fun x => flowRank I q (.inl x)) (x :: b ++ ω.1.1) + flowLetterRank q ρ ω.1.2 =
          negFlowRank q ρ (.inl x.1) + (wordRank (fun x => flowRank I q (.inl x)) (b ++ ω.1.1) +
            flowLetterRank q ρ ω.1.2) := by
        simp only [List.cons_append, wordRank_cons]
        rw [add_assoc]
        rfl
      rw [e]
      refine ⟨?_, ?_⟩
      · have h3 := creation_mem_rankLT (D := (negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl x.1) hx h1
        rwa [← add_assoc] at h3
      · rw [hσ.op (.inl x.1) hx h1, h2]
        rfl
  let F : {l : List (Neg I q × ℤ) // (∀ y ∈ l, y ∈ borelLetters q) ∧ IsPBWWord (negOPE p q Ψ) lt l} × Ω →
      NegExt q Ψ ρ := fun bω => negWordOp q Ψ ρ bω.1.1 (v bω.2)
  let r : {l : List (Neg I q × ℤ) // (∀ y ∈ l, y ∈ borelLetters q) ∧ IsPBWWord (negOPE p q Ψ) lt l} × Ω → ℕ :=
    fun bω => wordRank (fun x => flowRank I q (.inl x)) (bω.1.1 ++ bω.2.1.1) + flowLetterRank q ρ bω.2.1.2
  have hbneg : ∀ bω : {l : List (Neg I q × ℤ) // (∀ y ∈ l, y ∈ borelLetters q) ∧ IsPBWWord (negOPE p q Ψ) lt l} × Ω,
      ∀ y ∈ bω.1.1, y.2 < 0 := fun bω y hy => (bω.1.2.1 y hy).1
  refine linearIndependent_of_symbols (Fil := rankLT ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (negFlowRank q ρ))
    rankLT_mono (fun k v hv => hσ.low k v hv) (F := F) (r := r) (fun i => (key i.2 i.1.1 (hbneg i)).1) fun k => ?_
  -- the symbols of rank `k` are different ordered words
  let := pbwOrder g₀ hg₀ (borelLetters q) lt
  have : CreationFirst (Neg I q ⊕ J) := creationFirst_pbwOrder g₀ hg₀ _ lt
  have hS : IsSplitOrder (borelLetters q) lt g₀ := isSplitOrder_pbwOrder g₀ hg₀ _ lt fun y hy => hy.1
  have hc := commOPE_isLie (R := K) ((negOPE p q Ψ).extend (negRep q Ψ ρ)).par
  have hneg : ∀ i : {i // r i = k}, ∀ y ∈ i.1.1.1 ++ i.1.2.1.1, y.2 < 0 := fun i y hy => by
    rcases List.mem_append.mp hy with hy | hy
    · exact hbneg i.1 y hy
    · exact ((hΩ _ i.1.2.2).1 y hy).1
  let φ : {i // r i = k} → NormalWord hc := fun i => ⟨weylLetters (i.1.1.1 ++ i.1.2.1.1) i.1.2.1.2, fun z hz => by
    rcases List.mem_append.mp hz with hz | hz
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
      exact hneg i y hy
    · rw [List.mem_singleton.mp hz]
      exact neg_one_lt_zero,
    (isNormal_iff_isNormal hc h' rfl _).mpr ((isNormal_weylLetters_iff (negOPE_isLie p q Ψ) hS (hneg i) _).mpr
      ⟨i.1.1.1, i.1.2.1.1, rfl, i.1.1.2.1, i.1.1.2.2, fun y hy => ((hΩ _ i.1.2.2).1 y hy).2, (hΩ _ i.1.2.2).2⟩)⟩
  have hφ : Function.Injective φ := by
    rintro ⟨⟨⟨b, hb⟩, ⟨⟨s, j⟩, hs⟩⟩, hk⟩ ⟨⟨⟨b', hb'⟩, ⟨⟨s', j'⟩, hs'⟩⟩, hk'⟩ h
    have h1 := weylLetters_injective (show (fun x : List (Neg I q × ℤ) × J => weylLetters x.1 x.2) (b ++ s, j) =
      (fun x : List (Neg I q × ℤ) × J => weylLetters x.1 x.2) (b' ++ s', j') from congrArg Subtype.val h)
    simp only [Prod.mk.injEq] at h1
    obtain ⟨e1, e2⟩ := append_eq_append_of_mem hb.1 hb'.1 (fun y hy => ((hΩ _ hs).1 y hy).2)
      (fun y hy => ((hΩ _ hs').1 y hy).2) h1.1
    have e3 : j = j' := h1.2
    subst e1 e2 e3
    rfl
  have heq : (fun i : {i // r i = k} => σ k (F i.1)) = (fun l : NormalWord hc => lword _ l.1) ∘ φ :=
    funext fun i => by
      have hk : wordRank (fun x => flowRank I q (.inl x)) (i.1.1.1 ++ i.1.2.1.1) + flowLetterRank q ρ i.1.2.1.2 = k :=
        i.2
      have h4 := (key i.1.2 i.1.1.1 (hbneg i.1)).2
      rw [hk] at h4
      exact h4.trans (word_weylList_eq q _ _)
  rw [heq]
  exact (linearIndependent_normalWord hc).comp φ hφ

/-! ### The leading parts of the vectors `b · v_ω` -/

section Leading

omit [Fintype I] [DecidableEq I] in
/-- A word with a creation operator without a free letter has the polynomial zero. -/
theorem flowWord_eq_zero {g : Fin n → ℕ} : ∀ {l : List (Neg I q × ℤ)}, (∃ y ∈ l, flowFree g y.1.1 y.2 = none) →
    flowWord K p g l = 0
  | [], ⟨_, hy, _⟩ => absurd hy List.not_mem_nil
  | x :: l, ⟨y, hy, hn⟩ => by
    change flowOp K p g x.1.1 x.2 (flowWord K p g l) = 0
    rcases List.mem_cons.mp hy with rfl | hy
    · rw [flowOp_apply, hn]
      rfl
    · rw [flowWord_eq_zero ⟨y, hy, hn⟩, map_zero]

omit [Fintype I] [DecidableEq I] in
/-- The square of the operator of an odd free letter is zero. -/
theorem flowOp_flowOp_self {g : Fin n → ℕ} (x : Row n I × Row n I) (m : ℤ)
    (hx : rowParity p x.1 + rowParity p x.2 = Parity.odd) (f : LineFree K n p) :
    flowOp K p g x m (flowOp K p g x m f) = 0 := by
  have : CharZero K := algebraRat.charZero K
  have h := flowOp_flowOp (g := g) x x m m f
  rw [hx, Parity.koszulSign_odd_odd, neg_one_smul, eq_neg_iff_add_eq_zero, ← two_smul K] at h
  exact (smul_eq_zero.mp h).resolve_left two_ne_zero

omit [Fintype I] [DecidableEq I] in
/-- **Reordering a word changes its polynomial only by a sign.** -/
theorem flowWord_perm {g : Fin n → ℕ} {l l' : List (Neg I q × ℤ)} (h : l.Perm l') :
    ∃ ε : K, ε * ε = 1 ∧ flowWord K p g l = ε • flowWord K p g l' := by
  induction h with
  | nil => exact ⟨1, one_mul 1, (one_smul _ _).symm⟩
  | cons x _ ih =>
    obtain ⟨ε, hε, e⟩ := ih
    refine ⟨ε, hε, ?_⟩
    change flowOp K p g x.1.1 x.2 (flowWord K p g _) = ε • flowOp K p g x.1.1 x.2 (flowWord K p g _)
    rw [e, map_smul]
  | swap x y l =>
    refine ⟨Parity.koszulSign K (rowParity p y.1.1.1 + rowParity p y.1.1.2) (rowParity p x.1.1.1 + rowParity p x.1.1.2),
      Parity.koszulSign_mul_self K _ _, ?_⟩
    exact flowOp_flowOp (g := g) y.1.1 x.1.1 y.2 x.2 _
  | trans _ _ ih1 ih2 =>
    obtain ⟨ε₁, h₁, e₁⟩ := ih1
    obtain ⟨ε₂, h₂, e₂⟩ := ih2
    exact ⟨ε₁ * ε₂, by linear_combination ε₂ * ε₂ * h₁ + h₂, by rw [e₁, e₂, smul_smul]⟩

variable [Finite J]

/-- **The leading part of `b · v`** for a word `b` in creation operators of the hatted currents outside `𝔤𝔩(M|L)` and a
vector `v` whose leading part is `± m_j ⊗ s` up to lower rank: it is `± m_j ⊗ b s` up to lower rank. -/
theorem flowLeading_negWordOp {g : Fin n → ℕ} (j : J) (s : List (Neg I q × ℤ)) {v : NegExt q Ψ ρ} {k : ℕ}
    (hv : v ∈ rankLT ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (negFlowRank q ρ) (k + 1)) {ε : K} (hε : ε * ε = 1)
    (hθ : flowLeading q g Ψ ρ v - ε • (Finsupp.single j 1 ⊗ₜ flowWord K p g s) ∈ flowRankLT q g ρ k) :
    ∀ b : List (Neg I q × ℤ), (∀ y ∈ b, y.2 < 0 ∧ negKind q y.1 ≠ 0) → ∃ ε' : K, ε' * ε' = 1 ∧
      negWordOp q Ψ ρ b v ∈ rankLT ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (negFlowRank q ρ)
        (wordRank (fun x => flowRank I q (.inl x)) b + k + 1) ∧
      flowLeading q g Ψ ρ (negWordOp q Ψ ρ b v) - ε' • (Finsupp.single j 1 ⊗ₜ flowWord K p g (b ++ s)) ∈
        flowRankLT q g ρ (wordRank (fun x => flowRank I q (.inl x)) b + k)
  | [], _ => ⟨ε, hε, by simpa [negWordOp] using hv, by simpa [negWordOp] using hθ⟩
  | x :: b, hb => by
    obtain ⟨⟨hm, hx⟩, hb'⟩ := List.forall_mem_cons.mp hb
    obtain ⟨ε', hε', h1, h2⟩ := flowLeading_negWordOp j s hv hε hθ b hb'
    have e : wordRank (fun x => flowRank I q (.inl x)) (x :: b) + k =
        flowRank I q (.inl x.1) + (wordRank (fun x => flowRank I q (.inl x)) b + k) := by
      rw [wordRank_cons, add_assoc]
    rw [e]
    have hw : negWordOp q Ψ ρ (x :: b) v = Voa.op _ (.inl x.1) x.2 (negWordOp q Ψ ρ b v) := by
      rw [negWordOp, List.map_cons, List.prod_cons, mul_apply_eq_comp, ← negWordOp]
    set δ := Parity.koszulSign K (rowParity p x.1.1.1 + rowParity p x.1.1.2) (ρ.par j)
    refine ⟨ε' * δ, by linear_combination (δ * δ) * hε' + Parity.koszulSign_mul_self K _ _, ?_, ?_⟩
    · rw [hw]
      have h3 := creation_mem_rankLT (D := (negOPE p q Ψ).extend (negRep q Ψ ρ)) (ρ := negFlowRank q ρ)
        (.inl x.1) hm h1
      rwa [← add_assoc] at h3
    · have h3 := flowLeading_op q Ψ ρ (g := g) x.1 hx hm h1
      have h4 := flowTensorOp_mem_flowRankLT (q := q) (ρ := ρ) x.1 hm h2
      rw [map_sub, map_smul, flowTensorOp_single] at h4
      have h10 := add_mem h3 h4
      rw [sub_add_sub_cancel, smul_smul] at h10
      rw [hw]
      exact h10

end Leading

/-! ### The words in the free letters outside `𝔟` -/

omit [Fintype I] [DecidableEq I] [Algebra ℚ K] in
variable (K J p) in
/-- **The words in the free letters outside `𝔟`**, for the flow `g'`: lists of creation operators of the hatted currents
outside `𝔟` that have a free letter, in the order given by an injective map `g₀`, without repeated odd letters, together
with a letter `m_j`. -/
def freeWords (g' : Fin n → ℕ) {γ : Type*} [LinearOrder γ] (g₀ : Letter (Neg I q ⊕ J) → γ) :
    Set (List (Neg I q × ℤ) × J) :=
  {ω | (∀ y ∈ ω.1, y.2 < 0 ∧ y ∉ borelLetters q ∧ flowFree g' y.1.1 y.2 ≠ none) ∧
    ω.1.IsChain (OutsideRel (negOPE p q Ψ) g₀)}

omit [Fintype I] [DecidableEq I] [Algebra ℚ K] in
/-- If a subspace contains `a` and `a - ε t` with `ε² = 1`, then it contains `t`. -/
private theorem mem_of_sub_smul_mem {M : Type*} [AddCommGroup M] [Module K M] {S : Submodule K M} {a t : M} {ε : K}
    (hε : ε * ε = 1) (ha : a ∈ S) (h : a - ε • t ∈ S) : t ∈ S := by
  have h1 := S.smul_mem ε (S.sub_mem ha h)
  rwa [sub_sub_cancel, smul_smul, hε, one_smul] at h1

omit [Fintype I] [DecidableEq I] [Algebra ℚ K] in
/-- In a list in which every element with the property `P` occurs at most once, two equal elements at different places
do not have the property `P`. -/
private theorem pairwise_ne_of_count {α : Type*} [BEq α] [LawfulBEq α] {P : α → Prop} :
    ∀ {l : List α}, (∀ y ∈ l, P y → l.count y < 2) → l.Pairwise fun y y' => y = y' → ¬P y
  | [], _ => List.Pairwise.nil
  | a :: l, h => List.pairwise_cons.mpr ⟨fun y hy e hPa => by
      subst e
      have h1 := h a List.mem_cons_self hPa
      rw [List.count_cons_self] at h1
      have := List.count_pos_iff.mpr hy
      omega,
    pairwise_ne_of_count fun y hy hP =>
      lt_of_le_of_lt List.count_le_count_cons (h y (List.mem_cons_of_mem a hy) hP)⟩

/-- **The leading parts of the vectors `b · v_ω` span.** Let `v_ω` be vectors such that `v_ω - s m_j` has a smaller
rank than the word, for the words `ω = (s, j)` in free letters outside `𝔟`. Every element of `ρ ⊗ F` of rank smaller
than `k` is the leading part of a combination of the vectors `b · v_ω`, `b` a word in the letters of `𝔟`. -/
theorem flowRankLT_le_map_span [Finite J] {g' : Fin n → ℕ} (hg' : IsFlow p q g') {γ : Type*} [LinearOrder γ]
    {g₀ : Letter (Neg I q ⊕ J) → γ} {v : freeWords K J p q Ψ g' g₀ → NegExt q Ψ ρ}
    (hv : ∀ ω : freeWords K J p q Ψ g' g₀, v ω - Voa.word ((negOPE p q Ψ).extend (negRep q Ψ ρ))
      (weylList ω.1.1 ω.1.2) ∈ rankLT ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (negFlowRank q ρ)
        (wordRank (fun x => flowRank I q (.inl x)) ω.1.1 + flowLetterRank q ρ ω.1.2)) (k : ℕ) :
    flowRankLT q g' ρ k ≤ (Submodule.span K (Set.range fun lω : {l : List (Neg I q × ℤ) //
      ∀ y ∈ l, y ∈ borelLetters q} × freeWords K J p q Ψ g' g₀ => negWordOp q Ψ ρ lω.1.1 (v lω.2))).map
        (flowLeading q g' Ψ ρ) := by
  classical
  set S := Submodule.span K (Set.range fun lω : {l : List (Neg I q × ℤ) // ∀ y ∈ l, y ∈ borelLetters q} ×
    freeWords K J p q Ψ g' g₀ => negWordOp q Ψ ρ lω.1.1 (v lω.2)) with hS
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨j, l, hl, hk, rfl⟩
  by_cases hfree : ∀ y ∈ l, flowFree g' y.1.1 y.2 ≠ none
  swap
  · push Not at hfree
    rw [SetLike.mem_coe, flowWord_eq_zero q hfree, TensorProduct.tmul_zero]
    exact zero_mem _
  -- the letters of `𝔟` and the other letters
  set lr := l.filter fun y => decide (y ∈ borelLetters q) with hlr
  set lc := l.filter fun y => !decide (y ∈ borelLetters q) with hlc
  have hperm1 : (lr ++ lc).Perm l := List.filter_append_perm _ l
  by_cases hdup : ∃ y ∈ lc, (negOPE p q Ψ).par y.1 = Parity.odd ∧ 2 ≤ lc.count y
  · -- a repeated odd letter gives zero
    obtain ⟨y, hy, hodd, hc⟩ := hdup
    have hy2 : y ∈ lc.erase y := List.count_pos_iff.mp (by rw [List.count_erase_self]; omega)
    have hperm2 : l.Perm (y :: y :: (lr ++ (lc.erase y).erase y)) := by
      refine hperm1.symm.trans ((List.Perm.append_left lr ((List.perm_cons_erase hy).trans
        (List.Perm.cons y (List.perm_cons_erase hy2)))).trans ?_)
      exact List.perm_middle.trans (List.Perm.cons y List.perm_middle)
    obtain ⟨ε, -, e⟩ := flowWord_perm q (K := K) (p := p) (g := g') hperm2
    rw [SetLike.mem_coe, e]
    have h0 : flowWord K p g' (y :: y :: (lr ++ (lc.erase y).erase y)) = 0 :=
      flowOp_flowOp_self (K := K) (g := g') y.1.1 y.2 hodd _
    rw [h0, smul_zero, TensorProduct.tmul_zero]
    exact zero_mem _
  push Not at hdup
  -- the sorted word in the letters outside `𝔟`
  let r₀ : Neg I q × ℤ → Neg I q × ℤ → Prop := fun y y' =>
    g₀ (LinearOPE.letter (.inl y.1) y.2) ≤ g₀ (LinearOPE.letter (.inl y'.1) y'.2)
  have : Std.Total r₀ := ⟨fun _ _ => le_total _ _⟩
  have : IsTrans (Neg I q × ℤ) r₀ := ⟨fun _ _ _ => le_trans⟩
  set sc := lc.insertionSort r₀ with hsc
  have hperm3 : sc.Perm lc := List.perm_insertionSort _ _
  have hsorted : sc.Pairwise r₀ := List.pairwise_insertionSort _ _
  have hω : (sc, j) ∈ freeWords K J p q Ψ g' g₀ := by
    refine ⟨fun y hy => ?_, ?_⟩
    · have hy' := hperm3.mem_iff.mp hy
      have hyl := List.mem_of_mem_filter hy'
      exact ⟨hl y hyl, by simpa [hlc] using (List.mem_filter.mp hy').2, hfree y hyl⟩
    · -- ordered, and without repeated odd letters
      have hnd : sc.Pairwise fun y y' => y = y' → ¬(negOPE p q Ψ).par y.1 = Parity.odd :=
        pairwise_ne_of_count fun y hy hP => by
          rw [hperm3.count_eq]
          exact hdup y (hperm3.mem_iff.mp hy) hP
      refine List.Pairwise.isChain ((hsorted.and hnd).imp fun {y y'} h => ?_)
      exact fun h' => h'.elim (fun h2 => not_lt.mpr h.1 h2) fun h2 => h.2 h2.1 h2.2
  set ω : freeWords K J p q Ψ g' g₀ := ⟨(sc, j), hω⟩
  have hR : wordRank (fun x => flowRank I q (.inl x)) (lr ++ sc) = wordRank (fun x => flowRank I q (.inl x)) l := by
    unfold wordRank
    exact (((List.Perm.append_left lr hperm3).trans hperm1).map _).sum_eq
  -- the leading part of `v_ω`
  obtain ⟨-, ε₀, hε₀, hθ₀⟩ := word_free_lift q Ψ ρ hg' j sc fun y hy => ⟨(hω.1 y hy).1, (hω.1 y hy).2.2⟩
  have hvω : v ω - Voa.word ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (weylList sc j) ∈
      rankLT ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (negFlowRank q ρ)
        (wordRank (fun x => flowRank I q (.inl x)) sc + flowLetterRank q ρ j) := hv ω
  have hθv : flowLeading q g' Ψ ρ (v ω) - ε₀ • (Finsupp.single j 1 ⊗ₜ flowWord K p g' sc) ∈
      flowRankLT q g' ρ (wordRank (fun x => flowRank I q (.inl x)) sc + flowLetterRank q ρ j) := by
    have h1 := add_mem hθ₀ (flowLeading_mem_flowRankLT q Ψ ρ (g := g') hvω)
    rw [map_sub] at h1
    convert h1 using 1
    abel
  have hvR : v ω ∈ rankLT ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (negFlowRank q ρ)
      (wordRank (fun x => flowRank I q (.inl x)) sc + flowLetterRank q ρ j + 1) := by
    have hrank : wordRank (negFlowRank q ρ) (weylList sc j) <
        wordRank (fun x => flowRank I q (.inl x)) sc + flowLetterRank q ρ j + 1 := by
      rw [wordRank_weylList]
      exact Nat.lt_succ_self _
    have hw := word_mem_rankLT (D := (negOPE p q Ψ).extend (negRep q Ψ ρ)) (ρ := negFlowRank q ρ)
      (weylList_neg (fun y hy => (hω.1 y hy).1) j) hrank
    simpa using add_mem hw (rankLT_mono (Nat.le_succ _) hvω)
  have hlrk : ∀ y ∈ lr, y.2 < 0 ∧ negKind q y.1 ≠ 0 := fun y hy => by
    have hyl := List.mem_of_mem_filter hy
    exact ⟨hl y hyl, ((flowFree_ne_none_iff J (hl y hyl)).mp (hfree y hyl)).1⟩
  obtain ⟨ε₁, hε₁, -, hθ₁⟩ := flowLeading_negWordOp q Ψ ρ j sc hvR hε₀ hθv lr hlrk
  -- the remainder has a smaller rank
  have hrk : wordRank (fun x => flowRank I q (.inl x)) lr +
      (wordRank (fun x => flowRank I q (.inl x)) sc + flowLetterRank q ρ j) < k := by
    have hR' : wordRank (fun x => flowRank I q (.inl x)) lr + wordRank (fun x => flowRank I q (.inl x)) sc =
        wordRank (fun x => flowRank I q (.inl x)) l := by
      rw [← hR]
      simp [wordRank]
    omega
  have h2 : flowLeading q g' Ψ ρ (negWordOp q Ψ ρ lr (v ω)) - ε₁ • (Finsupp.single j 1 ⊗ₜ flowWord K p g' (lr ++ sc)) ∈
      S.map (flowLeading q g' Ψ ρ) := ih _ hrk hθ₁
  have hlrB : ∀ y ∈ lr, y ∈ borelLetters q := fun y hy => of_decide_eq_true (List.mem_filter.mp hy).2
  have h3 : flowLeading q g' Ψ ρ (negWordOp q Ψ ρ lr (v ω)) ∈ S.map (flowLeading q g' Ψ ρ) :=
    Submodule.mem_map_of_mem (Submodule.subset_span ⟨(⟨lr, hlrB⟩, ω), rfl⟩)
  have h4 := mem_of_sub_smul_mem (M := (J →₀ K) ⊗[K] LineFree K n p) hε₁ h3 h2
  -- the reordering of the word
  obtain ⟨ε₂, -, e₂⟩ := flowWord_perm q (K := K) (p := p) (g := g')
    (hperm1.symm.trans (List.Perm.append_left lr hperm3.symm))
  rw [SetLike.mem_coe, e₂, TensorProduct.tmul_smul]
  exact Submodule.smul_mem _ _ h4

/-! ### The grading by the energy and the charge -/

omit [Algebra ℚ K] in
/-- **The creation operators of the hatted currents raise the energy plus `g q` times the charge by at least
one**, for a flow with `IsFlowShape` in the first column. -/
theorem one_le_letterDeg (hq : (q : ℕ) = 0) {g : Fin n → ℕ} (hg : IsFlowShape q g) (x : Neg I q) {m : ℤ}
    (hm : m < 0) : 1 ≤ flowLineDeg q g ρ (.inl x) m + (g q : ℤ) * letterCharge K q ρ (.inl x) := by
  obtain ⟨⟨r, s⟩, hx⟩ := x
  simp only [flowLineDeg, letterCharge, genRowWt, Sum.elim_inl, Cohomology.GlSuper.diagWt, rowGap]
  rcases r with i | a <;> rcases s with j | b
  · have hji : j ≤ i := by
      change ((j : ℕ) : ℤ) - (i : ℕ) ≤ 0 at hx
      exact Fin.le_def.mpr (by omega)
    have := hg.mono hji
    simp
    omega
  · have := hg.le i
    simp
    omega
  · have hj : j = q := Fin.ext (by change ((j : ℕ) : ℤ) - (q : ℕ) ≤ 0 at hx; omega)
    subst hj
    simp [hq]
    omega
  · simp
    omega

/-- The energy plus `g q` times the charge on the affine algebra of `𝔭` with letters. -/
def gradingOp (g : Fin n → ℕ) : Module.End K (NegExt q Ψ ρ) := flowLineEnergy q g Ψ ρ + (g q : K) • chargeExt q Ψ ρ

/-- The value of the grading on a generator in a mode. -/
def gradingDeg (g : Fin n → ℕ) (x : Neg I q ⊕ J) (m : ℤ) : ℤ :=
  flowLineDeg q g ρ x m + (g q : ℤ) * letterCharge K q ρ x

/-- The grading and the creation operators. -/
theorem gradingOp_op (g : Fin n → ℕ) (x : Neg I q ⊕ J) (m : ℤ) (v : NegExt q Ψ ρ) :
    gradingOp q Ψ ρ g (Voa.op _ x m v) = Voa.op _ x m (gradingOp q Ψ ρ g v) +
      (gradingDeg q ρ g x m : K) • Voa.op _ x m v := by
  simp only [gradingOp, gradingDeg, LinearMap.add_apply, LinearMap.smul_apply, flowLineEnergy_op, chargeExt_op,
    map_add, map_smul, smul_add, smul_smul, Int.cast_add, Int.cast_mul, Int.cast_natCast, add_smul]
  abel

/-- The words are eigenvectors of the grading. -/
theorem gradingOp_word (g : Fin n → ℕ) (l : List ((Neg I q ⊕ J) × ℤ)) :
    gradingOp q Ψ ρ g (Voa.word _ l) = (((l.map fun y => gradingDeg q ρ g y.1 y.2).sum : ℤ) : K) • Voa.word _ l := by
  induction l with
  | nil =>
    rw [Voa.word_nil, List.map_nil, List.sum_nil, Int.cast_zero, zero_smul, gradingOp, LinearMap.add_apply,
      LinearMap.smul_apply, ← Voa.word_nil, flowLineEnergy_word, chargeExt_word]
    simp
  | cons y l ih =>
    rw [Voa.word_cons, gradingOp_op, ih, map_smul, ← add_smul, List.map_cons, List.sum_cons, Int.cast_add, add_comm]

/-- A word of operators applied to an eigenvector of the grading is an eigenvector. -/
theorem gradingOp_negWordOp (g : Fin n → ℕ) {v : NegExt q Ψ ρ} {μ : ℤ} (hv : gradingOp q Ψ ρ g v = (μ : K) • v) :
    ∀ l : List (Neg I q × ℤ), gradingOp q Ψ ρ g (negWordOp q Ψ ρ l v) =
      ((μ + (l.map fun y => gradingDeg q ρ g (.inl y.1) y.2).sum : ℤ) : K) • negWordOp q Ψ ρ l v
  | [] => by simpa [negWordOp] using hv
  | x :: l => by
    rw [negWordOp, List.map_cons, List.prod_cons, mul_apply_eq_comp, ← negWordOp, gradingOp_op,
      gradingOp_negWordOp g hv l, map_smul, ← add_smul, List.map_cons, List.sum_cons]
    push_cast
    ring_nf

/-- **The vectors `b · v_ω` span the closed vectors.** Let `g = g' + c` with `IsFlow g'`, let `v_ω` be closed
vectors that are eigenvectors of the energy and of the charge, with `v_ω - s m_j` of smaller rank, for the words
`ω = (s, j)` in free letters outside `𝔟`. For irrational `Ψ` the vectors `b · v_ω`, `b` a word in the letters of `𝔟`,
span the closed vectors. -/
theorem closedFlow_le_span [Finite J] (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) (hq : (q : ℕ) = 0) {g' : Fin n → ℕ}
    (hg' : IsFlow p q g') (c : ℕ) {γ : Type*} [LinearOrder γ] {g₀ : Letter (Neg I q ⊕ J) → γ}
    {v : freeWords K J p q Ψ g' g₀ → NegExt q Ψ ρ} (hv1 : ∀ ω, v ω ∈ closedFlow q (fun i => g' i + c) Ψ ρ)
    (hv2 : ∀ ω : freeWords K J p q Ψ g' g₀, v ω - Voa.word ((negOPE p q Ψ).extend (negRep q Ψ ρ))
      (weylList ω.1.1 ω.1.2) ∈ rankLT ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (negFlowRank q ρ)
        (wordRank (fun x => flowRank I q (.inl x)) ω.1.1 + flowLetterRank q ρ ω.1.2))
    (hv3 : ∀ ω, ∃ μ : ℤ, gradingOp q Ψ ρ (fun i => g' i + c) (v ω) = (μ : K) • v ω) :
    closedFlow q (fun i => g' i + c) Ψ ρ ≤ Submodule.span K (Set.range fun lω : {l : List (Neg I q × ℤ) //
      ∀ y ∈ l, y ∈ borelLetters q} × freeWords K J p q Ψ g' g₀ => negWordOp q Ψ ρ lω.1.1 (v lω.2)) := by
  classical
  have : CharZero K := algebraRat.charZero K
  set g : Fin n → ℕ := fun i => g' i + c with hgdef
  have hg : IsFlowShape q g := by
    refine ⟨fun i j h => Nat.add_le_add_right (hg'.mono h) c, fun i h => ?_⟩
    change g' i + c = g' q + c
    rw [hg'.const i h]
  set A := closedFlow q g Ψ ρ
  set S := Submodule.span K (Set.range fun lω : {l : List (Neg I q × ℤ) // ∀ y ∈ l, y ∈ borelLetters q} ×
    freeWords K J p q Ψ g' g₀ => negWordOp q Ψ ρ lω.1.1 (v lω.2)) with hSdef
  have hSA : S ≤ A := Submodule.span_le.mpr fun _ ⟨lω, h⟩ => h ▸ negWordOp_mem_closedFlow q Ψ ρ hq lω.1.2 (hv1 lω.2)
  -- every closed vector is the sum of an element of `S` and of an element of the image of the creation modes
  have hcl : closedFlow q g' Ψ ρ = A := (closedFlow_add q g' Ψ ρ c).symm
  have hsup : A ≤ S ⊔ creationSpan (hookExtCurrents q Ψ ρ) A := by
    intro x hx
    obtain ⟨k, hk⟩ := exists_mem_rankLT (D := (negOPE p q Ψ).extend (negRep q Ψ ρ)) (ρ := negFlowRank q ρ) x
    obtain ⟨y, hy, hxy⟩ := flowRankLT_le_map_span q Ψ ρ hg' hv2 k
      (flowLeading_mem_flowRankLT q Ψ ρ (g := g') hk)
    have h1 : x - y ∈ A := sub_mem hx (hSA hy)
    have h2 : x - y ∈ creationImage (hookExtCurrents q Ψ ρ) :=
      mem_creationImage_of_flowLeading q Ψ ρ hg' (hcl ▸ h1) (by rw [map_sub, hxy, sub_self])
    have h3 : x - y ∈ A ⊓ creationImage (hookExtCurrents q Ψ ρ) := ⟨h1, h2⟩
    rw [inf_creationImage (sub_one_irrational hΨ) (Cohomology.GlSuper.isShift_glForm K p (Ψ - 1))
      (nonempty_hookExtGraded q Ψ ρ).some (hookExtCurrents_mem_stab_closedFlow q Ψ ρ)] at h3
    rw [show x = y + (x - y) by abel]
    exact Submodule.add_mem_sup hy h3
  -- the grading
  have hT : ⨆ w : ℤ, Module.End.eigenspace (gradingOp q Ψ ρ g) (w : K) = ⊤ :=
    iSup_eigenspace_words q Ψ ρ (gradingOp_word q Ψ ρ g)
  have hTA : ∀ x ∈ A, gradingOp q Ψ ρ g x ∈ A := fun x hx =>
    add_mem (flowLineEnergy_mem_closedFlow hx) (Submodule.smul_mem _ _ (chargeExt_mem_closedFlow q Ψ ρ hx))
  have hTS : ∀ x ∈ S, gradingOp q Ψ ρ g x ∈ S := by
    intro x hx
    refine (Submodule.span_le (p := S.comap (gradingOp q Ψ ρ g))).mpr ?_ hx
    rintro _ ⟨lω, rfl⟩
    obtain ⟨μ, hμ⟩ := hv3 lω.2
    rw [SetLike.mem_coe, Submodule.mem_comap, gradingOp_negWordOp q Ψ ρ g hμ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨lω, rfl⟩)
  -- the creation modes of the currents of `𝔤𝔩(M|L)`
  let X : (I × I) × {m : ℤ // m < 0} → Module.End K (NegExt q Ψ ρ) := fun i =>
    Voa.op _ (.inl ⟨(.inr i.1.1, .inr i.1.2), (sub_self _).le⟩) i.2.1
  have hX : ∀ i v, gradingOp q Ψ ρ g (X i v) = X i (gradingOp q Ψ ρ g v) + ((-i.2.1 : ℤ) : K) • X i v := by
    intro i v
    rw [gradingOp_op]
    congr 3
    simp [gradingDeg, flowLineDeg, rowGap, letterCharge, genRowWt, Cohomology.GlSuper.diagWt]
  have hXS : ∀ i, ∀ v ∈ S, X i v ∈ S := by
    intro i v hv
    refine (Submodule.span_le (p := S.comap (X i))).mpr ?_ hv
    rintro _ ⟨lω, rfl⟩
    refine Submodule.subset_span ⟨(⟨(⟨(.inr i.1.1, .inr i.1.2), (sub_self _).le⟩, i.2.1) :: lω.1.1,
      List.forall_mem_cons.mpr ⟨⟨i.2.2, i.1.1, Or.inl ⟨i.1.2, rfl⟩⟩, lω.1.2⟩⟩, lω.2), ?_⟩
    simp only [negWordOp, List.map_cons, List.prod_cons, mul_apply_eq_comp]
    rfl
  have hsup' : A ≤ S ⊔ Submodule.span K {v | ∃ i, ∃ u ∈ A, v = X i u} := by
    refine hsup.trans (sup_le_sup_left (creationSpan_le fun a m hm u hu => ?_) S)
    exact Submodule.subset_span (show ∃ i, ∃ u' ∈ A, _ = X i u' from
      ⟨(a, ⟨m, hm⟩), u, hu, hookExtCurrents_prod a m u⟩)
  -- the lower bound of the grading on the Weyl module
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : ℤ, ∀ j, w₀ ≤ gradingDeg q ρ g (.inr j) (-1) := by
    obtain ⟨b, hb⟩ := (Set.finite_range fun j => -gradingDeg q ρ g (.inr j) (-1)).bddAbove
    exact ⟨-b, fun j => by have := hb ⟨j, rfl⟩; dsimp only at this; omega⟩
  refine le_of_le_sup_raise hT hTA hTS X (fun i => -i.2.1) (fun i => by have := i.2.2; omega) hX hXS hsup' w₀
    fun w hw x hx hxw => ?_
  -- a vector of the Weyl module has no component of an eigenvalue smaller than `w₀`
  have h0 : eigenComp hT w x = 0 := by
    refine Submodule.span_induction (p := fun x _ => eigenComp hT w x = 0) ?_ (map_zero _)
      (fun _ _ _ _ h1 h2 => by rw [map_add, h1, h2, add_zero]) (fun a _ _ h => by rw [map_smul, h, smul_zero]) hx.1
    rintro _ ⟨l, j, hl, rfl⟩
    refine eigenComp_of_mem_ne hT (v := (((weylList l j).map fun y => gradingDeg q ρ g y.1 y.2).sum)) ?_
      (Module.End.mem_eigenspace_iff.mpr (gradingOp_word q Ψ ρ g _))
    have h1 : ∀ y ∈ l, 1 ≤ gradingDeg q ρ g (.inl y.1) y.2 := fun y hy => one_le_letterDeg q ρ hq hg y.1 (hl y hy)
    have h2 : 0 ≤ (l.map fun y => gradingDeg q ρ g (.inl y.1) y.2).sum :=
      List.sum_nonneg fun z hz => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz; exact (h1 y hy).trans' zero_le_one
    have h3 := hw₀ j
    simp only [weylList, List.map_append, List.map_map, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, Function.comp_def] at h2 ⊢
    omega
  rwa [eigenComp_of_mem hT hxw] at h0

variable {q} {g : Fin n → ℕ} [Finite J]

/-- **Lifts with rank control, for every flow with `IsFlowShape`.** The flow `g' = g - g q` satisfies `IsFlow`, it has
the same closed vectors, and every element of `ρ ⊗ F'` of rank smaller than `k` is the leading part of a closed vector
(`flowRankLT_le`). -/
theorem IsFlowShape.exists_flowLift (hg : IsFlowShape q g) : ∃ g' : Fin n → ℕ, IsFlow p q g' ∧
    closedFlow q g' Ψ ρ = closedFlow q g Ψ ρ ∧
      ∀ k : ℕ, flowRankLT q g' ρ k ≤ (closedFlow q g Ψ ρ).map (flowLeading q g' Ψ ρ) := by
  obtain ⟨g', c, hg', rfl⟩ := hg.exists_add (p := p)
  refine ⟨g', hg', (closedFlow_add q g' Ψ ρ c).symm, fun k => ?_⟩
  rw [closedFlow_add]
  exact flowRankLT_le q Ψ ρ hg' k

/-- **The closed vectors are free over the enveloping algebra of `𝔟`, with the eigenvalues.** Let `Ψ` be irrational,
`q = 0` and `g` a flow with `IsFlowShape`. There are words `ω = (s, j)` in the creation letters outside `𝔟` and closed
vectors `v_ω`, eigenvectors of the energy and of the charge with the eigenvalues of the word `s m_j₍₋₁₎|0⟩`, such that
`v_ω - s m_j₍₋₁₎|0⟩` has a smaller rank than the word, and such that for every strict linear order of the letters the
vectors `b · v_ω`, `b` a word in the letters of `𝔟` in PBW order, form a basis of the closed vectors. -/
theorem exists_closedFlow_basis_eigen (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) (hq : (q : ℕ) = 0)
    (hg : IsFlowShape q g) :
    ∃ (Ω : Set (List (Neg I q × ℤ) × J)) (v : Ω → NegExt q Ψ ρ),
      (∀ ω ∈ Ω, ∀ y ∈ ω.1, y.2 < 0 ∧ y ∉ borelLetters q) ∧ (∀ ω, v ω ∈ closedFlow q g Ψ ρ) ∧
      (∀ ω : Ω, flowLineEnergy q g Ψ ρ (v ω) =
        (wordDeg (flowLineDeg q g ρ) (weylList ω.1.1 ω.1.2) : K) • v ω) ∧
      (∀ ω : Ω, chargeExt q Ψ ρ (v ω) =
        ((((weylList ω.1.1 ω.1.2).map fun y => letterCharge K q ρ y.1).sum : ℤ) : K) • v ω) ∧
      (∀ ω : Ω, v ω - Voa.word ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (weylList ω.1.1 ω.1.2) ∈
          rankLT ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (negFlowRank q ρ)
            (wordRank (fun x => flowRank I q (.inl x)) ω.1.1 + flowLetterRank q ρ ω.1.2)) ∧
      ∀ (lt : Neg I q × ℤ → Neg I q × ℤ → Prop) [IsStrictTotalOrder (Neg I q × ℤ) lt],
        LinearIndependent K (fun bω : {l : List (Neg I q × ℤ) // (∀ y ∈ l, y ∈ borelLetters q) ∧
            IsPBWWord (negOPE p q Ψ) lt l} × Ω => negWordOp q Ψ ρ bω.1.1 (v bω.2)) ∧
          Submodule.span K (Set.range fun bω : {l : List (Neg I q × ℤ) // (∀ y ∈ l, y ∈ borelLetters q) ∧
            IsPBWWord (negOPE p q Ψ) lt l} × Ω => negWordOp q Ψ ρ bω.1.1 (v bω.2)) = closedFlow q g Ψ ρ := by
  classical
  obtain ⟨g', c, hg', rfl⟩ := hg.exists_add (p := p)
  obtain ⟨γ, _, g₀, hg₀⟩ : ∃ (γ : Type _) (_ : LinearOrder γ) (g₀ : Letter (Neg I q ⊕ J) → γ),
      Function.Injective g₀ :=
    ⟨Letter (Neg I q ⊕ J), WellOrderingRel.isWellOrder.linearOrder, id, Function.injective_id⟩
  -- the closed lifts of the words in free letters
  have hlift := fun ω : freeWords K J p q Ψ g' g₀ =>
    exists_closed_lift Ψ ρ hg' c ω.1.2 ω.1.1 fun y hy => ⟨(ω.2.1 y hy).1, (ω.2.1 y hy).2.2⟩
  choose v hv1 hv2 hv3 hv4 using hlift
  have hΩ : ∀ ω ∈ freeWords K J p q Ψ g' g₀, (∀ y ∈ ω.1, y.2 < 0 ∧ y ∉ borelLetters q) ∧
      ω.1.IsChain (OutsideRel (negOPE p q Ψ) g₀) := fun ω hω =>
    ⟨fun y hy => ⟨(hω.1 y hy).1, (hω.1 y hy).2.1⟩, hω.2⟩
  refine ⟨freeWords K J p q Ψ g' g₀, v, fun ω hω => (hΩ ω hω).1, hv1, hv3, hv4, hv2,
    fun lt _ => ⟨linearIndependent_negWordOp q Ψ ρ hg₀ hΩ hv2 lt, ?_⟩⟩
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨bω, rfl⟩
    exact negWordOp_mem_closedFlow q Ψ ρ hq bω.1.2.1 (hv1 bω.2)
  -- the vectors `b · v_ω` for all words `b` in the letters of `𝔟` span, and they are combinations of PBW words
  refine (closedFlow_le_span q Ψ ρ hΨ hq hg' c hv1 hv2 fun ω =>
    ⟨wordDeg (flowLineDeg q (fun i => g' i + c) ρ) (weylList ω.1.1 ω.1.2) +
      ((g' q + c : ℕ) : ℤ) * ((weylList ω.1.1 ω.1.2).map fun y => letterCharge K q ρ y.1).sum, ?_⟩).trans
        (Submodule.span_le.mpr ?_)
  · rw [gradingOp, LinearMap.add_apply, LinearMap.smul_apply, hv3, hv4, smul_smul, ← add_smul]
    congr 1
    push_cast
    ring
  · rintro _ ⟨lω, rfl⟩
    refine Submodule.span_mono ?_ (negWordOp_mem_span_pbw q Ψ ρ lt (v lω.2) lω.1.2)
    rintro _ ⟨b, rfl⟩
    exact ⟨(b, lω.2), rfl⟩

/-- **The closed vectors are free over the enveloping algebra of `𝔟`.** Let `Ψ` be irrational, `q = 0`
and `g` a flow with `IsFlowShape`. There are words `ω = (s, j)` in the creation letters outside `𝔟` and closed vectors
`v_ω`, eigenvectors of the energy, such that `v_ω - ε_ω s m_j₍₋₁₎|0⟩` has a smaller rank than the word for a sign `ε_ω`
(here `ε_ω = 1`), and such that for every strict linear order of the letters the vectors `b · v_ω`, `b` a word in the
letters of `𝔟` in PBW order, form a basis of the closed vectors. -/
theorem exists_closedFlow_basis (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) (hq : (q : ℕ) = 0) (hg : IsFlowShape q g) :
    ∃ (Ω : Set (List (Neg I q × ℤ) × J)) (v : Ω → NegExt q Ψ ρ),
      (∀ ω ∈ Ω, ∀ y ∈ ω.1, y.2 < 0 ∧ y ∉ borelLetters q) ∧ (∀ ω, v ω ∈ closedFlow q g Ψ ρ) ∧
      (∀ ω, ∃ d : ℤ, flowLineEnergy q g Ψ ρ (v ω) = (d : K) • v ω) ∧
      (∀ ω : Ω, ∃ ε : K, (ε = 1 ∨ ε = -1) ∧
        v ω - ε • Voa.word ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (weylList ω.1.1 ω.1.2) ∈
          rankLT ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (negFlowRank q ρ)
            (wordRank (fun x => flowRank I q (.inl x)) ω.1.1 + flowLetterRank q ρ ω.1.2)) ∧
      ∀ (lt : Neg I q × ℤ → Neg I q × ℤ → Prop) [IsStrictTotalOrder (Neg I q × ℤ) lt],
        LinearIndependent K (fun bω : {l : List (Neg I q × ℤ) // (∀ y ∈ l, y ∈ borelLetters q) ∧
            IsPBWWord (negOPE p q Ψ) lt l} × Ω => negWordOp q Ψ ρ bω.1.1 (v bω.2)) ∧
          Submodule.span K (Set.range fun bω : {l : List (Neg I q × ℤ) // (∀ y ∈ l, y ∈ borelLetters q) ∧
            IsPBWWord (negOPE p q Ψ) lt l} × Ω => negWordOp q Ψ ρ bω.1.1 (v bω.2)) = closedFlow q g Ψ ρ := by
  obtain ⟨Ω, v, h1, h2, h3, -, h5, h6⟩ := exists_closedFlow_basis_eigen Ψ ρ hΨ hq hg
  exact ⟨Ω, v, h1, h2, fun ω => ⟨_, h3 ω⟩, fun ω => ⟨1, Or.inl rfl, by rw [one_smul]; exact h5 ω⟩, h6⟩

end W1Infinity.BRST.Hook
