module

public import W1Infinity.BRST.SpectralFlow.Twist.TwistAbsorptionMonomial
public import W1Infinity.BRST.SpectralFlow.Twist.TwistNeg

/-!
# The free letters and the multiplicities of the leading lists

Let `q = 0`, `g` a monotone flow and `α = g q`. These are the facts on lists of letters that the leading monomials of
the indices `(K, a, ω)` (`TwistAbsorptionIndex`) need.

* `freeLetters`, `flowWord_eq_word`: the free letters of a word, and its polynomial as their monomial;
  `count_freeLetters`: a free letter occurs in the free letters of a word as often as its creation operator.
* `count_leadList_dualLetter`, `count_leadList_y`, `count_leadList_odd`, `count_leadList_free`: **the multiplicities
  of the letters in the leading list** `leadList` of `TwistAbsorptionMonomial`, from which the index can be read off.
* `count_le_one_of_pairwise`, `pairwise_of_isChain`, `count_filterMap_eq`, `pairwise_ne_of_count_le`,
  `pairwise_outsideRel`: lists that are sorted by a strict order have no repeated elements, and the counts of the
  elements of their images.

*Proofs.* The four parts of `leadList` consist of letters of four different kinds: letters `y`, free letters `t_s` and
`x_a₍₋w₋₁₎` with `w > α`, even dual letters and odd dual letters. So the multiplicity of a letter in the leading list
is its multiplicity in the part of its kind. The free letters of the creation operators are pairwise different
(`flowFree_inj`), which gives the multiplicities of the free letters.
-/

@[expose] public section

noncomputable section

universe u

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE
open scoped TensorProduct

variable {K : Type u} [Field K] [Algebra ℚ K] {I J : Type} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  {q : Fin n}

/-! ### Free letters -/

section Free

variable (g : Fin n → ℕ)

/-- **The free letters of a word** of creation operators of the hatted currents. -/
def freeLetters (l : List (Neg I q × ℤ)) : List ((Fin n ⊕ (I ⊕ I)) × ℤ) :=
  l.filterMap fun y => flowFree g y.1.1 y.2

variable {g}

omit [Fintype I] [DecidableEq I] in
/-- The free letters of a concatenation. -/
theorem freeLetters_append (l l' : List (Neg I q × ℤ)) :
    freeLetters g (l ++ l') = freeLetters g l ++ freeLetters g l' := List.filterMap_append

omit [Fintype I] [DecidableEq I] in
/-- **The polynomial of a word** whose operators have free letters is the monomial of the free letters. -/
theorem flowWord_eq_word : ∀ {l : List (Neg I q × ℤ)}, (∀ y ∈ l, flowFree g y.1.1 y.2 ≠ none) →
    flowWord K p g l = Voa.word (commOPE K (linePar n p)) (freeLetters g l)
  | [], _ => rfl
  | y :: l, h => by
    obtain ⟨hy, hl⟩ := List.forall_mem_cons.mp h
    obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.mp hy
    have e : freeLetters g (y :: l) = z :: freeLetters g l := by
      simp only [freeLetters, List.filterMap_cons, hz]
    change flowOp K p g y.1.1 y.2 (flowWord K p g l) = _
    rw [flowOp_apply, hz, Option.elim_some, flowWord_eq_word hl, e, Voa.word_cons]

omit [Fintype I] in
/-- **The multiplicity of a free letter** in the free letters of a word is the multiplicity of its operator. -/
theorem count_freeLetters (hg : Monotone g) {y : Neg I q × ℤ} {z : (Fin n ⊕ (I ⊕ I)) × ℤ}
    (h : flowFree g y.1.1 y.2 = some z) (l : List (Neg I q × ℤ)) : (freeLetters g l).count z = l.count y := by
  rw [freeLetters, List.count_filterMap, List.count_eq_countP]
  refine List.countP_congr fun y' _ => ?_
  simp only [beq_iff_eq]
  constructor
  · intro h'
    obtain ⟨h1, h2⟩ := flowFree_inj hg h' h
    exact Prod.ext (Subtype.ext h1) h2
  · rintro rfl
    exact h

omit [Fintype I] in
/-- A letter that is not a free letter does not occur among the free letters of a word. -/
theorem count_freeLetters_eq_zero {z : (Fin n ⊕ (I ⊕ I)) × ℤ} (h : ∀ y : Neg I q × ℤ, flowFree g y.1.1 y.2 ≠ some z)
    (l : List (Neg I q × ℤ)) : (freeLetters g l).count z = 0 :=
  List.count_eq_zero.mpr fun hz => by
    obtain ⟨y, -, hy⟩ := List.mem_filterMap.mp hz
    exact h y hy

/-- **The letter `Ê_{a,r₀}(m)` of `𝔞`.** -/
abbrev rootLetter (q : Fin n) (a : I) (m : ℤ) : Neg I q × ℤ := (⟨(.inr a, .inl q), (sub_self _).le⟩, m)

omit [Fintype I] [DecidableEq I] in
/-- The free letter of `Ê_{a,r₀}(m)` is `y_a₍ₘ₎`. -/
theorem flowFree_rootLetter (hq : (q : ℕ) = 0) (a : I) {m : ℤ} (hm : m < 0) :
    flowFree g (rootLetter q a m).1.1 (rootLetter q a m).2 = some (.inr (.inr a), m) := by
  simp only [flowFree]
  rw [ite_eq_left ⟨hm, hq⟩]

omit [Fintype I] [DecidableEq I] in
/-- The letters of `𝔞` that are not inverted are the letters `Ê_{a,r₀}(m)`, `m < 0`, with `a` odd or `-m > α`. -/
theorem mem_otherRootLetters_iff {y : Neg I q × ℤ} :
    y ∈ otherRootLetters (p := p) q g ↔ ∃ a m, y = rootLetter q a m ∧ m < 0 ∧ (p a = Parity.even → (g q : ℤ) < -m) := by
  constructor
  · rintro ⟨hy, a, ha, h⟩
    refine ⟨a, y.2, Prod.ext (Subtype.ext ha) rfl, hy, h⟩
  · rintro ⟨a, m, rfl, hm, h⟩
    exact ⟨hm, a, rfl, h⟩

omit [Fintype I] [DecidableEq I] in
/-- The free letters of the letters of `𝔞` that are not inverted are letters `y_a₍ₘ₎`, `m < 0`, with `a` odd if
`-m ≤ α`. -/
theorem freeLetters_root (hq : (q : ℕ) = 0) {a : List (Neg I q × ℤ)} (ha : ∀ y ∈ a, y ∈ otherRootLetters (p := p) q g) :
    ∀ z ∈ freeLetters g a, ∃ b, z.1 = .inr (.inr b) ∧ z.2 < 0 ∧ (-z.2 ≤ (g q : ℤ) → p b = Parity.odd) := by
  intro z hz
  obtain ⟨y, hy, hyz⟩ := List.mem_filterMap.mp hz
  obtain ⟨b, m, rfl, hm, hb⟩ := mem_otherRootLetters_iff.mp (ha y hy)
  rw [flowFree_rootLetter hq b hm] at hyz
  obtain rfl := Option.some_injective _ hyz
  refine ⟨b, rfl, hm, fun h => ?_⟩
  rcases hpb : p b with _ | _
  · exact absurd (hb hpb) (by omega)
  · rfl

end Free

/-! ### The multiplicities in the leading list -/

section Lead

variable (α : ℕ)

/-- The letters `y` of a list. -/
abbrev IsYList (Y : List ((Fin n ⊕ (I ⊕ I)) × ℤ)) : Prop := ∀ z ∈ Y, ∃ b, z.1 = .inr (.inr b)

/-- The letters `t_s` and `x_a₍ₘ₎`, `-m - 1 > α`, of a list. -/
abbrev IsFreeList (S : List ((Fin n ⊕ (I ⊕ I)) × ℤ)) : Prop :=
  ∀ z ∈ S, (∃ s, z.1 = .inl s) ∨ ∃ b, z.1 = .inr (.inl b) ∧ (α : ℤ) < -z.2 - 1

omit [Fintype I] [DecidableEq I] in
/-- The renamed letters are letters `y`. -/
theorem fst_of_mem_bigRename {Y : List ((Fin n ⊕ (I ⊕ I)) × ℤ)} (hY : IsYList Y) {z : (Fin n ⊕ (I ⊕ I)) × ℤ}
    (hz : z ∈ Y.filterMap (bigRename α)) : ∃ b, z.1 = .inr (.inr b) := by
  obtain ⟨z', hz', e⟩ := List.mem_filterMap.mp hz
  simp only [bigRename] at e
  split_ifs at e
  obtain rfl := Option.some_injective _ e
  exact hY z' hz'

omit [DecidableEq I] in
/-- The odd dual letters have odd indices and modes `m - α - 1`, `1 ≤ m ≤ α`. -/
theorem odd_of_mem_oddDualWord {z : (Fin n ⊕ (I ⊕ I)) × ℤ} (hz : z ∈ oddDualWord n p α) :
    ∃ c, z.1 = .inr (.inl c) ∧ p c = Parity.odd ∧ -z.2 - 1 < (α : ℤ) ∧ 0 ≤ -z.2 - 1 := by
  obtain ⟨c, hc, i, hi, rfl⟩ := mem_oddDualWord hz
  exact ⟨c, rfl, hc, by simp only [dualMode]; omega, by simp only [dualMode]; omega⟩

omit [DecidableEq I] in
/-- The even dual letters have even indices and modes `m - α - 1`, `1 ≤ m ≤ α`. -/
theorem even_of_dualLetter (j : Fin (rootPairs p α).length) :
    ∃ c, (dualLetter (n := n) p α j).1 = .inr (.inl c) ∧ p c = Parity.even ∧
      -(dualLetter (n := n) p α j).2 - 1 < (α : ℤ) ∧ 0 ≤ -(dualLetter (n := n) p α j).2 - 1 := by
  have hm := mem_rootPairs.mp (List.get_mem _ j)
  exact ⟨_, rfl, ((rootPairs p α).get j).1.2, by simp only [dualMode]; omega, by simp only [dualMode]; omega⟩

omit [DecidableEq I] in
/-- An even dual letter is not an odd dual letter. -/
theorem dualLetter_not_mem_oddDualWord (j : Fin (rootPairs p α).length) :
    dualLetter (n := n) p α j ∉ oddDualWord n p α := fun h => by
  obtain ⟨c, hc, hodd, -⟩ := odd_of_mem_oddDualWord α h
  obtain ⟨c', hc', heven, -⟩ := even_of_dualLetter (n := n) α j
  rw [hc] at hc'
  simp only [Sum.inr.injEq, Sum.inl.injEq] at hc'
  rw [hc'] at hodd
  rw [hodd] at heven
  exact absurd heven (by decide)

/-- **The multiplicity of an even dual letter in the leading list** is its exponent. -/
theorem count_leadList_dualLetter (k : Fin (rootPairs p α).length → ℕ) {Y S : List ((Fin n ⊕ (I ⊕ I)) × ℤ)}
    (hY : IsYList Y) (hS : IsFreeList α S) (j : Fin (rootPairs p α).length) :
    (leadList p α k Y S).count (dualLetter (n := n) p α j) = k j := by
  obtain ⟨c, hc, -, hlt, -⟩ := even_of_dualLetter (n := n) α j
  have h1 : (Y.filterMap (bigRename α)).count (dualLetter (n := n) p α j) = 0 := List.count_eq_zero.mpr fun h => by
    obtain ⟨b, hb⟩ := fst_of_mem_bigRename α hY h
    rw [hc] at hb
    simp at hb
  have h2 : S.count (dualLetter (n := n) p α j) = 0 := List.count_eq_zero.mpr fun h => by
    rcases hS _ h with ⟨s, hs⟩ | ⟨b, hb, hlt'⟩
    · rw [hc] at hs
      simp at hs
    · omega
  have h3 : ((oddDualWord n p α).filter fun z => decide (z ∉ Y.filterMap (smallDual α))).count
      (dualLetter (n := n) p α j) = 0 :=
    List.count_eq_zero.mpr fun h => dualLetter_not_mem_oddDualWord α j (List.mem_of_mem_filter h)
  simp only [leadList, List.count_append, h1, h2, h3, count_dualList_dualLetter, zero_add, add_zero]

/-- **The multiplicity of a letter `y` in the leading list** is its multiplicity among the renamed letters. -/
theorem count_leadList_y (k : Fin (rootPairs p α).length → ℕ) {Y S : List ((Fin n ⊕ (I ⊕ I)) × ℤ)}
    (hS : IsFreeList α S) (b : I) (μ : ℤ) :
    (leadList p α k Y S).count (.inr (.inr b), μ) = (Y.filterMap (bigRename α)).count (.inr (.inr b), μ) := by
  have h2 : S.count (.inr (.inr b), μ) = 0 := List.count_eq_zero.mpr fun h => by
    rcases hS _ h with ⟨s, hs⟩ | ⟨b', hb, -⟩
    · simp at hs
    · simp at hb
  have h3 : (dualList p α k).count (.inr (.inr b), μ) = 0 := List.count_eq_zero.mpr fun h => by
    obtain ⟨j, hj⟩ := mem_dualList α h
    obtain ⟨c, hc, -⟩ := even_of_dualLetter (n := n) α j
    rw [← hj] at hc
    simp at hc
  have h4 : ((oddDualWord n p α).filter fun z => decide (z ∉ Y.filterMap (smallDual α))).count
      (.inr (.inr b), μ) = 0 := List.count_eq_zero.mpr fun h => by
    obtain ⟨c, hc, -⟩ := odd_of_mem_oddDualWord α (List.mem_of_mem_filter h)
    simp at hc
  simp only [leadList, List.count_append, h2, h3, h4, add_zero]

/-- **The multiplicity of an odd dual letter in the leading list**: one if it is not the dual letter of a letter of
`Y`, zero otherwise. -/
theorem count_leadList_odd (k : Fin (rootPairs p α).length → ℕ) {Y S : List ((Fin n ⊕ (I ⊕ I)) × ℤ)}
    (hY : IsYList Y) (hS : IsFreeList α S) {d : (Fin n ⊕ (I ⊕ I)) × ℤ} (hd : d ∈ oddDualWord n p α) :
    (leadList p α k Y S).count d = if d ∈ Y.filterMap (smallDual α) then 0 else 1 := by
  obtain ⟨c, hc, hodd, hlt, -⟩ := odd_of_mem_oddDualWord α hd
  have h1 : (Y.filterMap (bigRename α)).count d = 0 := List.count_eq_zero.mpr fun h => by
    obtain ⟨b, hb⟩ := fst_of_mem_bigRename α hY h
    rw [hc] at hb
    simp at hb
  have h2 : S.count d = 0 := List.count_eq_zero.mpr fun h => by
    rcases hS _ h with ⟨s, hs⟩ | ⟨b, hb, hlt'⟩
    · rw [hc] at hs
      simp at hs
    · omega
  have h3 : (dualList p α k).count d = 0 := List.count_eq_zero.mpr fun h => by
    obtain ⟨j, rfl⟩ := mem_dualList α h
    exact dualLetter_not_mem_oddDualWord α j hd
  simp only [leadList, List.count_append, h1, h2, h3, zero_add]
  split_ifs with h
  · exact List.count_eq_zero.mpr fun h' => by simpa [h] using (List.mem_filter.mp h').2
  · exact List.count_eq_one_of_mem ((nodup_oddDualWord α).filter _) (List.mem_filter.mpr ⟨hd, by simpa using h⟩)

/-- **The multiplicity of a letter `t_s` or `x_a₍ₘ₎`, `-m - 1 > α`, in the leading list** is its multiplicity in
`S`. -/
theorem count_leadList_free (k : Fin (rootPairs p α).length → ℕ) {Y S : List ((Fin n ⊕ (I ⊕ I)) × ℤ)}
    (hY : IsYList Y) {z : (Fin n ⊕ (I ⊕ I)) × ℤ}
    (hz : (∃ s, z.1 = .inl s) ∨ ∃ b, z.1 = .inr (.inl b) ∧ (α : ℤ) < -z.2 - 1) :
    (leadList p α k Y S).count z = S.count z := by
  have h1 : (Y.filterMap (bigRename α)).count z = 0 := List.count_eq_zero.mpr fun h => by
    obtain ⟨b, hb⟩ := fst_of_mem_bigRename α hY h
    rcases hz with ⟨s, hs⟩ | ⟨b', hb', -⟩ <;> rw [hb] at * <;> simp at *
  have h3 : (dualList p α k).count z = 0 := List.count_eq_zero.mpr fun h => by
    obtain ⟨j, rfl⟩ := mem_dualList α h
    obtain ⟨c, hc, -, hlt, -⟩ := even_of_dualLetter (n := n) α j
    rcases hz with ⟨s, hs⟩ | ⟨b', hb', hlt'⟩
    · rw [hc] at hs
      simp at hs
    · omega
  have h4 : ((oddDualWord n p α).filter fun z => decide (z ∉ Y.filterMap (smallDual α))).count z = 0 :=
    List.count_eq_zero.mpr fun h => by
      obtain ⟨c, hc, -, hlt, -⟩ := odd_of_mem_oddDualWord α (List.mem_of_mem_filter h)
      rcases hz with ⟨s, hs⟩ | ⟨b', hb', hlt'⟩
      · rw [hc] at hs
        simp at hs
      · omega
  simp only [leadList, List.count_append, h1, h3, h4, zero_add, add_zero]

end Lead

/-! ### Lists sorted by an order -/

section Sorted

omit [Fintype I] [DecidableEq I] in
/-- In a list sorted by a relation `R`, an element `y` with `¬R y y` occurs at most once. -/
theorem count_le_one_of_pairwise {α' : Type*} [BEq α'] [LawfulBEq α'] {R : α' → α' → Prop} {y : α'} (hy : ¬R y y) :
    ∀ {l : List α'}, l.Pairwise R → l.count y ≤ 1
  | [], _ => by simp
  | x :: l, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    by_cases hxy : x = y
    · subst hxy
      rw [List.count_cons_self, List.count_eq_zero.mpr fun hx => hy (h1 x hx)]
    · rw [List.count_cons_of_ne hxy]
      exact count_le_one_of_pairwise hy h2

omit [Fintype I] [DecidableEq I] in
/-- A chain for a transitive relation is sorted. -/
theorem pairwise_of_isChain {α' : Type*} {R : α' → α' → Prop} (htr : ∀ x y z, R x y → R y z → R x z) :
    ∀ {l : List α'}, l.IsChain R → l.Pairwise R
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | x :: y :: l, h => by
    obtain ⟨hxy, h'⟩ := List.isChain_cons_cons.mp h
    have ih := pairwise_of_isChain htr h'
    refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ih⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hxy
    · exact htr _ _ _ hxy ((List.pairwise_cons.mp ih).1 z hz)

omit [Fintype I] [DecidableEq I] in
/-- The multiplicity of a value in a `filterMap` whose only preimage in the list is `y`. -/
theorem count_filterMap_eq {α' β' : Type*} [BEq α'] [LawfulBEq α'] [BEq β'] [LawfulBEq β'] (f : α' → Option β')
    {l : List α'} {y : α'} {b : β'} (hf : ∀ x ∈ l, f x = some b ↔ x = y) : (l.filterMap f).count b = l.count y := by
  rw [List.count_filterMap, List.count_eq_countP]
  exact List.countP_congr fun x hx => by simpa using hf x hx

omit [Fintype I] [DecidableEq I] in
/-- A value without preimage in the list does not occur in the `filterMap`. -/
theorem count_filterMap_eq_zero {α' β' : Type*} [BEq β'] [LawfulBEq β'] (f : α' → Option β') {l : List α'} {b : β'}
    (hf : ∀ x ∈ l, f x ≠ some b) : (l.filterMap f).count b = 0 :=
  List.count_eq_zero.mpr fun h => by
    obtain ⟨x, hx, e⟩ := List.mem_filterMap.mp h
    exact hf x hx e

omit [Fintype I] [DecidableEq I] in
/-- In a list in which every element with the property `P` occurs at most once, two equal elements at different places
do not have the property `P`. -/
theorem pairwise_ne_of_count_le {α' : Type*} [BEq α'] [LawfulBEq α'] {P : α' → Prop} :
    ∀ {l : List α'}, (∀ y ∈ l, P y → l.count y ≤ 1) → l.Pairwise fun y y' => y = y' → ¬P y
  | [], _ => List.Pairwise.nil
  | a :: l, h => List.pairwise_cons.mpr ⟨fun y hy e hPa => by
      subst e
      have h1 := h a List.mem_cons_self hPa
      rw [List.count_cons_self] at h1
      have := List.count_pos_iff.mpr hy
      omega,
    pairwise_ne_of_count_le fun y hy hP =>
      le_trans List.count_le_count_cons (h y (List.mem_cons_of_mem a hy) hP)⟩

variable {R G J' : Type*} [CommRing R] {D : LinearOPE R G} {γ : Type*} [LinearOrder γ] {g₁ : Letter (G ⊕ J') → γ}

omit [Fintype I] [DecidableEq I] in
/-- **The words of `freeWords` are sorted**: the order `OutsideRel` is transitive for an injective `g₁`. -/
theorem pairwise_outsideRel (hg₁ : Function.Injective g₁) {l : List (G × ℤ)}
    (hl : l.IsChain (OutsideRel D g₁)) : l.Pairwise (OutsideRel D g₁) := by
  refine pairwise_of_isChain (fun x y z hxy hyz => ?_) hl
  simp only [OutsideRel, not_or, not_lt, not_and] at hxy hyz ⊢
  refine ⟨hxy.1.trans hyz.1, fun e hx => ?_⟩
  subst e
  have h1 : g₁ (LinearOPE.letter (Sum.inl y.1) y.2 : Letter (G ⊕ J')) =
      g₁ (LinearOPE.letter (Sum.inl x.1) x.2 : Letter (G ⊕ J')) := le_antisymm hyz.1 hxy.1
  have h2 := letter_inl_injective (G := G) (J := J') (hg₁ h1)
  subst h2
  exact hxy.2 rfl hx

end Sorted

end W1Infinity.BRST.Hook
