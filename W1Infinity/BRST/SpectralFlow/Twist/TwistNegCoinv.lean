module

public import W1Infinity.BRST.SpectralFlow.Twist.TwistCoinvFree

import Mathlib.Data.List.TakeWhile

/-!
# The affine algebra of `𝔭` with the letters is free over the currents and the inverted letters

Let `q = 0`, `g` a flow with `α = g q`, and `V` the affine algebra of `𝔭` with the letters `m_j` of `ρ` (`NegExt`),
with the flowed action (`negBundled`) and the twist data `negTwistData` of the inverted letters
`e_{u,m} = Ê_{u,r₀}(-m)`, `u ∈ I` even, `1 ≤ m ≤ α`. This file proves the hypotheses `IsCoinvFree` for `V`: the
vectors `u · e^k · y_t` form a basis of `V`, where `u` runs over the words in the creation letters of the currents of
`𝔤𝔩(M|L)` in PBW order, `e^k` over the monomials in the inverted letters, and `y_t = a · c` over the words `a` in the
other letters of `𝔞` in PBW order followed by an ordered word `c` in the letters outside `𝔟` (`NegTail`).

* `towerE_negTwistData`, `towerPow_negTwistData`: **the operators of the twist data on `V`** are the creation operators
  of the inverted letters, and the monomials `e^k` are the words `rootWord k`.
* `wordOp_negGlWord`: the creation modes of the currents of `𝔤𝔩(M|L)` act on `V` by the operators of their letters.
* `isNormal_split`: **the ordered words of `V` for an order with the letters of `𝔟` first** are the words
  `b ++ c` with `b` in PBW order in the letters of `𝔟` and `c` an ordered word in the other letters.
* `isCoinvFree_negBundled`: **the hypotheses `IsCoinvFree` for `V`**, for the creation modes of the currents, the words
  in their letters in PBW order, and the vectors `y_t`.
* `twistNegCreationSpan_eq`: the span `𝔤̂T(V)` is the span `towerCreationSpan` of the creation modes of the currents.
* `blockSpan_le_negNa`, `negNa_le_blockSpan`: for an order `g₀` that compares the blocks of the letters first
  (`IsBlockOrder`), the span `negNa` of the vectors `e^k y_t` is the span `blockSpan` of the words in creation letters
  outside `𝔤𝔩(M|L)` whose blocks weakly increase. `op_zero_mem_blockSpan`, `op_mem_blockSpan`: this span is preserved by
  the zero modes of the currents and by the letters of `𝔞`.

*Proof.* The order of the letters is `pbwOrder` for the set `𝔟` and the order `coinvLt` of the coinvariants, so a
word in PBW order in the letters of `𝔟` is a word `u e^k a` (`exists_eq_append_rootWord`). In an ordered word all
letters of `𝔟` come first, since they are smaller than the other letters; this splits the Poincaré-Birkhoff-Witt basis
of `V` as `(u e^k a) · c`. The creation modes of the currents and the inverted letters act on `V` by the creation
operators of their letters (`wordOp_negGlWord`, `towerE_negTwistData`). The straightening `c · u = ∑ u'` and
the commutator `e u - u e ∈ ∑ u' a` are the operator identities of `TwistWords`; a word in the letters of `𝔞` applied
to `c` is a combination of the vectors `e^k y_t`, because the letters of `𝔞` supercommute. For an order by blocks the
ordered words have increasing blocks (`isBlockList_negWordMap`), and a word with increasing blocks is brought into
order by exchanging letters of the same block, which supercommute (`blockSpan_le_negNa`).
-/

@[expose] public section

noncomputable section

universe u

namespace W1Infinity.BRST.Hook

open VertexAlgebraTools VertexSuperAlgebra LinearOPE

variable {K : Type u} [Field K] [Algebra ℚ K] {I J : Type} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  {q : Fin n}

/-! ### The operators of the twist data on `V` -/

section Letters

variable (hq : (q : ℕ) = 0) (Ψ : K) (g : Fin n → ℕ) (ρ : GlRep K (rowParity (n := n) p) J)

/-- The list of the twist data of `V` is the list of the data of the pairs. -/
theorem negTwistData_eq :
    negTwistData (p := p) q Ψ g = (twistPairs p q g).map fun um => negRootDatum q Ψ g um.1 um.2 := by
  rw [negTwistData, twistPairs, List.map_flatMap]
  congr 1
  funext u
  rw [List.map_map]
  rfl

/-- The position in the list `twistData` of a position in the list `negTwistData`. -/
abbrev negCast (j : Fin (negTwistData (p := p) q Ψ g).length) : Fin (twistData p q Ψ hq g).length :=
  Fin.cast (length_negTwistData q Ψ hq g) j

/-- The twist datum of `V` at a position is the datum of the pair at this position. -/
theorem negTwistData_get (j : Fin (negTwistData (p := p) q Ψ g).length) :
    (negTwistData (p := p) q Ψ g).get j =
      negRootDatum q Ψ g (twistPair hq Ψ (negCast hq Ψ g j)).1 (twistPair hq Ψ (negCast hq Ψ g j)).2 := by
  simp only [twistPair, List.get_eq_getElem, Fin.val_cast]
  rw [List.getElem_of_eq (negTwistData_eq Ψ g), List.getElem_map]

/-- **The operator of a twist datum on `V`**: `e_j = Ê_{u,r₀}(-m)` for the pair `(u, m)`, the creation operator of the
letter of the twist. -/
theorem towerE_negTwistData (j : Fin (negTwistData (p := p) q Ψ g).length) :
    ModeLocalization.towerE (negTwistData q Ψ g) (negBundled q g Ψ ρ) j =
      Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl (twistLetter hq Ψ (negCast hq Ψ g j)).1)
        (twistLetter hq Ψ (negCast hq Ψ g j)).2 := by
  refine LinearMap.ext fun (v : NegExt q Ψ ρ) => ?_
  rw [ModeLocalization.towerE, negTwistData_get hq Ψ g j]
  set um := twistPair hq Ψ (negCast hq Ψ g j)
  have hd : deg q ((.inr um.1.1 : Row n I), (.inl q : Row n I)) ≤ 0 := (sub_self _).le
  change (flowAct q g Ψ ρ).act ((g q : ℤ) - um.2) (neg p q Ψ (.inr um.1.1) (.inl q)) v = _
  rw [flowAct_neg q g Ψ ρ hd, negIncl_neg q Ψ ρ hd, Voa.prod_gen]
  have hrs : (Sum.inr um.1.1 : Row n I) ≠ Sum.inl q := Sum.inr_ne_inl
  simp only [hrs, ite_false, ite_self, add_zero, twistLetter]
  congr 1
  simp only [rowFlow, Sum.elim_inr, Sum.elim_inl]
  exact congrArg _ (by ring)

include hq in
/-- **The operators of the twist data on `V` commute**: they are creation operators of letters of `𝔞`. -/
theorem commute_towerE_negTwistData (i j : Fin (negTwistData (p := p) q Ψ g).length) :
    Commute (ModeLocalization.towerE (negTwistData q Ψ g) (negBundled q g Ψ ρ) i)
      (ModeLocalization.towerE (negTwistData q Ψ g) (negBundled q g Ψ ρ) j) := by
  rw [towerE_negTwistData hq, towerE_negTwistData hq]
  have hi := twistLetter_mem_rootLetters hq Ψ g (negCast hq Ψ g i)
  have hj := twistLetter_mem_rootLetters hq Ψ g (negCast hq Ψ g j)
  have h := op_mul_op_of_neg q Ψ ρ hi.1 hj.1
  rw [par_twistLetter, Parity.koszulSign_even_left, one_smul] at h
  -- the bracket of two letters of `𝔞` vanishes
  have h0 : (negOPE p q Ψ).lin (twistLetter hq Ψ (negCast hq Ψ g i)).1 (twistLetter hq Ψ (negCast hq Ψ g j)).1 = 0 := by
    refine Finsupp.ext fun c => ?_
    by_contra hc
    have h1 := mem_support_glBracket (mem_support_glBracket_of_mem (Finsupp.mem_support_iff.mpr hc))
    simp only [twistLetter] at h1
    rcases h1 with ⟨h2, -⟩ | ⟨h2, -⟩ <;> simp at h2
  rw [h0, map_zero, add_zero] at h
  exact h

/-- The monomial `e^k` on `V` is the product of the operators of a list of positions. -/
theorem towerPow_eq_prod_neg (k : Fin (negTwistData (p := p) q Ψ g).length → ℕ) :
    ModeLocalization.towerPow (negTwistData q Ψ g) (negBundled q g Ψ ρ) k =
      (((List.ofFn fun j => List.replicate (k j) j).flatten).map
        (ModeLocalization.towerE (negTwistData q Ψ g) (negBundled q g Ψ ρ))).prod := by
  rw [ModeLocalization.towerPow, List.map_flatten, List.prod_flatten, List.map_ofFn, List.map_ofFn]
  congr 1
  refine List.ofFn_inj.mpr (funext fun j => ?_)
  simp [List.map_replicate, List.prod_replicate]

/-- The operator of the word `e^k` is the monomial in the operators of the inverted letters. -/
theorem negWordOp_rootWord (k : Fin (twistData p q Ψ hq g).length → ℕ) :
    negWordOp q Ψ ρ (rootWord hq Ψ k) = (List.ofFn fun j => Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ))
      (.inl (twistLetter hq Ψ j).1) (twistLetter hq Ψ j).2 ^ k j).prod := by
  rw [negWordOp, rootWord, List.map_map, List.map_flatten, List.prod_flatten, List.map_ofFn, List.map_ofFn]
  congr 1
  refine List.ofFn_inj.mpr (funext fun j => ?_)
  simp [List.map_replicate, List.prod_replicate]

/-- **The monomial `e^k` on `V` is the operator of the word `e^k`** in the inverted letters. -/
theorem towerPow_negTwistData (k : Fin (twistData p q Ψ hq g).length → ℕ) :
    ModeLocalization.towerPow (negTwistData q Ψ g) (negBundled q g Ψ ρ) (k ∘ negCast hq Ψ g) =
      negWordOp q Ψ ρ (rootWord hq Ψ k) := by
  rw [negWordOp_rootWord, ModeLocalization.towerPow, List.ofFn_congr (length_negTwistData q Ψ hq g)]
  congr 1
  refine List.ofFn_inj.mpr (funext fun j => ?_)
  rw [towerE_negTwistData hq]
  rfl

end Letters

/-! ### The currents of `𝔤𝔩(M|L)` on `V` -/

section Currents

variable (p q) (Ψ : K)

/-- **The words of the currents in the affine algebra of `𝔭`**: the hatted currents `Ê_rs` of the letters of a word,
with their modes. -/
def negGlWord (u : List (Neg I q × ℤ)) : List (NegAlgebra p q Ψ × ℤ) :=
  u.map fun y => (neg p q Ψ y.1.1.1 y.1.1.2, y.2)

/-- **The creation modes of the currents of `𝔤𝔩(M|L)`** in the affine algebra of `𝔭`: the pairs `(Ê_ab, m)`, `m < 0`.
-/
def negGlCreation : Set (NegAlgebra p q Ψ × ℤ) :=
  {c | ∃ (x : I × I) (m : ℤ), m < 0 ∧ c = (innerCurr p q Ψ x, m)}

variable {p q Ψ} (g : Fin n → ℕ) (ρ : GlRep K (rowParity (n := n) p) J)

/-- **The creation modes of the currents act on `V` by the operators of their letters**: the flow does not change the
modes of the currents of `𝔤𝔩(M|L)`, and the constant of the flow occurs only in the mode zero. -/
theorem wordOp_negGlWord {u : List (Neg I q × ℤ)} (hu : ∀ y ∈ u, y ∈ glLetters q) :
    ModeLocalization.wordOp (negBundled q g Ψ ρ).mod (negGlWord p q Ψ u) = negWordOp q Ψ ρ u := by
  induction u with
  | nil => rfl
  | cons y u ih =>
    obtain ⟨hy, hu'⟩ := List.forall_mem_cons.mp hu
    rw [negGlWord, List.map_cons, ModeLocalization.wordOp_cons, ← negGlWord, ih hu', negWordOp_cons_eq_mul]
    congr 1
    refine LinearMap.ext fun (v : NegExt q Ψ ρ) => ?_
    obtain ⟨hm, a, b, hab⟩ := hy
    change (flowAct q g Ψ ρ).act y.2 (neg p q Ψ y.1.1.1 y.1.1.2) v = _
    rw [flowAct_neg q g Ψ ρ y.1.2, negIncl_neg q Ψ ρ y.1.2, Voa.prod_gen, ite_eq_right hm.ne, add_zero]
    have h0 : rowFlow I g y.1.1.1 - rowFlow I g y.1.1.2 = 0 := by
      rw [show y.1.1 = (.inr a, .inr b) from hab]
      rfl
    rw [h0, add_zero]
    rfl

/-- **The span `𝔤̂T(V)` is the span of the images of the creation modes of the currents** in the tower. -/
theorem twistNegCreationSpan_eq : twistNegCreationSpan q g Ψ ρ =
    ModeLocalization.towerCreationSpan (negTwistData q Ψ g) (negBundled q g Ψ ρ) (negGlCreation p q Ψ) := by
  rw [twistNegCreationSpan, ModeLocalization.towerCreationSpan]
  congr 1
  ext v
  constructor
  · rintro ⟨a, m, w, hm, rfl⟩
    exact ⟨_, ⟨a, m, hm, rfl⟩, w, rfl⟩
  · rintro ⟨_, ⟨a, m, hm, rfl⟩, w, rfl⟩
    exact ⟨a, m, w, hm, rfl⟩

end Currents

/-! ### Ordered words with the letters of a set first -/

section Split

variable {R G J' : Type*} [CommRing R] [Algebra ℚ R] {D : LinearOPE R G} (ρ' : LetterRep D J') (hD : IsLie D)

omit [CommRing R] [Algebra ℚ R] in
/-- A list of elements of the form `f y`, `y ∈ B`, is the image of a list in `B`. -/
theorem exists_eq_map_of_forall {α β : Type*} {B : Set α} (f : α → β) :
    ∀ {l : List β}, (∀ x ∈ l, ∃ y ∈ B, x = f y) → ∃ b : List α, (∀ y ∈ b, y ∈ B) ∧ l = b.map f
  | [], _ => ⟨[], fun _ h => absurd h List.not_mem_nil, rfl⟩
  | x :: l, h => by
    obtain ⟨⟨y, hy, rfl⟩, h'⟩ := List.forall_mem_cons.mp h
    obtain ⟨b, hb, rfl⟩ := exists_eq_map_of_forall f h'
    exact ⟨y :: b, List.forall_mem_cons.mpr ⟨hy, hb⟩, rfl⟩

variable (J') in
/-- The letter `a₍ₘ₎` of a field `a` of `D` in the algebra with the letters of `J'`. -/
abbrev inlLetter (y : G × ℤ) : Letter (G ⊕ J') := LinearOPE.letter (Sum.inl y.1) y.2

variable [LinearOrder (Letter (G ⊕ J'))] {B : Set (G × ℤ)} {lt : G × ℤ → G × ℤ → Prop}
  [IsStrictTotalOrder (G × ℤ) lt] {γ : Type*} [LinearOrder γ] {g₀ : Letter (G ⊕ J') → γ}

/-- **The ordered words for an order with the letters of `B` first.** Let the letters of `B` be ordered by `lt` and be
smaller than all other creation letters. A word in creation letters is ordered if and only if it is a word in the
letters of `B` in PBW order for `lt`, followed by an ordered word without letters of `B`. -/
theorem isNormal_split (hS : IsSplitOrder B lt g₀)
    (hsep : ∀ y ∈ B, ∀ x : Letter (G ⊕ J'), (ofLex x).1 < 0 → (∀ y' ∈ B, x ≠ inlLetter J' y') →
      inlLetter J' y < x)
    {l : List (Letter (G ⊕ J'))} (hl : ∀ x ∈ l, (ofLex x).1 < 0) :
    IsNormal (hD.extend ρ') l ↔ ∃ (b : List (G × ℤ)) (c : List (Letter (G ⊕ J'))),
      l = b.map (inlLetter J') ++ c ∧ (∀ y ∈ b, y ∈ B) ∧ IsPBWWord D lt b ∧
        (∀ x ∈ c, ∀ y ∈ B, x ≠ inlLetter J' y) ∧ IsNormal (hD.extend ρ') c := by
  classical
  have : Trans (NormalRel (D := D) (J := J')) (NormalRel (D := D) (J := J')) (NormalRel (D := D) (J := J')) :=
    ⟨normalRel_trans⟩
  set Rn : Letter (G ⊕ J') → Letter (G ⊕ J') → Prop :=
    fun x y => ¬(y < x ∨ x = y ∧ (D.extend ρ').par (ofLex x).2 = Parity.odd) with hRn
  -- the PBW condition on the letters of `B`
  have hpbw : ∀ b : List (G × ℤ), (∀ y ∈ b, y ∈ B) → ((b.map (inlLetter J')).IsChain Rn ↔ IsPBWWord D lt b) :=
    fun b hb => by
      rw [List.isChain_map]
      change b.IsChain (NormalRel (D := D) (J := J')) ↔ _
      rw [List.isChain_iff_pairwise]
      exact List.Pairwise.iff_of_mem fun hy hy' => normalRel_iff_of_mem hS (hb _ hy) (hb _ hy')
  let isB : Letter (G ⊕ J') → Prop := fun x => ∃ y ∈ B, x = inlLetter J' y
  constructor
  · intro h
    rw [isNormal_iff] at h
    have e := List.takeWhile_append_dropWhile (p := fun x => decide (isB x)) (l := l)
    have hb : ∀ x ∈ l.takeWhile fun x => decide (isB x), isB x := fun x hx =>
      of_decide_eq_true (List.mem_takeWhile_imp (p := fun x => decide (isB x)) hx)
    -- after a letter outside `B` there is no letter of `B`
    have key : ∀ {x : Letter (G ⊕ J')} {c : List (Letter (G ⊕ J'))}, (∀ z ∈ x :: c, (ofLex z).1 < 0) → ¬isB x →
        (x :: c).IsChain Rn → ∀ z ∈ x :: c, ¬isB z := by
      intro x c
      induction c generalizing x with
      | nil => intro _ hx _ z hz; rw [List.mem_singleton.mp hz]; exact hx
      | cons z' c ih =>
        intro h0 hx hch z hz
        rw [List.isChain_cons_cons] at hch
        have hz' : ¬isB z' := by
          rintro ⟨y, hy, rfl⟩
          exact hch.1 (Or.inl (hsep y hy x (h0 x (by simp)) fun y' hy' e => hx ⟨y', hy', e⟩))
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hx
        · exact ih (fun w hw => h0 w (List.mem_cons_of_mem _ hw)) hz' hch.2 z hz
    have hc : ∀ x ∈ l.dropWhile fun x => decide (isB x), ¬isB x := by
      intro x hx
      have hne : l.dropWhile (fun x => decide (isB x)) ≠ [] := List.ne_nil_of_mem hx
      have hx0 : ¬isB ((l.dropWhile fun x => decide (isB x)).head hne) := by
        simpa using List.head_dropWhile_not (fun x => decide (isB x)) hne
      have h3 := (e ▸ h).right_of_append
      have hl' : ∀ z ∈ l.dropWhile fun x => decide (isB x), (ofLex z).1 < 0 := fun z hz =>
        hl z ((List.dropWhile_sublist _).subset hz)
      rw [(List.cons_head_tail hne).symm] at h3 hx hl'
      exact key hl' hx0 h3 x hx
    obtain ⟨b, hbB, hbe⟩ := exists_eq_map_of_forall (B := B) (inlLetter J')
      (l := l.takeWhile fun x => decide (isB x)) hb
    refine ⟨b, l.dropWhile fun x => decide (isB x), ?_, hbB, ?_, fun x hx y hy e' => hc x hx ⟨y, hy, e'⟩, ?_⟩
    · rw [← hbe, e]
    · exact (hpbw b hbB).mp (hbe ▸ (e ▸ h).left_of_append)
    · rw [isNormal_iff]
      exact (e ▸ h).right_of_append
  · rintro ⟨b, c, rfl, hbB, hpb, hcB, hcn⟩
    rw [isNormal_iff] at hcn ⊢
    refine List.IsChain.append ((hpbw b hbB).mpr hpb) hcn fun x hx y hy => ?_
    -- the last letter of `b` is smaller than the first letter of `c`
    obtain ⟨y', hy', rfl⟩ := List.mem_map.mp (List.mem_of_getLast? hx)
    have hy0 : (ofLex y).1 < 0 := hl y (by simp [List.mem_of_head? hy])
    have h1 := hsep y' (hbB y' hy') y hy0 (hcB y (List.mem_of_head? hy))
    exact fun h2 => h2.elim (fun h3 => lt_asymm h1 h3) fun h3 => h1.ne h3.1

end Split

/-! ### The order of the letters of `V` -/

section Order

variable {R G J' : Type*} {γ : Type*} [LinearOrder γ] (g₀ : Letter (G ⊕ J') → γ) (hg₀ : Function.Injective g₀)
  (B : Set (G × ℤ)) (lt : G × ℤ → G × ℤ → Prop) [IsStrictTotalOrder (G × ℤ) lt]

/-- **In the order `pbwOrder` the letters of `B` come before the other creation letters**, the letters `m_j` of every
mode included. -/
theorem pbwOrder_sep (hB : ∀ y ∈ B, y.2 < 0) {y : G × ℤ} (hy : y ∈ B) {x : Letter (G ⊕ J')} (hx : (ofLex x).1 < 0)
    (hxB : ∀ y' ∈ B, x ≠ inlLetter J' y') :
    @LT.lt _ (pbwOrder g₀ hg₀ B lt).toLT (inlLetter J' y) x := by
  classical
  let := pbwOrder g₀ hg₀ B lt
  obtain ⟨m, a | j⟩ := x
  · exact (isSplitOrder_pbwOrder (J := J') g₀ hg₀ B lt hB).inB_out y hy (a, m) hx fun h => hxB (a, m) h rfl
  · -- a letter `m_j` has the class `2`, a letter of `B` the class `0`
    refine (pbwOrder_lt g₀ hg₀ B lt).mpr ?_
    let : LinearOrder (G × ℤ) := ltOrder lt
    rw [pbwKey_inl g₀ B _ (hB y hy)]
    refine Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨(decide_eq_false (not_le.mpr hx)).symm,
      Prod.Lex.toLex_lt_toLex.mpr (Or.inl ?_)⟩)
    simp only [letterClass, LinearOPE.letter, ofLex_toLex, Sum.elim_inl, hy, ite_true]
    exact (show (0 : Fin 3) < 2 by decide)

end Order

/-! ### The basis of `V` -/

section Basis

variable (hq : (q : ℕ) = 0) (Ψ : K) (g : Fin n → ℕ) (ρ : GlRep K (rowParity (n := n) p) J)
  (lt : Neg I q × ℤ → Neg I q × ℤ → Prop) [IsStrictTotalOrder (Neg I q × ℤ) lt]
  {γ : Type} [LinearOrder γ] (g₀ : Letter (Neg I q ⊕ J) → γ) (hg₀ : Function.Injective g₀)

/-- **The order of the letters of `V` for the coinvariants**: the letters of `𝔟` first, in the order `coinvLt` (the
currents ordered by `lt`, then the inverted letters, then the other letters of `𝔞` ordered by `lt`), then the other
creation letters of the hatted currents, ordered by `g₀`, then the creation letters of the `m_j`, ordered by `g₀`. -/
abbrev negCoinvOrder : LinearOrder (Letter (Neg I q ⊕ J)) :=
  letI := isStrictTotalOrder_coinvLt (p := p) hq Ψ g lt
  pbwOrder g₀ hg₀ (borelLetters q) (coinvLt (p := p) hq Ψ g lt)

/-- **The tails of the ordered words of `V`**: the words in creation letters without letters of `𝔟` that are ordered
for the order `negCoinvOrder`. -/
def NegTail : Type :=
  letI := negCoinvOrder (p := p) hq Ψ g lt g₀ hg₀
  {c : List (Letter (Neg I q ⊕ J)) // (∀ x ∈ c, (ofLex x).1 < 0) ∧ (∀ x ∈ c, ∀ y ∈ borelLetters q,
    x ≠ inlLetter J y) ∧ IsNormal ((negOPE_isLie p q Ψ).extend (negRep q Ψ ρ)) c}

/-- **The indices `(a, c)` of the vectors `y_t = a · c` of `V`**: the words `a` in the letters of `𝔞` that are not
inverted, in PBW order for `lt`, and the tails `c`. -/
abbrev NegIdx : Type :=
  {a : List (Neg I q × ℤ) // (∀ y ∈ a, y ∈ otherRootLetters (p := p) q g) ∧ IsPBWWord (negOPE p q Ψ) lt a} ×
    NegTail hq Ψ g ρ lt g₀ hg₀

/-- **The vectors `y_t = a · c`** of `V`. -/
def negVec (t : NegIdx hq Ψ g ρ lt g₀ hg₀) : NegExt q Ψ ρ :=
  negWordOp q Ψ ρ t.1.1 (lword ((negOPE p q Ψ).extend (negRep q Ψ ρ)) t.2.1)

/-- **The span of the vectors `e^k a · c`.** -/
def negNa : Submodule K (NegExt q Ψ ρ) :=
  Submodule.span K (Set.range fun x : (Fin (twistData p q Ψ hq g).length → ℕ) × NegIdx hq Ψ g ρ lt g₀ hg₀ =>
    negWordOp q Ψ ρ (rootWord hq Ψ x.1 ++ x.2.1.1) (lword ((negOPE p q Ψ).extend (negRep q Ψ ρ)) x.2.2.1))

omit [Algebra ℚ K] in
/-- A word of creation letters applied to a word of letters is the concatenated word. -/
theorem negWordOp_lword (b : List (Neg I q × ℤ)) (c : List (Letter (Neg I q ⊕ J))) :
    negWordOp q Ψ ρ b (lword ((negOPE p q Ψ).extend (negRep q Ψ ρ)) c) =
      lword ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (b.map (inlLetter J) ++ c) := by
  rw [negWordOp_eq_lwordOn, lwordOn, lword, lword, List.foldr_append]

/-- The exponents of the positions of `negTwistData` as exponents of the positions of `twistData`. -/
abbrev negExp (k : Fin (negTwistData (p := p) q Ψ g).length → ℕ) : Fin (twistData p q Ψ hq g).length → ℕ :=
  k ∘ Fin.cast (length_negTwistData q Ψ hq g).symm

/-- The exponents of `negTwistData` are the exponents of `twistData` composed with the cast. -/
theorem negExp_comp (k : Fin (negTwistData (p := p) q Ψ g).length → ℕ) : negExp hq Ψ g k ∘ negCast hq Ψ g = k :=
  funext fun _ => congrArg k (Fin.ext rfl)

/-- **The monomials `e^k` on the vectors `y_t`** are the words `e^k a · c`. -/
theorem towerPow_negVec (k : Fin (negTwistData (p := p) q Ψ g).length → ℕ) (t : NegIdx hq Ψ g ρ lt g₀ hg₀) :
    ModeLocalization.towerPow (negTwistData q Ψ g) (negBundled q g Ψ ρ) k (negVec hq Ψ g ρ lt g₀ hg₀ t) =
      negWordOp q Ψ ρ (rootWord hq Ψ (negExp hq Ψ g k) ++ t.1.1)
        (lword ((negOPE p q Ψ).extend (negRep q Ψ ρ)) t.2.1) := by
  conv_lhs => rw [← negExp_comp hq Ψ g k]
  rw [towerPow_negTwistData hq, negVec, negWordOp_append]
  rfl

/-- The span of the vectors `e^k y_t` is `negNa`. -/
theorem span_towerPow_negVec : Submodule.span K (Set.range fun x : (Fin (negTwistData (p := p) q Ψ g).length → ℕ) ×
    NegIdx hq Ψ g ρ lt g₀ hg₀ => ModeLocalization.towerPow (negTwistData q Ψ g) (negBundled q g Ψ ρ) x.1
      (negVec hq Ψ g ρ lt g₀ hg₀ x.2)) = negNa hq Ψ g ρ lt g₀ hg₀ := by
  rw [negNa]
  congr 1
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨(negExp hq Ψ g x.1, x.2), (towerPow_negVec hq Ψ g ρ lt g₀ hg₀ x.1 x.2).symm⟩
  · rintro ⟨x, rfl⟩
    refine ⟨(x.1 ∘ negCast hq Ψ g, x.2), ?_⟩
    dsimp only
    rw [towerPow_negVec]
    exact congrArg (fun k => negWordOp q Ψ ρ (rootWord hq Ψ k ++ x.2.1.1) _)
      (funext fun j => congrArg x.1 (Fin.ext rfl))

end Basis

/-! ### The hypotheses `IsCoinvFree` for `V` -/

section Coinv

variable (hq : (q : ℕ) = 0) (Ψ : K) (g : Fin n → ℕ) (ρ : GlRep K (rowParity (n := n) p) J)
  (lt : Neg I q × ℤ → Neg I q × ℤ → Prop) [IsStrictTotalOrder (Neg I q × ℤ) lt]
  {γ : Type} [LinearOrder γ] (g₀ : Letter (Neg I q ⊕ J) → γ) (hg₀ : Function.Injective g₀)

/-- The word `e^0` is empty. -/
theorem rootWord_zero : rootWord (p := p) hq Ψ (0 : Fin (twistData p q Ψ hq g).length → ℕ) = [] := by
  simp [rootWord]

/-- **The words in the letters of `𝔞` applied to a tail lie in `negNa`**: the letters of `𝔞` supercommute, so such a
word is a combination of the words `e^k a`. -/
theorem negWordOp_mem_negNa {w : List (Neg I q × ℤ)} (hw : ∀ y ∈ w, y ∈ rootLetters q)
    (c : NegTail hq Ψ g ρ lt g₀ hg₀) :
    negWordOp q Ψ ρ w (lword ((negOPE p q Ψ).extend (negRep q Ψ ρ)) c.1) ∈ negNa hq Ψ g ρ lt g₀ hg₀ := by
  have := isStrictTotalOrder_coinvLt (p := p) hq Ψ g lt
  have h := Submodule.mem_map_of_mem (f := LinearMap.applyₗ (R := K) (lword ((negOPE p q Ψ).extend
    (negRep q Ψ ρ)) c.1)) (negWordOp_mem_span_pbw_of q Ψ ρ (isLetterSubalgebra_rootLetters (p := p) (Ψ := Ψ))
      rootLetters_subset (coinvLt (p := p) hq Ψ g lt) hw)
  rw [Submodule.map_span] at h
  refine (Submodule.span_le.mpr ?_) h
  rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
  obtain ⟨k, a, rfl, ha, hpa⟩ := exists_eq_rootWord_append hq lt hb.1 hb.2.1
  exact Submodule.subset_span ⟨(k, ⟨a, ha, hpa⟩, c), rfl⟩

/-- **`negNa` is stable under the letters of `𝔞`.** -/
theorem op_mem_negNa {e : Neg I q × ℤ} (he : e ∈ rootLetters q) {x : NegExt q Ψ ρ}
    (hx : x ∈ negNa hq Ψ g ρ lt g₀ hg₀) :
    Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl e.1) e.2 x ∈ negNa hq Ψ g ρ lt g₀ hg₀ := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, rfl⟩ := hx
    rw [← mul_apply_eq_comp, ← negWordOp_cons_eq_mul]
    refine negWordOp_mem_negNa hq Ψ g ρ lt g₀ hg₀ (List.forall_mem_cons.mpr ⟨he, fun z hz => ?_⟩) y.2.2
    rcases List.mem_append.mp hz with hz | hz
    · obtain ⟨j, rfl⟩ := mem_rootWord hq Ψ hz
      exact twistLetter_mem_rootLetters hq Ψ g j
    · exact ⟨(y.2.1.2.1 z hz).1, (y.2.1.2.1 z hz).2.imp fun _ h => h.1⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
  | smul c x _ h => rw [map_smul]; exact Submodule.smul_mem _ c h

/-- **The words `u e^k a c` of the basis of `V`**, as lists of letters. -/
def negWordMap (x : GlPBWWord p q Ψ lt × (Fin (negTwistData (p := p) q Ψ g).length → ℕ) ×
    NegIdx hq Ψ g ρ lt g₀ hg₀) : List (Letter (Neg I q ⊕ J)) :=
  (x.1.1 ++ rootWord hq Ψ (negExp hq Ψ g x.2.1) ++ x.2.2.1.1).map (inlLetter J) ++ x.2.2.2.1

/-- **The vectors `u · e^k y_t` are the words `u e^k a c`.** -/
theorem wordOp_towerPow_negVec (x : GlPBWWord p q Ψ lt × (Fin (negTwistData (p := p) q Ψ g).length → ℕ) ×
    NegIdx hq Ψ g ρ lt g₀ hg₀) :
    ModeLocalization.wordOp (negBundled q g Ψ ρ).mod (negGlWord p q Ψ x.1.1)
        (ModeLocalization.towerPow (negTwistData q Ψ g) (negBundled q g Ψ ρ) x.2.1 (negVec hq Ψ g ρ lt g₀ hg₀ x.2.2)) =
      lword ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (negWordMap hq Ψ g ρ lt g₀ hg₀ x) := by
  rw [wordOp_negGlWord g ρ x.1.2.1, towerPow_negVec]
  refine (negWordOp_append Ψ ρ _ _ _).symm.trans ((negWordOp_lword Ψ ρ _ _).trans ?_)
  rw [negWordMap, List.append_assoc]

/-- The words `u e^k a c` are ordered words. -/
theorem isNormal_negWordMap (x : GlPBWWord p q Ψ lt × (Fin (negTwistData (p := p) q Ψ g).length → ℕ) ×
    NegIdx hq Ψ g ρ lt g₀ hg₀) :
    letI := negCoinvOrder (p := p) hq Ψ g lt g₀ hg₀
    (∀ z ∈ negWordMap hq Ψ g ρ lt g₀ hg₀ x, (ofLex z).1 < 0) ∧
      IsNormal ((negOPE_isLie p q Ψ).extend (negRep q Ψ ρ)) (negWordMap hq Ψ g ρ lt g₀ hg₀ x) := by
  let := negCoinvOrder (p := p) hq Ψ g lt g₀ hg₀
  have := isStrictTotalOrder_coinvLt (p := p) hq Ψ g lt
  have hB : ∀ y ∈ borelLetters (I := I) q, y.2 < 0 := fun y hy => hy.1
  have hS := isSplitOrder_pbwOrder (J := J) g₀ hg₀ (borelLetters q) (coinvLt (p := p) hq Ψ g lt) hB
  have hb : ∀ y ∈ x.1.1 ++ rootWord hq Ψ (negExp hq Ψ g x.2.1) ++ x.2.2.1.1, y ∈ borelLetters q := fun y hy => by
    rcases List.mem_append.mp hy with hy | hy
    · rcases List.mem_append.mp hy with hy | hy
      · exact glLetters_subset (x.1.2.1 y hy)
      · obtain ⟨j, rfl⟩ := mem_rootWord hq Ψ hy
        exact twistLetter_mem hq Ψ j
    · exact otherRootLetters_subset q g (x.2.2.1.2.1 y hy)
  have hneg : ∀ z ∈ negWordMap hq Ψ g ρ lt g₀ hg₀ x, (ofLex z).1 < 0 := fun z hz => by
    rcases List.mem_append.mp hz with hz | hz
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
      exact (hb y hy).1
    · exact x.2.2.2.2.1 z hz
  refine ⟨hneg, (isNormal_split (negRep q Ψ ρ) (negOPE_isLie p q Ψ) hS
    (fun y hy x' hx' hx'B => pbwOrder_sep g₀ hg₀ _ _ hB hy hx' hx'B) hneg).mpr
      ⟨_, _, rfl, hb, isPBWWord_append_rootWord hq lt x.1.2.1 x.1.2.2 x.2.2.1.2.1 x.2.2.1.2.2 _,
        x.2.2.2.2.2.1, x.2.2.2.2.2.2⟩⟩

/-- Two exponents of `negTwistData` with the same exponents of `twistData` are equal. -/
theorem negExp_injective : Function.Injective (negExp (p := p) hq Ψ g) := fun k k' h => by
  rw [← negExp_comp hq Ψ g k, ← negExp_comp hq Ψ g k', h]

/-- **The words `u e^k a c` determine `(u, k, a, c)`.** -/
theorem negWordMap_injective : Function.Injective (negWordMap hq Ψ g ρ lt g₀ hg₀) := by
  classical
  rintro ⟨u, k, a, c⟩ ⟨u', k', a', c'⟩ h
  have hb : ∀ (u : GlPBWWord p q Ψ lt) (k : Fin (twistData p q Ψ hq g).length → ℕ)
      (a : {a : List (Neg I q × ℤ) // (∀ y ∈ a, y ∈ otherRootLetters (p := p) q g) ∧ IsPBWWord (negOPE p q Ψ) lt a}),
      ∀ y ∈ (u.1 ++ rootWord hq Ψ k ++ a.1).map (inlLetter J), ∃ z ∈ borelLetters q, y = inlLetter J z :=
    fun u k a y hy => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      refine ⟨z, ?_, rfl⟩
      rcases List.mem_append.mp hz with hz | hz
      · rcases List.mem_append.mp hz with hz | hz
        · exact glLetters_subset (u.2.1 z hz)
        · obtain ⟨j, rfl⟩ := mem_rootWord hq Ψ hz
          exact twistLetter_mem hq Ψ j
      · exact otherRootLetters_subset q g (a.2.1 z hz)
  -- the letters of `𝔟` come first
  obtain ⟨h1, h2⟩ := append_eq_append_of_mem (B := {y | ∃ z ∈ borelLetters q, y = inlLetter J z})
    (hb u (negExp hq Ψ g k) a) (hb u' (negExp hq Ψ g k') a') (fun y hy ⟨z, hz, e⟩ => c.2.2.1 y hy z hz e)
    (fun y hy ⟨z, hz, e⟩ => c'.2.2.1 y hy z hz e) h
  have h3 := (List.map_injective_iff.mpr (letter_inl_injective (G := Neg I q) (J := J))) h1
  obtain ⟨e1, e2, e3⟩ := append_rootWord_inj hq u.2.1 u'.2.1 a.2.1 a'.2.1 h3
  obtain rfl : u = u' := Subtype.ext e1
  obtain rfl : k = k' := negExp_injective hq Ψ g e2
  obtain rfl : a = a' := Subtype.ext e3
  obtain rfl : c = c' := Subtype.ext h2
  rfl

/-- **Every ordered word of `V` is a word `u e^k a c`.** -/
theorem exists_negWordMap_eq {l : List (Letter (Neg I q ⊕ J))} (hl : ∀ z ∈ l, (ofLex z).1 < 0)
    (hn : letI := negCoinvOrder (p := p) hq Ψ g lt g₀ hg₀
      IsNormal ((negOPE_isLie p q Ψ).extend (negRep q Ψ ρ)) l) :
    ∃ x, negWordMap hq Ψ g ρ lt g₀ hg₀ x = l := by
  let := negCoinvOrder (p := p) hq Ψ g lt g₀ hg₀
  have := isStrictTotalOrder_coinvLt (p := p) hq Ψ g lt
  have hB : ∀ y ∈ borelLetters (I := I) q, y.2 < 0 := fun y hy => hy.1
  have hS := isSplitOrder_pbwOrder (J := J) g₀ hg₀ (borelLetters q) (coinvLt (p := p) hq Ψ g lt) hB
  obtain ⟨b, c, rfl, hb, hpb, hcB, hcn⟩ := (isNormal_split (negRep q Ψ ρ) (negOPE_isLie p q Ψ) hS
    (fun y hy x' hx' hx'B => pbwOrder_sep g₀ hg₀ _ _ hB hy hx' hx'B) hl).mp hn
  obtain ⟨u, k, a, rfl, hu, ha⟩ := exists_eq_append_rootWord hq lt hb hpb
  refine ⟨(⟨u, hu⟩, k ∘ negCast hq Ψ g, ⟨a, ha⟩, ⟨c, fun z hz => hl z (by simp [hz]), hcB, hcn⟩), ?_⟩
  have hk : negExp hq Ψ g (k ∘ negCast hq Ψ g) = k := funext fun j => congrArg k (Fin.ext rfl)
  simp only [negWordMap, hk]

/-- **The vectors `u · e^k y_t` are linearly independent.** -/
theorem linearIndependent_wordOp_towerPow_negVec :
    LinearIndependent K fun x : GlPBWWord p q Ψ lt × (Fin (negTwistData (p := p) q Ψ g).length → ℕ) ×
        NegIdx hq Ψ g ρ lt g₀ hg₀ =>
      ModeLocalization.wordOp (negBundled q g Ψ ρ).mod (negGlWord p q Ψ x.1.1)
        (ModeLocalization.towerPow (negTwistData q Ψ g) (negBundled q g Ψ ρ) x.2.1 (negVec hq Ψ g ρ lt g₀ hg₀ x.2.2)) :=
          by
  let := negCoinvOrder (p := p) hq Ψ g lt g₀ hg₀
  have := isStrictTotalOrder_coinvLt (p := p) hq Ψ g lt
  have : CreationFirst (Neg I q ⊕ J) := creationFirst_pbwOrder g₀ hg₀ _ _
  let Φ : GlPBWWord p q Ψ lt × (Fin (negTwistData (p := p) q Ψ g).length → ℕ) × NegIdx hq Ψ g ρ lt g₀ hg₀ →
      NormalWord ((negOPE_isLie p q Ψ).extend (negRep q Ψ ρ)) := fun x =>
    ⟨negWordMap hq Ψ g ρ lt g₀ hg₀ x, (isNormal_negWordMap hq Ψ g ρ lt g₀ hg₀ x).1,
      (isNormal_negWordMap hq Ψ g ρ lt g₀ hg₀ x).2⟩
  have hΦ : Function.Injective Φ := fun x x' e =>
    negWordMap_injective hq Ψ g ρ lt g₀ hg₀ (congrArg Subtype.val e)
  have e : (fun x : GlPBWWord p q Ψ lt × (Fin (negTwistData (p := p) q Ψ g).length → ℕ) ×
      NegIdx hq Ψ g ρ lt g₀ hg₀ => ModeLocalization.wordOp (negBundled q g Ψ ρ).mod (negGlWord p q Ψ x.1.1)
        (ModeLocalization.towerPow (negTwistData q Ψ g) (negBundled q g Ψ ρ) x.2.1 (negVec hq Ψ g ρ lt g₀ hg₀ x.2.2))) =
      (fun l : NormalWord ((negOPE_isLie p q Ψ).extend (negRep q Ψ ρ)) =>
        lword ((negOPE p q Ψ).extend (negRep q Ψ ρ)) l.1) ∘ Φ :=
    funext fun x => wordOp_towerPow_negVec hq Ψ g ρ lt g₀ hg₀ x
  rw [e]
  exact (linearIndependent_normalWord ((negOPE_isLie p q Ψ).extend (negRep q Ψ ρ))).comp Φ hΦ

/-- **The vectors `u · e^k y_t` span `V`.** -/
theorem span_wordOp_towerPow_negVec :
    Submodule.span K (Set.range fun x : GlPBWWord p q Ψ lt × (Fin (negTwistData (p := p) q Ψ g).length → ℕ) ×
        NegIdx hq Ψ g ρ lt g₀ hg₀ =>
      ModeLocalization.wordOp (negBundled q g Ψ ρ).mod (negGlWord p q Ψ x.1.1)
        (ModeLocalization.towerPow (negTwistData q Ψ g) (negBundled q g Ψ ρ) x.2.1 (negVec hq Ψ g ρ lt g₀ hg₀ x.2.2))) =
      ⊤ := by
  let := negCoinvOrder (p := p) hq Ψ g lt g₀ hg₀
  refine eq_top_iff.mpr ((span_normalWord ((negOPE_isLie p q Ψ).extend (negRep q Ψ ρ))).trans
    (Submodule.span_mono ?_))
  rintro _ ⟨l, rfl⟩
  obtain ⟨x, hx⟩ := exists_negWordMap_eq hq Ψ g ρ lt g₀ hg₀ l.2.1 l.2.2
  exact ⟨x, (wordOp_towerPow_negVec hq Ψ g ρ lt g₀ hg₀ x).trans (congrArg _ hx)⟩

/-- **A creation mode of the currents times a word in PBW order** is, as an operator on `V`, a combination of nonempty
words in PBW order with at most one more letter. -/
theorem wordOp_cons_negGlWord_mem_span {c : NegAlgebra p q Ψ × ℤ} (hc : c ∈ negGlCreation p q Ψ)
    (u : GlPBWWord p q Ψ lt) :
    ModeLocalization.wordOp (negBundled q g Ψ ρ).mod (c :: negGlWord p q Ψ u.1) ∈
      Submodule.span K (ModeLocalization.wordOp (negBundled q g Ψ ρ).mod '' ((fun u : GlPBWWord p q Ψ lt =>
        negGlWord p q Ψ u.1) '' {u' | u' ≠ glPBWNil lt ∧
          (negGlWord p q Ψ u'.1).length ≤ (negGlWord p q Ψ u.1).length + 1})) := by
  obtain ⟨x, m, hm, rfl⟩ := hc
  have hyc : ((⟨(.inr x.1, .inr x.2), (sub_self _).le⟩, m) : Neg I q × ℤ) ∈ glLetters q := ⟨hm, x.1, x.2, rfl⟩
  have hl := List.forall_mem_cons.mpr ⟨hyc, u.2.1⟩
  have e : ((innerCurr p q Ψ x, m) :: negGlWord p q Ψ u.1) =
      negGlWord p q Ψ ((⟨(.inr x.1, .inr x.2), (sub_self _).le⟩, m) :: u.1) := rfl
  rw [e, wordOp_negGlWord g ρ hl]
  have h := negWordOp_mem_span_pbw_of q Ψ ρ (isLetterSubalgebra_glLetters (p := p) (Ψ := Ψ)) glLetters_subset lt hl
  refine Submodule.span_mono ?_ h
  rintro _ ⟨b, hb, rfl⟩
  refine ⟨negGlWord p q Ψ b, ⟨⟨b, hb.1, hb.2.1⟩, ⟨fun h0 => ?_, ?_⟩, rfl⟩, wordOp_negGlWord g ρ hb.1⟩
  · exact List.cons_ne_nil _ _ (hb.2.2.2 (congrArg Subtype.val h0))
  · simpa [negGlWord] using hb.2.2.1

/-- **A word of the currents on a vector of `negNa`** lies in the step `s` of the filtration by the number of
letters, if it has at most `s` letters: it is a combination of words in PBW order. -/
theorem negWordOp_mem_wordFiltration {u : List (Neg I q × ℤ)} (hu : ∀ y ∈ u, y ∈ glLetters q) {s : ℕ}
    (hs : u.length ≤ s) {z : NegExt q Ψ ρ} (hz : z ∈ negNa hq Ψ g ρ lt g₀ hg₀) :
    negWordOp q Ψ ρ u z ∈ ModeLocalization.wordFiltration (negBundled q g Ψ ρ).mod
      (fun u : GlPBWWord p q Ψ lt => negGlWord p q Ψ u.1) (negNa hq Ψ g ρ lt g₀ hg₀) s := by
  have h := negWordOp_mem_span_pbw_of q Ψ ρ (isLetterSubalgebra_glLetters (p := p) (Ψ := Ψ)) glLetters_subset lt hu
  generalize negWordOp q Ψ ρ u = T₀ at h ⊢
  induction h using Submodule.span_induction with
  | mem T hT =>
    obtain ⟨b, hb, rfl⟩ := hT
    exact Submodule.subset_span ⟨⟨b, hb.1, hb.2.1⟩, by simpa [negGlWord] using hb.2.2.1.trans hs, z, hz,
      (LinearMap.congr_fun (wordOp_negGlWord g ρ hb.1) z).symm⟩
  | zero => exact zero_mem _
  | add T T' _ _ h1 h2 => rw [LinearMap.add_apply]; exact add_mem h1 h2
  | smul c T _ h => rw [LinearMap.smul_apply]; exact Submodule.smul_mem _ c h

/-- **The operators of the twist commute with the words of the currents on `negNa` up to fewer letters**:
`e_j (u · w) - u · (e_j w)` lies in the step `|u| - 1` of the filtration, since `[e_j, Ê_ab] ∈ 𝔞` and `[𝔞, 𝔤̂] ⊆ 𝔞`. -/
theorem towerE_wordOp_sub_mem_negNa (j : Fin (negTwistData (p := p) q Ψ g).length) (u : GlPBWWord p q Ψ lt)
    {w : NegExt q Ψ ρ} (hw : w ∈ negNa hq Ψ g ρ lt g₀ hg₀) :
    ModeLocalization.towerE (negTwistData q Ψ g) (negBundled q g Ψ ρ) j
        (ModeLocalization.wordOp (negBundled q g Ψ ρ).mod (negGlWord p q Ψ u.1) w) -
      ModeLocalization.wordOp (negBundled q g Ψ ρ).mod (negGlWord p q Ψ u.1)
        (ModeLocalization.towerE (negTwistData q Ψ g) (negBundled q g Ψ ρ) j w) ∈
    ModeLocalization.wordFiltration (negBundled q g Ψ ρ).mod (fun u : GlPBWWord p q Ψ lt => negGlWord p q Ψ u.1)
      (negNa hq Ψ g ρ lt g₀ hg₀) ((negGlWord p q Ψ u.1).length - 1) := by
  have hR := negWordOp_cons_sub_mem q Ψ ρ u.1 u.2.1 (twistLetter_mem_rootLetters hq Ψ g (negCast hq Ψ g j))
  rw [wordSign_of_even (par_twistLetter hq Ψ _), one_smul] at hR
  -- every element of `rootLowerSpan` maps `w` into the filtration
  have key : ∀ R ∈ rootLowerSpan q Ψ ρ u.1.length, R w ∈ ModeLocalization.wordFiltration (negBundled q g Ψ ρ).mod
      (fun u : GlPBWWord p q Ψ lt => negGlWord p q Ψ u.1) (negNa hq Ψ g ρ lt g₀ hg₀)
        ((negGlWord p q Ψ u.1).length - 1) := by
    intro R hR'
    induction hR' using Submodule.span_induction with
    | mem R hR' =>
      obtain ⟨u', a, hu', hs, ha, rfl⟩ := hR'
      rw [negWordOp_append]
      refine negWordOp_mem_wordFiltration hq Ψ g ρ lt g₀ hg₀ hu' (by simp only [negGlWord, List.length_map]; omega) ?_
      have h1 := op_mem_negNa hq Ψ g ρ lt g₀ hg₀ ha hw
      simpa [negWordOp] using h1
    | zero => rw [LinearMap.zero_apply]; exact zero_mem _
    | add R R' _ _ h1 h2 => rw [LinearMap.add_apply]; exact add_mem h1 h2
    | smul c R _ h => rw [LinearMap.smul_apply]; exact Submodule.smul_mem _ c h
  have h := key _ hR
  have e1 : negWordOp q Ψ ρ [twistLetter hq Ψ (negCast hq Ψ g j)] =
      Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl (twistLetter hq Ψ (negCast hq Ψ g j)).1)
        (twistLetter hq Ψ (negCast hq Ψ g j)).2 := by
    simp [negWordOp]
  rw [LinearMap.sub_apply, negWordOp_cons_eq_mul, negWordOp_append, mul_apply_eq_comp, e1] at h
  rw [towerE_negTwistData hq, wordOp_negGlWord g ρ u.2.1]
  exact h

/-- **The hypotheses `IsCoinvFree` for `V`** with the twist data `negTwistData`, for the creation modes of the currents
of `𝔤𝔩(M|L)`, the words in their letters in PBW order for `lt`, and the vectors `y_t = a · c`. -/
theorem isCoinvFree_negBundled :
    ModeLocalization.IsCoinvFree (negTwistData q Ψ g) (negBundled q g Ψ ρ) (negGlCreation p q Ψ)
      (negNa hq Ψ g ρ lt g₀ hg₀)
      (fun u : GlPBWWord p q Ψ lt => negGlWord p q Ψ u.1) (glPBWNil lt) (negVec hq Ψ g ρ lt g₀ hg₀) where
  letters u c hc := by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hc
    obtain ⟨hy0, a, b, hab⟩ := u.2.1 y hy
    refine ⟨(a, b), y.2, hy0, ?_⟩
    change (neg p q Ψ y.1.1.1 y.1.1.2, y.2) = (neg p q Ψ (.inr a) (.inr b), y.2)
    rw [show y.1.1 = (.inr a, .inr b) from hab]
  empty u := ⟨fun h => Subtype.ext (List.map_eq_nil_iff.mp h), fun h => by rw [h]; rfl⟩
  comm := commute_towerE_negTwistData hq Ψ g ρ
  stable j v hv := by
    rw [towerE_negTwistData hq]
    exact op_mem_negNa hq Ψ g ρ lt g₀ hg₀ (twistLetter_mem_rootLetters hq Ψ g _) hv
  mem t := by
    have h : negWordOp q Ψ ρ (rootWord hq Ψ 0 ++ t.1.1) (lword ((negOPE p q Ψ).extend (negRep q Ψ ρ)) t.2.1) ∈
        negNa hq Ψ g ρ lt g₀ hg₀ := Submodule.subset_span ⟨(0, t), rfl⟩
    rwa [rootWord_zero, List.nil_append] at h
  span_na := span_towerPow_negVec hq Ψ g ρ lt g₀ hg₀
  li := linearIndependent_wordOp_towerPow_negVec hq Ψ g ρ lt g₀ hg₀
  span := span_wordOp_towerPow_negVec hq Ψ g ρ lt g₀ hg₀
  creation c hc u := wordOp_cons_negGlWord_mem_span Ψ g ρ lt hc u
  filt j u w hw := towerE_wordOp_sub_mem_negNa hq Ψ g ρ lt g₀ hg₀ j u hw

end Coinv

/-! ### The blocks of the letters of `V` -/

section Blocks

open CosetBound

variable (hq : (q : ℕ) = 0) (Ψ : K) (g : Fin n → ℕ) (ρ : GlRep K (rowParity (n := n) p) J)
  (lt : Neg I q × ℤ → Neg I q × ℤ → Prop) [IsStrictTotalOrder (Neg I q × ℤ) lt]
  {γ : Type} [LinearOrder γ] (g₀ : Letter (Neg I q ⊕ J) → γ) (hg₀ : Function.Injective g₀)

variable (q J) in
/-- **An order by blocks**: `g₀` compares the numbers `lettersKind` of the blocks of the letters first. -/
def IsBlockOrder : Prop :=
  ∀ x y : Letter (Neg I q ⊕ J), lettersKind q (ofLex x).2 < lettersKind q (ofLex y).2 → g₀ x < g₀ y

omit [Fintype I] [DecidableEq I] in
/-- The letters of the currents of `𝔤𝔩(M|L)` belong to the block `0`. -/
theorem negKind_of_mem_glLetters {y : Neg I q × ℤ} (hy : y ∈ glLetters q) : negKind q y.1 = 0 := by
  obtain ⟨-, a, b, hab⟩ := hy
  rw [negKind_eq_zero, hab]
  exact ⟨rfl, rfl⟩

omit [Fintype I] [DecidableEq I] in
include hq in
/-- The letters of `𝔞` belong to the block `1`. -/
theorem negKind_of_mem_rootLetters {y : Neg I q × ℤ} (hy : y ∈ rootLetters q) : negKind q y.1 = 1 := by
  obtain ⟨-, a, ha⟩ := hy
  unfold negKind
  rw [ha]
  simp only [rowCode, Sum.elim_inr, Sum.elim_inl, hq]
  rfl

omit [Fintype I] [DecidableEq I] in
include hq in
/-- The creation letters outside `𝔟` belong to the blocks `≥ 2`. -/
theorem one_lt_negKind {y : Neg I q × ℤ} (hy0 : y.2 < 0) (hy : y ∉ borelLetters q) : 1 < negKind q y.1 := by
  obtain ⟨⟨⟨r, s⟩, hrs⟩, m⟩ := y
  have h0 : negKind q ⟨(r, s), hrs⟩ ≠ 0 := fun h => by
    obtain ⟨h1, h2⟩ := (negKind_eq_zero q).mp h
    rcases r with i | a
    · exact absurd h1 (Nat.succ_ne_zero _)
    · rcases s with j | b
      · exact absurd h2 (Nat.succ_ne_zero _)
      · exact hy ⟨hy0, a, Or.inl ⟨b, rfl⟩⟩
  have h1 : negKind q ⟨(r, s), hrs⟩ ≠ 1 := fun h => by
    have e : Nat.pair (rowCode r) (rowCode s) = Nat.pair 0 1 := h
    obtain ⟨h2, h3⟩ := Nat.pair_eq_pair.mp e
    rcases r with i | a
    · exact absurd h2 (Nat.succ_ne_zero _)
    · rcases s with j | b
      · have hj : j = q := Fin.ext (by simp only [rowCode, Sum.elim_inl] at h3; omega)
        subst hj
        exact hy ⟨hy0, a, Or.inr rfl⟩
      · exact absurd h3 (by simp [rowCode])
  dsimp only
  omega

include hq in
/-- **A creation letter of a smaller block is smaller** in the order `negCoinvOrder`, if `g₀` is an order by blocks. -/
theorem negCoinvOrder_lt_of_kind_lt (hb : IsBlockOrder (I := I) J q g₀) {x y : Letter (Neg I q ⊕ J)}
    (hx : (ofLex x).1 < 0) (hy : (ofLex y).1 < 0) (h : lettersKind q (ofLex x).2 < lettersKind q (ofLex y).2) :
    @LT.lt _ (negCoinvOrder (p := p) hq Ψ g lt g₀ hg₀).toLT x y := by
  classical
  have := isStrictTotalOrder_coinvLt (p := p) hq Ψ g lt
  have hB : ∀ z ∈ borelLetters (I := I) q, z.2 < 0 := fun z hz => hz.1
  obtain ⟨m, a | j⟩ := x
  · by_cases ha : (a, m) ∈ borelLetters q
    · obtain ⟨m', b | j'⟩ := y
      · by_cases hb' : (b, m') ∈ borelLetters q
        · -- two letters of `𝔟`: a letter of the currents and a letter of `𝔞`
          have h1 : negKind q a < negKind q b := h
          have hka : negKind q a = 0 := by
            rcases mem_glLetters_or_mem_rootLetters hb' with h2 | h2
            · have := negKind_of_mem_glLetters h2; dsimp only at this; omega
            · have := negKind_of_mem_rootLetters hq h2; dsimp only at this; omega
          have hga : (a, m) ∈ glLetters q := by
            rcases mem_glLetters_or_mem_rootLetters ha with h2 | h2
            · exact h2
            · have := negKind_of_mem_rootLetters hq h2; dsimp only at this; omega
          have hgb : (b, m') ∉ glLetters q := fun h2 => by
            have := negKind_of_mem_glLetters h2; dsimp only at this; omega
          have hlt : coinvLt (p := p) hq Ψ g lt (a, m) (b, m') := by
            refine Or.inl ?_
            rw [coinvKey_of_mem_glLetters hq hga]
            rcases mem_glLetters_or_mem_rootLetters hb' with h2 | h2
            · exact absurd h2 hgb
            · by_cases ht : (b, m') ∈ Set.range (twistLetter (p := p) hq Ψ (g := g))
              · obtain ⟨j, hj⟩ := ht
                rw [← hj, coinvKey_twistLetter, Prod.Lex.toLex_lt_toLex]
                exact Or.inl zero_lt_one
              · rw [coinvKey_of_mem_otherRootLetters hq (mem_otherRootLetters_of_mem_rootLetters hq Ψ g h2 ht),
                  Prod.Lex.toLex_lt_toLex]
                exact Or.inl (by norm_num)
          refine (pbwOrder_lt g₀ hg₀ _ _).mpr ?_
          let : LinearOrder (Neg I q × ℤ) := ltOrder (coinvLt (p := p) hq Ψ g lt)
          change pbwKey g₀ (borelLetters q) (LinearOPE.letter (Sum.inl a) m) <
            pbwKey g₀ (borelLetters q) (LinearOPE.letter (Sum.inl b) m')
          rw [pbwKey_inl g₀ _ a (show m < 0 from hx), pbwKey_inl g₀ _ b (show m' < 0 from hy)]
          refine Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨?_,
            Prod.Lex.toLex_lt_toLex.mpr (Or.inl ?_)⟩)⟩)
          · simp [letterClass, LinearOPE.letter, ha, hb']
          · simp only [letterKey, LinearOPE.letter, ofLex_toLex, Sum.elim_inl, ha, hb', ite_true]
            exact WithBot.coe_lt_coe.mpr hlt
        · refine pbwOrder_sep g₀ hg₀ _ _ hB ha hy fun y' hy' e => hb' ?_
          have e1 : (m', (Sum.inl b : Neg I q ⊕ J)) = (y'.2, Sum.inl y'.1) := e
          obtain ⟨rfl, e2⟩ := Prod.mk.inj e1
          rw [Sum.inl.inj e2]
          exact hy'
      · refine pbwOrder_sep g₀ hg₀ _ _ hB ha hy fun y' _ e => ?_
        have e1 : (m', (Sum.inr j' : Neg I q ⊕ J)) = (y'.2, Sum.inl y'.1) := e
        exact Sum.inr_ne_inl (Prod.mk.inj e1).2
    · -- a letter outside `𝔟`: compare by `g₀`, or a letter `m_j` comes later
      obtain ⟨m', b | j'⟩ := y
      · by_cases hb' : (b, m') ∈ borelLetters q
        · exfalso
          have h1 : negKind q a < negKind q b := h
          have h2 := one_lt_negKind hq (y := (a, m)) hx ha
          dsimp only at h2
          rcases mem_glLetters_or_mem_rootLetters hb' with h3 | h3
          · have := negKind_of_mem_glLetters h3; dsimp only at this; omega
          · have := negKind_of_mem_rootLetters hq h3; dsimp only at this; omega
        · refine (pbwOrder_lt g₀ hg₀ _ _).mpr ?_
          let : LinearOrder (Neg I q × ℤ) := ltOrder (coinvLt (p := p) hq Ψ g lt)
          change pbwKey g₀ (borelLetters q) (LinearOPE.letter (Sum.inl a) m) <
            pbwKey g₀ (borelLetters q) (LinearOPE.letter (Sum.inl b) m')
          rw [pbwKey_inl g₀ _ a (show m < 0 from hx), pbwKey_inl g₀ _ b (show m' < 0 from hy)]
          refine Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨?_,
            Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨?_, hb _ _ h⟩)⟩)⟩)
          · simp [letterClass, LinearOPE.letter, ha, hb']
          · simp [letterKey, LinearOPE.letter, ha, hb']
      · refine (pbwOrder_lt g₀ hg₀ _ _).mpr ?_
        let : LinearOrder (Neg I q × ℤ) := ltOrder (coinvLt (p := p) hq Ψ g lt)
        change pbwKey g₀ (borelLetters q) (LinearOPE.letter (Sum.inl a) m) <
          pbwKey g₀ (borelLetters q) (LinearOPE.letter (Sum.inr j') m')
        rw [pbwKey_inl g₀ _ a (show m < 0 from hx)]
        refine Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨(decide_eq_false (not_le.mpr hy)).symm,
          Prod.Lex.toLex_lt_toLex.mpr (Or.inl ?_)⟩)
        simp only [letterClass, LinearOPE.letter, ofLex_toLex, Sum.elim_inl, Sum.elim_inr, ha, ite_false]
        exact (show (1 : Fin 3) < 2 by decide)
  · -- a letter `m_j` is in the last block
    exfalso
    obtain ⟨m', b | j'⟩ := y
    · have h1 : (n + 1) ^ 2 < negKind q b := h
      have := negKind_lt q b
      omega
    · have h1 : (n + 1) ^ 2 < (n + 1) ^ 2 := h
      omega

variable (q J) in
/-- **The block words** in the letters of the blocks `≥ 1`: words in creation letters whose numbers of blocks are
not zero and weakly increase. -/
def IsBlockList (l : List (Letter (Neg I q ⊕ J))) : Prop :=
  (∀ x ∈ l, (ofLex x).1 < 0 ∧ lettersKind q (ofLex x).2 ≠ 0) ∧
    (l.map fun x => lettersKind q (ofLex x).2).Pairwise (· ≤ ·)

include hq in
/-- If `g₀` is an order by blocks, a smaller creation letter for `negCoinvOrder` has a block that is not larger. -/
theorem kind_le_of_le (hb : IsBlockOrder (I := I) J q g₀) {x y : Letter (Neg I q ⊕ J)} (hx : (ofLex x).1 < 0)
    (hy : (ofLex y).1 < 0) (h : ¬@LT.lt _ (negCoinvOrder (p := p) hq Ψ g lt g₀ hg₀).toLT y x) :
    lettersKind q (ofLex x).2 ≤ lettersKind q (ofLex y).2 :=
  not_lt.mp fun h' => h (negCoinvOrder_lt_of_kind_lt hq Ψ g lt g₀ hg₀ hb hy hx h')

include hq in
/-- **An ordered word without letters of the currents is a block word**, for an order by blocks. -/
theorem isBlockList_of_isNormal (hb : IsBlockOrder (I := I) J q g₀) {c : List (Letter (Neg I q ⊕ J))}
    (hc : ∀ x ∈ c, (ofLex x).1 < 0 ∧ lettersKind q (ofLex x).2 ≠ 0)
    (hn : letI := negCoinvOrder (p := p) hq Ψ g lt g₀ hg₀
      IsNormal ((negOPE_isLie p q Ψ).extend (negRep q Ψ ρ)) c) : IsBlockList (I := I) J q c := by
  let := negCoinvOrder (p := p) hq Ψ g lt g₀ hg₀
  refine ⟨hc, ?_⟩
  rw [isNormal_iff] at hn
  -- the ordered words are sorted
  have h1 : c.IsChain (· ≤ ·) := hn.imp fun _ _ h => not_lt.mp fun h' => h (Or.inl h')
  have h2 : c.Pairwise (· ≤ ·) := List.isChain_iff_pairwise.mp h1
  rw [List.pairwise_map]
  exact h2.imp_of_mem fun hx hy h => kind_le_of_le hq Ψ g lt g₀ hg₀ hb (hc _ hx).1 (hc _ hy).1 (not_lt.mpr h)

include hq in
/-- **The words `e^k a c` are block words**, if `g₀` is an order by blocks. -/
theorem isBlockList_negWordMap (hb : IsBlockOrder (I := I) J q g₀)
    (k : Fin (twistData p q Ψ hq g).length → ℕ) (t : NegIdx hq Ψ g ρ lt g₀ hg₀) :
    IsBlockList (I := I) J q ((rootWord hq Ψ k ++ t.1.1).map (inlLetter J) ++ t.2.1) := by
  have hroot : ∀ y ∈ rootWord hq Ψ k ++ t.1.1, y ∈ rootLetters q := fun y hy => by
    rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨j, rfl⟩ := mem_rootWord hq Ψ hy
      exact twistLetter_mem_rootLetters hq Ψ g j
    · exact ⟨(t.1.2.1 y hy).1, (t.1.2.1 y hy).2.imp fun _ h => h.1⟩
  -- the letters of the tail are in the blocks `≥ 2`
  have hc : ∀ x ∈ t.2.1, (ofLex x).1 < 0 ∧ 1 < lettersKind q (ofLex x).2 := fun x hx => by
    refine ⟨t.2.2.1 x hx, ?_⟩
    obtain ⟨m, a | j⟩ := x
    · have h0 : (a, m) ∉ borelLetters q := fun h => t.2.2.2.1 _ hx _ h rfl
      exact one_lt_negKind hq (y := (a, m)) (t.2.2.1 _ hx) h0
    · change 1 < (n + 1) ^ 2
      have := q.2
      nlinarith
  have hcb := isBlockList_of_isNormal hq Ψ g ρ lt g₀ hg₀ hb (c := t.2.1)
    (fun x hx => ⟨(hc x hx).1, by have := (hc x hx).2; omega⟩) t.2.2.2.2
  refine ⟨fun x hx => ?_, ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      refine ⟨(hroot y hy).1, ?_⟩
      change negKind q y.1 ≠ 0
      rw [negKind_of_mem_rootLetters hq (hroot y hy)]
      exact one_ne_zero
    · exact hcb.1 x hx
  · rw [List.map_append, List.pairwise_append]
    refine ⟨?_, hcb.2, fun a ha b hb' => ?_⟩
    · rw [List.map_map, List.pairwise_map]
      refine List.pairwise_of_forall_mem_list fun y hy z hz => ?_
      change negKind q y.1 ≤ negKind q z.1
      rw [negKind_of_mem_rootLetters hq (hroot y hy), negKind_of_mem_rootLetters hq (hroot z hz)]
    · rw [List.map_map] at ha
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb'
      change negKind q y.1 ≤ _
      rw [negKind_of_mem_rootLetters hq (hroot y hy)]
      exact (hc x hx).2.le

variable (q) in
/-- **The span of the block words** in the letters of the blocks `≥ 1`. -/
def blockSpan : Submodule K (NegExt q Ψ ρ) :=
  Submodule.span K {v | ∃ l, IsBlockList (I := I) J q l ∧ v = lword ((negOPE p q Ψ).extend (negRep q Ψ ρ)) l}

include hq in
/-- The vectors `e^k a c` are block words, if `g₀` is an order by blocks. -/
theorem negNa_le_blockSpan (hb : IsBlockOrder (I := I) J q g₀) :
    negNa hq Ψ g ρ lt g₀ hg₀ ≤ blockSpan q Ψ ρ := by
  rw [negNa, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  exact Submodule.subset_span ⟨_, isBlockList_negWordMap hq Ψ g ρ lt g₀ hg₀ hb x.1 x.2, negWordOp_lword Ψ ρ _ _⟩

include hq in
/-- **Every block word is a combination of the vectors `e^k a c`**, if `g₀` is an order by blocks: to bring it into
order one has to exchange only letters of the same block, which supercommute. -/
theorem blockSpan_le_negNa (hb : IsBlockOrder (I := I) J q g₀) : blockSpan q Ψ ρ ≤ negNa hq Ψ g ρ lt g₀ hg₀ := by
  let := negCoinvOrder (p := p) hq Ψ g lt g₀ hg₀
  have h' := (negOPE_isLie p q Ψ).extend (negRep q Ψ ρ)
  -- the block words are stable under the reductions
  have hst : h'.modes.rules.Stable (IsBlockList (I := I) J q) := by
    rintro p' x y q' t hr ⟨hw, hk⟩ ht
    have hx := hw x (by simp)
    have hy := hw y (by simp)
    have hxy : lettersKind q (ofLex x).2 = lettersKind q (ofLex y).2 := by
      refine le_antisymm ?_ (kind_le_of_le (p := p) hq Ψ g lt g₀ hg₀ hb hy.1 hx.1 ?_)
      · rw [List.map_append, List.pairwise_append] at hk
        exact (List.pairwise_cons.mp hk.2.1).1 _ (by simp)
      · rcases hr with h | ⟨e, -⟩
        · exact fun h' => lt_asymm h h'
        · rw [e]
          exact lt_irrefl _
    rcases h'.modes.mem_support_reduct ht with ⟨rfl, -⟩ | ⟨c, hc, rfl⟩ | ⟨-, hc⟩
    · refine ⟨fun z hz => hw z ?_, ?_⟩
      · simp only [List.mem_append, List.mem_cons] at hz ⊢
        tauto
      · have e : (p' ++ [y, x] ++ q').map (fun z => lettersKind q (ofLex z).2) =
            (p' ++ x :: y :: q').map (fun z => lettersKind q (ofLex z).2) := by
          simp [hxy]
        rw [e]
        exact hk
    · exfalso
      classical
      obtain ⟨d, hd, -⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hc)
      have h0 := (letters_blocks q Ψ ρ).abelian _ _ hxy hx.2
      change d ∈ (((negOPE p q Ψ).extend (negRep q Ψ ρ)).lin (ofLex x).2 (ofLex y).2).support at hd
      rw [h0] at hd
      exact absurd hd (Finsupp.notMem_support_iff.mpr rfl)
    · exact absurd ((negOPE p q Ψ).extend (negRep q Ψ ρ) |>.const_eq_zero_of_neg _ _ hx.1 hy.1) hc
  rw [blockSpan, Submodule.span_le]
  rintro _ ⟨l, hl, rfl⟩
  have h := h'.modes.rules.mem_span_of_good (lword_good h') hst l hl
  refine (Submodule.span_le.mpr ?_) h
  rintro _ ⟨w, ⟨hw, hn⟩, rfl⟩
  -- an ordered block word is a word `e^k a c`
  obtain ⟨x, hx⟩ := exists_negWordMap_eq hq Ψ g ρ lt g₀ hg₀ (fun z hz => (hw.1 z hz).1) hn
  have hu : x.1.1 = [] := List.eq_nil_iff_forall_not_mem.mpr fun y hy => by
    have h1 : inlLetter J y ∈ w := by
      rw [← hx, negWordMap]
      exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_left _ hy)))
    exact (hw.1 _ h1).2 (negKind_of_mem_glLetters (x.1.2.1 y hy))
  rw [← hx, negWordMap, hu, List.nil_append, ← negWordOp_lword]
  exact Submodule.subset_span ⟨(negExp hq Ψ g x.2.1, x.2.2), rfl⟩

omit [Algebra ℚ K] in
/-- The block words are stable under the zero modes of the currents of `𝔤𝔩(M|L)`: the zero mode replaces one letter
by a combination of letters of the same block. -/
theorem op_zero_mem_blockSpan (x : I × I) {v : NegExt q Ψ ρ} (hv : v ∈ blockSpan q Ψ ρ) :
    Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl ⟨(.inr x.1, .inr x.2), (sub_self _).le⟩) 0 v ∈
      blockSpan q Ψ ρ := by
  set D := (negOPE p q Ψ).extend (negRep q Ψ ρ)
  set X : Neg I q ⊕ J := .inl ⟨(.inr x.1, .inr x.2), (sub_self _).le⟩
  have hX : lettersKind q X = 0 :=
    (negKind_eq_zero q (x := ⟨(.inr x.1, .inr x.2), (sub_self _).le⟩)).mpr ⟨rfl, rfl⟩
  have hc : ∀ (b : Neg I q ⊕ J) (m : ℤ) (w : D.Voa), Voa.op D X 0 (Voa.op D b m w) =
      D.sg X b • Voa.op D b m (Voa.op D X 0 w) + Finsupp.linearCombination K (fun c => Voa.op D c m w) (D.lin X b) :=
    fun b m w => by
      have e := Voa.op_op D X b 0 m w
      have hs0 : D.simple X b = 0 := by rcases b with b | j <;> rfl
      have hs : D.const X b 0 m = 0 := by simp [LinearOPE.const, hs0]
      simp only [zero_add, hs, zero_smul, add_zero] at e
      exact e
  -- the words with letters of the blocks `≥ β`
  let W : ℕ → Submodule K D.Voa := fun β => Submodule.span K {v | ∃ l, IsBlockList (I := I) J q l ∧
    (∀ z ∈ l, β ≤ lettersKind q (ofLex z).2) ∧ v = lword D l}
  have hW : ∀ β, W β ≤ blockSpan q Ψ ρ := fun β => Submodule.span_le.mpr fun _ hv => by
    obtain ⟨l, hl, -, e⟩ := hv
    exact Submodule.subset_span ⟨l, hl, e⟩
  have key : ∀ (l : List (Letter (Neg I q ⊕ J))) (β : ℕ), IsBlockList (I := I) J q l →
      (∀ z ∈ l, β ≤ lettersKind q (ofLex z).2) → Voa.op D X 0 (lword D l) ∈ W β := by
    intro l
    induction l with
    | nil =>
      intro β _ _
      rw [show lword D [] = Voa.vac D from rfl, Voa.op_vac D _ le_rfl]
      exact zero_mem _
    | cons y l ih =>
      intro β hl hβ
      have hy := hl.1 y (by simp)
      have hl' : IsBlockList (I := I) J q l := ⟨fun z hz => hl.1 z (by simp [hz]),
        (List.pairwise_cons.mp hl.2).2⟩
      have hyl : ∀ z ∈ l, lettersKind q (ofLex y).2 ≤ lettersKind q (ofLex z).2 := fun z hz =>
        (List.pairwise_cons.mp hl.2).1 _ (List.mem_map_of_mem hz)
      change Voa.op D X 0 (Voa.op D (ofLex y).2 (ofLex y).1 (lword D l)) ∈ W β
      rw [hc]
      refine add_mem (Submodule.smul_mem _ _ ?_) ?_
      · -- the letter `y` in front of block words with blocks `≥ kind y`
        have h1 := ih _ hl' hyl
        refine (Submodule.span_le (p := (W β).comap (Voa.op D (ofLex y).2 (ofLex y).1))).mpr ?_ h1
        rintro _ ⟨l', hl'', hβ', rfl⟩
        refine Submodule.subset_span ⟨y :: l', ⟨List.forall_mem_cons.mpr ⟨hy, hl''.1⟩, ?_⟩,
          List.forall_mem_cons.mpr ⟨hβ y (by simp), fun z hz => (hβ y (by simp)).trans (hβ' z hz)⟩, rfl⟩
        rw [List.map_cons, List.pairwise_cons]
        refine ⟨fun k hk => ?_, hl''.2⟩
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hk
        exact hβ' z hz
      · -- the bracket replaces `y` by letters of the same block
        rw [Finsupp.linearCombination_apply]
        refine Submodule.finsuppSum_mem _ _ _ _ fun c hc' => Submodule.smul_mem _ _ ?_
        have hck : lettersKind q c = lettersKind q (ofLex y).2 :=
          (letters_blocks q Ψ ρ).bracket X _ hX c (Finsupp.mem_support_iff.mpr hc')
        have hc0 : lettersKind q (ofLex (LinearOPE.letter c (ofLex y).1)).2 ≠ 0 := by
          change lettersKind q c ≠ 0
          rw [hck]
          exact hy.2
        refine Submodule.subset_span ⟨LinearOPE.letter c (ofLex y).1 :: l,
          ⟨List.forall_mem_cons.mpr ⟨⟨hy.1, hc0⟩, hl'.1⟩, ?_⟩,
            List.forall_mem_cons.mpr ⟨?_, fun z hz => hβ z (by simp [hz])⟩, rfl⟩
        · rw [List.map_cons, List.pairwise_cons]
          refine ⟨fun k hk => ?_, hl'.2⟩
          obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hk
          change lettersKind q c ≤ _
          rw [hck]
          exact hyl z hz
        · change β ≤ lettersKind q c
          rw [hck]
          exact hβ y (by simp)
  rw [blockSpan] at hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨l, hl, rfl⟩ := hv
    exact hW 0 (key l 0 hl fun _ _ => Nat.zero_le _)
  | zero => rw [map_zero]; exact zero_mem _
  | add v w _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
  | smul c v _ h => rw [map_smul]; exact Submodule.smul_mem _ c h

omit [Algebra ℚ K] in
include hq in
/-- **A letter of `𝔞` preserves the block words**: it belongs to the block `1`. -/
theorem op_mem_blockSpan {e : Neg I q × ℤ} (he : e ∈ rootLetters q) {v : NegExt q Ψ ρ} (hv : v ∈ blockSpan q Ψ ρ) :
    Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl e.1) e.2 v ∈ blockSpan q Ψ ρ := by
  rw [blockSpan] at hv ⊢
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨l, hl, rfl⟩ := hv
    refine Submodule.subset_span ⟨LinearOPE.letter (.inl e.1) e.2 :: l, ⟨List.forall_mem_cons.mpr ⟨⟨he.1, ?_⟩,
      hl.1⟩, ?_⟩, rfl⟩
    · change negKind q e.1 ≠ 0
      rw [negKind_of_mem_rootLetters hq he]
      exact one_ne_zero
    · rw [List.map_cons, List.pairwise_cons]
      refine ⟨fun k hk => ?_, hl.2⟩
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hk
      change negKind q e.1 ≤ _
      rw [negKind_of_mem_rootLetters hq he]
      exact Nat.one_le_iff_ne_zero.mpr (hl.1 z hz).2
  | zero => rw [map_zero]; exact zero_mem _
  | add v w _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
  | smul c v _ h => rw [map_smul]; exact Submodule.smul_mem _ c h

end Blocks

end W1Infinity.BRST.Hook
