module

public import W1Infinity.BRST.SpectralFlow.Twist.TwistNeg

/-!
# Words in the letters of `𝔟` on the affine algebra of `𝔭`

Let `q = 0`, `g` a flow with `α = g q`, and let `V` be the affine algebra of `𝔭` with the letters of `ρ` (`NegExt`). The
creation letters of `𝔟 = 𝔤̂₋ ⋉ 𝔞` (`borelLetters`) are the letters `Ê_ab(-k)` of the currents of `𝔤𝔩(M|L)`
(`glLetters`) and the letters `Ê_{a,r₀}(-k)` of the abelian ideal `𝔞` (`rootLetters`), `k ≥ 1`. The letters of `𝔞` are
the inverted letters `e_{u,m} = Ê_{u,r₀}(-m)`, `u` even, `1 ≤ m ≤ α` (`twistLetter`), and the letters
`otherRootLetters`. This file collects the facts about words in these letters, as operators on `V`, that the
coinvariants of the module with the twist need (`TwistCoinvFree`).

* `isLetterSubalgebra_glLetters`, `isLetterSubalgebra_rootLetters`, `rootLetters_lin_mem`: the letters of the currents
  and of `𝔞` are closed under the brackets, and `[𝔞, 𝔤̂] ⊆ 𝔞`.
* `negWordOp_mem_span_pbw_of`: **straightening as operators**: for every strict linear order, the operator of a word in
  the letters of a set `B ⊆ 𝔟` closed under the brackets is a combination of the operators of the words in PBW order
  in the letters of `B`, with at most as many letters, and at least one letter if the word has one.
* `negWordOp_cons_sub_mem`: **a letter of `𝔞` moved through a word of the currents**: `e u = ±u e + ∑ u' a`, where the
  words `u'` have fewer letters than `u` and the `a` are letters of `𝔞` (`rootLowerSpan`).
* `coinvLt`, `isStrictTotalOrder_coinvLt`: **the order of the letters for the coinvariants**: the letters of the
  currents, ordered by a given order `lt`, then the inverted letters in the order of the list of the twist data, then
  the other letters, ordered by `lt`.
* `isPBWWord_append_rootWord`, `exists_eq_append_rootWord`, `append_rootWord_inj`: **the words in PBW order for this
  order are exactly the words `u e^k a`**, `u` in the letters of the currents and `a` in the letters `otherRootLetters`,
  both in PBW order for `lt`, and they determine `(u, k, a)`; `exists_eq_rootWord_append`: the same for words in the
  letters of `𝔞`.

*Proofs.* The straightening is the diamond lemma for the rules of the modes (`mem_span_of_good`) applied to the
operators of the words instead of their values at a vector (`lop_prod_good`, from `lwordOn_good`); the words in the
letters of `B` with at most as many letters as the given word are stable under the reductions, because a reduction
exchanges two letters or replaces them by one letter of their bracket, and the constant terms of two creation letters
vanish. For the commutator, `e X = ±X e + [e, X]` with `[e, X]` a combination of letters of `𝔞` (`op_mul_op_of_neg`),
and the statement follows by induction on the word. The decomposition of the words in PBW order compares a word with
the concatenation of its letters of the three classes: both are sorted for the order, and they have the same letters
(`List.Perm.eq_of_pairwise`).
-/

@[expose] public section

noncomputable section

universe u

namespace W1Infinity.BRST.Hook

open VertexAlgebraTools VertexSuperAlgebra LinearOPE

variable {K : Type u} [Field K] [Algebra ℚ K] {I J : Type} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  {q : Fin n}

/-! ### The letters of the currents and of `𝔞` -/

section Letters

variable {Ψ : K}

variable (q) in
/-- **The creation letters of the currents of `𝔤𝔩(M|L)`**: `Ê_ab(-k)`, `a, b ∈ I`, `k ≥ 1`. -/
def glLetters : Set (Neg I q × ℤ) := {y | y.2 < 0 ∧ ∃ a b : I, y.1.1 = (.inr a, .inr b)}

variable (q) in
/-- **The creation letters of `𝔞`**: `Ê_{a,r₀}(-k)`, `a ∈ I`, `k ≥ 1`. -/
def rootLetters : Set (Neg I q × ℤ) := {y | y.2 < 0 ∧ ∃ a : I, y.1.1 = (.inr a, .inl q)}

omit [Fintype I] [DecidableEq I] in
/-- The letters of the currents are letters of `𝔟`. -/
theorem glLetters_subset : glLetters q ⊆ borelLetters (I := I) q := fun _ hy =>
  ⟨hy.1, hy.2.imp fun _ ⟨b, h⟩ => Or.inl ⟨b, h⟩⟩

omit [Fintype I] [DecidableEq I] in
/-- The letters of `𝔞` are letters of `𝔟`. -/
theorem rootLetters_subset : rootLetters q ⊆ borelLetters (I := I) q := fun _ hy =>
  ⟨hy.1, hy.2.imp fun _ h => Or.inr h⟩

omit [Fintype I] [DecidableEq I] in
/-- The letters of `𝔟` are the letters of the currents and the letters of `𝔞`. -/
theorem mem_glLetters_or_mem_rootLetters {y : Neg I q × ℤ} (hy : y ∈ borelLetters q) :
    y ∈ glLetters q ∨ y ∈ rootLetters q := by
  obtain ⟨hy0, a, ⟨b, h⟩ | h⟩ := hy
  · exact Or.inl ⟨hy0, a, b, h⟩
  · exact Or.inr ⟨hy0, a, h⟩

omit [Fintype I] [DecidableEq I] in
/-- No letter of the currents is a letter of `𝔞`. -/
theorem not_mem_rootLetters_of_mem_glLetters {y : Neg I q × ℤ} (hy : y ∈ glLetters q) : y ∉ rootLetters q := by
  obtain ⟨-, a, b, h⟩ := hy
  rintro ⟨-, c, h'⟩
  rw [h] at h'
  exact Sum.inr_ne_inl (Prod.mk.inj h').2

omit [Algebra ℚ K] in
/-- The support of the bracket of two letters of `𝔭`, as matrix units. -/
theorem mem_support_glBracket_of_mem {x y : Neg I q} {c : Neg I q} (hc : c ∈ ((negOPE p q Ψ).lin x y).support) :
    c.1 ∈ (glBracket (R := K) (rowParity (n := n) p) x.1 y.1).support := by
  have h := Finsupp.mem_support_iff.mp hc
  rw [show (negOPE p q Ψ).lin x y = (glBracket (rowParity (n := n) p) x.1 y.1).subtypeDomain
    (fun z => deg q z ≤ 0) from rfl, Finsupp.subtypeDomain_apply] at h
  exact Finsupp.mem_support_iff.mpr h

omit [Algebra ℚ K] in
/-- **The letters of the currents are closed under the brackets.** -/
theorem isLetterSubalgebra_glLetters : IsLetterSubalgebra (negOPE p q Ψ) (glLetters q) where
  neg x hx := hx.1
  lin x hx y hy c hc := by
    refine ⟨add_neg hx.1 hy.1, ?_⟩
    obtain ⟨a, b, hab⟩ := hx.2
    obtain ⟨c', d, hcd⟩ := hy.2
    rcases mem_support_glBracket (mem_support_glBracket_of_mem hc) with ⟨-, h⟩ | ⟨-, h⟩
    · exact ⟨a, d, by simp [h, hab, hcd]⟩
    · exact ⟨c', b, by simp [h, hab, hcd]⟩

omit [Algebra ℚ K] in
/-- **The letters of `𝔞` are closed under the brackets.** -/
theorem isLetterSubalgebra_rootLetters : IsLetterSubalgebra (negOPE p q Ψ) (rootLetters q) where
  neg x hx := hx.1
  lin x hx y hy c hc := by
    refine ⟨add_neg hx.1 hy.1, ?_⟩
    obtain ⟨a, hab⟩ := hx.2
    obtain ⟨b, hb⟩ := hy.2
    rcases mem_support_glBracket (mem_support_glBracket_of_mem hc) with ⟨-, h⟩ | ⟨-, h⟩
    · exact ⟨a, by simp [h, hab, hb]⟩
    · exact ⟨b, by simp [h, hab, hb]⟩

omit [Algebra ℚ K] in
/-- **`𝔞` is an ideal**: the bracket of a letter of `𝔞` with a letter of the currents is a combination of letters of
`𝔞`, `[Ê_{a,r₀}, Ê_bc] = ±δ_ac Ê_{b,r₀}`. -/
theorem rootLetters_lin_mem {x y : Neg I q × ℤ} (hx : x ∈ rootLetters q) (hy : y ∈ glLetters q) {c : Neg I q}
    (hc : c ∈ ((negOPE p q Ψ).lin x.1 y.1).support) : (c, x.2 + y.2) ∈ rootLetters q := by
  refine ⟨add_neg hx.1 hy.1, ?_⟩
  obtain ⟨a, hab⟩ := hx.2
  obtain ⟨b, d, hbd⟩ := hy.2
  rcases mem_support_glBracket (mem_support_glBracket_of_mem hc) with ⟨h1, -⟩ | ⟨-, h⟩
  · -- the column `r₀` of the letter of `𝔞` is not a row of `𝔤𝔩(M|L)`
    simp [hab, hbd] at h1
  · exact ⟨b, by simp [h, hab, hbd]⟩

end Letters

/-! ### Words of creation letters -/

section Words

variable {Ψ : K}

omit [Algebra ℚ K] in
/-- The operator of a word with a first letter. -/
theorem negWordOp_cons_eq_mul (ρ : GlRep K (rowParity (n := n) p) J) (y : Neg I q × ℤ) (l : List (Neg I q × ℤ)) :
    negWordOp q Ψ ρ (y :: l) = Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl y.1) y.2 * negWordOp q Ψ ρ l := by
  rw [negWordOp, List.map_cons, List.prod_cons]
  rfl

end Words

/-! ### Straightening of words of operators -/

section Straightening

variable {R' G' : Type*} [CommRing R'] [Algebra ℚ R'] {D' : LinearOPE R' G'}

omit [Algebra ℚ R'] in
/-- A word of letters applied to a vector is the product of the operators of the letters, applied to the vector. -/
theorem lwordOn_eq_prod (v : D'.Voa) (l : List (Letter G')) : lwordOn D' v l = (l.map (lop (D := D'))).prod v := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, ← ih]
    rfl

/-- **The operators of the words of letters are compatible with all reductions**: the statement `lwordOn_good` for the
operators instead of their values at a vector. -/
theorem lop_prod_good [LinearOrder (Letter G')] (hD' : IsLie D') (w : List (Letter G')) :
    hD'.modes.rules.Good (fun w => (w.map (lop (D := D'))).prod) w := by
  intro p' x y q' hr e
  refine LinearMap.ext fun v => ?_
  have h := lwordOn_good hD' v w p' x y q' hr e
  rw [lwordOn_eq_prod] at h
  refine h.trans ?_
  rw [RewritingRules.ev, RewritingRules.ev, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
    LinearMap.finsupp_sum_apply]
  refine Finsupp.sum_congr fun t _ => ?_
  rw [LinearMap.smul_apply, lwordOn_eq_prod]

end Straightening

section PBW

variable (q) (Ψ : K) (ρ : GlRep K (rowParity (n := n) p) J)

omit [Algebra ℚ K] in
/-- The operator of a word of creation letters as the product of the operators of its letters. -/
theorem negWordOp_eq_lop_prod (l : List (Neg I q × ℤ)) :
    negWordOp q Ψ ρ l = ((l.map fun y => LinearOPE.letter (.inl y.1) y.2).map
      (lop (D := (negOPE p q Ψ).extend (negRep q Ψ ρ)))).prod := by
  rw [List.map_map]
  rfl

/-- **Straightening in a subalgebra of letters, as operators.** Let `B` be a set of letters of `𝔟` that is closed under
the brackets. For every strict linear order of the letters, the operator of a word `l` in the letters of `B` is a
combination of the operators of the words in the letters of `B` in PBW order that have at most as many letters as `l`,
and at least one letter if `l` has one. -/
theorem negWordOp_mem_span_pbw_of {B : Set (Neg I q × ℤ)} (hB : IsLetterSubalgebra (negOPE p q Ψ) B)
    (hBb : B ⊆ borelLetters q) (lt : Neg I q × ℤ → Neg I q × ℤ → Prop) [IsStrictTotalOrder (Neg I q × ℤ) lt]
    {l : List (Neg I q × ℤ)} (hl : ∀ y ∈ l, y ∈ B) :
    negWordOp q Ψ ρ l ∈ Submodule.span K (negWordOp q Ψ ρ '' {b | (∀ y ∈ b, y ∈ B) ∧
      IsPBWWord (negOPE p q Ψ) lt b ∧ b.length ≤ l.length ∧ (b = [] → l = [])}) := by
  obtain ⟨γ, _, g₀, hg₀⟩ : ∃ (γ : Type _) (_ : LinearOrder γ) (g₀ : Letter (Neg I q ⊕ J) → γ),
      Function.Injective g₀ :=
    ⟨Letter (Neg I q ⊕ J), WellOrderingRel.isWellOrder.linearOrder, id, Function.injective_id⟩
  let := pbwOrder g₀ hg₀ (borelLetters q) lt
  have hS : IsSplitOrder (borelLetters q) lt g₀ := isSplitOrder_pbwOrder g₀ hg₀ _ lt fun y hy => hy.1
  have h' := (negOPE_isLie p q Ψ).extend (negRep q Ψ ρ)
  -- the words in the letters of `B` with at most as many letters as `l` are stable under the reductions
  have hst : h'.modes.rules.Stable fun w => ∃ l' : List (Neg I q × ℤ), (∀ y ∈ l', y ∈ B) ∧
      l'.length ≤ l.length ∧ (l' = [] → l = []) ∧ w = l'.map fun y => LinearOPE.letter (.inl y.1) y.2 := by
    rintro p' x y q' t hr ⟨l', hl', hlen, -, e⟩ ht
    obtain ⟨l₁, l₂, rfl, rfl, e4⟩ := List.map_eq_append_iff.mp e.symm
    obtain ⟨⟨a, m⟩, l₃, rfl, rfl, e5⟩ := List.map_eq_cons_iff.mp e4
    obtain ⟨⟨b, k⟩, l₄, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp e5
    have ha : (a, m) ∈ B := hl' (a, m) (by simp)
    have hb : (b, k) ∈ B := hl' (b, k) (by simp)
    simp only [List.length_append, List.length_cons] at hlen
    rcases h'.modes.mem_support_reduct ht with ⟨rfl, -⟩ | ⟨c, hc, rfl⟩ | ⟨-, hc⟩
    · refine ⟨l₁ ++ (b, k) :: (a, m) :: l₄, fun z hz => hl' z ?_, by simp; omega, fun h => by simp at h,
        by simp⟩
      simp only [List.mem_append, List.mem_cons] at hz ⊢
      tauto
    · classical
      obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hc)
      obtain ⟨c'', hc'', rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hc')
      refine ⟨l₁ ++ (c'', m + k) :: l₄, fun z hz => ?_, by simp; omega, fun h => by simp at h, by simp⟩
      simp only [List.mem_append, List.mem_cons] at hz
      rcases hz with hz | rfl | hz
      · exact hl' z (by simp [hz])
      · exact hB.lin (a, m) ha (b, k) hb c'' hc''
      · exact hl' z (by simp [hz])
    · exact absurd ((negOPE p q Ψ).extend (negRep q Ψ ρ) |>.const_eq_zero_of_neg _ _ (hB.neg _ ha)
        (hB.neg _ hb)) hc
  have h := h'.modes.rules.mem_span_of_good (lop_prod_good h') hst _ ⟨l, hl, le_rfl, id, rfl⟩
  rw [← negWordOp_eq_lop_prod] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨w, ⟨⟨l', hl', hlen, hne, rfl⟩, hn⟩, rfl⟩
  -- an irreducible word is a word in PBW order
  have : Trans (NormalRel (D := negOPE p q Ψ) (J := J)) (NormalRel (D := negOPE p q Ψ) (J := J))
      (NormalRel (D := negOPE p q Ψ) (J := J)) := ⟨normalRel_trans⟩
  have hn' : IsNormal h' (l'.map fun y => LinearOPE.letter (.inl y.1) y.2) := hn
  rw [isNormal_iff, List.isChain_map] at hn'
  have hpbw : IsPBWWord (negOPE p q Ψ) lt l' :=
    (List.Pairwise.iff_of_mem fun hy hy' => normalRel_iff_of_mem hS (hBb (hl' _ hy)) (hBb (hl' _ hy'))).mp
      (List.isChain_iff_pairwise.mp hn')
  exact ⟨l', ⟨hl', hpbw, hlen, hne⟩, negWordOp_eq_lop_prod q Ψ ρ l'⟩

end PBW

/-! ### A letter of `𝔞` and a word of the currents -/

section Commutator

omit [Fintype I] [DecidableEq I] [Algebra ℚ K] in
/-- A linear combination of operators applied to a vector is the linear combination of the values. -/
theorem linearCombination_apply_apply {ι M : Type*} [AddCommGroup M] [Module K M] (f : ι → Module.End K M)
    (l : ι →₀ K) (v : M) : Finsupp.linearCombination K f l v = Finsupp.linearCombination K (fun i => f i v) l := by
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, LinearMap.finsupp_sum_apply]
  rfl

variable (q) (Ψ : K) (ρ : GlRep K (rowParity (n := n) p) J)

omit [Algebra ℚ K] in
/-- **The commutation relation of two creation letters**, as operators: `x y = ±y x + [x, y]`; there is no constant term
since both modes are negative. -/
theorem op_mul_op_of_neg {x y : Neg I q × ℤ} (hx : x.2 < 0) (hy : y.2 < 0) :
    Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl x.1) x.2 *
        Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl y.1) y.2 =
      Parity.koszulSign K ((negOPE p q Ψ).par x.1) ((negOPE p q Ψ).par y.1) •
          (Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl y.1) y.2 *
            Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl x.1) x.2) +
        Finsupp.linearCombination K (fun c => Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl c) (x.2 + y.2))
          ((negOPE p q Ψ).lin x.1 y.1) := by
  refine LinearMap.ext fun v => ?_
  rw [mul_apply_eq_comp, Voa.op_op, ((negOPE p q Ψ).extend (negRep q Ψ ρ)).const_eq_zero_of_neg _ _ hx hy, zero_smul,
    add_zero, LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp, extend_lin_inl_inl,
    Finsupp.linearCombination_mapDomain, linearCombination_apply_apply]
  rfl

/-- **The words `u' a`** with a word `u'` in the letters of the currents with fewer than `s` letters and a letter `a`
of `𝔞`, as operators. -/
def rootLowerSpan (s : ℕ) : Submodule K (Module.End K (NegExt q Ψ ρ)) :=
  Submodule.span K {T | ∃ (u' : List (Neg I q × ℤ)) (a : Neg I q × ℤ), (∀ y ∈ u', y ∈ glLetters q) ∧
    u'.length < s ∧ a ∈ rootLetters q ∧ T = negWordOp q Ψ ρ (u' ++ [a])}

omit [Algebra ℚ K] in
/-- The spans `rootLowerSpan s` increase with `s`. -/
theorem rootLowerSpan_mono {s t : ℕ} (h : s ≤ t) : rootLowerSpan q Ψ ρ s ≤ rootLowerSpan q Ψ ρ t :=
  Submodule.span_mono fun _ ⟨u', a, hu', hs, ha, e⟩ => ⟨u', a, hu', hs.trans_le h, ha, e⟩

omit [Algebra ℚ K] in
/-- A letter of the currents times an element of `rootLowerSpan s` lies in `rootLowerSpan (s + 1)`. -/
theorem op_mul_mem_rootLowerSpan {X : Neg I q × ℤ} (hX : X ∈ glLetters q) {s : ℕ} {T : Module.End K (NegExt q Ψ ρ)}
    (hT : T ∈ rootLowerSpan q Ψ ρ s) :
    Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl X.1) X.2 * T ∈ rootLowerSpan q Ψ ρ (s + 1) := by
  induction hT using Submodule.span_induction with
  | mem T hT =>
    obtain ⟨u', a, hu', hs, ha, rfl⟩ := hT
    refine Submodule.subset_span ⟨X :: u', a, List.forall_mem_cons.mpr ⟨hX, hu'⟩, by simp; omega, ha, ?_⟩
    rw [List.cons_append, negWordOp_cons_eq_mul]
  | zero => rw [mul_zero]; exact zero_mem _
  | add T T' _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
  | smul c T _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h

variable (p) {q} in
/-- The sign `∏_X (-1)^{|e||X|}` of moving a letter `e` past the letters `X` of a word `u`. -/
def wordSign (e : Neg I q × ℤ) (u : List (Neg I q × ℤ)) : K :=
  (u.map fun X => Parity.koszulSign K ((negOPE p q Ψ).par e.1) ((negOPE p q Ψ).par X.1)).prod

omit [Algebra ℚ K] in
/-- **A letter of `𝔞` moved through a word of the currents**: `e u = ±u e + ∑ u' a`, where the words `u'` in the
letters of the currents have fewer letters than `u` and the `a` are letters of `𝔞`, because `[𝔞, 𝔤̂] ⊆ 𝔞`. -/
theorem negWordOp_cons_sub_mem (u : List (Neg I q × ℤ)) (hu : ∀ y ∈ u, y ∈ glLetters q) {e : Neg I q × ℤ}
    (he : e ∈ rootLetters q) :
    negWordOp q Ψ ρ (e :: u) - wordSign p Ψ e u • negWordOp q Ψ ρ (u ++ [e]) ∈ rootLowerSpan q Ψ ρ u.length := by
  induction u generalizing e with
  | nil =>
    rw [wordSign, List.map_nil, List.prod_nil, one_smul, List.nil_append, sub_self]
    exact zero_mem _
  | cons X u ih =>
    obtain ⟨hX, hu'⟩ := List.forall_mem_cons.mp hu
    -- `e X = ±X e + [e, X]`
    have h1 := op_mul_op_of_neg q Ψ ρ he.1 hX.1
    have key : negWordOp q Ψ ρ (e :: X :: u) - wordSign p Ψ e (X :: u) • negWordOp q Ψ ρ ((X :: u) ++ [e]) =
        Parity.koszulSign K ((negOPE p q Ψ).par e.1) ((negOPE p q Ψ).par X.1) •
            (Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl X.1) X.2 *
              (negWordOp q Ψ ρ (e :: u) - wordSign p Ψ e u • negWordOp q Ψ ρ (u ++ [e]))) +
          Finsupp.linearCombination K (fun c => Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl c) (e.2 + X.2))
            ((negOPE p q Ψ).lin e.1 X.1) * negWordOp q Ψ ρ u := by
      simp only [negWordOp_cons_eq_mul, List.cons_append, wordSign, List.map_cons, List.prod_cons]
      rw [← mul_assoc (Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl e.1) e.2), h1]
      simp only [add_mul, smul_mul_assoc, mul_sub, smul_sub, mul_assoc, smul_smul, mul_smul_comm]
      abel
    rw [key, List.length_cons]
    refine add_mem (Submodule.smul_mem _ _ (op_mul_mem_rootLowerSpan q Ψ ρ hX (ih hu' he))) ?_
    -- the bracket `[e, X]` is a combination of letters of `𝔞`
    rw [Finsupp.linearCombination_apply, Finsupp.sum_mul]
    refine Submodule.finsuppSum_mem _ _ _ _ fun c hc => ?_
    have hc' := rootLetters_lin_mem he hX (Finsupp.mem_support_iff.mpr hc)
    rw [smul_mul_assoc]
    refine Submodule.smul_mem _ _ ?_
    have h2 := ih hu' hc'
    rw [← negWordOp_cons_eq_mul ρ (c, e.2 + X.2) u]
    rw [← sub_add_cancel (negWordOp q Ψ ρ ((c, e.2 + X.2) :: u))
      (wordSign p Ψ (c, e.2 + X.2) u • negWordOp q Ψ ρ (u ++ [(c, e.2 + X.2)]))]
    exact add_mem (rootLowerSpan_mono q Ψ ρ (Nat.le_succ _) h2)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, _, hu', Nat.lt_succ_self _, hc', rfl⟩))

end Commutator

/-! ### The order of the letters with the letters of the currents first -/

section Order

omit [Fintype I] [DecidableEq I] [Field K] [Algebra ℚ K] in
/-- **A key in a linear order followed by a strict total order is a strict total order.** -/
theorem isStrictTotalOrder_keyLt {α β : Type*} [LinearOrder β] (κ : α → β) (lt : α → α → Prop)
    [IsStrictTotalOrder α lt] : IsStrictTotalOrder α (fun x y => κ x < κ y ∨ (κ x = κ y ∧ lt x y)) where
  trichotomous x y h1 h2 := by
    simp only [not_or, not_and] at h1 h2
    have e : κ x = κ y := le_antisymm (not_lt.mp h2.1) (not_lt.mp h1.1)
    exact Std.Trichotomous.trichotomous x y (h1.2 e) (h2.2 e.symm)
  irrefl x h := by
    rcases h with h | ⟨-, h⟩
    · exact lt_irrefl _ h
    · exact Std.Irrefl.irrefl x h
  trans x y z h1 h2 := by
    rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
    · exact Or.inl (h1.trans h2)
    · exact Or.inl (lt_of_lt_of_eq h1 e2)
    · exact Or.inl (lt_of_eq_of_lt e1 h2)
    · exact Or.inr ⟨e1.trans e2, IsTrans.trans _ _ _ h1 h2⟩

variable (hq : (q : ℕ) = 0) (Ψ : K) (g : Fin n → ℕ)

/-- The letters of the twist are letters of `𝔞`. -/
theorem twistLetter_mem_rootLetters (j : Fin (twistData p q Ψ hq g).length) :
    twistLetter hq Ψ j ∈ rootLetters q :=
  ⟨(twistLetter_mem hq Ψ j).1, (twistPair hq Ψ j).1.1, rfl⟩

/-- The letters of the twist are not letters of the currents. -/
theorem twistLetter_not_mem_glLetters (j : Fin (twistData p q Ψ hq g).length) :
    twistLetter hq Ψ j ∉ glLetters q :=
  fun h => not_mem_rootLetters_of_mem_glLetters h (twistLetter_mem_rootLetters hq Ψ g j)

/-- The letters of the twist are not among the letters of `𝔞` that are not inverted. -/
theorem twistLetter_not_mem_otherRootLetters (j : Fin (twistData p q Ψ hq g).length) :
    twistLetter hq Ψ j ∉ otherRootLetters (p := p) q g := by
  rintro ⟨-, a, ha, h⟩
  have e : (twistPair hq Ψ j).1.1 = a := Sum.inr.inj (Prod.mk.inj ha).1
  have h1 := h (e ▸ (twistPair hq Ψ j).1.2)
  have h2 := (twistPair_bounds hq Ψ j).2
  simp only [twistLetter, neg_neg] at h1
  omega

omit [Fintype I] [DecidableEq I] in
/-- The letters of `𝔞` that are not inverted are not letters of the currents. -/
theorem not_mem_glLetters_of_mem_otherRootLetters {y : Neg I q × ℤ} (hy : y ∈ otherRootLetters (p := p) q g) :
    y ∉ glLetters q :=
  fun h => not_mem_rootLetters_of_mem_glLetters h ⟨hy.1, hy.2.imp fun _ h => h.1⟩

/-- **A letter of `𝔞` is inverted or one of the letters `otherRootLetters`.** -/
theorem mem_otherRootLetters_of_mem_rootLetters {y : Neg I q × ℤ} (hy : y ∈ rootLetters q)
    (ht : y ∉ Set.range (twistLetter (p := p) hq Ψ (g := g))) : y ∈ otherRootLetters (p := p) q g := by
  obtain ⟨hy0, a, ha⟩ := hy
  refine ⟨hy0, a, ha, fun hp => ?_⟩
  by_contra hle
  push Not at hle
  -- otherwise the letter is the letter of a twist datum
  obtain ⟨j, hj⟩ := exists_twistLetter_eq hq Ψ (g := g) hp (m := (-y.2).toNat) (by omega) (by omega)
  refine ht ⟨j, hj.trans (Prod.ext (Subtype.ext ha.symm) ?_)⟩
  change -(((-y.2).toNat : ℕ) : ℤ) = y.2
  omega

open Classical in
/-- The class of a letter for the order of the coinvariants: `0` for the letters of the currents, `1` for the
inverted letters, `2` for the other letters. -/
def coinvClass (y : Neg I q × ℤ) : ℕ :=
  if y ∈ glLetters q then 0 else if y ∈ Set.range (twistLetter (p := p) hq Ψ (g := g)) then 1 else 2

/-- The position of an inverted letter in the list of the twist data, and the length of the list for the other
letters. -/
def coinvIdx (y : Neg I q × ℤ) : ℕ :=
  ((Function.partialInv (twistLetter (p := p) hq Ψ (g := g)) y).map Fin.val).getD (twistData p q Ψ hq g).length

/-- The key of a letter for the order of the coinvariants: its class and its position. -/
def coinvKey (y : Neg I q × ℤ) : ℕ ×ₗ ℕ := toLex (coinvClass (p := p) hq Ψ g y, coinvIdx (p := p) hq Ψ g y)

variable (lt : Neg I q × ℤ → Neg I q × ℤ → Prop)

/-- **The order of the letters for the coinvariants**: first the letters of the currents, ordered by `lt`, then the
inverted letters in the order of the list of the twist data, then the other letters, ordered by `lt`. -/
def coinvLt (y z : Neg I q × ℤ) : Prop :=
  coinvKey (p := p) hq Ψ g y < coinvKey (p := p) hq Ψ g z ∨
    (coinvKey (p := p) hq Ψ g y = coinvKey (p := p) hq Ψ g z ∧ lt y z)

/-- The order of the letters for the coinvariants is a strict total order. -/
theorem isStrictTotalOrder_coinvLt [IsStrictTotalOrder (Neg I q × ℤ) lt] :
    IsStrictTotalOrder (Neg I q × ℤ) (coinvLt (p := p) hq Ψ g lt) :=
  isStrictTotalOrder_keyLt _ lt

variable {Ψ g}

/-- The key of a letter of the currents. -/
theorem coinvKey_of_mem_glLetters {y : Neg I q × ℤ} (hy : y ∈ glLetters q) :
    coinvKey (p := p) hq Ψ g y = toLex (0, (twistData p q Ψ hq g).length) := by
  have h1 : y ∉ Set.range (twistLetter (p := p) hq Ψ (g := g)) := by
    rintro ⟨j, rfl⟩
    exact twistLetter_not_mem_glLetters hq Ψ g j hy
  have h2 : ¬∃ j, twistLetter (p := p) hq Ψ (g := g) j = y := h1
  simp [coinvKey, coinvClass, coinvIdx, hy, Function.partialInv, h2]

/-- The key of a letter of `𝔞` that is not inverted. -/
theorem coinvKey_of_mem_otherRootLetters {y : Neg I q × ℤ} (hy : y ∈ otherRootLetters (p := p) q g) :
    coinvKey (p := p) hq Ψ g y = toLex (2, (twistData p q Ψ hq g).length) := by
  have h1 : y ∉ Set.range (twistLetter (p := p) hq Ψ (g := g)) := by
    rintro ⟨j, rfl⟩
    exact twistLetter_not_mem_otherRootLetters hq Ψ g j hy
  have h2 : ¬∃ j, twistLetter (p := p) hq Ψ (g := g) j = y := h1
  simp [coinvKey, coinvClass, coinvIdx, not_mem_glLetters_of_mem_otherRootLetters g hy, Function.partialInv, h2]

/-- The key of the letter of a twist datum. -/
theorem coinvKey_twistLetter (j : Fin (twistData p q Ψ hq g).length) :
    coinvKey (p := p) hq Ψ g (twistLetter hq Ψ j) = toLex (1, (j : ℕ)) := by
  simp [coinvKey, coinvClass, coinvIdx, twistLetter_not_mem_glLetters hq Ψ g j,
    Function.partialInv_left (twistLetter_injective (p := p) hq Ψ (g := g))]

/-- On the letters of the currents the order of the coinvariants is `lt`. -/
theorem coinvLt_iff_of_mem_glLetters {y z : Neg I q × ℤ} (hy : y ∈ glLetters q) (hz : z ∈ glLetters q) :
    coinvLt (p := p) hq Ψ g lt y z ↔ lt y z := by
  rw [coinvLt, coinvKey_of_mem_glLetters hq hy, coinvKey_of_mem_glLetters hq hz]
  simp

/-- On the letters of `𝔞` that are not inverted the order of the coinvariants is `lt`. -/
theorem coinvLt_iff_of_mem_otherRootLetters {y z : Neg I q × ℤ} (hy : y ∈ otherRootLetters (p := p) q g)
    (hz : z ∈ otherRootLetters (p := p) q g) : coinvLt (p := p) hq Ψ g lt y z ↔ lt y z := by
  rw [coinvLt, coinvKey_of_mem_otherRootLetters hq hy, coinvKey_of_mem_otherRootLetters hq hz]
  simp

/-- On the letters of the twist the order of the coinvariants is the order of the list. -/
theorem coinvLt_twistLetter_iff [IsStrictTotalOrder (Neg I q × ℤ) lt] (i j : Fin (twistData p q Ψ hq g).length) :
    coinvLt (p := p) hq Ψ g lt (twistLetter hq Ψ i) (twistLetter hq Ψ j) ↔ i < j := by
  rw [coinvLt, coinvKey_twistLetter, coinvKey_twistLetter, Prod.Lex.toLex_lt_toLex, Fin.lt_def]
  constructor
  · rintro ((h | ⟨-, h⟩) | ⟨e, h⟩)
    · omega
    · exact h
    · -- equal keys: the same letter, and `lt` is irreflexive
      obtain rfl : i = j := Fin.ext (by simpa using e)
      exact absurd h (Std.Irrefl.irrefl _)
  · exact fun h => Or.inl (Or.inr ⟨rfl, h⟩)

/-! ### Words in PBW order for the order of the coinvariants -/

variable [IsStrictTotalOrder (Neg I q × ℤ) lt]

/-- The words `e^k` are in PBW order for the order of the coinvariants. -/
theorem isPBWWord_rootWord (k : Fin (twistData p q Ψ hq g).length → ℕ) :
    IsPBWWord (negOPE p q Ψ) (coinvLt (p := p) hq Ψ g lt) (rootWord hq Ψ k) := by
  rw [IsPBWWord, rootWord, List.pairwise_map, List.pairwise_flatten, List.pairwise_ofFn]
  refine ⟨fun l hl => ?_, fun i k' hik x hx y hy => ?_⟩
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
    exact List.pairwise_replicate.mpr (Or.inr (Or.inr ⟨rfl, par_twistLetter hq Ψ i⟩))
  · rw [List.eq_of_mem_replicate hx, List.eq_of_mem_replicate hy]
    exact Or.inl ((coinvLt_twistLetter_iff hq lt i k').mpr hik)

omit [IsStrictTotalOrder (Neg I q × ℤ) lt] in
/-- On words in the letters of the currents, PBW order for the order of the coinvariants is PBW order for `lt`. -/
theorem isPBWWord_coinvLt_iff_of_gl {u : List (Neg I q × ℤ)} (hu : ∀ y ∈ u, y ∈ glLetters q) :
    IsPBWWord (negOPE p q Ψ) (coinvLt (p := p) hq Ψ g lt) u ↔ IsPBWWord (negOPE p q Ψ) lt u :=
  List.Pairwise.iff_of_mem fun hy hz => or_congr_left (coinvLt_iff_of_mem_glLetters hq lt (hu _ hy) (hu _ hz))

omit [IsStrictTotalOrder (Neg I q × ℤ) lt] in
/-- On words in the letters of `𝔞` that are not inverted, PBW order for the order of the coinvariants is PBW order for
`lt`. -/
theorem isPBWWord_coinvLt_iff_of_other {a : List (Neg I q × ℤ)} (ha : ∀ y ∈ a, y ∈ otherRootLetters (p := p) q g) :
    IsPBWWord (negOPE p q Ψ) (coinvLt (p := p) hq Ψ g lt) a ↔ IsPBWWord (negOPE p q Ψ) lt a :=
  List.Pairwise.iff_of_mem fun hy hz =>
    or_congr_left (coinvLt_iff_of_mem_otherRootLetters hq lt (ha _ hy) (ha _ hz))

/-- **The words `u e^k a` are in PBW order** for the order of the coinvariants, for words `u` in the letters of the
currents and `a` in the letters of `𝔞` that are not inverted, in PBW order for `lt`. -/
theorem isPBWWord_append_rootWord {u a : List (Neg I q × ℤ)} (hu : ∀ y ∈ u, y ∈ glLetters q)
    (hpu : IsPBWWord (negOPE p q Ψ) lt u) (ha : ∀ y ∈ a, y ∈ otherRootLetters (p := p) q g)
    (hpa : IsPBWWord (negOPE p q Ψ) lt a) (k : Fin (twistData p q Ψ hq g).length → ℕ) :
    IsPBWWord (negOPE p q Ψ) (coinvLt (p := p) hq Ψ g lt) (u ++ rootWord hq Ψ k ++ a) := by
  refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨(isPBWWord_coinvLt_iff_of_gl hq lt hu).mpr hpu,
    isPBWWord_rootWord hq lt k, fun x hx y hy => ?_⟩, (isPBWWord_coinvLt_iff_of_other hq lt ha).mpr hpa,
    fun x hx y hy => ?_⟩
  · -- the letters of the currents come before the letters of the twist
    obtain ⟨j, rfl⟩ := mem_rootWord hq Ψ hy
    refine Or.inl (Or.inl ?_)
    rw [coinvKey_of_mem_glLetters hq (hu x hx), coinvKey_twistLetter, Prod.Lex.toLex_lt_toLex]
    exact Or.inl zero_lt_one
  · -- the other letters of `𝔞` come last
    refine Or.inl (Or.inl ?_)
    rw [coinvKey_of_mem_otherRootLetters hq (ha y hy)]
    rcases List.mem_append.mp hx with hx | hx
    · rw [coinvKey_of_mem_glLetters hq (hu x hx), Prod.Lex.toLex_lt_toLex]
      exact Or.inl (by norm_num)
    · obtain ⟨j, rfl⟩ := mem_rootWord hq Ψ hx
      rw [coinvKey_twistLetter, Prod.Lex.toLex_lt_toLex]
      exact Or.inl (by norm_num)

/-- **Every word in the letters of `𝔟` in PBW order for the order of the coinvariants is a word `u e^k a`**, with
`u` in the letters of the currents and `a` in the letters of `𝔞` that are not inverted, both in PBW order for `lt`. -/
theorem exists_eq_append_rootWord {b : List (Neg I q × ℤ)} (hb : ∀ y ∈ b, y ∈ borelLetters q)
    (hpb : IsPBWWord (negOPE p q Ψ) (coinvLt (p := p) hq Ψ g lt) b) :
    ∃ (u : List (Neg I q × ℤ)) (k : Fin (twistData p q Ψ hq g).length → ℕ) (a : List (Neg I q × ℤ)),
      b = u ++ rootWord hq Ψ k ++ a ∧ ((∀ y ∈ u, y ∈ glLetters q) ∧ IsPBWWord (negOPE p q Ψ) lt u) ∧
        ((∀ y ∈ a, y ∈ otherRootLetters (p := p) q g) ∧ IsPBWWord (negOPE p q Ψ) lt a) := by
  classical
  have := isStrictTotalOrder_coinvLt (p := p) hq Ψ g lt
  have hu : ∀ y ∈ b.filter (fun y => decide (y ∈ glLetters q)), y ∈ glLetters q := fun y hy => by
    simpa using (List.mem_filter.mp hy).2
  have ha : ∀ y ∈ b.filter (fun y => decide (y ∈ otherRootLetters (p := p) q g)), y ∈ otherRootLetters (p := p) q g :=
    fun y hy => by simpa using (List.mem_filter.mp hy).2
  have hpu := (isPBWWord_coinvLt_iff_of_gl hq lt hu).mp (List.Pairwise.sublist List.filter_sublist hpb)
  have hpa := (isPBWWord_coinvLt_iff_of_other hq lt ha).mp (List.Pairwise.sublist List.filter_sublist hpb)
  refine ⟨_, fun j => b.count (twistLetter hq Ψ j), _, ?_, ⟨hu, hpu⟩, ⟨ha, hpa⟩⟩
  refine List.Perm.eq_of_pairwise (fun x y _ _ h1 h2 => ?_) hpb (isPBWWord_append_rootWord hq lt hu hpu ha hpa _) ?_
  · -- the condition of PBW words is antisymmetric
    rcases h1 with h1 | ⟨h1, -⟩
    · rcases h2 with h2 | ⟨h2, -⟩
      · exact absurd (IsTrans.trans _ _ _ h1 h2) (Std.Irrefl.irrefl _)
      · exact h2.symm
    · exact h1
  · -- the numbers of the letters agree
    rw [List.perm_iff_count]
    intro z
    rw [List.count_append, List.count_append]
    by_cases hzt : z ∈ Set.range (twistLetter (p := p) hq Ψ (g := g))
    · obtain ⟨j, rfl⟩ := hzt
      rw [count_rootWord, List.count_eq_zero_of_not_mem fun h => twistLetter_not_mem_glLetters hq Ψ g j (hu _ h),
        List.count_eq_zero_of_not_mem fun h => twistLetter_not_mem_otherRootLetters hq Ψ g j (ha _ h), zero_add,
        add_zero]
    · rw [List.count_eq_zero_of_not_mem fun h => hzt (mem_rootWord hq Ψ h), add_zero]
      by_cases hzg : z ∈ glLetters q
      · rw [List.count_filter (by simpa using hzg),
          List.count_eq_zero_of_not_mem fun h => not_mem_glLetters_of_mem_otherRootLetters g (ha _ h) hzg, add_zero]
      · rw [List.count_eq_zero_of_not_mem fun h => hzg (hu _ h), zero_add]
        by_cases hzo : z ∈ otherRootLetters (p := p) q g
        · rw [List.count_filter (by simpa using hzo)]
        · -- a letter of `b` is a letter of the currents, of the twist or of the other letters of `𝔞`
          have hzb : z ∉ b := fun h => by
            rcases mem_glLetters_or_mem_rootLetters (hb z h) with h' | h'
            · exact hzg h'
            · exact hzo (mem_otherRootLetters_of_mem_rootLetters hq Ψ g h' hzt)
          rw [List.count_eq_zero_of_not_mem hzb, List.count_eq_zero_of_not_mem fun h => hzo (ha _ h)]

omit [IsStrictTotalOrder (Neg I q × ℤ) lt] in
/-- **The words `u e^k a` determine `u`, `k` and `a`.** -/
theorem append_rootWord_inj {u u' a a' : List (Neg I q × ℤ)} {k k' : Fin (twistData p q Ψ hq g).length → ℕ}
    (hu : ∀ y ∈ u, y ∈ glLetters q) (hu' : ∀ y ∈ u', y ∈ glLetters q)
    (ha : ∀ y ∈ a, y ∈ otherRootLetters (p := p) q g) (ha' : ∀ y ∈ a', y ∈ otherRootLetters (p := p) q g)
    (h : u ++ rootWord hq Ψ k ++ a = u' ++ rootWord hq Ψ k' ++ a') : u = u' ∧ k = k' ∧ a = a' := by
  rw [List.append_assoc, List.append_assoc] at h
  -- the letters of the currents come first
  have hc : ∀ (k : Fin (twistData p q Ψ hq g).length → ℕ) (a : List (Neg I q × ℤ)),
      (∀ y ∈ a, y ∈ otherRootLetters (p := p) q g) → ∀ y ∈ rootWord hq Ψ k ++ a, y ∉ glLetters q :=
    fun k a ha y hy => by
      rcases List.mem_append.mp hy with hy | hy
      · obtain ⟨j, rfl⟩ := mem_rootWord hq Ψ hy
        exact twistLetter_not_mem_glLetters hq Ψ g j
      · exact not_mem_glLetters_of_mem_otherRootLetters g (ha y hy)
  obtain ⟨rfl, h2⟩ := append_eq_append_of_mem hu hu' (hc k a ha) (hc k' a' ha') h
  have hn : ∀ a : List (Neg I q × ℤ), (∀ y ∈ a, y ∈ otherRootLetters (p := p) q g) →
      ∀ y ∈ a, y ∉ Set.range (twistLetter (p := p) hq Ψ (g := g)) :=
    fun a ha y hy ⟨j, hj⟩ => twistLetter_not_mem_otherRootLetters hq Ψ g j (hj ▸ ha y hy)
  obtain ⟨rfl, rfl⟩ := rootWord_append_inj hq Ψ (hn a ha) (hn a' ha') h2
  exact ⟨rfl, rfl, rfl⟩

/-- **Every word in the letters of `𝔞` in PBW order for the order of the coinvariants is a word `e^k a`**, with `a` in
the letters of `𝔞` that are not inverted, in PBW order for `lt`. -/
theorem exists_eq_rootWord_append {b : List (Neg I q × ℤ)} (hb : ∀ y ∈ b, y ∈ rootLetters q)
    (hpb : IsPBWWord (negOPE p q Ψ) (coinvLt (p := p) hq Ψ g lt) b) :
    ∃ (k : Fin (twistData p q Ψ hq g).length → ℕ) (a : List (Neg I q × ℤ)), b = rootWord hq Ψ k ++ a ∧
      (∀ y ∈ a, y ∈ otherRootLetters (p := p) q g) ∧ IsPBWWord (negOPE p q Ψ) lt a := by
  obtain ⟨u, k, a, rfl, ⟨hu, -⟩, ha⟩ :=
    exists_eq_append_rootWord hq lt (fun y hy => rootLetters_subset (hb y hy)) hpb
  -- a word in the letters of `𝔞` contains no letter of the currents
  obtain rfl : u = [] := List.eq_nil_iff_forall_not_mem.mpr fun y hy =>
    not_mem_rootLetters_of_mem_glLetters (hu y hy) (hb y (by simp [hy]))
  exact ⟨k, a, by rw [List.nil_append], ha⟩

end Order

end W1Infinity.BRST.Hook
