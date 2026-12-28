module

public import W1Infinity.BRST.SpectralFlow.Twist.TwistAbsorptionCongruence
public import W1Infinity.BRST.SpectralFlow.Twist.TwistAbsorptionLists

/-!
# The leading monomials of the indices `(K, a, ω)`

Let `q = 0`, `g` a monotone flow, `α = g q`, and `F` the polynomials in the letters `biModes` of the two-sided table
with `k = 0`. For an index `(K, a, ω)` of `TwistIndex`, `ω = (s, j)`, the leading monomial of `Θ(e^{-(K+1)} a v_ω)` is
`m_j ⊗ f`, where `f` is the monomial of the list `indexLead` (`leadList` of `TwistAbsorptionMonomial` for the free
letters of `a` and of `s`): the renamed letters `y_b₍ₘ₊α₎` of the letters `Ê_{b,r₀}(m)` of `a` with `-m > α`, the free
letters of `s`, the even dual letters `x_j` with the multiplicities `K_j`, and the odd dual letters of the letters
`Ê_{c,r₀}(m)`, `-m ≤ α`, that do not occur in `a`.

* The free letters of a word (`freeLetters`) and **the multiplicities of the letters in the leading list**
  (`count_leadList_dualLetter`, `count_leadList_y`, `count_leadList_odd`, `count_leadList_free`), from which the index
  can be read off, are in `TwistAbsorptionLists`.
* `eq_of_perm_indexLead`: **two indices with the same letter `m_j` whose leading lists are permutations of each other
  are equal.**
* `exists_indexLead_perm`: **every list of letters of the table without repeated odd letters is, up to order, the
  leading list of an index**, for every letter `m_j`.
* `leadList_mem_table`, `count_indexLead_le_one`: the leading lists consist of letters of the table, and their odd
  letters are not repeated.
* `absWordRank_indexLead`: **the rank of the leading list** is the rank of `a` and `s` minus `|K| + N_odd`.

*Proofs.* The four parts of `leadList` consist of letters of four different kinds: letters `y`, free letters `t_s` and
`x_a₍₋w₋₁₎` with `w > α`, even dual letters and odd dual letters. The free letters of the creation operators are
pairwise different (`flowFree_inj`). So the multiplicities of the letters in the leading list determine the
multiplicities of the letters in `K`, `a` and `s`, and the words `a` and `s`, which are ordered, are determined by them.
Conversely a list of letters of the table gives the exponents `K` (the even dual letters), the word `a` (the letters `y`
and the odd dual letters that are absent, `smallKept`) and the word `s` (the free letters). A letter of `𝔞` that is not
inverted is either renamed (`-m > α`) or has a dual letter (`-m ≤ α`, then it is odd), so the lengths of the two parts
add up to the length of `a`.
-/

@[expose] public section

noncomputable section

universe u

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE
open scoped TensorProduct

variable {K : Type u} [Field K] [Algebra ℚ K] {I J : Type} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  {q : Fin n}

/-! ### The leading list of an index -/

section Index

variable (hq : (q : ℕ) = 0) (Ψ : K) (g : Fin n → ℕ) {γ' : Type} [LinearOrder γ'] (g' : Fin n → ℕ)
  (g₁ : Letter (Neg I q ⊕ J) → γ') (lt' : Neg I q × ℤ → Neg I q × ℤ → Prop)

/-- **The leading list of an index `(K, a, (s, j))`**: `leadList` for the exponents `K` of the inverted letters, the
free letters of `a` and the free letters of `s`. -/
def indexLead (i : TwistIndex (p := p) g hq Ψ lt' (freeWords K J p q Ψ g' g₁)) : List ((Fin n ⊕ (I ⊕ I)) × ℤ) :=
  leadList p (g q) (dualExp Ψ g (i.1 ∘ Fin.cast (length_negTwistData q Ψ hq g))) (freeLetters g i.2.1.1)
    (freeLetters g i.2.2.1.1)

variable {Ψ g g' g₁ lt'}

omit [Fintype I] [DecidableEq I] [Algebra ℚ K] in
/-- A creation operator that has a free letter for the flow `g' = g - c` also has one for the flow `g`. -/
theorem flowFree_ne_none_of_add {c : ℕ} (hgc : g = fun i => g' i + c) {x : Row n I × Row n I} {m : ℤ}
    (h : flowFree g' x m ≠ none) : flowFree g x m ≠ none := by
  have hfree : ∀ i, IsFreeMode g' i m → IsFreeMode g i m := fun i h' => by
    refine ⟨h'.1, fun hi => ?_⟩
    have := h'.2 hi
    rw [hgc]
    push_cast
    linarith
  obtain ⟨r | a, s | b⟩ := x <;> simp only [flowFree] at h ⊢
  · by_cases h1 : IsFreeMode g' r m
    · rw [ite_eq_left (hfree r h1)]
      exact Option.some_ne_none _
    · rw [ite_eq_right h1] at h
      exact absurd rfl h
  · by_cases h1 : IsFreeMode g' r m
    · rw [ite_eq_left (hfree r h1)]
      exact Option.some_ne_none _
    · rw [ite_eq_right h1] at h
      exact absurd rfl h
  · exact h
  · exact h

omit [Fintype I] [DecidableEq I] in
/-- **The free letters of the creation operators outside `𝔟`** are letters `t_s` or `x_a₍ₘ₎` with `-m - 1 > α`. -/
theorem flowFree_outside (hq : (q : ℕ) = 0) (hg : Monotone g) {y : Neg I q × ℤ} (hy0 : y.2 < 0)
    (hy : y ∉ borelLetters q) {z : (Fin n ⊕ (I ⊕ I)) × ℤ} (h : flowFree g y.1.1 y.2 = some z) :
    (∃ s, z.1 = .inl s) ∨ ∃ b, z.1 = .inr (.inl b) ∧ (g q : ℤ) < -z.2 - 1 := by
  obtain ⟨⟨⟨r, s⟩, hrs⟩, m⟩ := y
  rcases r with i | a
  · rcases s with j | b <;> simp only [flowFree] at h <;> split_ifs at h with h1 <;>
      obtain rfl := Option.some_injective _ h
    · exact Or.inl ⟨j, rfl⟩
    · have h2 := apply_le_of_val_eq_zero hq hg i
      have h3 := h1.1
      exact Or.inr ⟨b, rfl, by dsimp only; omega⟩
  · exfalso
    rcases s with j | b
    · have hj : j = q := Fin.ext (by
        change ((j : ℕ) : ℤ) - ((q : ℕ) : ℤ) ≤ 0 at hrs
        omega)
      subst hj
      exact hy ⟨hy0, a, Or.inr rfl⟩
    · exact hy ⟨hy0, a, Or.inl ⟨b, rfl⟩⟩

omit [Fintype I] [DecidableEq I] in
/-- The free letters of a word of `freeWords` are letters `t_s` or `x_a₍ₘ₎` with `-m - 1 > α`. -/
theorem freeLetters_outside (hq : (q : ℕ) = 0) (hg : Monotone g) {s : List (Neg I q × ℤ)}
    (hs : ∀ y ∈ s, y.2 < 0 ∧ y ∉ borelLetters q) : IsFreeList (g q) (freeLetters g s) := by
  intro z hz
  obtain ⟨y, hy, hyz⟩ := List.mem_filterMap.mp hz
  exact flowFree_outside hq hg (hs y hy).1 (hs y hy).2 hyz

omit [Fintype I] [DecidableEq I] in
/-- The free letters of the letters of `𝔞` that are not inverted are letters `y`. -/
theorem isYList_freeLetters (hq : (q : ℕ) = 0) {a : List (Neg I q × ℤ)}
    (ha : ∀ y ∈ a, y ∈ otherRootLetters (p := p) q g) : IsYList (freeLetters g a) := fun z hz => by
  obtain ⟨b, hb, -⟩ := freeLetters_root hq ha z hz
  exact ⟨b, hb⟩

omit [Fintype I] in
/-- **The renamed letters of the letters of `𝔞`**: the multiplicity of `y_b₍μ₎`, `μ < 0`, is the multiplicity of
`Ê_{b,r₀}(μ - α)` in `a`. -/
theorem count_bigRename_freeLetters (hq : (q : ℕ) = 0) {a : List (Neg I q × ℤ)}
    (ha : ∀ y ∈ a, y ∈ otherRootLetters (p := p) q g) (b : I) {μ : ℤ} (hμ : μ < 0) :
    ((freeLetters g a).filterMap (bigRename (g q))).count (.inr (.inr b), μ) =
      a.count (rootLetter q b (μ - g q)) := by
  rw [freeLetters, List.filterMap_filterMap, List.count_filterMap, List.count_eq_countP]
  refine List.countP_congr fun y hy => ?_
  obtain ⟨b', m, rfl, hm, -⟩ := mem_otherRootLetters_iff.mp (ha y hy)
  rw [flowFree_rootLetter hq b' hm, Option.bind_some]
  simp only [bigRename, beq_iff_eq]
  constructor
  · intro h
    split_ifs at h with h1
    simp only [Option.some.injEq, Prod.mk.injEq, Sum.inr.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    exact Prod.ext rfl (by dsimp only; omega)
  · intro h
    have h1 := congrArg Prod.snd h
    have h2 := congrArg (fun y : Neg I q × ℤ => y.1.1.1) h
    simp only [Sum.inr.injEq] at h1 h2
    subst h2
    rw [ite_eq_left (by omega)]
    simp only [Option.some.injEq, Prod.mk.injEq, true_and]
    omega

omit [Fintype I] [DecidableEq I] in
/-- **The dual letters of the letters of `𝔞`**: `x_c₍₋α₋ₘ₋₁₎`, `-m ≤ α`, is the dual letter of a free letter of `a` if
and only if `Ê_{c,r₀}(m)` occurs in `a`. -/
theorem mem_smallDual_freeLetters (hq : (q : ℕ) = 0) {a : List (Neg I q × ℤ)}
    (ha : ∀ y ∈ a, y ∈ otherRootLetters (p := p) q g) (c : I) {m : ℤ} (hm : m < 0) (hmα : -m ≤ (g q : ℤ)) :
    ((.inr (.inl c), -(g q : ℤ) - m - 1) : (Fin n ⊕ (I ⊕ I)) × ℤ) ∈
      (freeLetters g a).filterMap (smallDual (g q)) ↔ rootLetter q c m ∈ a := by
  rw [freeLetters, List.filterMap_filterMap, List.mem_filterMap]
  constructor
  · rintro ⟨y, hy, h⟩
    obtain ⟨b', m', rfl, hm', -⟩ := mem_otherRootLetters_iff.mp (ha y hy)
    rw [flowFree_rootLetter hq b' hm', Option.bind_some] at h
    simp only [smallDual] at h
    split_ifs at h with h1
    simp only [Option.some.injEq, Prod.mk.injEq, Sum.inr.injEq, Sum.inl.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    have : m' = m := by omega
    subst this
    exact hy
  · intro h
    refine ⟨_, h, ?_⟩
    rw [flowFree_rootLetter hq c hm, Option.bind_some]
    simp only [smallDual]
    rw [ite_eq_left hmα]

omit [Algebra ℚ K] in
/-- The parity of the letter `Ê_{b,r₀}` is the parity of `b`. -/
theorem par_rootLetter (Ψ : K) (b : I) (m : ℤ) : (negOPE p q Ψ).par (rootLetter q b m).1 = p b := by
  change p b + Parity.even = p b
  rcases p b <;> rfl

/-- The list of the inverted letters and the list of the twist data of `T(A)` have the same length. -/
theorem length_rootPairs_twistData (hq : (q : ℕ) = 0) (Ψ : K) (g : Fin n → ℕ) :
    (rootPairs p (g q)).length = (twistData p q Ψ hq g).length :=
  (length_rootPairs Ψ g).trans (length_negTwistData q Ψ hq g)

/-- **The leading list determines the index**: two indices with the same letter `m_j` whose leading lists are
permutations of each other are equal. The exponents `K` are the multiplicities of the even dual letters, the renamed
letters and the odd dual letters determine the word `a`, and the free letters determine the word `s`; words in PBW order
and the words of `freeWords` are determined by their letters. -/
theorem eq_of_perm_indexLead (hq : (q : ℕ) = 0) (hg : Monotone g) {c : ℕ} (hgc : g = fun i => g' i + c)
    (hg₁ : Function.Injective g₁) [IsStrictTotalOrder (Neg I q × ℤ) lt']
    {i i' : TwistIndex (p := p) g hq Ψ lt' (freeWords K J p q Ψ g' g₁)}
    (h : (indexLead hq Ψ g g' g₁ lt' i).Perm (indexLead hq Ψ g g' g₁ lt' i')) (hj : i.2.2.1.2 = i'.2.2.1.2) :
    i = i' := by
  obtain ⟨Kx, ⟨a, ha, hpbw⟩, ⟨⟨s, j⟩, hω⟩⟩ := i
  obtain ⟨Kx', ⟨a', ha', hpbw'⟩, ⟨⟨s', j'⟩, hω'⟩⟩ := i'
  simp only at hj
  subst hj
  have hY := isYList_freeLetters (p := p) (g := g) hq ha
  have hY' := isYList_freeLetters (p := p) (g := g) hq ha'
  have hS := freeLetters_outside hq hg (fun y hy => ⟨(hω.1 y hy).1, (hω.1 y hy).2.1⟩)
  have hS' := freeLetters_outside hq hg (fun y hy => ⟨(hω'.1 y hy).1, (hω'.1 y hy).2.1⟩)
  have hcount := List.perm_iff_count.mp h
  simp only [indexLead] at hcount
  -- the exponents
  have hK : Kx = Kx' := by
    funext j₀
    have e1 := hcount (dualLetter (n := n) p (g q) (Fin.cast (length_rootPairs_twistData hq Ψ g).symm j₀))
    rw [count_leadList_dualLetter _ _ hY hS, count_leadList_dualLetter _ _ hY' hS'] at e1
    have e2 : ∀ K₀ : Fin (twistData p q Ψ hq g).length → ℕ, dualExp Ψ g (K₀ ∘ Fin.cast (length_negTwistData q Ψ hq g))
        (Fin.cast (length_rootPairs_twistData hq Ψ g).symm j₀) = K₀ j₀ := fun K₀ => congrArg K₀ (Fin.ext rfl)
    rwa [e2, e2] at e1
  -- the words in the letters of `𝔞`
  have hR : ∀ y : Neg I q × ℤ, ¬((negOPE p q Ψ).par y.1 = Parity.odd ∧
      (lt' y y ∨ y = y ∧ (negOPE p q Ψ).par y.1 = Parity.even)) := fun y ⟨h1, h2⟩ => by
    rcases h2 with h2 | ⟨-, h2⟩
    · exact irrefl y h2
    · rw [h1] at h2
      exact absurd h2 (by decide)
  have ha_eq : a = a' := by
    refine List.Perm.eq_of_pairwise (fun x y _ _ hxy hyx => ?_) hpbw hpbw' (List.perm_iff_count.mpr fun y => ?_)
    · rcases hxy with h1 | ⟨h1, -⟩
      · rcases hyx with h2 | ⟨h2, -⟩
        · exact absurd h2 (asymm h1)
        · exact h2.symm
      · exact h1
    · by_cases hy : y ∈ otherRootLetters (p := p) q g
      · obtain ⟨b, m, rfl, hm, hb⟩ := mem_otherRootLetters_iff.mp hy
        by_cases hbig : (g q : ℤ) < -m
        · have e1 := hcount (.inr (.inr b), m + g q)
          rw [count_leadList_y _ _ hS, count_leadList_y _ _ hS', count_bigRename_freeLetters hq ha b (by omega),
            count_bigRename_freeLetters hq ha' b (by omega), add_sub_cancel_right] at e1
          exact e1
        · push Not at hbig
          have hodd : p b = Parity.odd := by
            rcases hpb : p b with _ | _
            · exact absurd (hb hpb) (by omega)
            · rfl
          have hdmem : ((.inr (.inl b), -(g q : ℤ) - m - 1) : (Fin n ⊕ (I ⊕ I)) × ℤ) ∈ oddDualWord n p (g q) := by
            refine List.mem_flatMap.mpr ⟨⟨b, hodd⟩, Finset.mem_toList.mpr (Finset.mem_univ _), ?_⟩
            refine List.mem_map.mpr ⟨(-m - 1).toNat, List.mem_range.mpr (by omega), ?_⟩
            simp only [dualMode]
            congr 1
            omega
          have e1 := hcount (.inr (.inl b), -(g q : ℤ) - m - 1)
          rw [count_leadList_odd _ _ hY hS hdmem, count_leadList_odd _ _ hY' hS' hdmem] at e1
          simp only [mem_smallDual_freeLetters hq ha b hm hbig, mem_smallDual_freeLetters hq ha' b hm hbig] at e1
          have hn : ¬(lt' (rootLetter q b m) (rootLetter q b m) ∨ rootLetter q b m = rootLetter q b m ∧
              (negOPE p q Ψ).par (rootLetter q b m).1 = Parity.even) := fun h' =>
            hR _ ⟨by rw [par_rootLetter, hodd], h'⟩
          have h1 := count_le_one_of_pairwise hn hpbw
          have h2 := count_le_one_of_pairwise hn hpbw'
          by_cases h3 : rootLetter q b m ∈ a <;> by_cases h4 : rootLetter q b m ∈ a'
          · have := List.count_pos_iff.mpr h3
            have := List.count_pos_iff.mpr h4
            omega
          · simp [h3, h4] at e1
          · simp [h3, h4] at e1
          · rw [List.count_eq_zero.mpr h3, List.count_eq_zero.mpr h4]
      · rw [List.count_eq_zero.mpr fun h' => hy (ha _ h'), List.count_eq_zero.mpr fun h' => hy (ha' _ h')]
  -- the words in the free letters outside `𝔟`
  have hs_eq : s = s' := by
    refine List.Perm.eq_of_pairwise (fun x y _ _ hxy hyx => ?_) (pairwise_outsideRel hg₁ hω.2)
      (pairwise_outsideRel hg₁ hω'.2) (List.perm_iff_count.mpr fun y => ?_)
    · simp only [OutsideRel, not_or, not_lt] at hxy hyx
      exact letter_inl_injective (G := Neg I q) (J := J) (hg₁ (le_antisymm hxy.1 hyx.1))
    · by_cases hy : y.2 < 0 ∧ y ∉ borelLetters q ∧ flowFree g' y.1.1 y.2 ≠ none
      · obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.mp (flowFree_ne_none_of_add hgc hy.2.2)
        have e1 := hcount z
        rw [count_leadList_free _ _ hY (flowFree_outside hq hg hy.1 hy.2.1 hz),
          count_leadList_free _ _ hY' (flowFree_outside hq hg hy.1 hy.2.1 hz), count_freeLetters hg hz,
          count_freeLetters hg hz] at e1
        exact e1
      · rw [List.count_eq_zero.mpr fun h' => hy (hω.1 y h'), List.count_eq_zero.mpr fun h' => hy (hω'.1 y h')]
  subst hK
  subst ha_eq
  subst hs_eq
  rfl

omit [Fintype I] [DecidableEq I] [Algebra ℚ K] in
/-- The flows `g` and `g' = g - c` have the same creation operators with free letters. -/
theorem flowFree_ne_none_iff_add {c : ℕ} (hgc : g = fun i => g' i + c) {x : Row n I × Row n I} {m : ℤ} :
    flowFree g' x m ≠ none ↔ flowFree g x m ≠ none := by
  refine ⟨flowFree_ne_none_of_add hgc, fun h => ?_⟩
  have hfree : ∀ i, IsFreeMode g i m → IsFreeMode g' i m := fun i h' => by
    refine ⟨h'.1, fun hi => ?_⟩
    have := h'.2 hi
    rw [hgc] at this
    push_cast at this
    linarith
  obtain ⟨r | a, s | b⟩ := x <;> simp only [flowFree] at h ⊢
  · by_cases h1 : IsFreeMode g r m
    · rw [ite_eq_left (hfree r h1)]
      exact Option.some_ne_none _
    · rw [ite_eq_right h1] at h
      exact absurd rfl h
  · by_cases h1 : IsFreeMode g r m
    · rw [ite_eq_left (hfree r h1)]
      exact Option.some_ne_none _
    · rw [ite_eq_right h1] at h
      exact absurd rfl h
  · exact h
  · exact h

omit [Fintype I] [DecidableEq I] in
/-- **Every letter `t_s` or `x_a₍ₘ₎`, `-m - 1 > α`, of the table is the free letter** of a creation operator outside
`𝔟`. -/
theorem exists_flowFree_outside (hq : (q : ℕ) = 0) {z : (Fin n ⊕ (I ⊕ I)) × ℤ}
    (hz : z ∈ biModes (k := 0) I g (rightFlow (flowDiagram g) n 0))
    (hz' : (∃ s, z.1 = .inl s) ∨ ∃ b, z.1 = .inr (.inl b) ∧ (g q : ℤ) < -z.2 - 1) :
    ∃ y : Neg I q × ℤ, y.2 < 0 ∧ y ∉ borelLetters q ∧ flowFree g y.1.1 y.2 = some z := by
  have hmem : z ∈ flowModes I g q := by
    obtain ⟨z1, μ⟩ := z
    rcases hz' with ⟨s, rfl⟩ | ⟨b, rfl, hb⟩
    · exact ⟨hz.1, fun r => by simpa [gap] using (mem_biModes_castAdd.mp hz).2 r⟩
    · refine ⟨hz.1, ?_, fun r => by simpa [gap] using hz.2 r⟩
      simp only [hq]
      push_cast
      simpa using hb
  obtain ⟨x, m, hx⟩ := exists_flowFree hmem
  refine ⟨(x, m), (flowFree_spec (p := fun _ : I => Parity.even) hx).1, fun hb => ?_, hx⟩
  obtain ⟨-, a, ⟨b, hab⟩ | hab⟩ := hb
  · change flowFree g x.1 m = some z at hx
    rw [hab] at hx
    simp [flowFree] at hx
  · change flowFree g x.1 m = some z at hx
    rw [hab] at hx
    simp only [flowFree] at hx
    split_ifs at hx
    obtain rfl := Option.some_injective _ hx
    rcases hz' with ⟨s, hs⟩ | ⟨b', hb', -⟩
    · simp at hs
    · simp at hb'

omit [Algebra ℚ K] in
/-- The free letter has the parity of its hatted current. -/
theorem linePar_flowFree (Ψ : K) {y : Neg I q × ℤ} {z : (Fin n ⊕ (I ⊕ I)) × ℤ} (h : flowFree g y.1.1 y.2 = some z) :
    linePar n p z.1 = (negOPE p q Ψ).par y.1 :=
  (flowFree_spec (p := p) h).2

omit [Algebra ℚ K] in
/-- **The letters of the leading list are letters of the table.** -/
theorem leadList_mem_table (hq : (q : ℕ) = 0) (hg : Monotone g) (k : Fin (rootPairs p (g q)).length → ℕ)
    {a s : List (Neg I q × ℤ)} (hY : IsYList (freeLetters g a)) :
    ∀ z ∈ leadList p (g q) k (freeLetters g a) (freeLetters g s),
      z ∈ biModes (k := 0) I g (rightFlow (flowDiagram g) n 0) := by
  intro z hz
  simp only [leadList, List.mem_append] at hz
  rcases hz with ((hz | hz) | hz) | hz
  · obtain ⟨z', hz', e⟩ := List.mem_filterMap.mp hz
    obtain ⟨b, hb⟩ := hY z' hz'
    simp only [bigRename] at e
    split_ifs at e with h
    obtain rfl := Option.some_injective _ e
    obtain ⟨z1, μ⟩ := z'
    simp only at hb h
    subst hb
    exact ⟨by dsimp only; omega, fun r => r.elim0⟩
  · obtain ⟨y, -, hy⟩ := List.mem_filterMap.mp hz
    exact flowFree_mem_table hg hy
  · obtain ⟨j, rfl⟩ := mem_dualList (g q) hz
    exact (dualLetter_table hq hg j).1
  · exact (mem_oddDualWord_table hq hg (List.mem_of_mem_filter hz)).1

variable (q) in
/-- The letter `Ê_{c,r₀}(m)` of `𝔞` of a dual letter `x_c₍₋α₋ₘ₋₁₎`, and nothing for the other letters. -/
def smallRoot (α : ℕ) (z : (Fin n ⊕ (I ⊕ I)) × ℤ) : Option (Neg I q × ℤ) :=
  Sum.elim (fun _ => none) (Sum.elim (fun c => some (rootLetter q c (-(α : ℤ) - z.2 - 1))) fun _ => none) z.1

variable (q) in
/-- **The letters `Ê_{c,r₀}(-m)` of `𝔞`, `c` odd, `1 ≤ m ≤ α`, whose dual letters do not occur in `N`.** -/
def smallKept (α : ℕ) (N : List ((Fin n ⊕ (I ⊕ I)) × ℤ)) : List (Neg I q × ℤ) :=
  (oddDualWord n p α).filterMap fun z => if z ∈ N then none else smallRoot q α z

omit [Algebra ℚ K] in
/-- The letters of `smallKept`. -/
theorem mem_smallKept {α : ℕ} {N : List ((Fin n ⊕ (I ⊕ I)) × ℤ)} {y : Neg I q × ℤ} :
    y ∈ smallKept (p := p) q α N ↔ ∃ b : I, p b = Parity.odd ∧ ∃ m : ℤ, m < 0 ∧ -m ≤ α ∧
      y = rootLetter q b m ∧ ((.inr (.inl b), -(α : ℤ) - m - 1) : (Fin n ⊕ (I ⊕ I)) × ℤ) ∉ N := by
  simp only [smallKept, List.mem_filterMap]
  constructor
  · rintro ⟨z, hz, h⟩
    obtain ⟨b, hzb, hb, hlt, hge⟩ := odd_of_mem_oddDualWord α hz
    obtain ⟨z1, μ⟩ := z
    simp only at hzb hlt hge
    subst hzb
    split_ifs at h with hN'
    simp only [smallRoot, Sum.elim_inr, Sum.elim_inl, Option.some.injEq] at h
    subst h
    refine ⟨b, hb, -(α : ℤ) - μ - 1, by omega, by omega, rfl, ?_⟩
    convert hN' using 3
    ring
  · rintro ⟨b, hb, m, hm, hmα, rfl, hN'⟩
    refine ⟨(.inr (.inl b), -(α : ℤ) - m - 1), ?_, ?_⟩
    · refine List.mem_flatMap.mpr ⟨⟨b, hb⟩, Finset.mem_toList.mpr (Finset.mem_univ _), ?_⟩
      refine List.mem_map.mpr ⟨(-m - 1).toNat, List.mem_range.mpr (by omega), ?_⟩
      simp only [dualMode]
      congr 1
      omega
    · rw [ite_eq_right hN']
      simp only [smallRoot, Sum.elim_inr, Sum.elim_inl, Option.some.injEq]
      exact Prod.ext rfl (by dsimp only; ring)

omit [Algebra ℚ K] in
/-- The list `smallKept` has no repeated letters. -/
theorem nodup_smallKept (α : ℕ) (N : List ((Fin n ⊕ (I ⊕ I)) × ℤ)) : (smallKept (p := p) q α N).Nodup := by
  refine (nodup_oddDualWord α).filterMap fun z z' y hz hz' => ?_
  by_cases h1 : z ∈ N
  · rw [ite_eq_left h1] at hz
    exact absurd hz (by simp)
  by_cases h2 : z' ∈ N
  · rw [ite_eq_left h2] at hz'
    exact absurd hz' (by simp)
  rw [ite_eq_right h1] at hz
  rw [ite_eq_right h2] at hz'
  obtain ⟨z1, μ⟩ := z
  obtain ⟨z1', μ'⟩ := z'
  rcases z1 with s1 | c | c
  · simp [smallRoot] at hz
  · rcases z1' with s1' | c' | c'
    · simp [smallRoot] at hz'
    · simp only [smallRoot, Sum.elim_inr, Sum.elim_inl, Option.mem_def, Option.some.injEq] at hz hz'
      subst hz
      have e1 := congrArg (fun y : Neg I q × ℤ => y.1.1.1) hz'
      have e2 := congrArg Prod.snd hz'
      simp only [Sum.inr.injEq] at e1 e2
      subst e1
      exact Prod.ext rfl (by dsimp only at e2 ⊢; omega)
    · simp [smallRoot] at hz'
  · simp [smallRoot] at hz

/-- **Every list of letters of the table without repeated odd letters is a leading list**, up to the order: for the
exponents `K` the multiplicities of the even dual letters, for `a` the sorted list of the letters of `𝔞` whose renamed
letters occur and of the letters `Ê_{c,r₀}(-m)`, `c` odd, `m ≤ α`, whose dual letters do not occur, and for `s` the
sorted list of the operators of the free letters. -/
theorem exists_indexLead_perm (hq : (q : ℕ) = 0) (hg : Monotone g) {c : ℕ} (hgc : g = fun i => g' i + c)
    [IsStrictTotalOrder (Neg I q × ℤ) lt'] {N : List ((Fin n ⊕ (I ⊕ I)) × ℤ)}
    (hN : ∀ z ∈ N, z ∈ biModes (k := 0) I g (rightFlow (flowDiagram g) n 0))
    (hodd : ∀ z, linePar n p z.1 = Parity.odd → N.count z ≤ 1) (j : J) :
    ∃ i : TwistIndex (p := p) g hq Ψ lt' (freeWords K J p q Ψ g' g₁), i.2.2.1.2 = j ∧
      (indexLead hq Ψ g g' g₁ lt' i).Perm N := by
  classical
  set α := g q
  -- the exponents
  let k' : Fin (rootPairs p α).length → ℕ := fun j₀ => N.count (dualLetter (n := n) p α j₀)
  let Kx : Fin (twistData p q Ψ hq g).length → ℕ := fun j₀ => k' (Fin.cast (length_rootPairs_twistData hq Ψ g).symm j₀)
  have hK : dualExp Ψ g (Kx ∘ Fin.cast (length_negTwistData q Ψ hq g)) = k' := funext fun j₀ =>
    congrArg k' (Fin.ext rfl)
  -- the letters of `𝔞`
  set unBig : (Fin n ⊕ (I ⊕ I)) × ℤ → Option (Neg I q × ℤ) := fun z =>
    Sum.elim (fun _ => none) (Sum.elim (fun _ => none) fun b => some (rootLetter q b (z.2 - α))) z.1 with hub
  set unFree : (Fin n ⊕ (I ⊕ I)) × ℤ → Option (Neg I q × ℤ) := fun z =>
    if h : ∃ y : Neg I q × ℤ, y.2 < 0 ∧ y ∉ borelLetters q ∧ flowFree g y.1.1 y.2 = some z then some h.choose
      else none with huf
  have hN0 : ∀ z ∈ N, z.2 < 0 := fun z hz => (hN z hz).1
  have hsmall : ∀ y, y ∈ smallKept (p := p) q α N ↔ ∃ b : I, p b = Parity.odd ∧ ∃ m : ℤ, m < 0 ∧ -m ≤ α ∧
      y = rootLetter q b m ∧ ((.inr (.inl b), -(α : ℤ) - m - 1) : (Fin n ⊕ (I ⊕ I)) × ℤ) ∉ N := fun y =>
    mem_smallKept
  have hub_spec : ∀ (x : (Fin n ⊕ (I ⊕ I)) × ℤ) (b : I) (m : ℤ),
      unBig x = some (rootLetter q b m) ↔ x = (.inr (.inr b), m + α) := by
    rintro ⟨x1, μ⟩ b m
    rcases x1 with s' | c | c
    · simp [hub]
    · simp [hub]
    · simp only [hub, Sum.elim_inr, Option.some.injEq]
      constructor
      · intro h
        have h1 := congrArg (fun y : Neg I q × ℤ => y.1.1.1) h
        have h2 := congrArg Prod.snd h
        simp only [Sum.inr.injEq] at h1 h2
        subst h1
        exact Prod.ext rfl (by dsimp only at h2 ⊢; omega)
      · intro h
        simp only [Prod.mk.injEq, Sum.inr.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact Prod.ext rfl (by dsimp only; omega)
  have huf_spec : ∀ x y, unFree x = some y → y.2 < 0 ∧ y ∉ borelLetters q ∧ flowFree g y.1.1 y.2 = some x := by
    intro x y h
    simp only [huf] at h
    split_ifs at h with h1
    obtain rfl := Option.some_injective _ h
    exact h1.choose_spec
  have huf_eq : ∀ x y, y.2 < 0 → y ∉ borelLetters q → flowFree g y.1.1 y.2 = some x →
      ∀ x', unFree x' = some y ↔ x' = x := by
    intro x y hy0 hyb hyx x'
    constructor
    · intro h
      have h1 := (huf_spec x' y h).2.2
      rw [hyx] at h1
      exact (Option.some_injective _ h1).symm
    · rintro rfl
      have hex : ∃ y : Neg I q × ℤ, y.2 < 0 ∧ y ∉ borelLetters q ∧ flowFree g y.1.1 y.2 = some x' :=
        ⟨y, hy0, hyb, hyx⟩
      simp only [huf, dite_eq_left hex]
      obtain ⟨h1, h2⟩ := flowFree_inj hg hex.choose_spec.2.2 hyx
      exact congrArg some (Prod.ext (Subtype.ext h1) h2)
  -- the counts of the letters of `𝔞` in `a₀`
  let a₀ := smallKept (p := p) q α N ++ N.filterMap unBig
  have hcount_big : ∀ (b : I) {m : ℤ}, (α : ℤ) < -m → a₀.count (rootLetter q b m) = N.count (.inr (.inr b), m + α) := by
    intro b m hm
    have h1 : (smallKept (p := p) q α N).count (rootLetter q b m) = 0 := List.count_eq_zero.mpr fun h => by
      obtain ⟨b', -, m', -, hm', e, -⟩ := (hsmall _).mp h
      have := congrArg Prod.snd e
      dsimp only at this
      omega
    rw [List.count_append, h1, zero_add]
    exact count_filterMap_eq unBig fun x _ => hub_spec x b m
  have hcount_small : ∀ (b : I) {m : ℤ}, 0 ≤ m + α →
      a₀.count (rootLetter q b m) = (smallKept (p := p) q α N).count (rootLetter q b m) := by
    intro b m hm
    rw [List.count_append, count_filterMap_eq_zero unBig fun x hx h => by
      rw [hub_spec] at h
      have := hN0 x hx
      rw [h] at this
      dsimp only at this
      omega, add_zero]
  -- the word `a`
  let Ra : Neg I q × ℤ → Neg I q × ℤ → Prop := fun x y => lt' x y ∨ x = y
  have : Std.Total Ra := ⟨fun x y => by
    rcases trichotomous_of lt' x y with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl h)⟩
  have : IsTrans (Neg I q × ℤ) Ra := ⟨fun x y z hxy hyz => by
    rcases hxy with h1 | rfl
    · rcases hyz with h2 | rfl
      · exact Or.inl (_root_.trans h1 h2)
      · exact Or.inl h1
    · exact hyz⟩
  set a := List.insertionSort Ra a₀ with ha_def
  have hpa : a.Perm a₀ := List.perm_insertionSort Ra a₀
  have ha_mem : ∀ y ∈ a, y ∈ otherRootLetters (p := p) q g := by
    intro y hy
    rcases List.mem_append.mp (hpa.mem_iff.mp hy) with hy | hy
    · obtain ⟨b, hb, m, hm, -, rfl, -⟩ := (hsmall _).mp hy
      exact mem_otherRootLetters_iff.mpr ⟨b, m, rfl, hm, fun h => absurd (hb.symm.trans h) (by decide)⟩
    · obtain ⟨x, hx, e⟩ := List.mem_filterMap.mp hy
      obtain ⟨x1, μ⟩ := x
      have hμ := hN0 _ hx
      rcases x1 with s' | c' | c'
      · simp [hub] at e
      · simp [hub] at e
      · simp only [hub, Sum.elim_inr, Option.some.injEq] at e
        subst e
        exact mem_otherRootLetters_iff.mpr ⟨c', μ - α, rfl, by dsimp only at hμ; omega, fun _ => by
          dsimp only at hμ; omega⟩
  have hodd_a : ∀ y ∈ a, (negOPE p q Ψ).par y.1 = Parity.odd → a.count y ≤ 1 := by
    intro y hy hodd'
    obtain ⟨b, m, rfl, hm, -⟩ := mem_otherRootLetters_iff.mp (ha_mem y hy)
    rw [hpa.count_eq]
    by_cases hbig : (α : ℤ) < -m
    · rw [hcount_big b hbig]
      refine hodd _ ?_
      rw [par_rootLetter] at hodd'
      exact hodd'
    · rw [hcount_small b (by omega)]
      exact List.nodup_iff_count_le_one.mp (nodup_smallKept α N) _
  have ha_pbw : IsPBWWord (negOPE p q Ψ) lt' a := by
    refine ((List.pairwise_insertionSort Ra a₀).and (pairwise_ne_of_count_le hodd_a)).imp fun {x y} h => ?_
    rcases h.1 with h1 | rfl
    · exact Or.inl h1
    · refine Or.inr ⟨rfl, ?_⟩
      rcases hx : (negOPE p q Ψ).par x.1 with _ | _
      · rfl
      · exact absurd hx (h.2 rfl)
  -- the word `s`
  let s₀ := N.filterMap unFree
  let Rs : Neg I q × ℤ → Neg I q × ℤ → Prop := fun x y =>
    g₁ (LinearOPE.letter (Sum.inl x.1) x.2 : Letter (Neg I q ⊕ J)) ≤ g₁ (LinearOPE.letter (Sum.inl y.1) y.2)
  have : Std.Total Rs := ⟨fun _ _ => le_total _ _⟩
  have : IsTrans (Neg I q × ℤ) Rs := ⟨fun _ _ _ => le_trans⟩
  set s' := List.insertionSort Rs s₀ with hs_def
  have hps : s'.Perm s₀ := List.perm_insertionSort Rs s₀
  have hs_mem : ∀ y ∈ s', y.2 < 0 ∧ y ∉ borelLetters q ∧ flowFree g y.1.1 y.2 ≠ none := by
    intro y hy
    obtain ⟨x, -, e⟩ := List.mem_filterMap.mp (hps.mem_iff.mp hy)
    obtain ⟨h1, h2, h3⟩ := huf_spec x y e
    exact ⟨h1, h2, by rw [h3]; exact Option.some_ne_none _⟩
  have hodd_s : ∀ y ∈ s', (negOPE p q Ψ).par y.1 = Parity.odd → s'.count y ≤ 1 := by
    intro y hy hodd'
    obtain ⟨x, -, e⟩ := List.mem_filterMap.mp (hps.mem_iff.mp hy)
    obtain ⟨h1, h2, h3⟩ := huf_spec x y e
    rw [hps.count_eq, count_filterMap_eq unFree fun x' _ => huf_eq x y h1 h2 h3 x']
    exact hodd x (by rw [linePar_flowFree Ψ h3]; exact hodd')
  have hω : ((s', j) : List (Neg I q × ℤ) × J) ∈ freeWords K J p q Ψ g' g₁ := by
    refine ⟨fun y hy => ⟨(hs_mem y hy).1, (hs_mem y hy).2.1, (flowFree_ne_none_iff_add hgc).mpr (hs_mem y hy).2.2⟩,
      List.Pairwise.isChain ?_⟩
    refine ((List.pairwise_insertionSort Rs s₀).and (pairwise_ne_of_count_le hodd_s)).imp fun {x y} h => ?_
    simp only [OutsideRel, not_or, not_lt, not_and]
    exact ⟨h.1, h.2⟩
  -- the index and its leading list
  refine ⟨(Kx, ⟨a, ha_mem, ha_pbw⟩, ⟨(s', j), hω⟩), rfl, ?_⟩
  have hY := isYList_freeLetters (p := p) (g := g) hq ha_mem
  have hS := freeLetters_outside hq hg (fun y hy => ⟨(hs_mem y hy).1, (hs_mem y hy).2.1⟩)
  refine List.perm_iff_count.mpr fun z => ?_
  change (leadList p α (dualExp Ψ g (Kx ∘ Fin.cast (length_negTwistData q Ψ hq g))) (freeLetters g a)
    (freeLetters g s')).count z = N.count z
  rw [hK]
  by_cases hzT : z ∈ biModes (k := 0) I g (rightFlow (flowDiagram g) n 0)
  swap
  · rw [List.count_eq_zero.mpr fun h => hzT (leadList_mem_table hq hg k' hY z h),
      List.count_eq_zero.mpr fun h => hzT (hN z h)]
  obtain ⟨z1, μ⟩ := z
  have hμ : μ < 0 := hzT.1
  rcases z1 with s1 | b | b
  · -- a letter `t`
    obtain ⟨y, hy0, hyb, hyz⟩ := exists_flowFree_outside hq hzT (Or.inl ⟨s1, rfl⟩)
    rw [count_leadList_free _ _ hY (Or.inl ⟨s1, rfl⟩), count_freeLetters hg hyz, hps.count_eq,
      count_filterMap_eq unFree fun x' _ => huf_eq _ y hy0 hyb hyz x']
  · by_cases hbig : (α : ℤ) < -μ - 1
    · -- a letter `x_b` that is not a dual letter
      obtain ⟨y, hy0, hyb, hyz⟩ := exists_flowFree_outside hq hzT (Or.inr ⟨b, rfl, hbig⟩)
      rw [count_leadList_free _ _ hY (Or.inr ⟨b, rfl, hbig⟩), count_freeLetters hg hyz, hps.count_eq,
        count_filterMap_eq unFree fun x' _ => huf_eq _ y hy0 hyb hyz x']
    · -- a dual letter
      have hne : -μ - 1 ≠ (α : ℤ) := by
        have h1 := hzT.2 q
        simp only [gap, hq] at h1
        push_cast at h1
        simpa using h1
      have hlt : -μ - 1 < (α : ℤ) := lt_of_le_of_ne (not_lt.mp hbig) hne
      rcases hpb : p b with _ | _
      · -- an even dual letter
        obtain ⟨j₀, hj₀⟩ := List.mem_iff_get.mp ((mem_rootPairs (p := p) (α := α)
          (x := (⟨b, hpb⟩, (α + μ + 1 : ℤ).toNat))).mpr ⟨by omega, by omega⟩)
        have hz : ((.inr (.inl b), μ) : (Fin n ⊕ (I ⊕ I)) × ℤ) = dualLetter (n := n) p α j₀ := by
          simp only [dualLetter, hj₀, dualMode]
          exact Prod.ext rfl (by dsimp only; omega)
        rw [hz, count_leadList_dualLetter _ _ hY hS]
      · -- an odd dual letter
        have hmem : ((.inr (.inl b), μ) : (Fin n ⊕ (I ⊕ I)) × ℤ) ∈ oddDualWord n p α := by
          refine List.mem_flatMap.mpr ⟨⟨b, hpb⟩, Finset.mem_toList.mpr (Finset.mem_univ _), ?_⟩
          refine List.mem_map.mpr ⟨(α + μ : ℤ).toNat, List.mem_range.mpr (by omega), ?_⟩
          simp only [dualMode]
          exact Prod.ext rfl (by dsimp only; omega)
        have hiff := mem_smallDual_freeLetters hq ha_mem b (m := -(α : ℤ) - μ - 1) (by omega) (by omega)
        rw [show -(α : ℤ) - (-(α : ℤ) - μ - 1) - 1 = μ by ring] at hiff
        rw [count_leadList_odd _ _ hY hS hmem]
        simp only [hiff]
        have hnb : rootLetter q b (-(α : ℤ) - μ - 1) ∉ N.filterMap unBig := fun h => by
          obtain ⟨x, hx, e⟩ := List.mem_filterMap.mp h
          rw [hub_spec] at e
          have := hN0 x hx
          rw [e] at this
          dsimp only at this
          omega
        have hdual : ((.inr (.inl b), -(α : ℤ) - (-(α : ℤ) - μ - 1) - 1) : (Fin n ⊕ (I ⊕ I)) × ℤ) =
            (.inr (.inl b), μ) :=
          Prod.ext rfl (by dsimp only; ring)
        by_cases hzN : ((.inr (.inl b), μ) : (Fin n ⊕ (I ⊕ I)) × ℤ) ∈ N
        · have h1 : rootLetter q b (-(α : ℤ) - μ - 1) ∉ a := fun h => by
            rcases List.mem_append.mp (hpa.mem_iff.mp h) with h | h
            · obtain ⟨b', -, m', -, -, e, hN'⟩ := (hsmall _).mp h
              have e1 := congrArg (fun y : Neg I q × ℤ => y.1.1.1) e
              have e2 := congrArg Prod.snd e
              simp only [Sum.inr.injEq] at e1 e2
              subst e1
              rw [← e2, hdual] at hN'
              exact hN' hzN
            · exact hnb h
          rw [ite_eq_right h1]
          have h2 := hodd ((.inr (.inl b), μ) : (Fin n ⊕ (I ⊕ I)) × ℤ) ((linePar_inr_inl (n := n) b).trans hpb)
          have h3 := List.count_pos_iff.mpr hzN
          omega
        · have h1 : rootLetter q b (-(α : ℤ) - μ - 1) ∈ a := by
            refine hpa.mem_iff.mpr (List.mem_append_left _ ((hsmall _).mpr ⟨b, hpb, _, by omega, by omega, rfl, ?_⟩))
            rw [hdual]
            exact hzN
          rw [ite_eq_left h1, List.count_eq_zero.mpr hzN]
  · -- a letter `y_b`
    rw [count_leadList_y _ _ hS, count_bigRename_freeLetters hq ha_mem b hμ, hpa.count_eq,
      hcount_big b (by omega), sub_add_cancel]

/-- **The leading list has no repeated odd letters**: the odd letters `y` come from the odd letters of `a`, which occur
at most once in a word in PBW order, the odd free letters from the odd letters of `s`, which occur at most once in a
word of `freeWords`, and the odd dual letters occur at most once. -/
theorem count_indexLead_le_one (hq : (q : ℕ) = 0) (hg : Monotone g) (hg₁ : Function.Injective g₁)
    [IsStrictTotalOrder (Neg I q × ℤ) lt'] (i : TwistIndex (p := p) g hq Ψ lt' (freeWords K J p q Ψ g' g₁))
    {z : (Fin n ⊕ (I ⊕ I)) × ℤ} (hz : linePar n p z.1 = Parity.odd) : (indexLead hq Ψ g g' g₁ lt' i).count z ≤ 1 := by
  obtain ⟨Kx, ⟨a, ha, hpbw⟩, ⟨⟨s, j⟩, hω⟩⟩ := i
  have hY := isYList_freeLetters (p := p) (g := g) hq ha
  have hS := freeLetters_outside hq hg (fun y hy => ⟨(hω.1 y hy).1, (hω.1 y hy).2.1⟩)
  change (leadList p (g q) _ (freeLetters g a) (freeLetters g s)).count z ≤ 1
  by_cases hzT : z ∈ biModes (k := 0) I g (rightFlow (flowDiagram g) n 0)
  swap
  · rw [List.count_eq_zero.mpr fun h => hzT (leadList_mem_table hq hg _ hY z h)]
    exact Nat.zero_le _
  obtain ⟨z1, μ⟩ := z
  have hμ : μ < 0 := hzT.1
  rcases z1 with s1 | b | b
  · exact absurd hz (by simp)
  · by_cases hbig : (g q : ℤ) < -μ - 1
    · obtain ⟨y, hy0, hyb, hyz⟩ := exists_flowFree_outside hq hzT (Or.inr ⟨b, rfl, hbig⟩)
      rw [count_leadList_free _ _ hY (Or.inr ⟨b, rfl, hbig⟩), count_freeLetters hg hyz]
      refine count_le_one_of_pairwise (fun h => ?_) (pairwise_outsideRel hg₁ hω.2)
      simp only [OutsideRel, not_or, not_lt, not_and, forall_const] at h
      exact h.2 (by rw [← linePar_flowFree Ψ hyz]; exact hz)
    · have hmem : ((.inr (.inl b), μ) : (Fin n ⊕ (I ⊕ I)) × ℤ) ∈ oddDualWord n p (g q) := by
        have hne : -μ - 1 ≠ (g q : ℤ) := by
          have h1 := hzT.2 q
          simp only [gap, hq] at h1
          push_cast at h1
          simpa using h1
        have hb : p b = Parity.odd := hz
        refine List.mem_flatMap.mpr ⟨⟨b, hb⟩, Finset.mem_toList.mpr (Finset.mem_univ _), ?_⟩
        refine List.mem_map.mpr ⟨(g q + μ : ℤ).toNat, List.mem_range.mpr (by omega), ?_⟩
        simp only [dualMode]
        exact Prod.ext rfl (by dsimp only; omega)
      rw [count_leadList_odd _ _ hY hS hmem]
      split_ifs <;> omega
  · rw [count_leadList_y _ _ hS, count_bigRename_freeLetters hq ha b hμ]
    refine count_le_one_of_pairwise (fun h => ?_) hpbw
    rcases h with h | ⟨-, h⟩
    · exact irrefl _ h
    · rw [par_rootLetter] at h
      have hb : p b = Parity.odd := hz
      rw [hb] at h
      exact absurd h (by decide)

omit [Fintype I] [DecidableEq I] in
/-- A word whose letters have the rank `1` has its length as its rank. -/
theorem absWordRank_of_forall_eq {L : List ((Fin n ⊕ (I ⊕ I)) × ℤ)} (h : ∀ z ∈ L, absLetterRank q g z = 1) :
    absWordRank q g L = L.length := by
  induction L with
  | nil => rfl
  | cons z L ih =>
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.mp h
    rw [absWordRank_cons, h1, ih h2, List.length_cons]
    push_cast
    ring

omit [Fintype I] [DecidableEq I] in
/-- The renamed letters and the dual letters of a list of letters `y_b₍ₘ₎` with `m < 0` together are as many as the
letters. -/
theorem length_bigRename_add_smallDual (α : ℕ) :
    ∀ {Y : List ((Fin n ⊕ (I ⊕ I)) × ℤ)}, IsYList Y →
      (Y.filterMap (bigRename α)).length + (Y.filterMap (smallDual α)).length = Y.length
  | [], _ => rfl
  | z :: Y, h => by
    obtain ⟨hz, hY⟩ := List.forall_mem_cons.mp h
    obtain ⟨b, hb⟩ := hz
    have ih := length_bigRename_add_smallDual α hY
    obtain ⟨z1, μ⟩ := z
    simp only at hb
    subst hb
    by_cases h1 : (α : ℤ) < -μ
    · have e1 : bigRename α ((.inr (.inr b), μ) : (Fin n ⊕ (I ⊕ I)) × ℤ) = some (.inr (.inr b), μ + α) := by
        simp only [bigRename]
        rw [ite_eq_left h1]
      have e2 : smallDual α ((.inr (.inr b), μ) : (Fin n ⊕ (I ⊕ I)) × ℤ) = none := by
        simp only [smallDual]
        rw [ite_eq_right (by omega)]
      simp only [List.filterMap_cons, e1, e2, List.length_cons]
      omega
    · have e1 : bigRename α ((.inr (.inr b), μ) : (Fin n ⊕ (I ⊕ I)) × ℤ) = none := by
        simp only [bigRename]
        rw [ite_eq_right h1]
      have e2 : smallDual α ((.inr (.inr b), μ) : (Fin n ⊕ (I ⊕ I)) × ℤ) = some (.inr (.inl b), -(α : ℤ) - μ - 1) := by
        simp only [smallDual]
        rw [ite_eq_left (by omega)]
      simp only [List.filterMap_cons, e1, e2, List.length_cons]
      omega

omit [Fintype I] [DecidableEq I] in
/-- The letters of `𝔞` have the rank `1`, so a word in them has its length as its rank. -/
theorem wordRank_of_root (hq : (q : ℕ) = 0) : ∀ {a : List (Neg I q × ℤ)},
    (∀ y ∈ a, y ∈ otherRootLetters (p := p) q g) → wordRank (fun x => flowRank I q (.inl x)) a = a.length
  | [], _ => rfl
  | y :: a, ha => by
    obtain ⟨hy, ha'⟩ := List.forall_mem_cons.mp ha
    obtain ⟨b, m, rfl, -, -⟩ := mem_otherRootLetters_iff.mp hy
    rw [wordRank_cons, wordRank_of_root hq ha', flowRank_root_eq_one (a := b) hq rfl, List.length_cons]
    ring

omit [Algebra ℚ K] in
/-- **The dual letters of the letters of `a` of the modes `≤ α` are not repeated**: these letters of `a` are odd, and
the odd letters of a word in PBW order are not repeated. -/
theorem nodup_smallDual_freeLetters (hq : (q : ℕ) = 0) [IsStrictTotalOrder (Neg I q × ℤ) lt']
    {a : List (Neg I q × ℤ)} (ha : ∀ y ∈ a, y ∈ otherRootLetters (p := p) q g)
    (hpbw : IsPBWWord (negOPE p q Ψ) lt' a) : ((freeLetters g a).filterMap (smallDual (g q))).Nodup := by
  set sd := (freeLetters g a).filterMap (smallDual (g q)) with hsd
  refine List.nodup_iff_count_le_one.mpr fun d => ?_
  by_cases hd : d ∈ sd
  · obtain ⟨z, hz, e⟩ := List.mem_filterMap.mp hd
    obtain ⟨y, hy, hyz⟩ := List.mem_filterMap.mp hz
    obtain ⟨b, m, rfl, hm, hb⟩ := mem_otherRootLetters_iff.mp (ha y hy)
    rw [flowFree_rootLetter hq b hm] at hyz
    obtain rfl := Option.some_injective _ hyz
    simp only [smallDual] at e
    split_ifs at e with hmα
    obtain rfl := Option.some_injective _ e
    have hodd : p b = Parity.odd := by
      rcases hpb : p b with _ | _
      · exact absurd (hb hpb) (by omega)
      · rfl
    have hcount : sd.count ((.inr (.inl b), -(g q : ℤ) - m - 1)) = a.count (rootLetter q b m) := by
      rw [hsd, freeLetters, List.filterMap_filterMap]
      refine count_filterMap_eq _ fun y' hy' => ?_
      obtain ⟨b', m', rfl, hm', -⟩ := mem_otherRootLetters_iff.mp (ha y' hy')
      rw [flowFree_rootLetter hq b' hm', Option.bind_some]
      simp only [smallDual]
      constructor
      · intro h
        split_ifs at h with h1
        simp only [Option.some.injEq, Prod.mk.injEq, Sum.inr.injEq, Sum.inl.injEq] at h
        obtain ⟨rfl, h2⟩ := h
        exact Prod.ext rfl (by dsimp only; omega)
      · intro h
        have e1 := congrArg (fun y : Neg I q × ℤ => y.1.1.1) h
        have e2 := congrArg Prod.snd h
        simp only [Sum.inr.injEq] at e1 e2
        subst e1
        rw [ite_eq_left (by omega)]
        simp only [Option.some.injEq, Prod.mk.injEq, true_and]
        omega
    rw [hcount]
    refine count_le_one_of_pairwise (fun h => ?_) hpbw
    rcases h with h | ⟨-, h⟩
    · exact irrefl _ h
    · rw [par_rootLetter, hodd] at h
      exact absurd h (by decide)
  · rw [List.count_eq_zero.mpr hd]
    exact Nat.zero_le _

/-- **The rank of the leading list**: the rank of `a` and of `s` minus `|K| + N_odd`. -/
theorem absWordRank_indexLead (hq : (q : ℕ) = 0) (hg : Monotone g) {c : ℕ} (hgc : g = fun i => g' i + c)
    [IsStrictTotalOrder (Neg I q × ℤ) lt'] (i : TwistIndex (p := p) g hq Ψ lt' (freeWords K J p q Ψ g' g₁)) :
    absWordRank q g (indexLead hq Ψ g g' g₁ lt' i) = (wordRank (fun x => flowRank I q (.inl x)) i.2.1.1 : ℤ) +
      wordRank (fun x => flowRank I q (.inl x)) i.2.2.1.1 -
        ∑ j, ((i.1 ∘ Fin.cast (length_negTwistData q Ψ hq g)) j : ℤ) - (oddDualWord n p (g q)).length := by
  obtain ⟨Kx, ⟨a, ha, hpbw⟩, ⟨⟨s, j⟩, hω⟩⟩ := i
  obtain ⟨k, hk⟩ : ∃ k, k = dualExp Ψ g (Kx ∘ Fin.cast (length_negTwistData q Ψ hq g)) := ⟨_, rfl⟩
  have hY := isYList_freeLetters (p := p) (g := g) hq ha
  change absWordRank q g (leadList p (g q) (dualExp Ψ g (Kx ∘ Fin.cast (length_negTwistData q Ψ hq g)))
    (freeLetters g a) (freeLetters g s)) = _
  rw [← hk]
  simp only [leadList, absWordRank_append]
  -- the renamed letters have the rank `1`
  have h1 : absWordRank q g ((freeLetters g a).filterMap (bigRename (g q))) =
      ((freeLetters g a).filterMap (bigRename (g q))).length := by
    have : ∀ z ∈ (freeLetters g a).filterMap (bigRename (g q)), absLetterRank q g z = 1 := by
      intro z hz
      obtain ⟨z', hz', e⟩ := List.mem_filterMap.mp hz
      obtain ⟨b, hb⟩ := hY z' hz'
      simp only [bigRename] at e
      split_ifs at e with h
      obtain rfl := Option.some_injective _ e
      obtain ⟨z1, μ⟩ := z'
      simp only at hb h
      subst hb
      have hf : flowFree g (rootLetter q b (μ + g q)).1.1 (rootLetter q b (μ + g q)).2 =
          some (.inr (.inr b), μ + g q) :=
        flowFree_rootLetter hq b (by omega)
      rw [absLetterRank_of_flowFree hg hf]
      simp only [flowRank, hq]
      rfl
    exact absWordRank_of_forall_eq this
  -- the free letters have the ranks of their operators
  have h2 : ∀ s' : List (Neg I q × ℤ), (∀ y ∈ s', flowFree g y.1.1 y.2 ≠ none) →
      absWordRank q g (freeLetters g s') = wordRank (fun x => flowRank I q (.inl x)) s' := by
    intro s'
    induction s' with
    | nil => intro _; rfl
    | cons y s' ih =>
      intro hs'
      obtain ⟨hy, hs''⟩ := List.forall_mem_cons.mp hs'
      obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.mp hy
      have e : freeLetters g (y :: s') = z :: freeLetters g s' := by
        simp only [freeLetters, List.filterMap_cons, hz]
      rw [e, absWordRank_cons, absLetterRank_of_flowFree hg hz, ih hs'', wordRank_cons]
      push_cast
      ring
  have hs_free : ∀ y ∈ s, flowFree g y.1.1 y.2 ≠ none := fun y hy => flowFree_ne_none_of_add hgc (hω.1 y hy).2.2
  -- the even dual letters
  have h3 := absWordRank_dualList hq hg k
  -- the odd dual letters
  set sd := (freeLetters g a).filterMap (smallDual (g q)) with hsd
  have hsd_nodup : sd.Nodup := nodup_smallDual_freeLetters hq ha hpbw
  have hsd_sub : ∀ d ∈ sd, d ∈ oddDualWord n p (g q) := by
    intro d hd
    obtain ⟨z, hz, e⟩ := List.mem_filterMap.mp hd
    obtain ⟨y, hy, hyz⟩ := List.mem_filterMap.mp hz
    obtain ⟨b, m, rfl, hm, hb⟩ := mem_otherRootLetters_iff.mp (ha y hy)
    rw [flowFree_rootLetter hq b hm] at hyz
    obtain rfl := Option.some_injective _ hyz
    simp only [smallDual] at e
    split_ifs at e with hmα
    obtain rfl := Option.some_injective _ e
    have hodd : p b = Parity.odd := by
      rcases hpb : p b with _ | _
      · exact absurd (hb hpb) (by omega)
      · rfl
    refine List.mem_flatMap.mpr ⟨⟨b, hodd⟩, Finset.mem_toList.mpr (Finset.mem_univ _), ?_⟩
    refine List.mem_map.mpr ⟨(-m - 1).toNat, List.mem_range.mpr (by omega), ?_⟩
    simp only [dualMode]
    exact Prod.ext rfl (by dsimp only; omega)
  have h4 : absWordRank q g ((oddDualWord n p (g q)).filter fun z => decide (z ∉ sd)) =
      -(((oddDualWord n p (g q)).length : ℤ) - sd.length) := by
    rw [absWordRank_of_forall fun z hz => (mem_oddDualWord_table hq hg (List.mem_of_mem_filter hz)).2]
    have hlen := List.length_eq_length_filter_add (l := oddDualWord n p (g q)) fun z => decide (z ∉ sd)
    have hperm : ((oddDualWord n p (g q)).filter fun z => !decide (z ∉ sd)).Perm sd := by
      refine (List.perm_ext_iff_of_nodup ((nodup_oddDualWord (g q)).filter _) hsd_nodup).mpr fun d => ?_
      simp only [List.mem_filter, decide_not, Bool.not_not, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨hsd_sub d h, h⟩⟩
    rw [hperm.length_eq] at hlen
    omega
  -- the letters of `a`
  have h5 : (wordRank (fun x => flowRank I q (.inl x)) a : ℤ) = (freeLetters g a).length := by
    have e1 := wordRank_of_root (p := p) hq ha
    have e2 : (freeLetters g a).length = a.length := by
      rw [freeLetters, List.length_filterMap_eq_countP, List.countP_eq_length]
      intro y hy
      obtain ⟨b, m, rfl, hm, -⟩ := mem_otherRootLetters_iff.mp (ha y hy)
      rw [flowFree_rootLetter hq b hm]
      rfl
    rw [e1, e2]
  have h6 := length_bigRename_add_smallDual (g q) hY
  have hsum : ∑ j, (k j : ℤ) = ∑ j, ((Kx ∘ Fin.cast (length_negTwistData q Ψ hq g)) j : ℤ) := by
    rw [hk, sum_dualExp]
  rw [h1, h2 s hs_free, h3, h4, hsum, h5, hsd]
  rw [← h6]
  push_cast
  ring

end Index

end W1Infinity.BRST.Hook
