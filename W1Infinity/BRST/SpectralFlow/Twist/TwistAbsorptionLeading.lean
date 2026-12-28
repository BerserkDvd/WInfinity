module

public import W1Infinity.BRST.SpectralFlow.Twist.TwistAbsorptionNormal

/-!
# The leading terms of the vectors `Θ(e^{-(K+1)} a v_ω)`

Let `q = 0`, `g` a flow with `IsFlowShape q g`, `α = g q`, `ρ` finite dimensional, and `Θ = absorptionMap` the leading
map of the twist `T(V)` of the affine algebra of `𝔭` with the letters, for an order of the letters by blocks. Let
`g = g' + c`, and let `v_ω` be vectors of `V`, one for every word `ω = (s, j)` in the free letters outside `𝔟`
(`freeWords`), that differ from the words `s m_j₍₋₁₎|0⟩` by vectors of smaller rank. `F` consists of the
polynomials in the letters `biModes` of the two-sided table with `k = 0`.

* `absorptionMap_wordOp_leading`: **the leading term of `Θ(e^{-(K+1)} a v_ω)`**: it is a nonzero multiple of a
  monomial `m_j ⊗ L`, where `L` is a permutation of the leading list `leadList` of `(K, a, ω)`, plus an element of
  `ρ ⊗ F` of rank smaller than `rank(a) + rank(s) + rank(m_j) - |K| - N_odd`.
* `exists_absorptionMap_leading`: **the vectors `Θ(e^{-(K+1)} a v_ω)` are unitriangular against a basis of
  monomials of `ρ ⊗ F`.** There are a basis `b` of `ρ ⊗ F` by joint eigenvectors of the energy `modeEnergy` and of
  the charge `∑_a lineOp (a, a)`, an integer rank on its vectors, nonzero numbers `u` and a bijection `σ` from the
  indices `(K, a, ω)` of `TwistIndex` to the vectors of the basis, such that `Θ(e^{-(K+1)} a v_ω)` is
  `u(K, a, ω) b(σ(K, a, ω))` plus a combination of vectors of the basis of smaller rank. With
  `TwistAbsorptionTriangular` this gives the basis property `absorptionMap_basis`.

*Proofs.* The basis consists of the monomials `m_j ⊗ f`, `f` a normal word in the letters `biModes`
(`TwistAbsorptionNormal`); their weights and charges are the sums over the letters. The rank of a monomial is the sum of
the ranks of its letters, where the dual letters of the inverted letters have the rank `-1` (`absWordRank`). The map
`Θ_K = Θ(e^{-(K+1)} ·)` lowers the rank by `|K| + N_odd` (`absorptionMap_negDiv_mem`). Write `v_ω` as the word `s m_j`
plus a vector of smaller rank; the second part contributes only terms of smaller rank. The word `a s m_j` is, up to a
sign and terms of smaller rank, a word ordered by blocks; such a word lies in `negNa`, where `Θ_K = Λ_K θ`
(`absorptionMap_negDiv_of_mem`). The leading part `θ(a s m_j)` is `± m_j ⊗ a s` up to terms of smaller rank
(`flowLeading_negWordOp`), and `Λ_K(m_j ⊗ a s)` is a nonzero multiple of `m_j ⊗ L`, `L` a permutation of the leading
list (`dualSubst_word_eq`). The map from the indices `(K, a, ω)` to the normal words of the leading lists is a bijection
onto the monomials (`eq_of_perm_indexLead`, `exists_indexLead_perm`), and the rank of the leading list is
`rank(a) + rank(s) - |K| - N_odd` (`absWordRank_indexLead`).
-/

@[expose] public section

noncomputable section

universe u

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE
open scoped TensorProduct

variable {K : Type u} [Field K] [Algebra ℚ K] {I J : Type} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  {q : Fin n}

omit [Algebra ℚ K] in
/-- In a module, `y + x + (-1) • y = x`. -/
theorem add_add_neg_one_smul {M : Type*} [AddCommMonoid M] [Module K M] (x y : M) : y + x + (-1 : K) • y = x := by
  have h : y + (-1 : K) • y = 0 := by
    calc y + (-1 : K) • y = (1 : K) • y + (-1 : K) • y := by rw [one_smul]
      _ = 0 := by rw [← add_smul, add_neg_cancel, zero_smul]
  rw [add_comm y x, add_assoc, h, add_zero]

variable (hq : (q : ℕ) = 0) (Ψ : K) (g : Fin n → ℕ) (ρ : GlRep K (rowParity (n := n) p) J)
  (lt : Neg I q × ℤ → Neg I q × ℤ → Prop) [IsStrictTotalOrder (Neg I q × ℤ) lt]
  {γ : Type} [LinearOrder γ] (g₀ : Letter (Neg I q ⊕ J) → γ) (hg₀ : Function.Injective g₀)

/-! ### The leading term of `Θ(e^{-(K+1)} a w)` -/

section Leading

variable [Finite J]

/-- **The leading term of `Θ(e^{-(K+1)} a w)`** for a word `a` in PBW order in the letters of `𝔞` that are not inverted
and a vector `w` that differs from the word `s m_j` by a vector of smaller rank, for a word `ω = (s, j)` of `freeWords`:
it is a nonzero multiple of a monomial `m_j ⊗ L`, where `L` is a permutation of the leading list `leadList`, plus an
element of `ρ ⊗ F` of rank smaller than `rank(a) + rank(s) + rank(m_j) - |K| - N_odd`. -/
theorem absorptionMap_wordOp_leading (hb : IsBlockOrder (I := I) J q g₀) (hg : IsFlowShape q g)
    {g' : Fin n → ℕ} {c₀ : ℕ} (hgc : g = fun i => g' i + c₀) {γ' : Type} [LinearOrder γ']
    {g₁ : Letter (Neg I q ⊕ J) → γ'} {lt' : Neg I q × ℤ → Neg I q × ℤ → Prop}
    [IsStrictTotalOrder (Neg I q × ℤ) lt'] (k : Fin (negTwistData (p := p) q Ψ g).length → ℕ)
    {a : List (Neg I q × ℤ)} (ha : ∀ y ∈ a, y ∈ otherRootLetters (p := p) q g)
    (hpbw : IsPBWWord (negOPE p q Ψ) lt' a) {s : List (Neg I q × ℤ)} {j : J}
    (hω : (s, j) ∈ freeWords K J p q Ψ g' g₁) {w : NegExt q Ψ ρ}
    (hw : w - Voa.word ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (weylList s j) ∈
      rankLT ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (negFlowRank q ρ)
        (wordRank (fun x => flowRank I q (.inl x)) s + flowLetterRank q ρ j)) :
    ∃ c : K, c ≠ 0 ∧ ∃ L : List ((Fin n ⊕ (I ⊕ I)) × ℤ),
      L.Perm (leadList p (g q) (dualExp Ψ g k) (freeLetters g a) (freeLetters g s)) ∧
      ∃ t ∈ absTensorLT q g ρ ((wordRank (fun x => flowRank I q (.inl x)) a : ℤ) +
          wordRank (fun x => flowRank I q (.inl x)) s + flowLetterRank q ρ j - ∑ i, (k i : ℤ) -
          (oddDualWord n p (g q)).length),
        absorptionMap hq Ψ g ρ lt g₀ hg₀ (negDiv Ψ g ρ (k + 1) (negWordOp q Ψ ρ a w)) =
          c • (Finsupp.single j 1 ⊗ₜ Voa.word (commOPE K (linePar n p)) L) + t := by
  -- the letters of `a s`
  have hneg : ∀ y ∈ a ++ s, y.2 < 0 ∧ CosetBound.negKind q y.1 ≠ 0 := by
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨b, m, rfl, hm, -⟩ := mem_otherRootLetters_iff.mp (ha y hy)
      refine ⟨hm, ?_⟩
      rw [negKind_of_mem_rootLetters hq (y := rootLetter q b m) ⟨hm, b, rfl⟩]
      exact one_ne_zero
    · obtain ⟨hy0, -, hyf⟩ := hω.1 y hy
      refine ⟨hy0, fun h0 => hyf ?_⟩
      obtain ⟨⟨⟨r, s'⟩, hrs⟩, m⟩ := y
      obtain ⟨hr0, hs0⟩ := (CosetBound.negKind_eq_zero q).mp h0
      rcases r with i | b
      · exact absurd hr0 (Nat.succ_ne_zero _)
      rcases s' with i | b'
      · exact absurd hs0 (Nat.succ_ne_zero _)
      rfl
  have hfree : ∀ y ∈ a ++ s, flowFree g y.1.1 y.2 ≠ none := by
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨b, m, rfl, hm, -⟩ := mem_otherRootLetters_iff.mp (ha y hy)
      rw [flowFree_rootLetter hq b hm]
      exact Option.some_ne_none _
    · exact flowFree_ne_none_of_add hgc (hω.1 y hy).2.2
  have hra : wordRank (fun x => flowRank I q (.inl x)) (a ++ s) =
      wordRank (fun x => flowRank I q (.inl x)) a + wordRank (fun x => flowRank I q (.inl x)) s := by
    simp only [wordRank, List.map_append, List.sum_append]
  -- the leading part of the word `a s m_j`
  have hj : letterVec (negRep q Ψ ρ) j ∈ rankLT ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (negFlowRank q ρ)
      (flowLetterRank q ρ j + 1) := by
    refine word_mem_rankLT (l := weylList [] j) (by simp [weylList]) ?_
    rw [wordRank_weylList, wordRank_nil, zero_add]
    exact Nat.lt_succ_self _
  have hθ0 : flowLeading q g Ψ ρ (letterVec (negRep q Ψ ρ) j) -
      (1 : K) • (Finsupp.single j 1 ⊗ₜ flowWord K p g ([] : List (Neg I q × ℤ))) ∈
        flowRankLT q g ρ (flowLetterRank q ρ j) := by
    rw [flowLeading_letterVec, one_smul]
    rw [show (Finsupp.single j 1 ⊗ₜ Voa.vac _ : (J →₀ K) ⊗[K] LineFree K n p) -
      Finsupp.single j 1 ⊗ₜ flowWord K p g ([] : List (Neg I q × ℤ)) = 0 from sub_self _]
    exact zero_mem _
  obtain ⟨ε', hε', -, hX⟩ := flowLeading_negWordOp q Ψ ρ (g := g) j [] hj (one_mul 1) hθ0 (a ++ s) hneg
  rw [List.append_nil, ← word_weylList_eq_negWordOp] at hX
  -- the word `a s m_j`, ordered by blocks
  have hL₀ : ∀ x ∈ weylList (a ++ s) j, x.2 < 0 := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact (hneg y hy).1
    · rw [List.mem_singleton.mp hx]
      norm_num
  obtain ⟨L', hp, hL'⟩ := exists_perm_block (lettersKind q) hL₀
  have hblock : IsBlockWord (lettersKind q) L' := by
    rcases hL' with h | ⟨a₀, m, w', ha₀, -, rfl⟩
    · exact h
    · exfalso
      rcases List.mem_append.mp (hp.mem_iff.mpr List.mem_cons_self) with hx | hx
      · obtain ⟨y, hy, e⟩ := List.mem_map.mp hx
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, -⟩ := e
        exact (hneg y hy).2 ha₀
      · simp only [List.mem_singleton, Prod.mk.injEq] at hx
        obtain ⟨rfl, -⟩ := hx
        exact (pow_pos (Nat.succ_pos n) 2).ne' ha₀
  obtain ⟨ε, -, hZ, -⟩ := word_sub_smul_mem_rankLT (isRank_negFlowRank q Ψ ρ) hp hL₀
  rw [wordRank_weylList] at hZ
  obtain ⟨Z, hZdef⟩ : ∃ Z, Z = Voa.word ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (weylList (a ++ s) j) -
      ε • Voa.word ((negOPE p q Ψ).extend (negRep q Ψ ρ)) L' := ⟨_, rfl⟩
  rw [← hZdef] at hZ
  have e2 : Voa.word ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (weylList (a ++ s) j) =
      Z + ε • Voa.word ((negOPE p q Ψ).extend (negRep q Ψ ρ)) L' := by
    rw [hZdef, sub_add_cancel]
  have hmem : Voa.word ((negOPE p q Ψ).extend (negRep q Ψ ρ)) L' ∈ negNa hq Ψ g ρ lt g₀ hg₀ := by
    refine blockSpan_le_negNa hq Ψ g ρ lt g₀ hg₀ hb (Submodule.subset_span
      ⟨L'.map fun x => LinearOPE.letter x.1 x.2, ⟨fun y hy => ?_, ?_⟩, word_eq_lword L'⟩)
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact hblock.1 x hx
    · rw [List.map_map]
      exact hblock.2
  -- the substitution `Λ_K` of the leading monomial `m_j ⊗ a s`
  have hY := freeLetters_root (p := p) (g := g) hq ha
  have hnd := nodup_smallDual_freeLetters (Ψ := Ψ) hq ha hpbw
  have hS : ∀ z ∈ freeLetters g s, z.2 < 0 ∧
      ((∃ t, z.1 = .inl t) ∨ ∃ b, z.1 = .inr (.inl b) ∧ (g q : ℤ) < -z.2 - 1) := by
    intro z hz
    refine ⟨?_, freeLetters_outside hq hg.mono (fun y hy => ⟨(hω.1 y hy).1, (hω.1 y hy).2.1⟩) z hz⟩
    obtain ⟨y, -, hyz⟩ := List.mem_filterMap.mp hz
    exact (flowFree_mem_table hg.mono hyz).1
  obtain ⟨c, hc, L, hL, hsub⟩ := dualSubst_word_eq (K := K) (n := n) (p := p) (g q) (dualExp Ψ g k)
    (freeLetters g a) (freeLetters g s) hY hnd hS
  have hT₀ : dualTensor K n p (g q) (dualExp Ψ g k) (Finsupp.single j 1 ⊗ₜ flowWord K p g (a ++ s)) =
      c • (Finsupp.single j 1 ⊗ₜ Voa.word (commOPE K (linePar n p)) L) := by
    rw [dualTensor_tmul, flowWord_eq_word hfree, freeLetters_append, hsub, TensorProduct.tmul_smul]
  obtain ⟨E, hEdef⟩ : ∃ E, E = flowLeading q g Ψ ρ (Voa.word ((negOPE p q Ψ).extend (negRep q Ψ ρ))
      (weylList (a ++ s) j)) - ε' • (Finsupp.single j 1 ⊗ₜ flowWord K p g (a ++ s)) := ⟨_, rfl⟩
  rw [← hEdef] at hX
  -- the equation of the leading parts
  have hθeq : flowLeading q g Ψ ρ Z + ε • flowLeading q g Ψ ρ (Voa.word ((negOPE p q Ψ).extend (negRep q Ψ ρ)) L') =
      ε' • (Finsupp.single j 1 ⊗ₜ flowWord K p g (a ++ s)) + E := by
    rw [← map_smul, ← map_add, ← e2, hEdef, add_sub_cancel]
  have E4 : absorptionValue Ψ g ρ k Z + ε • absorptionValue Ψ g ρ k
      (Voa.word ((negOPE p q Ψ).extend (negRep q Ψ ρ)) L') =
        ε' • (c • (Finsupp.single j 1 ⊗ₜ Voa.word (commOPE K (linePar n p)) L)) +
          dualTensor K n p (g q) (dualExp Ψ g k) E := by
    have h := congrArg (dualTensor K n p (g q) (dualExp Ψ g k)) hθeq
    rw [map_add, map_smul, map_add, map_smul, hT₀] at h
    exact h
  -- the word `a s m_j` and the rest
  have e1 : negWordOp q Ψ ρ a w = Voa.word ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (weylList (a ++ s) j) +
      negWordOp q Ψ ρ a (w - Voa.word ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (weylList s j)) := by
    rw [word_weylList_eq_negWordOp, word_weylList_eq_negWordOp, negWordOp_append, ← map_add, add_sub_cancel]
  -- the terms of smaller rank
  have hR₀ : ((wordRank (fun x => flowRank I q (.inl x)) (a ++ s) + flowLetterRank q ρ j : ℕ) : ℤ) -
      ∑ i, (k i : ℤ) - (oddDualWord n p (g q)).length = (wordRank (fun x => flowRank I q (.inl x)) a : ℤ) +
        wordRank (fun x => flowRank I q (.inl x)) s + flowLetterRank q ρ j - ∑ i, (k i : ℤ) -
          (oddDualWord n p (g q)).length := by
    rw [hra]
    push_cast
    ring
  have h1 := absorptionMap_negDiv_mem hq Ψ g ρ lt g₀ hg₀ hb hg hZ k
  have h2 := dualTensor_mem_absTensorLT hq hg.mono ρ (dualExp Ψ g k) hX
  rw [sum_dualExp] at h2
  have h3 := absorptionValue_mem hq Ψ g ρ hg.mono hZ k
  have h4 := absorptionMap_negDiv_mem hq Ψ g ρ lt g₀ hg₀ hb hg
    (negWordOp_mem_rankLT Ψ ρ (fun y hy => (hneg y (List.mem_append_left s hy)).1) hw) k
  rw [hR₀] at h1 h2 h3
  have hR₁ : ((wordRank (fun x => flowRank I q (.inl x)) a +
      (wordRank (fun x => flowRank I q (.inl x)) s + flowLetterRank q ρ j) : ℕ) : ℤ) - ∑ i, (k i : ℤ) -
        (oddDualWord n p (g q)).length = (wordRank (fun x => flowRank I q (.inl x)) a : ℤ) +
          wordRank (fun x => flowRank I q (.inl x)) s + flowLetterRank q ρ j - ∑ i, (k i : ℤ) -
            (oddDualWord n p (g q)).length := by
    push_cast
    ring
  rw [hR₁] at h4
  refine ⟨ε' * c, mul_ne_zero (left_ne_zero_of_mul_eq_one hε') hc, L, hL, _,
    add_mem (add_mem (add_mem h1 h2) (Submodule.smul_mem _ (-1 : K) h3)) h4, ?_⟩
  have E5 := (add_add_neg_one_smul (K := K) _ _).symm.trans (congrArg (· + (-1 : K) • absorptionValue Ψ g ρ k Z) E4)
  rw [e1, map_add, map_add, e2, map_add, map_add, map_smul, map_smul,
    absorptionMap_negDiv_of_mem hq Ψ g ρ lt g₀ hg₀ hb hmem k, E5, mul_smul]
  abel

end Leading

/-! ### The basis of monomials and the unitriangularity -/

/-- The vectors `Θ(e^{-(K+1)} a v_ω)` of the basis property, written with the map `negDiv`. -/
theorem absorptionFamily_eq_negDiv {J' : Type} {Ω : Set (List (Neg I q × ℤ) × J')} (v : Ω → NegExt q Ψ ρ)
    (lt' : Neg I q × ℤ → Neg I q × ℤ → Prop) (i : TwistIndex (p := p) g hq Ψ lt' Ω) :
    absorptionFamily hq Ψ g ρ lt g₀ hg₀ v lt' i = absorptionMap hq Ψ g ρ lt g₀ hg₀
      (negDiv Ψ g ρ (i.1 ∘ Fin.cast (length_negTwistData q Ψ hq g) + 1) (negWordOp q Ψ ρ i.2.1.1 (v i.2.2))) := by
  have e : (i.1 + 1) ∘ Fin.cast (length_negTwistData q Ψ hq g) =
      i.1 ∘ Fin.cast (length_negTwistData q Ψ hq g) + 1 := by
    funext x
    rfl
  rw [absorptionFamily, e]
  rfl

/-- **The vectors `Θ(e^{-(K+1)} a v_ω)` are unitriangular against a basis of monomials.** Let `Θ = absorptionMap` for an
order by blocks `g₀`, `g = g' + c`, `g₁` an injective map of the letters to a linear order, and `v_ω`
vectors of `V` that differ from the words `s m_j` of the free words `ω = (s, j)` by vectors of smaller rank.
Then there are a basis `b` of `ρ ⊗ F` (linearly independent, with the span `ρ ⊗ F`) by joint eigenvectors of the
energy `modeEnergy` and of the charge `∑_a lineOp (a, a)`, an integer rank `r` on the basis, a bijection `σ` from the
indices `(K, a, ω)` to the basis, and nonzero numbers `u(K, a, ω)`, such that `Θ(e^{-(K+1)} a v_ω) - u b(σ(K, a, ω))`
is a combination of the vectors `b j` with `r j < r(σ(K, a, ω))`. -/
theorem exists_absorptionMap_leading (hb : IsBlockOrder (I := I) J q g₀) (hg : IsFlowShape q g) [Finite J]
    (g' : Fin n → ℕ) (c : ℕ) (hgc : g = fun i => g' i + c)
    {γ' : Type} [LinearOrder γ'] (g₁ : Letter (Neg I q ⊕ J) → γ') (hg₁ : Function.Injective g₁)
    (v : freeWords K J p q Ψ g' g₁ → NegExt q Ψ ρ)
    (hv : ∀ ω, v ω - Voa.word ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (weylList ω.1.1 ω.1.2) ∈
      rankLT ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (negFlowRank q ρ)
        (wordRank (fun x => flowRank I q (.inl x)) ω.1.1 + flowLetterRank q ρ ω.1.2))
    (lt' : Neg I q × ℤ → Neg I q × ℤ → Prop) [IsStrictTotalOrder (Neg I q × ℤ) lt'] :
    ∃ (M : Type) (b : M → (J →₀ K) ⊗[K] LineFree K n p) (eE eC : M → K) (r : M → ℤ)
      (σ : TwistIndex (p := p) g hq Ψ lt' (freeWords K J p q Ψ g' g₁) ≃ M)
      (u : TwistIndex (p := p) g hq Ψ lt' (freeWords K J p q Ψ g' g₁) → K),
      LinearIndependent K b ∧
      Submodule.span K (Set.range b) = tensorIn (J →₀ K) (letterSpan (commOPE K (linePar n p))
        (biModes (k := 0) I g (rightFlow (flowDiagram g) n 0))) ∧
      (∀ j, modeEnergy n p (dualTargetDeg I n) (flowBlockWeight g ρ) (b j) = eE j • b j ∧
        lineCharge n (innerRep ρ) (b j) = eC j • b j) ∧
      (∀ i, u i ≠ 0) ∧
      ∀ i, ∃ s ∈ Submodule.span K (b '' {j | r j < r (σ i)}),
        absorptionFamily hq Ψ g ρ lt g₀ hg₀ v lt' i = u i • b (σ i) + s := by
  -- an order of the letters in which the creation operators come first
  obtain ⟨_, _, -⟩ := exists_creationFirst (G := Fin n ⊕ (I ⊕ I)) (fun _ : Letter (Fin n ⊕ (I ⊕ I)) => (0 : ℕ))
  have hP : ∀ z ∈ biModes (k := 0) I g (rightFlow (flowDiagram g) n 0), z.2 < 0 := fun z hz => hz.1
  -- the leading lists are lists of letters of the table without repeated odd letters
  have hT : ∀ i : TwistIndex (p := p) g hq Ψ lt' (freeWords K J p q Ψ g' g₁),
      ∀ z ∈ indexLead hq Ψ g g' g₁ lt' i, z ∈ biModes (k := 0) I g (rightFlow (flowDiagram g) n 0) := by
    rintro ⟨Kx, ⟨a, ha, -⟩, ω⟩
    exact leadList_mem_table hq hg.mono _ (isYList_freeLetters hq ha)
  have hO : ∀ (i : TwistIndex (p := p) g hq Ψ lt' (freeWords K J p q Ψ g' g₁)) (z : (Fin n ⊕ (I ⊕ I)) × ℤ),
      linePar n p z.1 = Parity.odd → (indexLead hq Ψ g g' g₁ lt' i).count z ≤ 1 :=
    fun i z hz => count_indexLead_le_one hq hg.mono hg₁ i hz
  -- the bijection to the normal words of the leading lists
  let σf : TwistIndex (p := p) g hq Ψ lt' (freeWords K J p q Ψ g' g₁) →
      J × MonoIndex K n p (biModes (k := 0) I g (rightFlow (flowDiagram g) n 0)) :=
    fun i => (i.2.2.1.2, monoOf (K := K) (n := n) hP (indexLead hq Ψ g g' g₁ lt' i) (hT i) (hO i))
  have hinj : Function.Injective σf := by
    intro i i' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact eq_of_perm_indexLead hq hg.mono hgc hg₁ (perm_of_monoOf_eq hP (hT i) (hT i') (hO i) (hO i') h2) h1
  have hsurj : Function.Surjective σf := by
    rintro ⟨j, w⟩
    obtain ⟨i, hij, hperm⟩ := exists_indexLead_perm (g₁ := g₁) (Ψ := Ψ) (lt' := lt') hq hg.mono hgc
      (mem_of_monoIndex w) (count_of_monoIndex w) j
    refine ⟨i, Prod.ext hij ?_⟩
    change monoOf hP (indexLead hq Ψ g g' g₁ lt' i) (hT i) (hO i) = w
    rw [monoOf_eq_of_perm hP (hT i) (mem_of_monoIndex w) (hO i) (count_of_monoIndex w) hperm]
    exact monoOf_monoIndex hP w
  -- the rank of the vectors of the basis
  let r : J × MonoIndex K n p (biModes (k := 0) I g (rightFlow (flowDiagram g) n 0)) → ℤ :=
    fun x => (flowLetterRank q ρ x.1 : ℤ) + absWordRank q g (x.2.1.1.map monoPair)
  -- the leading terms
  have key : ∀ i : TwistIndex (p := p) g hq Ψ lt' (freeWords K J p q Ψ g' g₁), ∃ u : K, u ≠ 0 ∧
      ∃ s ∈ Submodule.span K (monoVec (n := n) (p := p) K J (biModes (k := 0) I g (rightFlow (flowDiagram g) n 0)) ''
        {x | r x < r (σf i)}), absorptionFamily hq Ψ g ρ lt g₀ hg₀ v lt' i =
          u • monoVec (n := n) (p := p) K J (biModes (k := 0) I g (rightFlow (flowDiagram g) n 0)) (σf i) + s := by
    intro i
    obtain ⟨Kx, ⟨a, ha, hpbw⟩, ω⟩ := i
    obtain ⟨c₁, hc₁, L, hL, t, ht, e⟩ := absorptionMap_wordOp_leading hq Ψ g ρ lt g₀ hg₀ hb hg hgc
      (Kx ∘ Fin.cast (length_negTwistData q Ψ hq g)) ha hpbw ω.2 (hv ω)
    obtain ⟨ε, hε, eL⟩ := word_perm (K := K)
      (hL.trans (perm_monoOf (K := K) (n := n) (p := p) hP _ (hT ⟨Kx, ⟨a, ha, hpbw⟩, ω⟩)
        (hO ⟨Kx, ⟨a, ha, hpbw⟩, ω⟩)).symm)
    refine ⟨c₁ * ε, mul_ne_zero hc₁ (left_ne_zero_of_mul_eq_one hε), t, ?_, ?_⟩
    · have hr : r (σf ⟨Kx, ⟨a, ha, hpbw⟩, ω⟩) = (wordRank (fun x => flowRank I q (.inl x)) a : ℤ) +
          wordRank (fun x => flowRank I q (.inl x)) ω.1.1 + flowLetterRank q ρ ω.1.2 -
          ∑ i, ((Kx ∘ Fin.cast (length_negTwistData q Ψ hq g)) i : ℤ) - (oddDualWord n p (g q)).length := by
        change (flowLetterRank q ρ ω.1.2 : ℤ) + absWordRank q g ((monoOf (K := K) (n := n) (p := p) hP
          (indexLead hq Ψ g g' g₁ lt' ⟨Kx, ⟨a, ha, hpbw⟩, ω⟩) (hT ⟨Kx, ⟨a, ha, hpbw⟩, ω⟩)
            (hO ⟨Kx, ⟨a, ha, hpbw⟩, ω⟩)).1.1.map monoPair) = _
        rw [absWordRank_perm q g (perm_monoOf (K := K) (n := n) (p := p) hP _ (hT ⟨Kx, ⟨a, ha, hpbw⟩, ω⟩)
          (hO ⟨Kx, ⟨a, ha, hpbw⟩, ω⟩)), absWordRank_indexLead hq hg.mono hgc]
        ring
      rw [hr]
      exact absTensorLT_le_span_monoVec q g ρ _ ht
    · refine (absorptionFamily_eq_negDiv hq Ψ g ρ lt g₀ hg₀ v lt' _).trans (e.trans ?_)
      rw [eL, TensorProduct.tmul_smul, smul_smul, monoVec, lword_eq_word]
  choose u hu hs using key
  choose eC heC using fun x => lineCharge_monoVec (P := biModes (k := 0) I g (rightFlow (flowDiagram g) n 0))
    (n := n) (innerRep ρ) x
  exact ⟨J × MonoIndex K n p (biModes (k := 0) I g (rightFlow (flowDiagram g) n 0)),
    monoVec (n := n) (p := p) K J (biModes (k := 0) I g (rightFlow (flowDiagram g) n 0)),
    fun x => ((flowBlockWeight g ρ x.1 + wordDeg (dualTargetDeg I n) (x.2.1.1.map monoPair) : ℤ) : K), eC, r,
    Equiv.ofBijective σf ⟨hinj, hsurj⟩, u, linearIndependent_monoVec, span_monoVec hP,
    fun x => ⟨modeEnergy_monoVec _ _ x, heC x⟩, hu, hs⟩

end W1Infinity.BRST.Hook
