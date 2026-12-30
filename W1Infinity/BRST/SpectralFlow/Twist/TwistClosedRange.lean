module

public import W1Infinity.BRST.SpectralFlow.Twist.TwistLowest

import W1Infinity.BRST.SpectralFlow.Twist.TwistLeading

/-!
# The closed vectors in the span of the letters of the twist

Let `q = 0`, `g` a flow with `IsFlowShape q g`, `α = g q`, and `ρ` finite dimensional. `A = closedFlow` is the space of
the closed vectors in the affine algebra `V` of `𝔭` with the letters of `ρ`, and its classes form the reduction. `R₊` is
the ideal of the polynomial algebra of the letters `e_{u,m}` of the twist; `R₊V` (`twistLetterRange`) and `R₊A` are the
spans of the images of these letters in `V` and in the reduction.

* `closedFlowClass_mem_iSup_towerE`: **`A ∩ R₊V = R₊A`**: if a closed vector lies in `R₊V`, its class lies in the span
  of the images of the operators `e_{u,m}` of the twist on the reduction.
* `linearIndependent_mkQ_of_leading`: **linear independence modulo a subspace from leading basis vectors.**
* `exists_strictTotalOrder_first`: a strict total order in which the elements of a given set come first.
* `eq_twistLetter_of_lt_pbwOrder_of_mem`, `basis_mem_twistLetterRange_of_mem`: in the order `pbwOrder` of the letters
  of the algebra with letters, for an order in which the letters of the twist come first, a creation letter before a
  letter of the twist is a letter of the twist, and a normal word that contains a letter of the twist lies in `R₊V`.
* `exists_isNormal_twistLetter_cons`, `coord_eq_zero_of_mem_twistLetterRange`: in such an order a letter of the twist
  applied to a normal word gives a normal word that contains it, and the coordinates at the normal words without a
  letter of the twist vanish on `R₊V`.

*Proof of `closedFlowClass_mem_iSup_towerE`.* The closed vectors have the basis `b · w_ω` of
`exists_closedFlow_basis_freeWords`, where `b` runs over the words in PBW order in the letters of `𝔟` for an order `lt`
in which the letters of the twist come first (`exists_twistOrder`), so `b = e^k b'` with `b'` without a letter of the
twist. In the order `pbwOrder` of the letters of the algebra with letters for `lt`, a creation letter before a letter of
the twist is a letter of the twist (`eq_twistLetter_of_lt_pbwOrder_of_mem`). So a letter of the twist applied to a
normal word gives a normal word that contains it (`exists_isNormal_twistLetter_cons`), and the coordinates at the normal
words without a letter of the twist vanish on `R₊V` (`coord_eq_zero_of_mem_twistLetterRange`). The vector `b' · w_ω` is
the normal word `b' s m_j` plus normal words of smaller rank (`LinearOPE.rankLT_le_span_isNormal`). So the vectors
`b' · w_ω` without a letter of the twist are linearly independent modulo `R₊V` (`linearIndependent_mkQ_of_leading`). Let
`v` be closed and in `R₊V`, and write `v = z + y` with `z` a combination of the vectors `b' · w_ω` and `y` a combination
of the vectors `e_j u`, `u` closed. Then `z = v - y ∈ R₊V`, so `z = 0`, and `[v] = [y]` is a combination of the vectors
`e_j [u]` (`closedFlowClass_mem_of_mem_iSup_map`).
-/

@[expose] public section

noncomputable section

universe u

namespace W1Infinity.BRST.Hook

open VertexAlgebraTools VertexSuperAlgebra LinearOPE
open Module.End (eigenspace mem_eigenspace_iff)
open scoped TensorProduct

/-- **Linear independence modulo a subspace from leading basis vectors.** Let `B` be a basis with a rank `rk` of its
vectors, let the coordinates at the basis vectors of a set `S` vanish on the subspace `R`, and let every vector `F i`
be a basis vector `B (w i)` of `S` plus a combination of basis vectors of smaller rank, with `w` injective. Then the
classes of the vectors `F i` modulo `R` are linearly independent. -/
theorem linearIndependent_mkQ_of_leading {K V ι κ : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : Module.Basis ι K V) (rk : ι → ℕ) {S : Set ι} {R : Submodule K V} (hR : ∀ u ∈ S, ∀ v ∈ R, B.coord u v = 0)
    {F : κ → V} {w : κ → ι} (hw : Function.Injective w) (hwS : ∀ i, w i ∈ S)
    (hF : ∀ i, F i - B (w i) ∈ Submodule.span K (B '' {u | rk u < rk (w i)})) :
    LinearIndependent K fun i => Submodule.Quotient.mk (p := R) (F i) := by
  classical
  rw [linearIndependent_iff']
  intro s c hsum i hi
  by_contra hc
  -- the largest rank of a leading vector with a nonzero coefficient
  set s' := s.filter fun i => c i ≠ 0 with hs'
  have hne : s'.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hc⟩⟩
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_mem_eq_sup' hne fun i => rk (w i)
  have hle : ∀ i ∈ s', rk (w i) ≤ rk (w i₀) := fun i hi => hmax ▸ Finset.le_sup' (fun i => rk (w i)) hi
  obtain ⟨hi₀s, hci₀⟩ := Finset.mem_filter.mp hi₀
  have hmem : ∑ i ∈ s, c i • F i ∈ R := by
    rw [← Submodule.Quotient.mk_eq_zero]
    change R.mkQ (∑ i ∈ s, c i • F i) = 0
    rw [map_sum]
    simpa only [map_smul, Submodule.mkQ_apply] using hsum
  have h0 := hR _ (hwS i₀) _ hmem
  -- the coordinate of the sum at `w i₀` is `c i₀`
  have h1 : ∀ i ∈ s, c i * B.coord (w i₀) (F i) = if i = i₀ then c i₀ else 0 := fun i hi => by
    by_cases hci : c i = 0
    · rw [hci, zero_mul]
      split_ifs with e
      · rw [← e, hci]
      · rfl
    have hi' : i ∈ s' := Finset.mem_filter.mpr ⟨hi, hci⟩
    have h2 : B.coord (w i₀) (F i - B (w i)) = 0 := by
      have h3 := (B.mem_span_image).mp (hF i)
      rw [Module.Basis.coord_apply]
      by_contra h4
      have h5 := h3 (Finsupp.mem_support_iff.mpr h4)
      exact absurd (hle i hi') (not_le.mpr h5)
    have h6 : B.coord (w i₀) (F i) = if i = i₀ then 1 else 0 := by
      rw [map_sub, sub_eq_zero] at h2
      rw [h2, Module.Basis.coord_apply, Module.Basis.repr_self]
      by_cases e : i = i₀
      · rw [ite_eq_left e, e, Finsupp.single_eq_same]
      · rw [ite_eq_right e, Finsupp.single_eq_of_ne fun h => e (hw h).symm]
    rw [h6]
    split_ifs with e
    · rw [e, mul_one]
    · rw [mul_zero]
  rw [map_sum] at h0
  simp only [map_smul, smul_eq_mul] at h0
  rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq' s i₀, ite_eq_left hi₀s] at h0
  exact hci₀ h0

variable {K : Type u} [Field K] [Algebra ℚ K] {I I₀ J J₁ J₂ : Type} [Fintype I] [DecidableEq I] [Fintype I₀]
  [DecidableEq I₀] [IsEmpty I₀] {p : I → Parity} {p₀ : I₀ → Parity}

/-! ### Orders with a set of letters first -/

/-- **A strict total order in which the elements of a set `T` come first.** -/
theorem exists_strictTotalOrder_first {α : Type*} (T : Set α) :
    ∃ (lt : α → α → Prop) (_ : IsStrictTotalOrder α lt), ∀ x y, lt x y → y ∈ T → x ∈ T := by
  classical
  obtain ⟨γ, _, e, he⟩ : ∃ (γ : Type _) (_ : LinearOrder γ) (e : α → γ), Function.Injective e :=
    ⟨α, WellOrderingRel.isWellOrder.linearOrder, id, Function.injective_id⟩
  let key : α → Bool ×ₗ γ := fun x => toLex (decide (x ∉ T), e x)
  have hkey : Function.Injective key := fun x y h => he (congrArg (fun z => (ofLex z).2) h)
  have hsto : IsStrictTotalOrder α (fun x y => key x < key y) :=
    { trichotomous := fun x y h1 h2 => hkey (le_antisymm (not_lt.mp h2) (not_lt.mp h1))
      irrefl := fun x => lt_irrefl _
      trans := fun x y z => lt_trans }
  refine ⟨fun x y => key x < key y, hsto, fun x y h hy => ?_⟩
  have h1 : key y = toLex (false, e y) := by simp [key, hy]
  change key x < key y at h
  rw [h1, Prod.Lex.lt_iff] at h
  simp only [key, ofLex_toLex] at h
  rcases h with h | ⟨h, -⟩
  · revert h
    cases decide (x ∉ T) <;> simp
  · simpa using h

section TwistFirst

variable {n : ℕ} {q : Fin n} (hq : (q : ℕ) = 0) {Ψ : K} {g : Fin n → ℕ} {ρ : GlRep K (rowParity (n := n) p) J}

/-- **In the order `pbwOrder` a creation letter before a letter of the twist is a letter of the twist**, if the letters
of the twist belong to `B` and come first among the letters of `B` for the order `lt`. -/
theorem eq_twistLetter_of_lt_pbwOrder_of_mem {γ : Type*} [LinearOrder γ] {g₀ : LinearOPE.Letter (Neg I q ⊕ J) → γ}
    (hg₀ : Function.Injective g₀) {B : Set (Neg I q × ℤ)}
    (hB : ∀ j : Fin (twistData p q Ψ hq g).length, twistLetter hq Ψ j ∈ B)
    {lt : Neg I q × ℤ → Neg I q × ℤ → Prop} [IsStrictTotalOrder (Neg I q × ℤ) lt]
    (hfirst : ∀ y ∈ B, ∀ j : Fin (twistData p q Ψ hq g).length, lt y (twistLetter hq Ψ j) →
      y ∈ Set.range (twistLetter (p := p) hq Ψ (g := g)))
    (j : Fin (twistData p q Ψ hq g).length) (x : LinearOPE.Letter (Neg I q ⊕ J)) (hx : (ofLex x).1 < 0)
    (h : (pbwOrder g₀ hg₀ B lt).lt x
      (LinearOPE.letter (.inl (twistLetter hq Ψ j).1) (twistLetter hq Ψ j).2)) :
    ∃ j' : Fin (twistData p q Ψ hq g).length,
      x = LinearOPE.letter (.inl (twistLetter hq Ψ j').1) (twistLetter hq Ψ j').2 := by
  classical
  let : LinearOrder (Neg I q × ℤ) := ltOrder lt
  have hneg : (twistLetter hq Ψ j).2 < 0 := by
    have := (twistPair_bounds hq Ψ j).1
    simp only [twistLetter]
    omega
  have hBj : ((twistLetter hq Ψ j).1, (twistLetter hq Ψ j).2) ∈ B := hB j
  change pbwKey g₀ B x < pbwKey g₀ B _ at h
  rw [pbwKey_inl g₀ B _ hneg] at h
  obtain ⟨m, a⟩ := x
  change toLex (decide (0 ≤ m), toLex (letterClass J B (toLex (m, a)),
    toLex (letterKey J B (toLex (m, a)), g₀ (toLex (m, a))))) < _ at h
  change m < 0 at hx
  rw [decide_eq_false (not_le.mpr hx), Prod.Lex.toLex_lt_toLex, Prod.Lex.toLex_lt_toLex] at h
  simp only [lt_self_iff_false, true_and, false_or] at h
  rcases a with y | i
  · by_cases hy : (y, m) ∈ B
    · simp only [letterClass, letterKey, ofLex_toLex, Sum.elim_inl, hy, hBj, ite_true, Prod.mk.eta,
        lt_self_iff_false, false_or, true_and, Prod.Lex.toLex_lt_toLex, WithBot.coe_lt_coe, WithBot.coe_inj] at h
      rcases h with h | ⟨e, -⟩
      · obtain ⟨j', hj'⟩ := hfirst (y, m) hy j h
        exact ⟨j', by rw [hj']; rfl⟩
      · exact ⟨j, by rw [← e]; rfl⟩
    · simp only [letterClass, ofLex_toLex, Sum.elim_inl, hy, hBj, ite_true, ite_false] at h
      rcases h with h | ⟨h, -⟩
      · exact absurd h (by decide)
      · exact absurd h (by decide)
  · simp only [letterClass, ofLex_toLex, Sum.elim_inr, Sum.elim_inl, hBj, ite_true] at h
    rcases h with h | ⟨h, -⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)

variable [LinearOrder (LinearOPE.Letter (Neg I q ⊕ J))] (hD : IsLie ((negOPE p q Ψ).extend (negRep q Ψ ρ)))

/-- **A normal word that contains a letter of the twist lies in `R₊V`**, in an order in which a creation letter before
a letter of the twist is a letter of the twist: its first letter is a letter of the twist. -/
theorem basis_mem_twistLetterRange_of_mem
    (h1 : ∀ (j : Fin (twistData p q Ψ hq g).length) (x : LinearOPE.Letter (Neg I q ⊕ J)), (ofLex x).1 < 0 →
      x < LinearOPE.letter (.inl (twistLetter hq Ψ j).1) (twistLetter hq Ψ j).2 →
        ∃ j' : Fin (twistData p q Ψ hq g).length,
          x = LinearOPE.letter (.inl (twistLetter hq Ψ j').1) (twistLetter hq Ψ j').2)
    [CreationFirst (Neg I q ⊕ J)] (u : NormalWord hD) (j : Fin (twistData p q Ψ hq g).length)
    (hj : LinearOPE.letter (.inl (twistLetter hq Ψ j).1) (twistLetter hq Ψ j).2 ∈ u.1) :
    basis hD u ∈ twistLetterRange hq Ψ (g := g) ρ := by
  obtain ⟨l, hl1, hl2⟩ := u
  rcases l with _ | ⟨x, l⟩
  · simp at hj
  have hR := (isNormal_iff hD _).mp hl2
  have hle : ∀ y ∈ l, x ≤ y := by
    have h3 : (x :: l).IsChain (· ≤ ·) := hR.imp fun a b hab => not_lt.mp fun h => hab (Or.inl h)
    exact fun y hy => (List.pairwise_cons.mp (List.isChain_iff_pairwise.mp h3)).1 y hy
  have hx : x ≤ LinearOPE.letter (.inl (twistLetter hq Ψ j).1) (twistLetter hq Ψ j).2 := by
    rcases List.mem_cons.mp hj with e | hj
    · exact e ▸ le_rfl
    · exact hle _ hj
  obtain ⟨j', rfl⟩ : ∃ j' : Fin (twistData p q Ψ hq g).length,
      x = LinearOPE.letter (.inl (twistLetter hq Ψ j').1) (twistLetter hq Ψ j').2 := by
    rcases lt_or_eq_of_le hx with h | h
    · exact h1 j x (hl1 x List.mem_cons_self) h
    · exact ⟨j, h⟩
  have e := basis_apply hD ⟨_, hl1, hl2⟩
  refine e ▸ Submodule.mem_iSup_of_mem j' ⟨lword _ l, rfl⟩

end TwistFirst

section General

variable {n : ℕ}

section TwistOrder

variable {q : Fin n} (hq : (q : ℕ) = 0) (Ψ : K) {g : Fin n → ℕ} (ρ : GlRep K (rowParity (n := n) p) J)

/-- **The letters of the twist come first** in an order `lt` of the letters for which the words in PBW order in the
letters of `𝔟` are the words `e^k b`, `b` without a letter of the twist (`exists_twistOrder`): a letter of `𝔟` before
a letter of the twist is a letter of the twist. -/
theorem mem_range_twistLetter_of_lt {lt : Neg I q × ℤ → Neg I q × ℤ → Prop}
    (hsplit : ∀ b : List (Neg I q × ℤ), ((∀ y ∈ b, y ∈ borelLetters q) ∧ IsPBWWord (negOPE p q Ψ) lt b) ↔
      ∃ (k : Fin (twistData p q Ψ hq g).length → ℕ) (b' : List (Neg I q × ℤ)), b = rootWord hq Ψ k ++ b' ∧
        (∀ y ∈ b', y ∈ borelLetters q ∧ y ∉ Set.range (twistLetter (p := p) hq Ψ (g := g))) ∧
          IsPBWWord (negOPE p q Ψ) lt b')
    {y : Neg I q × ℤ} (hy : y ∈ borelLetters q) {j : Fin (twistData p q Ψ hq g).length}
    (h : lt y (twistLetter hq Ψ j)) : y ∈ Set.range (twistLetter (p := p) hq Ψ (g := g)) := by
  by_contra hn
  obtain ⟨k, b', e, hb', -⟩ := (hsplit [y, twistLetter hq Ψ j]).mp ⟨fun z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact hy
      · exact twistLetter_mem hq Ψ j, List.pairwise_pair.mpr (Or.inl h)⟩
  rcases hk : rootWord hq Ψ k with _ | ⟨z, l⟩
  · rw [hk, List.nil_append] at e
    exact (hb' _ (e ▸ List.mem_cons_of_mem _ (List.mem_singleton_self _))).2 ⟨j, rfl⟩
  · rw [hk, List.cons_append] at e
    obtain ⟨rfl, -⟩ := List.cons.inj e
    obtain ⟨j', hj'⟩ := mem_rootWord hq Ψ (hk ▸ List.mem_cons_self : y ∈ rootWord hq Ψ k)
    exact hn ⟨j', hj'⟩

/-! ### Normal words with the letters of the twist first -/

section Normal

variable [LinearOrder (LinearOPE.Letter (Neg I q ⊕ J))] (hD : IsLie ((negOPE p q Ψ).extend (negRep q Ψ ρ)))
  (h1 : ∀ (j : Fin (twistData p q Ψ hq g).length) (x : LinearOPE.Letter (Neg I q ⊕ J)), (ofLex x).1 < 0 →
    x < LinearOPE.letter (.inl (twistLetter hq Ψ j).1) (twistLetter hq Ψ j).2 →
      ∃ j' : Fin (twistData p q Ψ hq g).length,
        x = LinearOPE.letter (.inl (twistLetter hq Ψ j').1) (twistLetter hq Ψ j').2)
include h1

/-- **A letter of the twist applied to a normal word is a normal word that contains this letter**, in an order of the
letters in which a creation letter before a letter of the twist is a letter of the twist: the letter of the twist is
inserted among the first letters of the word, which are letters of the twist and commute with it. -/
theorem exists_isNormal_twistLetter_cons (j : Fin (twistData p q Ψ hq g).length)
    (u : List (LinearOPE.Letter (Neg I q ⊕ J))) (hu : ∀ x ∈ u, (ofLex x).1 < 0) (hn : IsNormal hD u) :
    ∃ u' : List (LinearOPE.Letter (Neg I q ⊕ J)), (∀ x ∈ u', (ofLex x).1 < 0) ∧ IsNormal hD u' ∧
      LinearOPE.letter (.inl (twistLetter hq Ψ j).1) (twistLetter hq Ψ j).2 ∈ u' ∧
      lword ((negOPE p q Ψ).extend (negRep q Ψ ρ))
        (LinearOPE.letter (.inl (twistLetter hq Ψ j).1) (twistLetter hq Ψ j).2 :: u) =
          lword ((negOPE p q Ψ).extend (negRep q Ψ ρ)) u' := by
  let tw : Fin (twistData p q Ψ hq g).length → LinearOPE.Letter (Neg I q ⊕ J) := fun j =>
    LinearOPE.letter (.inl (twistLetter hq Ψ j).1) (twistLetter hq Ψ j).2
  have htw_neg : ∀ j, (ofLex (tw j)).1 < 0 := fun j => by
    have := (twistPair_bounds hq Ψ j).1
    change -((twistPair hq Ψ j).2 : ℤ) < 0
    omega
  -- the relation of the neighbours in a normal word
  let R : LinearOPE.Letter (Neg I q ⊕ J) → LinearOPE.Letter (Neg I q ⊕ J) → Prop :=
    fun x y => ¬(y < x ∨ x = y ∧ ((negOPE p q Ψ).extend (negRep q Ψ ρ)).par (ofLex x).2 = Parity.odd)
  have hRlt : ∀ x y, x < y → R x y := fun x y h h' => h'.elim (fun h'' => lt_asymm h h'') fun h'' => h.ne h''.1
  suffices h3 : ∀ u : List (LinearOPE.Letter (Neg I q ⊕ J)), (∀ x ∈ u, (ofLex x).1 < 0) → u.IsChain R →
      ∃ u' : List (LinearOPE.Letter (Neg I q ⊕ J)), (∀ x ∈ u', (ofLex x).1 < 0) ∧ u'.IsChain R ∧ tw j ∈ u' ∧
        lword ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (tw j :: u) =
          lword ((negOPE p q Ψ).extend (negRep q Ψ ρ)) u' ∧
        ∀ z, R z (tw j) → (z :: u).IsChain R → (z :: u').IsChain R by
    obtain ⟨u', h2, h3, h4, h5, -⟩ := h3 u hu ((isNormal_iff hD _).mp hn)
    exact ⟨u', h2, (isNormal_iff hD _).mpr h3, h4, h5⟩
  intro u
  induction u with
  | nil =>
    refine fun _ _ => ⟨[tw j], fun x hx => ?_, List.isChain_singleton _, List.mem_singleton_self _, rfl,
      fun z hz _ => List.isChain_pair.mpr hz⟩
    rw [List.mem_singleton.mp hx]
    exact htw_neg j
  | cons y u ih =>
    intro hu hn
    have hu' : ∀ x ∈ u, (ofLex x).1 < 0 := fun x hx => hu x (List.mem_cons_of_mem _ hx)
    have hn' : u.IsChain R := hn.tail
    by_cases hy : y < tw j
    · obtain ⟨j', rfl⟩ := h1 j y (hu y List.mem_cons_self) hy
      obtain ⟨u'', hu1, -, hu3, hu4, hu5⟩ := ih hu' hn'
      have hR : R (tw j') (tw j) := hRlt _ _ hy
      refine ⟨tw j' :: u'', fun x hx => ?_, hu5 _ hR hn, List.mem_cons_of_mem _ hu3, ?_, fun z hz hzc => ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact htw_neg j'
        · exact hu1 x hx
      · rw [lword_twistLetter_comm]
        change lop (tw j') (lword ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (tw j :: u)) =
          lop (tw j') (lword ((negOPE p q Ψ).extend (negRep q Ψ ρ)) u'')
        rw [hu4]
      · exact List.isChain_cons_cons.mpr ⟨(List.isChain_cons_cons.mp hzc).1, hu5 _ hR hn⟩
    · have hR : R (tw j) y := fun h => h.elim hy fun h' => by
        have e := h'.2
        change (negOPE p q Ψ).par (twistLetter hq Ψ j).1 = Parity.odd at e
        rw [par_twistLetter] at e
        exact Parity.noConfusion e
      refine ⟨tw j :: y :: u, fun x hx => ?_, List.isChain_cons_cons.mpr ⟨hR, hn⟩, List.mem_cons_self, rfl,
        fun z hz _ => List.isChain_cons_cons.mpr ⟨hz, List.isChain_cons_cons.mpr ⟨hR, hn⟩⟩⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact htw_neg j
      · exact hu x hx

/-- **The coordinates at the normal words without a letter of the twist vanish on the span `R₊V` of the images of the
letters of the twist**, in an order of the letters in which a creation letter before a letter of the twist is a letter
of the twist. -/
theorem coord_eq_zero_of_mem_twistLetterRange [CreationFirst (Neg I q ⊕ J)] (w : NormalWord hD)
    (hw : ∀ j : Fin (twistData p q Ψ hq g).length,
      LinearOPE.letter (.inl (twistLetter hq Ψ j).1) (twistLetter hq Ψ j).2 ∉ w.1)
    {v : NegExt q Ψ ρ} (hv : v ∈ twistLetterRange hq Ψ (g := g) ρ) : (basis hD).coord w v = 0 := by
  classical
  refine Submodule.iSup_induction _ (motive := fun v => (basis hD).coord w v = 0) hv ?_ (map_zero _)
    fun a b ha hb => by rw [map_add, ha, hb, add_zero]
  rintro j _ ⟨y, rfl⟩
  have h5 : (basis hD).coord w ∘ₗ Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl (twistLetter hq Ψ j).1)
      (twistLetter hq Ψ j).2 = 0 := (basis hD).ext fun u => by
    obtain ⟨u', hu1, hu2, hu3, hu4⟩ := exists_isNormal_twistLetter_cons hq Ψ ρ hD h1 j u.1 u.2.1 u.2.2
    let uN : NormalWord hD := ⟨u', hu1, hu2⟩
    have h6 : Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl (twistLetter hq Ψ j).1) (twistLetter hq Ψ j).2
        (basis hD u) = basis hD uN :=
      (congrArg _ (basis_apply hD u)).trans (hu4.trans (basis_apply hD uN).symm)
    rw [LinearMap.comp_apply, LinearMap.zero_apply, h6, Module.Basis.coord_apply, Module.Basis.repr_self]
    refine Finsupp.single_eq_of_ne fun e => hw j ?_
    rw [e]
    exact hu3
  exact LinearMap.congr_fun h5 y

end Normal

/-! ### The closed vectors in the span of the letters of the twist -/

section Closed

variable [Finite J]

omit [Algebra ℚ K] in
/-- The rank of the normal word `a₁₍ₘ₁₎ ⋯ aᵣ₍ₘᵣ₎ m_j` is the sum of the ranks of the letters and of `m_j`. -/
theorem lrank_weylLetters (l : List (Neg I q × ℤ)) (j : J) :
    lrank (negFlowRank q ρ) (weylLetters l j) =
      wordRank (fun x => flowRank I q (.inl x)) l + flowLetterRank q ρ j := by
  simp [lrank, weylLetters, wordRank, Function.comp_def]

omit [Finite J] in
/-- **The classes of the closed vectors `e_j x`** lie in the span of the images of the operators `e_j` of the twist on
the reduction: `[e_j x] = e_j [x]`. -/
theorem closedFlowClass_mem_of_mem_iSup_map {y : NegExt q Ψ ρ}
    (hy : y ∈ ⨆ j : Fin (twistData p q Ψ hq g).length, (closedFlow q g Ψ ρ).map
      (Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl (twistLetter hq Ψ j).1) (twistLetter hq Ψ j).2)) :
    y ∈ closedFlow q g Ψ ρ ∧ ∀ hy' : y ∈ closedFlow q g Ψ ρ, closedFlowClass q g Ψ ρ ⟨y, hy'⟩ ∈
      ⨆ j, LinearMap.range (ModeLocalization.towerE (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) j) := by
  refine Submodule.iSup_induction _ (motive := fun y => y ∈ closedFlow q g Ψ ρ ∧ ∀ hy : y ∈ closedFlow q g Ψ ρ,
    closedFlowClass q g Ψ ρ ⟨y, hy⟩ ∈ ⨆ j, LinearMap.range (ModeLocalization.towerE (twistData p q Ψ hq g)
      (flowBundled q g Ψ ρ) j)) hy ?_ ?_ ?_
  · rintro j _ ⟨y', hy', rfl⟩
    refine ⟨op_mem_closedFlow hq Ψ ρ (twistLetter_mem hq Ψ j) hy', fun hy => ?_⟩
    exact (le_iSup (fun j => LinearMap.range (ModeLocalization.towerE (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) j))
      j)
      (LinearMap.mem_range.mpr ⟨_, towerE_closedFlowClass hq Ψ ρ j ⟨y', hy'⟩⟩)
  · exact ⟨zero_mem _, fun hy => by
      rw [show (⟨0, hy⟩ : closedFlow q g Ψ ρ) = 0 from rfl, map_zero]
      exact zero_mem _⟩
  · rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨add_mem ha hb, fun hab => ?_⟩
    rw [show (⟨a + b, hab⟩ : closedFlow q g Ψ ρ) = ⟨a, ha⟩ + ⟨b, hb⟩ from rfl, map_add]
    exact add_mem (ha' ha) (hb' hb)

/-- **`A ∩ R₊V = R₊A`.** Let `Ψ` be irrational, `q = 0` and `g` a flow with `IsFlowShape`. If a closed vector `v`
lies in the span of the images of the letters `e_{u,m}` of the twist in the affine algebra of `𝔭` with the letters,
then its class `[v]` lies in the span of the images of the operators `e_{u,m}` of the twist on the reduction. -/
theorem closedFlowClass_mem_iSup_towerE (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) (hg : IsFlowShape q g)
    {v : NegExt q Ψ ρ} (hv : v ∈ closedFlow q g Ψ ρ) (hR : v ∈ twistLetterRange hq Ψ (g := g) ρ) :
    closedFlowClass q g Ψ ρ ⟨v, hv⟩ ∈
      ⨆ j, LinearMap.range (ModeLocalization.towerE (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) j) := by
  classical
  obtain ⟨lt, hlt, hsplit⟩ := exists_twistOrder hq Ψ (p := p) (g := g)
  obtain ⟨g', c, -, -, γ, _, g₀, hg₀, w, hw1, -, -, hw2, hbasis⟩ := exists_closedFlow_basis_freeWords hq ρ hΨ hg
  obtain ⟨-, hsp⟩ := hbasis lt
  -- the order of the letters: the creation operators, among them the letters of the twist first
  let : LinearOrder (LinearOPE.Letter (Neg I q ⊕ J)) := pbwOrder g₀ hg₀ (borelLetters q) lt
  have : CreationFirst (Neg I q ⊕ J) := creationFirst_pbwOrder g₀ hg₀ _ lt
  have hS : IsSplitOrder (borelLetters q) lt g₀ := isSplitOrder_pbwOrder g₀ hg₀ _ lt fun y hy => hy.1
  have h1 := eq_twistLetter_of_lt_pbwOrder_of_mem hq (J := J) hg₀ (B := borelLetters q) (twistLetter_mem hq Ψ)
    (lt := lt) fun y hy j h => mem_range_twistLetter_of_lt hq Ψ hsplit hy h
  have hD : IsLie ((negOPE p q Ψ).extend (negRep q Ψ ρ)) := (negOPE_isLie p q Ψ).extend (negRep q Ψ ρ)
  -- the basis `b · w_ω` of the closed vectors, and the indices with words `b` without a letter of the twist
  let F : {l : List (Neg I q × ℤ) // (∀ y ∈ l, y ∈ borelLetters q) ∧ IsPBWWord (negOPE p q Ψ) lt l} ×
      freeWords K J p q Ψ g' g₀ → NegExt q Ψ ρ := fun bω => negWordOp q Ψ ρ bω.1.1 (w bω.2)
  let tf : Set ({l : List (Neg I q × ℤ) // (∀ y ∈ l, y ∈ borelLetters q) ∧ IsPBWWord (negOPE p q Ψ) lt l} ×
      freeWords K J p q Ψ g' g₀) := {bω | ∀ y ∈ bω.1.1, y ∉ Set.range (twistLetter (p := p) hq Ψ (g := g))}
  -- (1) the vectors `b · w_ω` without a letter of the twist are linearly independent modulo `R₊V`
  have hli : LinearIndependent K fun i : tf =>
      Submodule.Quotient.mk (p := twistLetterRange hq Ψ (g := g) ρ) (F i.1) := by
    have hneg : ∀ i : tf, ∀ y ∈ i.1.1.1 ++ i.1.2.1.1, y.2 < 0 := fun i y hy => by
      rcases List.mem_append.mp hy with hy | hy
      · exact (i.1.1.2.1 y hy).1
      · exact (i.1.2.2.1 y hy).1
    -- the leading normal word `b s m_j` of `b · w_ω`
    let wn : tf → NormalWord hD := fun i => ⟨weylLetters (i.1.1.1 ++ i.1.2.1.1) i.1.2.1.2, fun z hz => by
      rcases List.mem_append.mp hz with hz | hz
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
        exact hneg i y hy
      · rw [List.mem_singleton.mp hz]
        exact neg_one_lt_zero,
      (isNormal_weylLetters_iff (negOPE_isLie p q Ψ) hS (hneg i) _).mpr ⟨i.1.1.1, i.1.2.1.1, rfl, i.1.1.2.1,
        i.1.1.2.2, fun y hy => (i.1.2.2.1 y hy).2.1, i.1.2.2.2⟩⟩
    have hinj : Function.Injective wn := by
      rintro ⟨⟨⟨b, hb⟩, ⟨⟨s, j⟩, hs⟩⟩, hi⟩ ⟨⟨⟨b', hb'⟩, ⟨⟨s', j'⟩, hs'⟩⟩, hi'⟩ h
      have h2 := weylLetters_injective (show (fun x : List (Neg I q × ℤ) × J => weylLetters x.1 x.2) (b ++ s, j) =
        (fun x : List (Neg I q × ℤ) × J => weylLetters x.1 x.2) (b' ++ s', j') from congrArg Subtype.val h)
      simp only [Prod.mk.injEq] at h2
      obtain ⟨e1, e2⟩ := append_eq_append_of_mem hb.1 hb'.1 (fun y hy => (hs.1 y hy).2.1)
        (fun y hy => (hs'.1 y hy).2.1) h2.1
      obtain rfl : j = j' := h2.2
      subst e1 e2
      rfl
    have hwS : ∀ i, wn i ∈ {u : NormalWord hD | ∀ j : Fin (twistData p q Ψ hq g).length,
        LinearOPE.letter (.inl (twistLetter hq Ψ j).1) (twistLetter hq Ψ j).2 ∉ u.1} := fun i j₁ hj₁ => by
      rcases List.mem_append.mp hj₁ with h | h
      · obtain ⟨y, hy, e⟩ := List.mem_map.mp h
        have e' : y = twistLetter hq Ψ j₁ := letter_inl_injective (G := Neg I q) (J := J) e
        rcases List.mem_append.mp hy with hy | hy
        · exact i.2 y hy ⟨j₁, e'.symm⟩
        · exact (i.1.2.2.1 y hy).2.1 (e' ▸ twistLetter_mem hq Ψ j₁)
      · have e1 := congrArg (fun z : LinearOPE.Letter (Neg I q ⊕ J) => (ofLex z).2) (List.mem_singleton.mp h)
        simp at e1
    refine linearIndependent_mkQ_of_leading (basis hD) (fun u => lrank (negFlowRank q ρ) u.1)
      (fun u hu v hv => coord_eq_zero_of_mem_twistLetterRange hq Ψ ρ hD h1 u hu hv) hinj hwS fun i => ?_
    -- `b · w_ω` is its leading word plus a vector of smaller rank
    have e1 : basis hD (wn i) = negWordOp q Ψ ρ i.1.1.1
        (Voa.word ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (weylList i.1.2.1.1 i.1.2.1.2)) := by
      rw [basis_apply, word_weylList_eq_negWordOp, ← negWordOp_append, ← word_weylList_eq_negWordOp,
        word_weylList_eq]
    have e2 : lrank (negFlowRank q ρ) (wn i).1 = wordRank (fun x => flowRank I q (.inl x)) i.1.1.1 +
        (wordRank (fun x => flowRank I q (.inl x)) i.1.2.1.1 + flowLetterRank q ρ i.1.2.1.2) := by
      change lrank _ (weylLetters _ _) = _
      rw [lrank_weylLetters]
      simp only [wordRank, List.map_append, List.sum_append]
      ring
    have h2 : F i.1 - basis hD (wn i) ∈ rankLT ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (negFlowRank q ρ)
        (lrank (negFlowRank q ρ) (wn i).1) := by
      rw [e1, ← map_sub, e2]
      exact negWordOp_mem_rankLT Ψ ρ (fun y hy => (i.1.1.2.1 y hy).1) (hw2 i.1.2)
    refine (rankLT_le_span_isNormal hD (isRank_negFlowRank q Ψ ρ) _).trans (Submodule.span_mono ?_) h2
    rintro _ ⟨l, ⟨hl1, hl2⟩, hl3, rfl⟩
    exact ⟨⟨l, hl1, hl3⟩, hl2, basis_apply hD _⟩
  -- (2) the span `Y` of the images of the letters of the twist on the closed vectors
  let Y : Submodule K (NegExt q Ψ ρ) := ⨆ j : Fin (twistData p q Ψ hq g).length, (closedFlow q g Ψ ρ).map
    (Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl (twistLetter hq Ψ j).1) (twistLetter hq Ψ j).2)
  have hYR : Y ≤ twistLetterRange hq Ψ (g := g) ρ := iSup_mono fun j => LinearMap.map_le_range
  -- the vectors `b · w_ω` whose word `b` contains a letter of the twist lie in `Y`
  have hFY : ∀ i ∉ tf, F i ∈ Y := fun i hi => by
    obtain ⟨k, b', e, hb', -⟩ := (hsplit i.1.1).mp i.1.2
    have hk : rootWord hq Ψ k ≠ [] := fun hk => hi (show ∀ y ∈ i.1.1, _ by
      rw [e, hk, List.nil_append]
      exact fun y hy => (hb' y hy).2)
    obtain ⟨z, l, hzl⟩ := List.exists_cons_of_ne_nil hk
    obtain ⟨j, rfl⟩ := mem_rootWord hq Ψ (show z ∈ rootWord hq Ψ k by rw [hzl]; exact List.mem_cons_self)
    have hcl : negWordOp q Ψ ρ (l ++ b') (w i.2) ∈ closedFlow q g Ψ ρ := by
      refine negWordOp_mem_closedFlow q Ψ ρ hq (fun y hy => ?_) (hw1 i.2)
      rcases List.mem_append.mp hy with hy | hy
      · obtain ⟨j', rfl⟩ := mem_rootWord hq Ψ (show y ∈ rootWord hq Ψ k by
          rw [hzl]; exact List.mem_cons_of_mem _ hy)
        exact twistLetter_mem hq Ψ j'
      · exact (hb' y hy).1
    refine Submodule.mem_iSup_of_mem j ⟨_, hcl, ?_⟩
    change Voa.op _ _ _ (negWordOp q Ψ ρ (l ++ b') (w i.2)) = negWordOp q Ψ ρ i.1.1 (w i.2)
    rw [e, hzl, List.cons_append, negWordOp_cons]
  -- (3) `v = z + y` with `z` in the span of the vectors without a letter of the twist and `y ∈ Y`
  have hsup : closedFlow q g Ψ ρ ≤ Submodule.span K (F '' tf) ⊔ Y := by
    rw [← hsp, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    by_cases hi : i ∈ tf
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨i, hi, rfl⟩)
    · exact Submodule.mem_sup_right (hFY i hi)
  obtain ⟨z, hz, y, hy, hzy⟩ := Submodule.mem_sup.mp (hsup hv)
  have hzR : z ∈ twistLetterRange hq Ψ (g := g) ρ := by
    rw [show z = v - y by rw [← hzy, add_sub_cancel_right]]
    exact sub_mem hR (hYR hy)
  -- `z ∈ R₊V` forces `z = 0`
  have hz0 : z = 0 := by
    rw [Set.image_eq_range] at hz
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hz
    have h0 : Finsupp.linearCombination K (fun i : tf =>
        Submodule.Quotient.mk (p := twistLetterRange hq Ψ (g := g) ρ) (F i.1)) c = 0 := by
      rw [Finsupp.linearCombination_apply]
      have h3 := congrArg (twistLetterRange hq Ψ (g := g) ρ).mkQ hc
      have h4 : (twistLetterRange hq Ψ (g := g) ρ).mkQ z = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hzR
      rw [map_finsuppSum, h4] at h3
      simpa only [map_smul, Submodule.mkQ_apply] using h3
    rw [← hc, linearIndependent_iff.mp hli c h0, Finsupp.sum_zero_index]
  obtain rfl : v = y := by rw [← hzy, hz0, zero_add]
  exact (closedFlowClass_mem_of_mem_iSup_map hq Ψ ρ hy).2 hv

end Closed

end TwistOrder

end General

end W1Infinity.BRST.Hook
