module

public import VertexAlgebraTools.WeylModules.Freeness

/-!
# Normal words, commuting creation operators and words of a subalgebra

Let `D` be a list of linear operator products with skew-symmetry and the Jacobi identity, so that the ordered words in
the creation operators are a basis of `Voa D` (`basis`). This file contains two statements about this basis for a fixed
order of the modes `a₍ₘ₎`. A mode in a word is also called a letter of the word, as in the type `Letter G` of all modes.
The letters of a representation are always written `m_j`.

* `coord_lop_eq_zero`: let `tw i` be a family of even creation operators with vanishing brackets that come first in the
  order: every mode smaller than some `tw i` is itself an operator `tw i'`. Then **the coordinates at the normal words
  without these operators vanish on the images of the operators `tw i`**. So these coordinates vanish on the span of the
  images, the analogue of the ideal `R₊` of positive degree of the polynomial algebra of the operators `tw i`.
* `lword_weylLetters_mem_span`: let `B` be a set of fields of `D` that is closed under the brackets, and `S` a set of
  letters `m_j` of a representation that is stable under the fields of `B`. If the creation operators of the fields of
  `B` come before the letters `m_j` in the mode `-1`, then **a word `a₁₍ₘ₁₎ ⋯ aᵣ₍ₘᵣ₎ m_j` with fields `aᵢ ∈ B` in
  arbitrary modes and `j ∈ S` is a combination of normal words `b m_{j'}`** with an ordered word `b` in creation
  operators of the fields of `B` and `j' ∈ S`.

*Proof of the first statement.* The operator `tw i` applied to a normal word gives a normal word that contains `tw i`
(`exists_lword_cons_eq`): it is moved to its place among the first operators of the word, which are operators `tw i'`,
and these commute with it (`lword_comm_of_family`). So the coordinate at a normal word without such operators vanishes.

*Proof of the second statement.* The words of this form, together with the words that end with an annihilation operator,
are stable under the straightening rules (`stable_weylLetters`): the bracket of two fields of `B` is a combination of
fields of `B`; a field of `B` meets the letter `m_j` only if its mode is not negative, and then the bracket is a
letter `m_{j'}`, `j' ∈ S`, in the mode `-1` or a letter in a nonnegative mode; there are no constant terms between a
field and a letter. The words that end with an annihilation operator are zero (`lword_append_eq_zero`), and in a
normal word that ends with `m_j₍₋₁₎` all modes are negative (`neg_of_isNormal_weylLetters`).
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.LinearOPE

open VertexSuperAlgebra

/-! ### Coordinates and commuting operators -/

section Coord

variable {R G : Type*} [CommRing R] [Algebra ℚ R] {D : LinearOPE R G} (hD : D.IsLie) [LinearOrder (Letter G)]
  [CreationFirst G] {ι : Type*} {tw : ι → Letter G} (hneg : ∀ i, (ofLex (tw i)).1 < 0)
  (heven : ∀ i, D.par (ofLex (tw i)).2 = Parity.even) (hbr : ∀ i i', modeBr D (tw i) (tw i') = 0)
  (hmin : ∀ i y, y < tw i → ∃ i', y = tw i')

omit [Algebra ℚ R] [LinearOrder (Letter G)] [CreationFirst G] in
include heven hbr in
/-- **Two operators of the family commute in every word**: they are even, and their bracket vanishes. -/
theorem lword_comm_of_family (i i' : ι) (u : List (Letter G)) :
    lword D (tw i :: tw i' :: u) = lword D (tw i' :: tw i :: u) := by
  have h := lword_pair (D := D) [] u (tw i) (tw i')
  rw [hbr, map_zero, add_zero, sg, heven, heven, Parity.koszulSign_even_left, one_smul] at h
  exact h

omit [Algebra ℚ R] [CreationFirst G] in
include hneg heven hbr hmin in
/-- **An operator of the family applied to a normal word** gives a normal word that contains this operator: it is moved
to its place among the first operators of the word, which belong to the family and commute with it. If the given word is
normal with `z` in front, and `z` may stand before the operator of the family, then so is the new word. -/
theorem exists_lword_cons_eq (i : ι) (u : List (Letter G)) (hu : ∀ x ∈ u, (ofLex x).1 < 0)
    (hn : u.IsChain fun x y => ¬(y < x ∨ x = y ∧ D.par (ofLex x).2 = Parity.odd)) :
    ∃ u' : List (Letter G), (∀ x ∈ u', (ofLex x).1 < 0) ∧
      u'.IsChain (fun x y => ¬(y < x ∨ x = y ∧ D.par (ofLex x).2 = Parity.odd)) ∧ tw i ∈ u' ∧
        lword D (tw i :: u) = lword D u' ∧
        ∀ z, ¬(tw i < z ∨ z = tw i ∧ D.par (ofLex z).2 = Parity.odd) →
          (z :: u).IsChain (fun x y => ¬(y < x ∨ x = y ∧ D.par (ofLex x).2 = Parity.odd)) →
          (z :: u').IsChain (fun x y => ¬(y < x ∨ x = y ∧ D.par (ofLex x).2 = Parity.odd)) := by
  set Rl : Letter G → Letter G → Prop := fun x y => ¬(y < x ∨ x = y ∧ D.par (ofLex x).2 = Parity.odd) with hRl
  have hRlt : ∀ x y, x < y → Rl x y := fun x y h h' => h'.elim (fun h'' => lt_asymm h h'') fun h'' => h.ne h''.1
  induction u with
  | nil =>
    refine ⟨[tw i], fun x hx => ?_, List.isChain_singleton _, List.mem_singleton_self _, rfl,
      fun z hz _ => List.isChain_pair.mpr hz⟩
    rw [List.mem_singleton.mp hx]
    exact hneg i
  | cons y u ih =>
    have hu' : ∀ x ∈ u, (ofLex x).1 < 0 := fun x hx => hu x (List.mem_cons_of_mem _ hx)
    have hn' : u.IsChain Rl := hn.tail
    by_cases hy : y < tw i
    · -- the first letter is a letter of the family: it commutes with `tw i`
      obtain ⟨i', rfl⟩ := hmin i y hy
      obtain ⟨u'', hu1, -, hu3, hu4, hu5⟩ := ih hu' hn'
      have hR : Rl (tw i') (tw i) := hRlt _ _ hy
      refine ⟨tw i' :: u'', fun x hx => ?_, hu5 _ hR hn, List.mem_cons_of_mem _ hu3, ?_, fun z hz hzc => ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact hneg i'
        · exact hu1 x hx
      · rw [lword_comm_of_family heven hbr]
        change lop (tw i') (lword D (tw i :: u)) = lop (tw i') (lword D u'')
        rw [hu4]
      · exact List.isChain_cons_cons.mpr ⟨(List.isChain_cons_cons.mp hzc).1, hu5 _ hR hn⟩
    · -- `tw i` may stand before the first letter
      have hR : Rl (tw i) y := fun h => h.elim hy fun h' => by
        have e := h'.2
        rw [heven] at e
        exact Parity.noConfusion e
      refine ⟨tw i :: y :: u, fun x hx => ?_, List.isChain_cons_cons.mpr ⟨hR, hn⟩, List.mem_cons_self, rfl,
        fun z hz _ => List.isChain_cons_cons.mpr ⟨hz, List.isChain_cons_cons.mpr ⟨hR, hn⟩⟩⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hneg i
      · exact hu x hx

include hneg heven hbr hmin in
/-- **The coordinates at the normal words without operators of the family vanish on the images of these operators.** Let
the `tw i` be even creation operators with vanishing brackets such that every mode smaller than one of them belongs to
the family. Then the coordinate of `tw i · v` at a normal word that contains no operator of the family is zero, for
every vector `v`. -/
theorem coord_lop_eq_zero (ν : NormalWord hD) (hν : ∀ i, tw i ∉ ν.1) (i : ι) (v : D.Voa) :
    (basis hD).coord ν (lop (tw i) v) = 0 := by
  classical
  have h5 : (basis hD).coord ν ∘ₗ lop (tw i) = 0 := (basis hD).ext fun u => by
    obtain ⟨u', hu1, hu2, hu3, hu4, -⟩ := exists_lword_cons_eq hneg heven hbr hmin i u.1 u.2.1
      ((isNormal_iff hD _).mp u.2.2)
    let uN : NormalWord hD := ⟨u', hu1, (isNormal_iff hD _).mpr hu2⟩
    have h6 : lop (tw i) (basis hD u) = basis hD uN := by
      rw [basis_apply, basis_apply]
      exact hu4
    rw [LinearMap.comp_apply, LinearMap.zero_apply, h6, Module.Basis.coord_apply, Module.Basis.repr_self]
    refine Finsupp.single_eq_of_ne fun e => hν i ?_
    rw [e]
    exact hu3
  exact LinearMap.congr_fun h5 v

end Coord

/-! ### Words of a subalgebra applied to the letters -/

section Span

variable {R G J : Type*} [CommRing R] [Algebra ℚ R] {D : LinearOPE R G} {ρ : LetterRep D J}
  (hE : (D.extend ρ).IsLie) [LinearOrder (Letter (G ⊕ J))] [CreationFirst (G ⊕ J)]

omit [Algebra ℚ R] [LinearOrder (Letter (G ⊕ J))] [CreationFirst (G ⊕ J)] in
/-- **A word that ends with an annihilation operator is zero**, since this operator annihilates the vacuum. -/
theorem lword_append_eq_zero (v : List (Letter (G ⊕ J))) {x : Letter (G ⊕ J)} (hx : 0 ≤ (ofLex x).1) :
    lword (D.extend ρ) (v ++ [x]) = 0 := by
  induction v with
  | nil => exact Voa.op_vac _ _ hx
  | cons y v ih =>
    change lop y (lword (D.extend ρ) (v ++ [x])) = 0
    rw [ih, map_zero]

/-- **The words of a subalgebra applied to the letters are stable under the straightening.** Let `B` be a set of fields
closed under the brackets and `S` a set of letters stable under the fields of `B`, and let the creation operators of the
fields of `B` come before the letters `m_j₍₋₁₎`. The words `a₁₍ₘ₁₎ ⋯ aᵣ₍ₘᵣ₎ m_j` with `aᵢ ∈ B`, arbitrary modes `mᵢ` and
`j ∈ S`, together with the words that end with an annihilation operator, are stable under the reductions of the
straightening rules. -/
theorem stable_weylLetters {B : Set G} (hB : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ (D.lin a b).support, c ∈ B) {S : Set J}
    (hS : ∀ a ∈ B, ∀ j ∈ S, ∀ i ∈ (ρ.act a j).support, i ∈ S)
    (hlt : ∀ a ∈ B, ∀ m : ℤ, m < 0 → ∀ j, (letter (.inl a) m : Letter (G ⊕ J)) < letter (.inr j) (-1)) :
    hE.modes.rules.Stable fun w => (∃ l j, w = weylLetters (G := G) l j ∧ (∀ y ∈ l, y.1 ∈ B) ∧ j ∈ S) ∨
      ∃ v x, 0 ≤ (ofLex x).1 ∧ w = v ++ [x] := by
  classical
  rintro p x y q t hr (⟨l, j, e, hl, hj⟩ | ⟨v, z, hz, e⟩) ht
  · rcases List.eq_nil_or_concat q with rfl | ⟨q', u, rfl⟩
    · -- the pair is at the end: `x` is a field of `B` and `y` the letter `m_j₍₋₁₎`
      have e1 : p ++ [x] ++ [y] = (l.map fun y => letter (.inl y.1) y.2) ++ [letter (.inr j) (-1)] := by
        simpa [weylLetters] using e
      obtain ⟨e2, e3⟩ := List.append_inj' e1 rfl
      obtain rfl : y = letter (.inr j) (-1) := by simpa using e3
      obtain ⟨l₁, l₂, rfl, hl₁, hl₂⟩ := List.map_eq_append_iff.mp e2.symm
      obtain ⟨⟨a, m⟩, rfl, hx⟩ : ∃ y₀, l₂ = [y₀] ∧ letter (.inl y₀.1) y₀.2 = x := by
        obtain ⟨y₀, h⟩ := List.map_eq_singleton_iff.mp hl₂
        exact ⟨y₀, h.1, h.2⟩
      subst hx
      have ha : a ∈ B := hl (a, m) (by simp)
      -- a field before the letter in the wrong order is an annihilation operator
      have hm : 0 ≤ m := by
        by_contra hm
        rcases hr with h | h
        · exact absurd (hlt a ha m (by omega) j) (not_lt.mpr h.le)
        · exact absurd (congrArg (fun z : Letter (G ⊕ J) => (ofLex z).2) h.1) (by simp)
      rcases hE.modes.mem_support_reduct ht with ⟨rfl, -⟩ | ⟨c, hc, rfl⟩ | ⟨-, hc⟩
      · exact Or.inr ⟨p ++ [letter (.inr j) (-1)], letter (.inl a) m, hm, by simp⟩
      · -- the bracket is a letter of `S` in the mode `m - 1`
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hc)
        change d ∈ ((ρ.act a j).mapDomain Sum.inr).support at hd
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hd)
        rcases eq_or_lt_of_le hm with rfl | hm1
        · refine Or.inl ⟨l₁, i, ?_, fun y hy => hl y (by simp [hy]), hS a ha j hj i hi⟩
          rw [weylLetters, hl₁]
          simp
        · exact Or.inr ⟨p, letter (.inr i) (m + -1), by change (0 : ℤ) ≤ m + -1; omega, List.append_nil _⟩
      · exact absurd (by simp [modeBr, const, extend] : (modeBr (D.extend ρ) (letter (.inl a) m)
          (letter (.inr j) (-1))).2 = 0) hc
    · -- the pair is inside the word of the fields
      have e1 : p ++ x :: y :: q' ++ [u] = (l.map fun y => letter (.inl y.1) y.2) ++ [letter (.inr j) (-1)] := by
        simpa [weylLetters] using e
      obtain ⟨e2, e3⟩ := List.append_inj' e1 rfl
      obtain rfl : u = letter (.inr j) (-1) := by simpa using e3
      obtain ⟨l₁, l₂, rfl, hl₁, hl₂⟩ := List.map_eq_append_iff.mp e2.symm
      obtain ⟨⟨a, m⟩, l₂, rfl, hx, hl₂⟩ := List.map_eq_cons_iff.mp hl₂
      obtain ⟨⟨b, k⟩, l₃, rfl, hy, hl₃⟩ := List.map_eq_cons_iff.mp hl₂
      subst hx hy
      have hab : a ∈ B ∧ b ∈ B := ⟨hl (a, m) (by simp), hl (b, k) (by simp)⟩
      rcases hE.modes.mem_support_reduct ht with ⟨rfl, -⟩ | ⟨c, hc, rfl⟩ | ⟨rfl, -⟩
      · refine Or.inl ⟨l₁ ++ (b, k) :: (a, m) :: l₃, j, ?_, fun y hy => ?_, hj⟩
        · simp [weylLetters, hl₁, hl₃]
        · simp only [List.mem_append, List.mem_cons] at hy
          rcases hy with hy | rfl | rfl | hy
          · exact hl y (by simp [hy])
          · exact hab.2
          · exact hab.1
          · exact hl y (by simp [hy])
      · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hc)
        change d ∈ ((D.lin a b).mapDomain Sum.inl).support at hd
        obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hd)
        refine Or.inl ⟨l₁ ++ (c₀, m + k) :: l₃, j, ?_, fun y hy => ?_, hj⟩
        · simp [weylLetters, hl₁, hl₃]
        · simp only [List.mem_append, List.mem_cons] at hy
          rcases hy with hy | rfl | hy
          · exact hl y (by simp [hy])
          · exact hB a hab.1 b hab.2 c₀ hc₀
          · exact hl y (by simp [hy])
      · refine Or.inl ⟨l₁ ++ l₃, j, ?_, fun y hy => hl y (by simp only [List.mem_append] at hy ⊢; tauto), hj⟩
        simp [weylLetters, hl₁, hl₃]
  · -- the words that end with an annihilation operator
    rcases List.eq_nil_or_concat q with rfl | ⟨q', u, rfl⟩
    · have e1 : p ++ [x] ++ [y] = v ++ [z] := by simpa using e
      obtain ⟨-, e2⟩ := List.append_inj' e1 rfl
      obtain rfl : y = z := by simpa using e2
      have hx : 0 ≤ (ofLex x).1 := by
        rcases hr with h1 | ⟨h1, -⟩
        · exact CreationFirst.nonneg_of_le _ _ h1.le hz
        · rwa [h1]
      rcases hE.modes.mem_support_reduct ht with ⟨rfl, -⟩ | ⟨c, hc, rfl⟩ | ⟨-, hc⟩
      · exact Or.inr ⟨p ++ [y], x, hx, by simp⟩
      · obtain ⟨d, -, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hc)
        exact Or.inr ⟨p, letter d ((ofLex x).1 + (ofLex y).1), add_nonneg hx hz, by simp⟩
      · exact absurd ((D.extend ρ).const_eq_zero_of_nonneg _ _ hx hz) hc
    · refine Or.inr ⟨p ++ t ++ q', u, ?_, by simp⟩
      have e1 : p ++ x :: y :: q' ++ [u] = v ++ [z] := by simpa using e
      obtain ⟨-, e2⟩ := List.append_inj' e1 rfl
      obtain rfl : u = z := by simpa using e2
      exact hz

/-- **In a normal word with the letter `m_j₍₋₁₎` at the end all letters are creation operators**: the letters of a
normal word increase, and the annihilation operators come after all creation operators. -/
theorem neg_of_isNormal_weylLetters {l : List (G × ℤ)} {j : J} (h : IsNormal hE (weylLetters l j)) :
    ∀ y ∈ l, y.2 < 0 := by
  have h1 := (isNormal_iff hE _).mp h
  have h2 : (weylLetters (G := G) l j).Pairwise (· ≤ ·) :=
    List.isChain_iff_pairwise.mp (h1.imp fun x y hxy => not_lt.mp fun h' => hxy (Or.inl h'))
  rw [weylLetters, List.pairwise_append] at h2
  intro y hy
  by_contra hy0
  have h3 := h2.2.2 _ (List.mem_map_of_mem hy) _ (List.mem_singleton_self _)
  have h4 := CreationFirst.nonneg_of_le _ _ h3 (by change (0 : ℤ) ≤ y.2; omega)
  exact absurd h4 (by change ¬(0 : ℤ) ≤ -1; omega)

/-- **The words of a subalgebra applied to the letters are combinations of normal words of the same kind.** Let `B` be a
set of fields closed under the brackets, `S` a set of letters stable under the fields of `B`, and let the creation
operators of the fields of `B` come before the letters `m_j₍₋₁₎`. Then a word `a₁₍ₘ₁₎ ⋯ aᵣ₍ₘᵣ₎ m_j` with `aᵢ ∈ B`,
arbitrary modes and `j ∈ S` is a combination of normal words `b m_{j'}`, where `b` is a word in creation operators of
the fields of `B` and `j' ∈ S`. -/
theorem lword_weylLetters_mem_span {B : Set G} (hB : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ (D.lin a b).support, c ∈ B)
    {S : Set J} (hS : ∀ a ∈ B, ∀ j ∈ S, ∀ i ∈ (ρ.act a j).support, i ∈ S)
    (hlt : ∀ a ∈ B, ∀ m : ℤ, m < 0 → ∀ j, (letter (.inl a) m : Letter (G ⊕ J)) < letter (.inr j) (-1))
    {l : List (G × ℤ)} (hl : ∀ y ∈ l, y.1 ∈ B) {j : J} (hj : j ∈ S) :
    lword (D.extend ρ) (weylLetters l j) ∈ Submodule.span R (lword (D.extend ρ) '' {w | IsNormal hE w ∧
      ∃ l' j', w = weylLetters (G := G) l' j' ∧ (∀ y ∈ l', y.1 ∈ B ∧ y.2 < 0) ∧ j' ∈ S}) := by
  have h := hE.modes.rules.mem_span_of_good (lword_good hE) (stable_weylLetters hE hB hS hlt) _
    (Or.inl ⟨l, j, rfl, hl, hj⟩)
  refine Submodule.span_le.mpr ?_ h
  rintro _ ⟨v, ⟨⟨l', j', rfl, hl', hj'⟩ | ⟨v', x, hx, rfl⟩, hirr⟩, rfl⟩
  · exact Submodule.subset_span ⟨_, ⟨hirr, l', j', rfl,
      fun y hy => ⟨hl' y hy, neg_of_isNormal_weylLetters hE hirr y hy⟩, hj'⟩, rfl⟩
  · rw [SetLike.mem_coe, lword_append_eq_zero v' hx]
    exact zero_mem _

end Span

end VertexAlgebraTools.LinearOPE
