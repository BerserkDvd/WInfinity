module

public import W1Infinity.BRST.SpectralFlow.Twist.TwistComplexRange
public import W1Infinity.BRST.SpectralFlow.Twist.TwistLowest
public import W1Infinity.BRST.SpectralFlow.Twist.TwistMiura
public import W1Infinity.BRST.SpectralFlow.Twist.TwistPlainWords
public import W1Infinity.BRST.SpectralFlow.Twist.TwistPlainCoeff

import Mathlib.Tactic.Abel

/-!
# The BRST operator without the character on the Weyl modules of the column algebra, modulo the twist

Let `q = 0`, `g` a flow with `α = g q`, and `ρ` a representation of `𝔤𝔩(M+n|L)` of contravariant type. The degree of a
letter `m_j` of `ρ` is `letterCol q ρ j = ∑_r col(r) wt_j(r)`; let `k₀` be the lowest degree. `columnSpan k` is the Weyl
module `Ind_{𝔩[t]}^{𝔩̂} ρ_k` of the column algebra `𝔩` induced from the part `ρ_k` of `ρ` of the degree `k`, inside the
affine algebra `V` of `𝔭` with the letters. `R₊V` (`twistLetterRange`) and `R₊C` (`twistComplexRange`) are the spans of
the images of the letters `e_{u,m}` of the twist in `V` and in the BRST complex. `Q₀ = plainQ` is the BRST operator
without the character.

* `mem_twistLetterRange_of_plainQ`: **`Q₀` is injective modulo the letters of the twist on `columnSpan k` for every
  degree `k` above the degree `k₀` of a letter**: if `y ∈ columnSpan k`, `k > k₀`, and `Q₀ y ∈ R₊C`, then `y ∈ R₊V`.
  It is the part of `mem_iSup_towerE_of_lastBase` above the lowest degree.
* `eq_zero_of_pos_op_eq_zero`: **the invariants of `𝔪` have the lowest degree**: for irreducible `ρ`, a vector of the
  degree `k > k₀` that is annihilated by the matrix units of `𝔪` is zero, because it generates `ρ` with the matrix units
  of `𝔭`, which do not lower the degree.
* `repr_support_columnSpan`: the vectors of `columnSpan k` are combinations of normal words `u m_j`, with an ordered
  word `u` in the creation letters of the currents of the columns and a letter of the degree `k`.
* `mem_twistLetterRange_of_order`: the statement for a fixed order of the letters with the properties below.

*Proof.* Order the letters of `V` and of the affine algebra `M` of `𝔤𝔩(M+n|L)` with the letters in the same way
(`negLetterIncl`): the creation operators first, among them the letters of the twist, then the other currents of the
columns, then the other currents, then the letters `m_j`. Then the normal words form bases of `V` and of `M`
(`basis`). The normal words of `V` with a letter of the twist lie in `R₊V` (`basis_mem_twistLetterRange`), and `R₊M`
lies in the span of the normal words of `M` with a letter of the twist (`coord_lop_eq_zero`). Write `y = y₁ + y₀`,
where `y₁` is the part of `y` in the normal words with a letter of the twist, so `y₁ ∈ R₊V`, and `y₀ = ∑ u m_{c(u)}`
the part in the words `u m_j` without such letters, with `c(u) ∈ ρ_k` (`repr_support_columnSpan`).

For `a ∈ 𝔪` the map `Φ_a` of `TwistPlainCoeff` (the BRST operator without the character followed by the coefficient of
the ghost `c^a₍₋₁₎`) maps `R₊V` and, through the complex, `R₊C` into `R₊M`, so `Φ_a(y₀) = Φ_a(y) - Φ_a(y₁) ∈ R₊M`. On
the other hand `Φ_a(u m) = ± u (E_a m)` with the same word `u` in `M` (`plainCoeff_negWordOp`,
`plainCoeff_letterMap`). The coordinates of `Φ_a(y₀)` at the normal words `u m_i` of `M` are therefore `±(E_a c(u))_i`,
and they vanish since these words contain no letter of the twist. So `E_a c(u) = 0` for all `a ∈ 𝔪`: `c(u)` is an
invariant of `𝔪` of the degree `k > k₀`, hence zero. So `y₀ = 0` and `y = y₁ ∈ R₊V`.
-/

@[expose] public section

noncomputable section

universe u

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE

section Rep

variable {K : Type u} [Field K] [Algebra ℚ K] {I J : Type} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  (q : Fin n) (ρ : GlRep K (rowParity (n := n) p) J)

/-- **The invariants of `𝔪` have the lowest degree.** Let `ρ` be irreducible, and let `k` be larger than the degree
`k₀` of some letter. A vector of the degree `k` that is annihilated by all matrix units of `𝔪` is zero: otherwise it
would generate `ρ` with the operators of `𝔭`, which do not lower the degree. -/
theorem eq_zero_of_pos_op_eq_zero (hρ : ρ.IsIrreducible) {k₀ k : ℤ} (hk₀ : ∃ j, letterCol q ρ j = k₀) (hk : k₀ < k)
    {m : J →₀ K} (hm : m ∈ Finsupp.supported K K {j | letterCol q ρ j = k}) (h : ∀ a : Pos I q, ρ.op a.1 m = 0) :
    m = 0 := by
  by_contra h0
  obtain ⟨j₀, hj₀⟩ := hk₀
  -- the vectors of degree at least `k` are stable under the matrix units of `𝔭`
  have hT : ∀ x : Row n I × Row n I, deg q x ≤ 0 → ∀ v ∈ Finsupp.supported K K {j | k ≤ letterCol q ρ j},
      ρ.op x v ∈ Finsupp.supported K K {j | k ≤ letterCol q ρ j} := by
    intro x hx v hv
    rw [Finsupp.supported_eq_span_single] at hv
    refine Submodule.span_induction (p := fun v _ => ρ.op x v ∈ Finsupp.supported K K {j | k ≤ letterCol q ρ j})
      ?_ (by rw [map_zero]; exact zero_mem _) (fun u v _ _ hu hv => by rw [map_add]; exact add_mem hu hv)
      (fun c v _ hv => by rw [map_smul]; exact Submodule.smul_mem _ c hv) hv
    rintro _ ⟨j, hj, rfl⟩
    rw [GlRep.op_single, one_smul, Finsupp.mem_supported]
    intro i hi
    have h1 := letterCol_act q ρ (Finset.mem_coe.mp hi)
    have h2 : k ≤ letterCol q ρ j := hj
    change k ≤ letterCol q ρ i
    omega
  have htop := ρ.satisfies_op.eq_top hρ.family (fun x => deg q x ≤ 0) (W := Submodule.span K {m})
    (T := Finsupp.supported K K {j | k ≤ letterCol q ρ j}) (fun x hx v hv => ?_) hT ?_ ?_
  · have h1 : Finsupp.single j₀ (1 : K) ∈ Finsupp.supported K K {j | k ≤ letterCol q ρ j} := htop ▸ Submodule.mem_top
    have h2 := (Finsupp.mem_supported K _).mp h1 (show j₀ ∈ ((Finsupp.single j₀ (1 : K)).support : Set J) by simp)
    change k ≤ letterCol q ρ j₀ at h2
    omega
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [map_smul, h ⟨x, not_le.mp hx⟩, smul_zero]
    exact zero_mem _
  · refine (Submodule.span_singleton_le_iff_mem _ _).mpr ?_
    exact Finsupp.supported_mono (fun j hj => le_of_eq (Eq.symm hj)) hm
  · exact fun h1 => h0 (Submodule.span_singleton_eq_bot.mp h1)


end Rep


section Order

variable {K : Type u} [Field K] [Algebra ℚ K] {I J : Type} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  {q : Fin n} (hq : (q : ℕ) = 0) (Ψ : K) {g : Fin n → ℕ} (ρ : GlRep K (rowParity (n := n) p) J)

/-- The letters of the affine algebra of `𝔭` with letters as letters of the algebra of `𝔤𝔩(M+n|L)` with letters. -/
def negLetterIncl (x : Letter (Neg I q ⊕ J)) : Letter ((Row n I × Row n I) ⊕ J) :=
  LinearOPE.letter (Sum.map Subtype.val id (ofLex x).2) (ofLex x).1

omit [Fintype I] [DecidableEq I] in
/-- Different letters of the affine algebra of `𝔭` are different letters of the algebra of `𝔤𝔩(M+n|L)`. -/
theorem negLetterIncl_injective : Function.Injective (negLetterIncl (I := I) (n := n) (q := q) (J := J)) := by
  intro x y h
  have h1 : (ofLex x).1 = (ofLex y).1 := congrArg (fun z => (ofLex z).1) h
  have h2 : Sum.map Subtype.val id (ofLex x).2 = Sum.map Subtype.val id (ofLex y).2 :=
    congrArg (fun z => (ofLex z).2) h
  exact ofLex.injective (Prod.ext h1 ((Subtype.val_injective.sumMap Function.injective_id) h2))

omit [Fintype I] [DecidableEq I] in
/-- The word `u m_j` of the affine algebra of `𝔭` is the word `u m_j` of the algebra of `𝔤𝔩(M+n|L)`. -/
theorem weylLetters_map_negLetterIncl (l : List (Neg I q × ℤ)) (j : J) :
    (weylLetters l j).map negLetterIncl = weylLetters (l.map fun y => (y.1.1, y.2)) j := by
  simp [weylLetters, negLetterIncl, Function.comp_def]

/-- The letter of a twist datum in the affine algebra of `𝔭` with letters. -/
abbrev twistNegLetter (j : Fin (twistData p q Ψ hq g).length) : Letter (Neg I q ⊕ J) :=
  LinearOPE.letter (.inl (twistLetter hq Ψ j).1) (twistLetter hq Ψ j).2

/-- The letter of a twist datum in the algebra of `𝔤𝔩(M+n|L)` with letters. -/
abbrev twistGlLetter (j : Fin (twistData p q Ψ hq g).length) : Letter ((Row n I × Row n I) ⊕ J) :=
  LinearOPE.letter (.inl (twistLetter hq Ψ j).1.1) (twistLetter hq Ψ j).2

/-- The letter of the twist of the affine algebra of `𝔭` is the letter of the twist of the algebra of
`𝔤𝔩(M+n|L)`. -/
theorem negLetterIncl_twistNegLetter (j : Fin (twistData p q Ψ hq g).length) :
    negLetterIncl (twistNegLetter (J := J) hq Ψ j) = twistGlLetter hq Ψ j := rfl

variable [LinearOrder (Letter (Neg I q ⊕ J))] [CreationFirst (Neg I q ⊕ J)]

omit [CreationFirst (Neg I q ⊕ J)] in
/-- In a normal word `u m_j` in the creation letters of the currents of the columns, the letter `m_j` can be replaced by
any other letter, if these creation letters come before the letters `m_i`. -/
theorem isNormal_weylLetters_of (hlt : ∀ a : Neg I q, deg q a.1 = 0 → ∀ m : ℤ, m < 0 → ∀ j,
      (LinearOPE.letter (.inl a) m : Letter (Neg I q ⊕ J)) < LinearOPE.letter (.inr j) (-1))
    {l : List (Neg I q × ℤ)} (hl : ∀ y ∈ l, deg q y.1.1 = 0 ∧ y.2 < 0) {j : J}
    (h : IsNormal ((negOPE_isLie p q Ψ).extend (negRep q Ψ ρ)) (weylLetters l j)) (i : J) :
    IsNormal ((negOPE_isLie p q Ψ).extend (negRep q Ψ ρ)) (weylLetters l i) := by
  rw [isNormal_iff] at h ⊢
  rw [weylLetters, List.isChain_append] at h ⊢
  refine ⟨h.1, List.isChain_singleton _, fun x hx z hz => ?_⟩
  obtain rfl : LinearOPE.letter (.inr i) (-1) = z := by simpa using hz
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_of_getLast? hx)
  have h1 := hlt y.1 (hl y hy).1 y.2 (hl y hy).2 i
  exact fun h2 => h2.elim (fun h3 => lt_asymm h1 h3) fun h3 => h1.ne h3.1

/-- **A normal word that contains a letter of the twist** lies in the span of the images of the letters of the twist,
if these letters come first. -/
theorem basis_mem_twistLetterRange (hmin : ∀ (j : Fin (twistData p q Ψ hq g).length) y,
      y < twistNegLetter (J := J) hq Ψ j → ∃ j' : Fin (twistData p q Ψ hq g).length, y = twistNegLetter hq Ψ j')
    (v : NormalWord ((negOPE_isLie p q Ψ).extend (negRep q Ψ ρ)))
    (hv : ∃ j : Fin (twistData p q Ψ hq g).length, twistNegLetter hq Ψ j ∈ v.1) :
    basis ((negOPE_isLie p q Ψ).extend (negRep q Ψ ρ)) v ∈ twistLetterRange hq Ψ (g := g) ρ := by
  obtain ⟨j, hj⟩ := hv
  have hn := (isNormal_iff _ _).mp v.2.2
  rw [basis_apply]
  obtain ⟨x, rest, hxr⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hj)
  rw [hxr] at hj hn ⊢
  -- the first letter is a letter of the twist
  have h2 : (x :: rest).Pairwise (· ≤ ·) :=
    List.isChain_iff_pairwise.mp (hn.imp fun a b hab => not_lt.mp fun h' => hab (Or.inl h'))
  have h3 : x ≤ twistNegLetter hq Ψ j := by
    rcases List.mem_cons.mp hj with h | h
    · exact h.symm ▸ le_rfl
    · exact List.rel_of_pairwise_cons h2 h
  obtain ⟨j', rfl⟩ : ∃ j' : Fin (twistData p q Ψ hq g).length, x = twistNegLetter hq Ψ j' := by
    rcases eq_or_lt_of_le h3 with h | h
    · exact ⟨j, h⟩
    · exact hmin j x h
  exact Submodule.mem_iSup_of_mem j' (LinearMap.mem_range_self _ _)

/-- **The coordinates of the vectors of `columnSpan k`**: they are combinations of normal words `u m_j` with an ordered
word `u` in the creation letters of the currents of the columns and a letter `m_j` of the degree `k`. -/
theorem repr_support_columnSpan (hlt : ∀ a : Neg I q, deg q a.1 = 0 → ∀ m : ℤ, m < 0 → ∀ j,
      (LinearOPE.letter (.inl a) m : Letter (Neg I q ⊕ J)) < LinearOPE.letter (.inr j) (-1))
    {k : ℤ} {y : NegExt q Ψ ρ} (hy : y ∈ columnSpan q Ψ ρ k) :
    ∀ v ∈ ((basis ((negOPE_isLie p q Ψ).extend (negRep q Ψ ρ))).repr y).support,
      ∃ l j, v.1 = weylLetters l j ∧ (∀ z ∈ l, deg q z.1.1 = 0 ∧ z.2 < 0) ∧ letterCol q ρ j = k := by
  set hV := (negOPE_isLie p q Ψ).extend (negRep q Ψ ρ)
  let Y : Set (NormalWord hV) := {v | ∃ l j, v.1 = weylLetters l j ∧ (∀ z ∈ l, deg q z.1.1 = 0 ∧ z.2 < 0) ∧
    letterCol q ρ j = k}
  suffices h : y ∈ Submodule.span K (basis hV '' Y) from fun v hv => (basis hV).mem_span_image.mp h hv
  -- the currents of the columns are closed under the brackets, and they preserve the degree of the letters
  have hB : ∀ a ∈ {a : Neg I q | deg q a.1 = 0}, ∀ b ∈ {a : Neg I q | deg q a.1 = 0},
      ∀ c ∈ ((negOPE p q Ψ).lin a b).support, c ∈ {a : Neg I q | deg q a.1 = 0} := by
    intro a ha b hb c hc
    have hc' : c.1 ∈ (glBracket (R := K) (rowParity (n := n) p) a.1 b.1).support := by
      have h := Finsupp.mem_support_iff.mp hc
      rw [show (negOPE p q Ψ).lin a b = (glBracket (rowParity (n := n) p) a.1 b.1).subtypeDomain
        (fun z => deg q z ≤ 0) from rfl, Finsupp.subtypeDomain_apply] at h
      exact Finsupp.mem_support_iff.mpr h
    have h1 := deg_of_mem_support p q hc'
    change deg q c.1 = 0
    change deg q a.1 = 0 at ha
    change deg q b.1 = 0 at hb
    omega
  have hS : ∀ a ∈ {a : Neg I q | deg q a.1 = 0}, ∀ j ∈ {j | letterCol q ρ j = k},
      ∀ i ∈ ((negRep q Ψ ρ).act a j).support, i ∈ {j | letterCol q ρ j = k} := by
    intro a ha j hj i hi
    have h1 := letterCol_act q ρ hi
    change deg q a.1 = 0 at ha
    change letterCol q ρ j = k at hj
    change letterCol q ρ i = k
    omega
  refine (Submodule.span_le.mpr ?_ : columnSpan q Ψ ρ k ≤ _) hy
  rintro _ ⟨w, j, hw, hj, rfl⟩
  rw [negWordOp_letterVec]
  refine Submodule.span_mono ?_ (lword_weylLetters_mem_span hV hB hS (fun a ha m hm j => hlt a ha m hm j)
    (l := w) (fun z hz => by
      have := hw z hz
      change deg q z.1.1 = 0
      unfold deg
      rw [this, sub_self]) hj)
  rintro _ ⟨u, ⟨hu, l', j', rfl, hl', hj'⟩, rfl⟩
  have hneg : ∀ x ∈ weylLetters l' j', (ofLex x).1 < 0 := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
      exact (hl' z hz).2
    · rw [List.mem_singleton.mp hx]
      exact neg_one_lt_zero
  refine ⟨⟨weylLetters l' j', hneg, hu⟩, ⟨l', j', rfl, fun z hz => ⟨hl' z hz |>.1, (hl' z hz).2⟩, hj'⟩, ?_⟩
  exact basis_apply _ _

end Order


section Core

variable {K : Type u} [Field K] [Algebra ℚ K] {I J : Type} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  {q : Fin n} (hq : (q : ℕ) = 0) (Ψ : K) {g : Fin n → ℕ} (ρ : GlRep K (rowParity (n := n) p) J)

variable [LinearOrder (Letter (Neg I q ⊕ J))] [CreationFirst (Neg I q ⊕ J)]
  [LinearOrder (Letter ((Row n I × Row n I) ⊕ J))] [CreationFirst ((Row n I × Row n I) ⊕ J)]

omit [CreationFirst (Neg I q ⊕ J)] [CreationFirst ((Row n I × Row n I) ⊕ J)] in
/-- A normal word of the affine algebra of `𝔭` with letters is a normal word of the algebra of `𝔤𝔩(M+n|L)` with
letters, if the orders of the letters agree. -/
theorem isNormal_map_negLetterIncl (hcompat : ∀ x y : Letter (Neg I q ⊕ J), x < y ↔ negLetterIncl x < negLetterIncl y)
    {w : List (Letter (Neg I q ⊕ J))} (h : IsNormal ((negOPE_isLie p q Ψ).extend (negRep q Ψ ρ)) w) :
    IsNormal ((glOPE_isLie (rowParity (n := n) p) (Ψ - sdim K (rowParity (n := n) p)) 1).extend
      (ρ.letters (Ψ - sdim K (rowParity (n := n) p)) 1)) (w.map negLetterIncl) := by
  have hpar : ∀ x : Letter (Neg I q ⊕ J), (glExtOPE Ψ ρ).par (ofLex (negLetterIncl x)).2 =
      ((negOPE p q Ψ).extend (negRep q Ψ ρ)).par (ofLex x).2 := fun x => by
    change (glExtOPE Ψ ρ).par (Sum.map Subtype.val id (ofLex x).2) = _
    generalize (ofLex x).2 = z
    rcases z with a | j <;> rfl
  rw [isNormal_iff] at h ⊢
  rw [List.isChain_map]
  refine h.imp fun x y hxy => ?_
  rintro (h1 | ⟨h1, h2⟩)
  · exact hxy (Or.inl ((hcompat y x).mpr h1))
  · exact hxy (Or.inr ⟨negLetterIncl_injective h1, (hpar x).symm.trans h2⟩)


/-- **The statement for fixed orders of the letters.** Let the letters of the affine algebra of `𝔭` and of the algebra
of `𝔤𝔩(M+n|L)` with the letters be ordered in the same way, with the creation operators first, the letters of the twist
before all other letters, and the creation letters of the currents of the columns before the letters `m_j₍₋₁₎`. Let
`ρ` be irreducible, `k` larger than the degree `k₀` of some letter, `y ∈ columnSpan k` and `Q₀ y ∈ R₊C`. Then
`y ∈ R₊V`. -/
theorem mem_twistLetterRange_of_order (hρ : ρ.IsIrreducible) {k₀ : ℤ} (hk₀ : ∃ j, letterCol q ρ j = k₀) {k : ℤ}
    (hk : k₀ < k) {y : NegExt q Ψ ρ} (hy : y ∈ columnSpan q Ψ ρ k)
    (hQ : plainQ q Ψ ρ (toComplexExt q Ψ ρ y) ∈ twistComplexRange hq Ψ (g := g) ρ)
    (hcompat : ∀ x y : Letter (Neg I q ⊕ J), x < y ↔ negLetterIncl x < negLetterIncl y)
    (hlt : ∀ a : Neg I q, deg q a.1 = 0 → ∀ m : ℤ, m < 0 → ∀ j,
      (LinearOPE.letter (.inl a) m : Letter (Neg I q ⊕ J)) < LinearOPE.letter (.inr j) (-1))
    (hminV : ∀ (j : Fin (twistData p q Ψ hq g).length) y,
      y < twistNegLetter (J := J) hq Ψ j → ∃ j' : Fin (twistData p q Ψ hq g).length, y = twistNegLetter hq Ψ j')
    (hminM : ∀ (j : Fin (twistData p q Ψ hq g).length) y,
      y < twistGlLetter (J := J) hq Ψ j → ∃ j' : Fin (twistData p q Ψ hq g).length, y = twistGlLetter hq Ψ j') :
    y ∈ twistLetterRange hq Ψ (g := g) ρ := by
  classical
  set hV := (negOPE_isLie p q Ψ).extend (negRep q Ψ ρ)
  set hM := (glOPE_isLie (rowParity (n := n) p) (Ψ - sdim K (rowParity (n := n) p)) 1).extend
    (ρ.letters (Ψ - sdim K (rowParity (n := n) p)) 1)
  set BV := basis hV
  set BM := basis hM
  -- the part `y₀` of `y` in the normal words without letters of the twist, and the rest `y₁`
  let P : NormalWord hV → Prop := fun v => ∀ j : Fin (twistData p q Ψ hq g).length, twistNegLetter hq Ψ j ∉ v.1
  set c := BV.repr y
  set y₀ := BV.repr.symm (c.filter P)
  set y₁ := BV.repr.symm (c.filter (¬ P ·))
  have hsplit : y = y₁ + y₀ := by
    rw [← map_add, add_comm, Finsupp.filter_add_filter_not, LinearEquiv.symm_apply_apply]
  have hy₁ : y₁ ∈ twistLetterRange hq Ψ (g := g) ρ := by
    have h1 : y₁ ∈ Submodule.span K (BV '' {v | ¬ P v}) := BV.mem_span_image.mpr fun v hv => by
      rw [LinearEquiv.apply_symm_apply, Finset.mem_coe, Finsupp.support_filter, Finset.mem_filter] at hv
      exact hv.2
    refine Submodule.span_le.mpr ?_ h1
    rintro _ ⟨v, hv, rfl⟩
    refine basis_mem_twistLetterRange hq Ψ ρ hminV v ?_
    by_contra h
    exact hv fun j hj => h ⟨j, hj⟩
  -- `Φ_a(y₀)` lies in `R₊M`
  have hΦ : ∀ a : Pos I q, plainCoeff q Ψ ρ a y₀ ∈ twistGlRange q Ψ ρ hq (g := g) := fun a => by
    have h1 := rightContract_mem_twistGlRange q Ψ ρ hq a hQ
    have h2 := plainCoeff_mem_twistGlRange q Ψ ρ hq a hy₁
    have h3 : y₀ = y - y₁ := by rw [hsplit]; abel
    rw [h3, map_sub]
    exact sub_mem h1 h2
  -- the normal words of `y₀`
  have hsupp := repr_support_columnSpan Ψ ρ hlt hy
  have hy₀supp : ∀ v ∈ (BV.repr y₀).support, P v ∧ ∃ l j, v.1 = weylLetters l j ∧
      (∀ z ∈ l, deg q z.1.1 = 0 ∧ z.2 < 0) ∧ letterCol q ρ j = k := fun v hv => by
    rw [LinearEquiv.apply_symm_apply, Finsupp.support_filter, Finset.mem_filter] at hv
    exact ⟨hv.2, hsupp v hv.1⟩
  -- every coordinate of `y₀` vanishes
  suffices hz : y₀ = 0 by rw [hsplit, hz, add_zero]; exact hy₁
  refine BV.repr.injective ?_
  rw [map_zero]
  ext v
  by_contra hv0
  have hv : v ∈ (BV.repr y₀).support := Finsupp.mem_support_iff.mpr hv0
  obtain ⟨hPv, l, j, hvl, hl, hj⟩ := hy₀supp v hv
  -- the normal words `l m_i` of both algebras
  have hneg : ∀ (l' : List (Neg I q × ℤ)), (∀ z ∈ l', deg q z.1.1 = 0 ∧ z.2 < 0) → ∀ i : J,
      ∀ x ∈ weylLetters l' i, (ofLex x).1 < 0 := fun l' hl' i x hx => by
    simp only [weylLetters, List.mem_append, List.mem_map, List.mem_singleton] at hx
    rcases hx with ⟨z, hz, rfl⟩ | rfl
    · exact (hl' z hz).2
    · exact neg_one_lt_zero
  have hnegM : ∀ (l' : List (Neg I q × ℤ)), (∀ z ∈ l', deg q z.1.1 = 0 ∧ z.2 < 0) → ∀ i : J,
      ∀ x ∈ weylLetters (l'.map fun z => (z.1.1, z.2)) i, (ofLex x).1 < 0 := fun l' hl' i x hx => by
    rw [← weylLetters_map_negLetterIncl] at hx
    obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hx
    exact hneg l' hl' i x' hx'
  have hnM : ∀ (l' : List (Neg I q × ℤ)), (∀ i : J, IsNormal hV (weylLetters l' i)) → ∀ i : J,
      IsNormal hM (weylLetters (l'.map fun z => (z.1.1, z.2)) i) := fun l' hn i => by
    rw [← weylLetters_map_negLetterIncl]
    exact isNormal_map_negLetterIncl Ψ ρ hcompat (hn i)
  have hnV : ∀ i : J, IsNormal hV (weylLetters l i) := isNormal_weylLetters_of Ψ ρ hlt hl (hvl ▸ v.2.2)
  have hinjM : Function.Injective fun l' : List (Neg I q × ℤ) => l'.map fun z => (z.1.1, z.2) :=
    List.map_injective_iff.mpr fun z z' h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Subtype.ext h.1) h.2
  let FV : J → NormalWord hV := fun i => ⟨weylLetters l i, hneg l hl i, hnV i⟩
  let FM : J → NormalWord hM := fun i => ⟨weylLetters (l.map fun z => (z.1.1, z.2)) i, hnegM l hl i, hnM l hnV i⟩
  have hFV : Function.Injective FV := fun i i' h =>
    congrArg Prod.snd (weylLetters_injective (G := Neg I q) (J := J) (a₁ := (l, i)) (a₂ := (l, i'))
      (congrArg Subtype.val h))
  have hFM : Function.Injective FM := fun i i' h =>
    congrArg Prod.snd (weylLetters_injective (G := Row n I × Row n I) (J := J)
      (a₁ := (l.map fun z => (z.1.1, z.2), i)) (a₂ := (l.map fun z => (z.1.1, z.2), i')) (congrArg Subtype.val h))
  -- the coordinates at these words
  let ψ : NegExt q Ψ ρ →ₗ[K] (J →₀ K) := Finsupp.lcomapDomain FV hFV ∘ₗ BV.repr.toLinearMap
  let θ : (glExtOPE Ψ ρ).Voa →ₗ[K] (J →₀ K) := Finsupp.lcomapDomain FM hFM ∘ₗ BM.repr.toLinearMap
  have hψ : ∀ z i, ψ z i = BV.repr z (FV i) := fun _ _ => rfl
  have hθ : ∀ z i, θ z i = BM.repr z (FM i) := fun _ _ => rfl
  -- `θ` vanishes on `R₊M`, since the words `l m_i` contain no letter of the twist
  have hfree : ∀ (i : J) (j' : Fin (twistData p q Ψ hq g).length), twistGlLetter (J := J) hq Ψ j' ∉ (FM i).1 := by
    intro i j' h
    change twistGlLetter hq Ψ j' ∈ weylLetters (l.map fun z => (z.1.1, z.2)) i at h
    rw [← weylLetters_map_negLetterIncl, ← negLetterIncl_twistNegLetter] at h
    obtain ⟨x, hx, hxe⟩ := List.mem_map.mp h
    obtain rfl := negLetterIncl_injective hxe
    simp only [weylLetters, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | hx
    · exact hPv j' (hvl ▸ List.mem_append_left _ hx)
    · exact absurd (congrArg (fun z => (ofLex z).2) hx) (by simp)
  have hbr : ∀ i i' : Fin (twistData p q Ψ hq g).length,
      modeBr (glExtOPE Ψ ρ) (twistGlLetter (J := J) hq Ψ i) (twistGlLetter hq Ψ i') = 0 := fun i i' => by
    have hlin : (glOPE (rowParity (n := n) p) (Ψ - sdim K (rowParity (n := n) p)) 1).lin
        (twistLetter hq Ψ i).1.1 (twistLetter hq Ψ i').1.1 = 0 := by
      change glBracket (R := K) (rowParity (n := n) p) _ _ = 0
      simp [glBracket, twistLetter]
    refine Prod.ext ?_ ((glExtOPE Ψ ρ).const_eq_zero_of_neg _ _ (twistLetter_neg hq Ψ i)
      (twistLetter_neg hq Ψ i'))
    simp only [modeBr, twistGlLetter, LinearOPE.letter, ofLex_toLex, extend_lin_inl_inl, hlin,
      Finsupp.mapDomain_zero, Prod.fst_zero]
  have hθ0 : ∀ z ∈ twistGlRange q Ψ ρ hq (g := g), θ z = 0 := by
    intro z hz
    refine Submodule.iSup_induction _ (motive := fun z => θ z = 0) hz ?_ (map_zero _)
      fun a b ha hb => by rw [map_add, ha, hb, add_zero]
    rintro j' _ ⟨w, rfl⟩
    ext i
    rw [hθ, Finsupp.zero_apply]
    exact coord_lop_eq_zero hM (tw := twistGlLetter hq Ψ) (fun j'' => twistLetter_neg hq Ψ j'')
      (fun j'' => par_twistLetter hq Ψ j'') hbr hminM (FM i) (fun j'' => hfree i j'') j' w
  -- the coordinates `θ` of a word `l' u` in the algebra of `𝔤𝔩(M+n|L)`
  have hθword : ∀ (l' : List (Neg I q × ℤ)) (hl' : ∀ z ∈ l', deg q z.1.1 = 0 ∧ z.2 < 0)
      (hn' : ∀ i : J, IsNormal hV (weylLetters l' i)) (u : J →₀ K),
      θ (glWordOp Ψ ρ (l'.map fun z => (z.1.1, z.2))
        (letterMap (ρ.letters (Ψ - sdim K (rowParity (n := n) p)) 1) u)) = if l' = l then u else 0 := by
    intro l' hl' hn' u
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add u u' hu hu' =>
      rw [map_add, map_add, map_add, hu, hu']
      split_ifs <;> simp
    | single i c =>
      let w : NormalWord hM := ⟨weylLetters (l'.map fun z => (z.1.1, z.2)) i, hnegM l' hl' i, hnM l' hn' i⟩
      have hw : lword (glExtOPE Ψ ρ) (weylLetters (l'.map fun z => (z.1.1, z.2)) i) = BM w :=
        (basis_apply hM w).symm
      rw [letterMap, Finsupp.linearCombination_single, map_smul, map_smul, glWordOp_letterVec, hw]
      ext i₀
      rw [Finsupp.smul_apply, hθ, Module.Basis.repr_self]
      by_cases hl'l : l' = l
      · subst hl'l
        rw [ite_eq_left rfl]
        by_cases hi : i = i₀
        · subst hi
          exact (congrArg (c • ·) (Finsupp.single_eq_same (a := FM i) (b := (1 : K)))).trans
            ((smul_eq_mul _ _).trans ((mul_one c).trans Finsupp.single_eq_same.symm))
        · rw [Finsupp.single_eq_of_ne (show FM i₀ ≠ FM i from fun h => hi (hFM h).symm),
            Finsupp.single_eq_of_ne (Ne.symm hi), smul_zero]
      · rw [ite_eq_right hl'l, Finsupp.zero_apply, Finsupp.single_eq_of_ne, smul_zero]
        intro h
        have h1 := weylLetters_injective (G := Row n I × Row n I) (J := J)
          (a₁ := (l.map fun z => (z.1.1, z.2), i₀)) (a₂ := (l'.map fun z => (z.1.1, z.2), i)) (congrArg Subtype.val h)
        exact hl'l (hinjM (congrArg Prod.fst h1)).symm
  -- the coordinates `ψ` of a normal word `l' m_{j'}` of the affine algebra of `𝔭`
  have hψword : ∀ (v' : NormalWord hV) (l' : List (Neg I q × ℤ)) (j' : J), v'.1 = weylLetters l' j' →
      ψ (BV v') = if l' = l then Finsupp.single j' 1 else 0 := by
    intro v' l' j' hv'
    ext i₀
    rw [hψ, Module.Basis.repr_self]
    by_cases hl'l : l' = l
    · subst hl'l
      rw [ite_eq_left rfl]
      by_cases hi : j' = i₀
      · subst hi
        rw [show v' = FV j' from Subtype.ext hv', Finsupp.single_eq_same, Finsupp.single_eq_same]
      · rw [Finsupp.single_eq_of_ne (Ne.symm hi), Finsupp.single_eq_of_ne]
        intro h
        exact hi (hFV (Subtype.ext ((congrArg Subtype.val h).trans hv'))).symm
    · rw [ite_eq_right hl'l, Finsupp.zero_apply, Finsupp.single_eq_of_ne]
      intro h
      have h1 := weylLetters_injective (G := Neg I q) (J := J) (a₁ := (l, i₀)) (a₂ := (l', j'))
        ((congrArg Subtype.val h).trans hv')
      exact hl'l (congrArg Prod.fst h1).symm
  -- on the span of the normal words of `y₀`, `θ ∘ Φ_a` is a nonzero multiple of `ghostSign ∘ E_a ∘ ψ`
  have hagree : ∀ a : Pos I q, θ (plainCoeff q Ψ ρ a y₀) =
      (columnWordSign (p := p) q Ψ l * (posLie K p q).s a) • ghostSign q ρ a (ρ.op a.1 (ψ y₀)) := by
    intro a
    refine LinearMap.eqOn_span' (f := θ ∘ₗ plainCoeff q Ψ ρ a)
      (g := (columnWordSign (p := p) q Ψ l * (posLie K p q).s a) • (ghostSign q ρ a ∘ₗ ρ.op a.1 ∘ₗ ψ)) ?_
      (BV.mem_span_repr_support y₀)
    rintro _ ⟨v', hv', rfl⟩
    obtain ⟨-, l', j', hv'l, hl', -⟩ := hy₀supp v' hv'
    have hn' : ∀ i : J, IsNormal hV (weylLetters l' i) := isNormal_weylLetters_of Ψ ρ hlt hl' (hv'l ▸ v'.2.2)
    have hBV : BV v' = negWordOp q Ψ ρ l' (letterVec (negRep q Ψ ρ) j') := by
      rw [basis_apply, hv'l, negWordOp_letterVec]
    change θ (plainCoeff q Ψ ρ a (BV v')) = (columnWordSign (p := p) q Ψ l * (posLie K p q).s a) •
      ghostSign q ρ a (ρ.op a.1 (ψ (BV v')))
    rw [hψword v' l' j' hv'l, hBV, plainCoeff_negWordOp q Ψ ρ a hl', ← letterMap_single, plainCoeff_letterMap,
      map_smul, map_smul, map_smul, hθword l' hl' hn']
    split_ifs with h
    · subst h
      rw [smul_smul]
    · rw [smul_zero, smul_zero, map_zero, map_zero, smul_zero]
  -- so `ψ y₀` is an invariant of `𝔪` of the degree `k`
  have hsign : ∀ a : Pos I q, columnWordSign (p := p) q Ψ l * (posLie K p q).s a ≠ 0 := fun a => by
    refine mul_ne_zero ?_ (left_ne_zero_of_mul_eq_one ((posLie K p q).s_mul_s a))
    refine List.prod_ne_zero fun h => ?_
    obtain ⟨z, -, hz⟩ := List.mem_map.mp h
    have h1 := Parity.koszulSign_mul_self K Parity.odd ((negOPE p q Ψ).par z.1)
    rw [hz, zero_mul] at h1
    exact zero_ne_one h1
  have hinv : ∀ a : Pos I q, ρ.op a.1 (ψ y₀) = 0 := fun a => by
    have h1 := hagree a
    rw [hθ0 _ (hΦ a)] at h1
    refine ghostSign_injective q ρ a ?_
    rw [map_zero]
    exact ((smul_eq_zero.mp h1.symm).resolve_left (hsign a))
  have hdeg : ψ y₀ ∈ Finsupp.supported K K {j | letterCol q ρ j = k} := by
    rw [Finsupp.mem_supported]
    intro i hi
    have hi' : FV i ∈ (BV.repr y₀).support := by
      rw [Finsupp.mem_support_iff, ← hψ]
      exact Finsupp.mem_support_iff.mp hi
    obtain ⟨-, l'', j'', hv'', -, hj''⟩ := hy₀supp (FV i) hi'
    have h1 := weylLetters_injective (G := Neg I q) (J := J) (a₁ := (l, i)) (a₂ := (l'', j'')) hv''
    change letterCol q ρ i = k
    rw [show i = j'' from congrArg Prod.snd h1]
    exact hj''
  have h0 := eq_zero_of_pos_op_eq_zero q ρ hρ hk₀ hk hdeg hinv
  have h1 : BV.repr y₀ v = ψ y₀ j := by
    rw [hψ]
    exact congrArg _ (Subtype.ext hvl)
  exact hv0 (by rw [Finsupp.zero_apply, h1, h0, Finsupp.zero_apply])


end Core


section Main

variable {K : Type u} [Field K] [Algebra ℚ K] {I J : Type} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  {q : Fin n} (hq : (q : ℕ) = 0) (Ψ : K) {g : Fin n → ℕ} (ρ : GlRep K (rowParity (n := n) p) J)

/-- **The BRST operator without the character is injective modulo the letters of the twist above a degree of the
letters.** Let `q = 0`, `ρ` of contravariant type, `k₀` a degree of the letters of `ρ`, and `k > k₀`. If a vector `y` of
the Weyl module `columnSpan k` of the column algebra has an image `Q₀ y` in the span `R₊C` of the images of the letters
of the twist in the complex, then `y` lies in the span `R₊V` of the images of the letters of the twist. -/
theorem mem_twistLetterRange_of_plainQ {l : YoungDiagram} (hρ : ρ.IsContravariant l) {k₀ : ℤ}
    (hk₀ : ∃ j, letterCol q ρ j = k₀) {k : ℤ} (hk : k₀ < k)
    {y : NegExt q Ψ ρ} (hy : y ∈ columnSpan q Ψ ρ k)
    (hQ : plainQ q Ψ ρ (toComplexExt q Ψ ρ y) ∈ twistComplexRange hq Ψ (g := g) ρ) :
    y ∈ twistLetterRange hq Ψ (g := g) ρ := by
  classical
  -- the order of the letters of the algebra of `𝔤𝔩(M+n|L)`: the creation operators first, among them the letters of
  -- the twist, then the other currents of the columns, then the other currents, then the letters `m_j`
  obtain ⟨γ, _, g₁, hg₁⟩ : ∃ (γ : Type) (_ : LinearOrder γ) (g₁ : Letter ((Row n I × Row n I) ⊕ J) → γ),
      Function.Injective g₁ :=
    ⟨Letter ((Row n I × Row n I) ⊕ J), WellOrderingRel.isWellOrder.linearOrder, id, Function.injective_id⟩
  let cls : Letter ((Row n I × Row n I) ⊕ J) → ℕ := fun x =>
    if ∃ j : Fin (twistData p q Ψ hq g).length, x = twistGlLetter hq Ψ j then 0
    else Sum.elim (fun y : Row n I × Row n I => if col q y.1 = col q y.2 then 1 else 2) (fun _ => 3) (ofLex x).2
  have hcls : ∀ x, cls x = 0 → ∃ j : Fin (twistData p q Ψ hq g).length, x = twistGlLetter hq Ψ j := fun x hx => by
    by_contra h
    simp only [cls, ite_eq_right h] at hx
    generalize (ofLex x).2 = z at hx
    rcases z with y | j
    · simp only [Sum.elim_inl] at hx
      split_ifs at hx
    · simp at hx
  have hcls1 : ∀ x : Letter ((Row n I × Row n I) ⊕ J), ∀ a : Row n I × Row n I, (ofLex x).2 = Sum.inl a →
      col q a.1 = col q a.2 → cls x ≤ 1 := fun x a hx ha => by
    simp only [cls]
    split_ifs
    · omega
    · rw [hx, Sum.elim_inl, ite_eq_left ha]
  have hcls3 : ∀ j : J, cls (LinearOPE.letter (.inr j) (-1)) = 3 := fun j => by
    have h : ¬∃ j' : Fin (twistData p q Ψ hq g).length, (LinearOPE.letter (.inr j) (-1) :
        Letter ((Row n I × Row n I) ⊕ J)) = twistGlLetter hq Ψ j' := fun ⟨j', hj'⟩ => by
      have := congrArg (fun z => (ofLex z).2) hj'
      simp at this
    simp only [cls, ite_eq_right h]
    rfl
  let key : Letter ((Row n I × Row n I) ⊕ J) → Bool ×ₗ ℕ ×ₗ γ := fun x =>
    toLex (decide (0 ≤ (ofLex x).1), toLex (cls x, g₁ x))
  have hkey : Function.Injective key := fun x y e => hg₁ (congrArg (fun z => (ofLex (ofLex z).2).2) e)
  let : LinearOrder (Letter ((Row n I × Row n I) ⊕ J)) := LinearOrder.lift' key hkey
  let : LinearOrder (Letter (Neg I q ⊕ J)) :=
    LinearOrder.lift' (key ∘ negLetterIncl) (hkey.comp negLetterIncl_injective)
  have hkeyM : ∀ x y : Letter ((Row n I × Row n I) ⊕ J), x < y ↔ key x < key y := fun _ _ => Iff.rfl
  have hkeyV : ∀ x y : Letter (Neg I q ⊕ J), x < y ↔ key (negLetterIncl x) < key (negLetterIncl y) := fun _ _ => Iff.rfl
  have : CreationFirst ((Row n I × Row n I) ⊕ J) := ⟨fun x y hxy hx => by
    have h1 : decide (0 ≤ (ofLex x).1) ≤ decide (0 ≤ (ofLex y).1) :=
      Prod.Lex.monotone_fst _ _ (show key x ≤ key y from hxy)
    rw [decide_eq_true hx] at h1
    exact of_decide_eq_true (top_le_iff.mp h1)⟩
  have : CreationFirst (Neg I q ⊕ J) := ⟨fun x y hxy hx => by
    have h1 : decide (0 ≤ (ofLex (negLetterIncl x)).1) ≤ decide (0 ≤ (ofLex (negLetterIncl y)).1) :=
      Prod.Lex.monotone_fst _ _ (show key (negLetterIncl x) ≤ key (negLetterIncl y) from hxy)
    rw [decide_eq_true (show 0 ≤ (ofLex (negLetterIncl x)).1 from hx)] at h1
    exact of_decide_eq_true (top_le_iff.mp h1)⟩
  -- the letters before a letter of the twist are letters of the twist
  have hmin' : ∀ (j : Fin (twistData p q Ψ hq g).length) (x : Letter ((Row n I × Row n I) ⊕ J)),
      key x < key (twistGlLetter hq Ψ j) → ∃ j' : Fin (twistData p q Ψ hq g).length, x = twistGlLetter hq Ψ j' := by
    intro j x hx
    have hj0 : cls (twistGlLetter hq Ψ j) = 0 := by simp only [cls]; rw [ite_eq_left ⟨j, rfl⟩]
    have hneg : decide (0 ≤ (ofLex (twistGlLetter (J := J) hq Ψ j)).1) = false :=
      decide_eq_false (not_le.mpr (twistLetter_neg hq Ψ j))
    simp only [key, Prod.Lex.toLex_lt_toLex, hneg, hj0] at hx
    rcases hx with hx | ⟨-, hx | ⟨hx, -⟩⟩
    · exact absurd hx (not_lt.mpr (Bool.false_le _))
    · exact absurd hx (Nat.not_lt_zero _)
    · exact hcls x hx
  refine mem_twistLetterRange_of_order hq Ψ ρ hρ.1 hk₀ hk hy hQ (fun _ _ => Iff.rfl) (fun a ha m hm j => ?_)
    (fun j x hx => ?_) (fun j x hx => hmin' j x ((hkeyM _ _).mp hx))
  · -- the currents of the columns come before the letters `m_j`
    rw [hkeyV]
    have h1 : cls (negLetterIncl (LinearOPE.letter (.inl a) m : Letter (Neg I q ⊕ J))) ≤ 1 := by
      refine hcls1 _ a.1 rfl ?_
      unfold deg at ha
      exact Fin.ext (by omega)
    have h2 := hcls3 j
    simp only [key, Prod.Lex.toLex_lt_toLex]
    refine Or.inr ⟨?_, Or.inl ?_⟩
    · change decide (0 ≤ m) = decide (0 ≤ (-1 : ℤ))
      rw [decide_eq_false (not_le.mpr hm), decide_eq_false (by norm_num)]
    · rw [show negLetterIncl (LinearOPE.letter (.inr j) (-1) : Letter (Neg I q ⊕ J)) =
        LinearOPE.letter (.inr j) (-1) from rfl, h2]
      omega
  · -- the letters of `V` before a letter of the twist are letters of the twist
    obtain ⟨j', hj'⟩ := hmin' j (negLetterIncl x) ((hkeyV _ _).mp hx)
    exact ⟨j', negLetterIncl_injective (hj'.trans (negLetterIncl_twistNegLetter hq Ψ j').symm)⟩

end Main

end W1Infinity.BRST.Hook
