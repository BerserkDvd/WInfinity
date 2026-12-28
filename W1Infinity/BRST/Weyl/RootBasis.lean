module

public import W1Infinity.BRST.Basis
public import W1Infinity.BRST.Weyl.WeylWords
public import W1Infinity.BRST.Hook.Hat

import Mathlib.Data.List.TakeWhile

/-!
# The Weyl module is free over the polynomial algebra of commuting creation operators

Let `D` be a list of linear operator products with skew-symmetry and the Jacobi identity, let `ρ` be a
representation, and let `e_i = a_i₍ₘᵢ₎`, `i = 1, …, r`, be creation operators of even fields `a_i` whose brackets
vanish (`IsRootFamily`). Then the operators `e_i` commute on the algebra with letters (`IsRootFamily.rootOp_comm`),
and

* `IsRootFamily.free_root_weyl`: **the Weyl module of `ρ` is free over the polynomial algebra `R[e_1, …, e_r]`**: there
  is a set `W` of words `a₍ₘ₎ ⋯ m_j` in creation operators without the letters `e_i`, with the letter `m_j` in the mode
  `-1` at the end, such that the vectors `e^K w`, `K ∈ ℕ^r`, `w ∈ W`, form a basis of the Weyl module.
* `IsRootFamily.free_root_weyl_degSpan`: the same over a field for the vectors of a given degree, for a degree that is
  compatible with the operator products and zero for the `e_i` (the ghost number of the reduced complex).
* `free_letters_weyl`: **the Weyl module is free over the enveloping algebra of a set `B` of creation letters that
  is closed under the brackets**: there are words `w` in the letters outside `B` such that, for every linear order of
  the letters of `B`, the vectors `b · w`, `b` an ordered word in the letters of `B` (`IsPBWWord`), form a basis. This
  is the form used for the subalgebra `𝔟 = 𝔤̂₋ ⋉ 𝔞` of the creation modes of the currents of `𝔤𝔩(M|L)` and of the
  hatted currents `Ê_{a,r₀}`.

*Proof.* Choose a linear order of the letters in which the creation operators come first, and among them the fields
of `D` before the letters `m_j` (`pbwOrder`). The ordered words with one letter `m_j`, in the mode `-1`, at the end
are linearly independent, because they are ordered words of the Poincaré-Birkhoff-Witt basis of the algebra with
letters (`linearIndependent_normalWord`, `IsLie.extend`). They span the Weyl module: the words with one letter `m_j₍₋₁₎`
at the end are stable under the reductions of the straightening, because the bracket of two creation operators of `D`
is a creation operator of `D`, without vacuum terms (`mem_span_of_good`). For `free_letters_weyl` the letters of `B` are
put before the other fields of `D`, in the order `lt`; the other fields are ordered by a fixed order, which does not
depend on `lt`. An ordered word is then an ordered word in the letters of `B`, followed by an ordered word in the other
letters. For `free_root_weyl` the set `B` consists of the letters `e_i`, ordered by `i`; an ordered word in these
letters is `e^K`, because they are even. For the degree version the words are eigenvectors of the degree, and the
spaces of the vectors of a given degree are independent (`iSupIndep_degSpan`).

Applications: `D = negOPE p q Ψ` (the Weyl module of `𝔭`, the degree zero of the reduced complex; the finite pieces of
the twisted modules) and `D = extOPE p q Ψ` (the reduced complex, graded by the number of ghosts), with
`e_{u,m} = Ê_{u,r₀}(-m)`, `u ∈ I` even, `1 ≤ m ≤ α`, for a natural number `α` (`negRoots`, `extRoots`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.LinearOPE

open W1Infinity.VOA W1Infinity.Algebra

variable {R G J : Type*} [CommRing R] [Algebra ℚ R] {D : LinearOPE R G} (ρ : LetterRep D J) {r : ℕ}
  (e : Fin r → G × ℤ)

/-- **A family of commuting creation operators** `e_i = a_i₍ₘᵢ₎`: the modes are negative, the fields are even, their
brackets vanish, and the letters are pairwise different. -/
structure IsRootFamily (D : LinearOPE R G) (e : Fin r → G × ℤ) : Prop where
  /-- The modes are negative. -/
  neg : ∀ i, (e i).2 < 0
  /-- The fields are even. -/
  even : ∀ i, D.par (e i).1 = Parity.even
  /-- The brackets vanish. -/
  lin : ∀ i j, D.lin (e i).1 (e j).1 = 0
  /-- The letters are pairwise different. -/
  inj : Function.Injective e

/-- The operator `e_i` on the algebra with letters. -/
def rootOp (i : Fin r) : Module.End R (D.extend ρ).Voa := Voa.op (D.extend ρ) (.inl (e i).1) (e i).2

/-- The monomial `e^K = e_1^{K_1} ⋯ e_r^{K_r}`. -/
def rootPow (K : Fin r → ℕ) : Module.End R (D.extend ρ).Voa := (List.ofFn fun i => rootOp ρ e i ^ K i).prod

variable {ρ e}

omit [Algebra ℚ R] in
/-- **The operators `e_i` commute.** The bracket vanishes, and there is no vacuum term because the sum of the modes is
at most `-2`. -/
theorem IsRootFamily.rootOp_comm (he : IsRootFamily D e) (i j : Fin r) :
    rootOp ρ e i * rootOp ρ e j = rootOp ρ e j * rootOp ρ e i := by
  refine LinearMap.ext fun v => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, rootOp, rootOp, Voa.op_op, extend_lin_inl_inl, he.lin,
    Finsupp.mapDomain_zero, map_zero, add_zero]
  have h1 : (D.extend ρ).const (.inl (e i).1) (.inl (e j).1) (e i).2 (e j).2 = 0 := by
    have := he.neg i; have := he.neg j
    rw [const, ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
  rw [h1, zero_smul, add_zero]
  change Parity.koszulSign R (D.par (e i).1) (D.par (e j).1) • _ = _
  rw [he.even i, Parity.koszulSign_even_left, one_smul]

omit [CommRing R] [Algebra ℚ R] in
/-- Multiplication of a monomial in pairwise commuting elements by one of them raises its exponent by one. -/
theorem mul_ofFn_pow_prod {M : Type*} [Monoid M] : ∀ {r : ℕ} (x : Fin r → M),
    (∀ i j, Commute (x i) (x j)) → ∀ (i : Fin r) (K : Fin r → ℕ),
      x i * (List.ofFn fun j => x j ^ K j).prod =
        (List.ofFn fun j => x j ^ (K + Pi.single i 1 : Fin r → ℕ) j).prod
  | 0, _, _, i, _ => i.elim0
  | r + 1, x, hx, i, K => by
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
    cases i using Fin.cases with
    | zero =>
      have h : ∀ j : Fin r, (K + Pi.single (0 : Fin (r + 1)) 1 : Fin (r + 1) → ℕ) j.succ = K j.succ := fun j => by
        simp [Fin.succ_ne_zero]
      simp only [h, Pi.add_apply, Pi.single_eq_same, pow_succ', mul_assoc]
    | succ i =>
      have h0 : (K + Pi.single i.succ 1 : Fin (r + 1) → ℕ) 0 = K 0 := by
        simp [(Fin.succ_ne_zero i).symm]
      have h1 : ∀ j : Fin r, (K + Pi.single i.succ 1 : Fin (r + 1) → ℕ) j.succ =
          ((fun j => K j.succ) + Pi.single i 1 : Fin r → ℕ) j := fun j => by
        simp [Pi.single_apply, Fin.succ_inj]
      rw [h0, ← mul_assoc, ((hx i.succ 0).pow_right (K 0)).eq, mul_assoc]
      congr 1
      have h2 := mul_ofFn_pow_prod (fun j => x j.succ) (fun a b => hx _ _) i (fun j => K j.succ)
      simpa only [h1] using h2

omit [Algebra ℚ R] in
/-- **Multiplication by `e_i` raises the exponent of `e_i` by one.** -/
theorem IsRootFamily.rootOp_mul_rootPow (he : IsRootFamily D e) (i : Fin r) (K : Fin r → ℕ) :
    rootOp ρ e i * rootPow ρ e K = rootPow ρ e (K + Pi.single i 1) :=
  mul_ofFn_pow_prod _ (fun a b => he.rootOp_comm a b) i K

/-! ### Free over the enveloping algebra of a set of letters -/

/-- **A word in PBW order** for a strict order `lt` of the letters: the letters weakly increase, and a letter occurs
more than once only if it is even. -/
def IsPBWWord (D : LinearOPE R G) (lt : G × ℤ → G × ℤ → Prop) (l : List (G × ℤ)) : Prop :=
  l.Pairwise fun x y => lt x y ∨ (x = y ∧ D.par x.1 = Parity.even)

/-- **A set of creation letters that is closed under the brackets**: the modes are negative, and the bracket of two
letters `a₍ₘ₎`, `b₍ₙ₎` of the set is a combination of letters `c₍ₘ₊ₙ₎` of the set. -/
structure IsLetterSubalgebra (D : LinearOPE R G) (B : Set (G × ℤ)) : Prop where
  /-- The modes are negative. -/
  neg : ∀ x ∈ B, x.2 < 0
  /-- The brackets of the letters are combinations of letters. -/
  lin : ∀ x ∈ B, ∀ y ∈ B, ∀ c ∈ (D.lin x.1 y.1).support, (c, x.2 + y.2) ∈ B

/-! ### Ordered words with one letter at the end -/

section WeylBasis

omit [CommRing R] [Algebra ℚ R] in
/-- The word `a₁₍ₘ₁₎ ⋯ aᵣ₍ₘᵣ₎ m_j` as a list of letters, with the letter `m_j` in the mode `-1`. -/
def weylLetters (l : List (G × ℤ)) (j : J) : List (Letter (G ⊕ J)) :=
  (l.map fun y => letter (.inl y.1) y.2) ++ [letter (.inr j) (-1)]

omit [Algebra ℚ R] in
/-- The word `a₁₍ₘ₁₎ ⋯ aᵣ₍ₘᵣ₎ m_j` of operators is the word of its letters. -/
theorem word_weylList (l : List (G × ℤ)) (j : J) :
    Voa.word (D.extend ρ) (weylList l j) = lword (D.extend ρ) (weylLetters l j) := by
  rw [word_eq_lword]
  simp [weylList, weylLetters, Function.comp_def]

omit [CommRing R] [Algebra ℚ R] in
/-- The letters `a₍ₘ₎` of fields of `D` are pairwise different. -/
theorem letter_inl_injective : Function.Injective fun y : G × ℤ => (letter (.inl y.1) y.2 : Letter (G ⊕ J)) := by
  rintro ⟨a, m⟩ ⟨b, n⟩ h
  simp only [letter, toLex_inj, Prod.mk.injEq, Sum.inl.injEq] at h
  rw [h.1, h.2]

omit [Algebra ℚ R] in
/-- Different words give different lists of letters. -/
theorem weylLetters_injective : Function.Injective fun x : List (G × ℤ) × J => weylLetters x.1 x.2 := by
  rintro ⟨l, j⟩ ⟨l', j'⟩ h
  obtain ⟨h1, h2⟩ := List.append_inj' h rfl
  have h3 : l = l' := (List.map_injective_iff.mpr letter_inl_injective) h1
  simp only [List.cons.injEq, and_true, letter, toLex_inj, Prod.mk.injEq, Sum.inr.injEq, true_and] at h2
  rw [h3, h2]

variable (hD : IsLie D) [LinearOrder (Letter (G ⊕ J))]

variable (ρ) in
/-- The words `a₁₍ₘ₁₎ ⋯ aᵣ₍ₘᵣ₎ m_j` in creation operators whose letters are in the right order. -/
private def WeylNormal : Set (List (G × ℤ) × J) :=
  {x | (∀ y ∈ x.1, y.2 < 0) ∧ IsNormal (hD.extend ρ) (weylLetters x.1 x.2)}

/-- **The ordered words with one letter at the end are linearly independent.** -/
private theorem linearIndependent_weylNormal [CreationFirst (G ⊕ J)] :
    LinearIndependent R fun x : WeylNormal ρ hD => Voa.word (D.extend ρ) (weylList x.1.1 x.1.2) := by
  -- they are ordered words of the basis of the algebra with letters
  let φ : WeylNormal ρ hD → NormalWord (hD.extend ρ) := fun x => ⟨weylLetters x.1.1 x.1.2, fun z hz => by
    rcases List.mem_append.mp hz with hz | hz
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
      exact x.2.1 y hy
    · rw [List.mem_singleton.mp hz]
      exact neg_one_lt_zero, x.2.2⟩
  have hφ : Function.Injective φ := fun x y h => Subtype.ext (weylLetters_injective (congrArg Subtype.val h))
  have h1 : (fun x : WeylNormal ρ hD => Voa.word (D.extend ρ) (weylList x.1.1 x.1.2)) =
      (fun l : NormalWord (hD.extend ρ) => lword (D.extend ρ) l.1) ∘ φ :=
    funext fun x => word_weylList x.1.1 x.1.2
  rw [h1]
  exact (linearIndependent_normalWord (hD.extend ρ)).comp φ hφ

/-- **The ordered words with one letter at the end span the Weyl module**, if the creation operators of `D` come before
the letters `m_j₍₋₁₎`. -/
private theorem span_weylNormal
    (hlt : ∀ (a : G) (m : ℤ) (j : J), m < 0 → (letter (.inl a) m : Letter (G ⊕ J)) < letter (.inr j) (-1)) :
    Submodule.span R (Set.range fun x : WeylNormal ρ hD => Voa.word (D.extend ρ) (weylList x.1.1 x.1.2)) =
      weyl ρ := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨x, rfl⟩
    exact Submodule.subset_span ⟨x.1.1, x.1.2, x.2.1, rfl⟩
  · rintro _ ⟨l, j, hl, rfl⟩
    -- the words with one letter `m_j₍₋₁₎` at the end are stable under the reductions
    have hst : (hD.extend ρ).modes.rules.Stable fun w => ∃ (l : List (G × ℤ)) (j : J), (∀ y ∈ l, y.2 < 0) ∧
        w = weylLetters l j := by
      rintro p x y q t hr ⟨l, j, hl, e⟩ ht
      obtain rfl | ⟨q', w, rfl⟩ := List.eq_nil_or_concat q
      · -- the last letter is `m_j₍₋₁₎`, it is larger than the other letters
        exfalso
        have e1 : (p ++ [x]) ++ [y] = (l.map fun y => letter (.inl y.1) y.2) ++ [letter (.inr j) (-1)] := by
          simpa [weylLetters] using e
        obtain ⟨e2, e3⟩ := List.append_inj' e1 rfl
        obtain rfl : y = letter (.inr j) (-1) := by simpa using e3
        have hx : x ∈ l.map fun y => (letter (.inl y.1) y.2 : Letter (G ⊕ J)) := e2 ▸ by simp
        obtain ⟨⟨a, m⟩, ha, rfl⟩ := List.mem_map.mp hx
        have h1 := hlt a m j (hl _ ha)
        rcases hr with h2 | ⟨h2, -⟩
        · exact lt_asymm h1 h2
        · exact h1.ne h2
      · have e1 : (p ++ x :: y :: q') ++ [w] =
            (l.map fun y => letter (.inl y.1) y.2) ++ [letter (.inr j) (-1)] := by
          simpa [weylLetters] using e
        obtain ⟨e2, e3⟩ := List.append_inj' e1 rfl
        obtain rfl : w = letter (.inr j) (-1) := by simpa using e3
        obtain ⟨l₁, l₂, rfl, rfl, e4⟩ := List.map_eq_append_iff.mp e2.symm
        obtain ⟨⟨a, m⟩, l₃, rfl, rfl, e5⟩ := List.map_eq_cons_iff.mp e4
        obtain ⟨⟨b, k⟩, l₄, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp e5
        have hm : m < 0 := hl (a, m) (by simp)
        have hk : k < 0 := hl (b, k) (by simp)
        rcases (hD.extend ρ).modes.mem_support_reduct ht with ⟨rfl, -⟩ | ⟨c, hc, rfl⟩ | ⟨-, hc⟩
        · refine ⟨l₁ ++ (b, k) :: (a, m) :: l₄, j, fun z hz => hl z ?_, by simp [weylLetters]⟩
          simp only [List.mem_append, List.mem_cons] at hz ⊢
          tauto
        · -- the bracket of two fields of `D` is a combination of fields of `D`
          classical
          obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hc)
          obtain ⟨c'', -, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hc')
          refine ⟨l₁ ++ (c'', m + k) :: l₄, j, fun z hz => ?_, by simp [weylLetters]⟩
          simp only [List.mem_append, List.mem_cons] at hz
          rcases hz with hz | rfl | hz
          · exact hl z (by simp [hz])
          · exact add_neg hm hk
          · exact hl z (by simp [hz])
        · exact absurd ((D.extend ρ).const_eq_zero_of_neg _ _ hm hk) hc
    have h := (hD.extend ρ).modes.rules.mem_span_of_good (lword_good (hD.extend ρ)) hst (weylLetters l j)
      ⟨l, j, hl, rfl⟩
    rw [SetLike.mem_coe, show Voa.word (D.extend ρ) ((l.map fun x => (.inl x.1, x.2)) ++ [(.inr j, -1)]) =
      lword (D.extend ρ) (weylLetters l j) from word_weylList l j]
    refine Submodule.span_mono ?_ h
    rintro _ ⟨w, ⟨⟨l', j', hl', rfl⟩, hn⟩, rfl⟩
    exact ⟨⟨(l', j'), hl', hn⟩, word_weylList l' j'⟩

end WeylBasis

/-! ### Ordered words in the letters of a set `B` and in the other letters -/

section Split

variable (hD : IsLie D) [LinearOrder (Letter (G ⊕ J))] {B : Set (G × ℤ)} {lt : G × ℤ → G × ℤ → Prop}
  {γ : Type*} [LinearOrder γ] {g : Letter (G ⊕ J) → γ}

variable (D g) in
/-- The order of the fields outside `B`: by the values of `g`, and an odd letter is not repeated. -/
def OutsideRel (y y' : G × ℤ) : Prop :=
  ¬(g (letter (.inl y'.1) y'.2) < g (letter (.inl y.1) y.2) ∨ y = y' ∧ D.par y.1 = Parity.odd)

/-- The condition for ordered words in the letters of a list. -/
def NormalRel (y y' : G × ℤ) : Prop :=
  ¬((letter (.inl y'.1) y'.2 : Letter (G ⊕ J)) < letter (.inl y.1) y.2 ∨
    (letter (.inl y.1) y.2 : Letter (G ⊕ J)) = letter (.inl y'.1) y'.2 ∧ D.par y.1 = Parity.odd)

omit [Algebra ℚ R] in
/-- The condition for ordered words is transitive. -/
theorem normalRel_trans {y y' y'' : G × ℤ} (h1 : NormalRel (D := D) (J := J) y y')
    (h2 : NormalRel (D := D) (J := J) y' y'') : NormalRel (D := D) (J := J) y y'' := by
  simp only [NormalRel, not_or, not_lt, not_and] at h1 h2 ⊢
  exact ⟨h1.1.trans h2.1, fun e => h1.2 (le_antisymm h1.1 (h2.1.trans e.symm.le))⟩

/-- The properties of the order of the letters: the fields of `D` come before the letters `m_j₍₋₁₎`, the letters of
`B` are ordered by `lt` and come before the other fields of `D`, and these are ordered by `g`. -/
structure IsSplitOrder (B : Set (G × ℤ)) (lt : G × ℤ → G × ℤ → Prop) (g : Letter (G ⊕ J) → γ) : Prop where
  /-- The creation operators of the fields of `D` come before the letters `m_j₍₋₁₎`. -/
  inr : ∀ (a : G) (m : ℤ) (j : J), m < 0 → (letter (.inl a) m : Letter (G ⊕ J)) < letter (.inr j) (-1)
  inB : ∀ y ∈ B, ∀ y' ∈ B, ((letter (.inl y.1) y.2 : Letter (G ⊕ J)) < letter (.inl y'.1) y'.2 ↔ lt y y')
  /-- The letters of `B` come before the other creation operators of the fields of `D`. -/
  inB_out : ∀ y ∈ B, ∀ y', y'.2 < 0 → y' ∉ B →
    (letter (.inl y.1) y.2 : Letter (G ⊕ J)) < letter (.inl y'.1) y'.2
  /-- The other creation operators of the fields of `D` are ordered by `g`. -/
  out : ∀ y y', y.2 < 0 → y ∉ B → y'.2 < 0 → y' ∉ B →
    ((letter (.inl y.1) y.2 : Letter (G ⊕ J)) < letter (.inl y'.1) y'.2 ↔
      g (letter (.inl y.1) y.2) < g (letter (.inl y'.1) y'.2))

omit [Algebra ℚ R] in
/-- The condition of normal words for two letters of `B` is the condition of PBW words. -/
theorem normalRel_iff_of_mem (hS : IsSplitOrder B lt g) [IsStrictTotalOrder (G × ℤ) lt] {y y' : G × ℤ}
    (hy : y ∈ B) (hy' : y' ∈ B) :
    NormalRel (D := D) (J := J) y y' ↔ (lt y y' ∨ y = y' ∧ D.par y.1 = Parity.even) := by
  unfold NormalRel
  rw [hS.inB y' hy' y hy]
  constructor
  · intro h
    rcases trichotomous_of lt y y' with h1 | rfl | h1
    · exact Or.inl h1
    · refine Or.inr ⟨rfl, ?_⟩
      cases hp : D.par y.1
      · rfl
      · exact absurd (Or.inr ⟨rfl, hp⟩) h
    · exact absurd (Or.inl h1) h
  · rintro (h | ⟨rfl, h⟩) h'
    · rcases h' with h2 | ⟨e, -⟩
      · exact asymm h h2
      · exact irrefl _ (letter_inl_injective (G := G) (J := J) e ▸ h)
    · rcases h' with h2 | ⟨-, h2⟩
      · exact irrefl _ h2
      · rw [h] at h2
        exact Parity.noConfusion h2

omit [Algebra ℚ R] in
/-- In a normal word, the letters after a letter outside `B` are outside `B`. -/
private theorem not_mem_of_isChain_normalRel (hS : IsSplitOrder B lt g) :
    ∀ {y : G × ℤ} {c : List (G × ℤ)}, y.2 < 0 → (∀ z ∈ c, z.2 < 0) →
    y ∉ B → (y :: c).IsChain (NormalRel (D := D) (J := J)) → ∀ z ∈ y :: c, z ∉ B
  | _, [], _, _, hy, _, z, hz => by rw [List.mem_singleton.mp hz]; exact hy
  | y, z' :: c, hy0, hc, hy, h, z, hz => by
    rw [List.isChain_cons_cons] at h
    have hz' : z' ∉ B := fun hz' => h.1 (Or.inl (hS.inB_out z' hz' y hy0 hy))
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hy
    · exact not_mem_of_isChain_normalRel hS (hc z' (by simp)) (fun x hx => hc x (by simp [hx])) hz' h.2 z hz

omit [CommRing R] [Algebra ℚ R] in
/-- **Normality of a word depends only on the order of the letters and on the parities**, not on the brackets. -/
theorem isNormal_iff_isNormal {R₁ R₂ : Type*} [CommRing R₁] [Algebra ℚ R₁] [CommRing R₂] [Algebra ℚ R₂] {G' : Type*}
    [LinearOrder (Letter G')] {D₁ : LinearOPE R₁ G'} {D₂ : LinearOPE R₂ G'} (h₁ : IsLie D₁) (h₂ : IsLie D₂)
    (hpar : D₁.par = D₂.par) (l : List (Letter G')) : IsNormal h₁ l ↔ IsNormal h₂ l := by
  rw [isNormal_iff, isNormal_iff, hpar]

/-- **Normal words with one letter at the end**: a word `l` of creation operators followed by `m_j₍₋₁₎` is normal if and
only if `l` is a word in the letters of `B` in PBW order for `lt`, followed by an ordered word in the other letters. -/
theorem isNormal_weylLetters_iff (hS : IsSplitOrder B lt g) [IsStrictTotalOrder (G × ℤ) lt]
    {l : List (G × ℤ)} (hl : ∀ y ∈ l, y.2 < 0) (j : J) : IsNormal (hD.extend ρ) (weylLetters l j) ↔
      ∃ b c, l = b ++ c ∧ (∀ y ∈ b, y ∈ B) ∧ IsPBWWord D lt b ∧ (∀ y ∈ c, y ∉ B) ∧ c.IsChain (OutsideRel D g) := by
  classical
  -- normality is a condition on neighbouring letters of `l`
  have h1 : IsNormal (hD.extend ρ) (weylLetters l j) ↔ l.IsChain (NormalRel (D := D) (J := J)) := by
    rw [isNormal_iff, weylLetters, List.isChain_append, List.isChain_map]
    refine ⟨fun h => h.1, fun h => ⟨h, List.isChain_singleton _, fun x hx y hy => ?_⟩⟩
    obtain rfl : letter (.inr j) (-1) = y := by simpa using hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp (List.mem_of_getLast? hx)
    have h2 := hS.inr z.1 z.2 j (hl z hz)
    exact fun h3 => h3.elim (fun h4 => lt_asymm h2 h4) fun h4 => h2.ne h4.1
  rw [h1]
  have : Trans (NormalRel (D := D) (J := J)) (NormalRel (D := D) (J := J)) (NormalRel (D := D) (J := J)) :=
    ⟨normalRel_trans⟩
  -- for letters outside `B` the condition is the order by `g`
  have hout : ∀ c : List (G × ℤ), (∀ y ∈ c, y.2 < 0) → (∀ y ∈ c, y ∉ B) →
      (c.IsChain (NormalRel (D := D) (J := J)) ↔ c.IsChain (OutsideRel D g)) := fun c hc0 hc =>
    List.IsChain.iff_of_mem_imp fun y y' hy hy' => by
      unfold NormalRel OutsideRel
      rw [hS.out y' y (hc0 y' hy') (hc y' hy') (hc0 y hy) (hc y hy),
        (letter_inl_injective (G := G) (J := J)).eq_iff]
  constructor
  · intro h
    have e := List.takeWhile_append_dropWhile (p := fun y => decide (y ∈ B)) (l := l)
    have hb : ∀ y ∈ l.takeWhile fun y => decide (y ∈ B), y ∈ B := fun y hy =>
      of_decide_eq_true (List.mem_takeWhile_imp (p := fun y => decide (y ∈ B)) hy)
    have h2 := e ▸ h
    -- the letters after the first letter outside `B` are outside `B`
    have hc : ∀ y ∈ l.dropWhile fun y => decide (y ∈ B), y ∉ B := by
      intro y hy
      have hne : l.dropWhile (fun y => decide (y ∈ B)) ≠ [] := List.ne_nil_of_mem hy
      have hy0 : (l.dropWhile fun y => decide (y ∈ B)).head hne ∉ B := by
        simpa using List.head_dropWhile_not (fun y => decide (y ∈ B)) hne
      have hl' : ∀ z ∈ l.dropWhile fun y => decide (y ∈ B), z.2 < 0 := fun z hz =>
        hl z ((List.dropWhile_sublist _).subset hz)
      have h3 := h2.right_of_append
      have e2 := (List.cons_head_tail hne).symm
      rw [e2] at h3 hy
      exact not_mem_of_isChain_normalRel hS (hl' _ (List.head_mem hne)) (fun z hz => hl' z (List.mem_of_mem_tail hz))
        hy0 h3 y hy
    refine ⟨_, _, e.symm, hb, ?_, hc, ?_⟩
    · refine (List.Pairwise.iff_of_mem fun hy hy' => normalRel_iff_of_mem hS (hb _ hy) (hb _ hy')).mp ?_
      exact List.isChain_iff_pairwise.mp h2.left_of_append
    · exact (hout _ (fun z hz => hl z ((List.dropWhile_sublist _).subset hz)) hc).mp h2.right_of_append
  · rintro ⟨b, c, rfl, hb, hpb, hc, hcc⟩
    refine List.IsChain.append ?_ ((hout c (fun z hz => hl z (by simp [hz])) hc).mpr hcc) fun y hy y' hy' => ?_
    · refine List.Pairwise.isChain ((List.Pairwise.iff_of_mem fun hy hy' =>
        normalRel_iff_of_mem hS (hb _ hy) (hb _ hy')).mpr hpb)
    · have h3 := hS.inB_out y (hb y (List.mem_of_getLast? hy)) y' (hl y' (by simp [List.mem_of_head? hy']))
        (hc y' (List.mem_of_head? hy'))
      exact fun h4 => h4.elim (fun h5 => lt_asymm h3 h5) fun h5 => h3.ne h5.1

end Split

/-! ### The order of the letters -/

section Order

variable {γ : Type*} [LinearOrder γ] (g : Letter (G ⊕ J) → γ) (hg : Function.Injective g) (B : Set (G × ℤ))

open Classical in
variable (J) in
/-- The class of a letter: `0` for the letters of `B`, `1` for the other fields of `D`, `2` for the letters `m_j`. -/
def letterClass (x : Letter (G ⊕ J)) : Fin 3 :=
  Sum.elim (fun a => if (a, (ofLex x).1) ∈ B then 0 else 1) (fun _ => 2) (ofLex x).2

open Classical in
variable (J) in
/-- The key of a letter of `B` for the order `lt`, and `⊥` for the other letters. -/
def letterKey (x : Letter (G ⊕ J)) : WithBot (G × ℤ) :=
  Sum.elim (fun a => if (a, (ofLex x).1) ∈ B then ((a, (ofLex x).1) : WithBot (G × ℤ)) else ⊥) (fun _ => ⊥) (ofLex x).2

/-- The function that defines the order of the letters. -/
def pbwKey (x : Letter (G ⊕ J)) : Bool ×ₗ Fin 3 ×ₗ WithBot (G × ℤ) ×ₗ γ :=
  toLex (decide (0 ≤ (ofLex x).1), toLex (letterClass J B x, toLex (letterKey J B x, g x)))

omit [LinearOrder γ] in
include hg in
/-- The function that defines the order of the letters is injective. -/
theorem pbwKey_injective : Function.Injective (pbwKey (J := J) g B) :=
  fun _ _ e => hg (congrArg (fun z => (ofLex (ofLex (ofLex z).2).2).2) e)

variable (lt : G × ℤ → G × ℤ → Prop) [IsStrictTotalOrder (G × ℤ) lt]

/-- The linear order of `G × ℤ` given by `lt`. -/
abbrev ltOrder : LinearOrder (G × ℤ) := @linearOrderOfSTO _ lt _ (Classical.decRel _)

/-- **The order of the letters for a strict order `lt` of the letters of `B`**: the creation operators come first;
among them the letters of `B`, ordered by `lt`, then the other fields of `D`, ordered by `g`, then the letters
`m_j`. -/
abbrev pbwOrder : LinearOrder (Letter (G ⊕ J)) :=
  letI : LinearOrder (G × ℤ) := ltOrder lt
  LinearOrder.lift' (pbwKey g B) (pbwKey_injective g hg B)

omit [CommRing R] [Algebra ℚ R] in
/-- The comparison of two letters in the order `pbwOrder`. -/
theorem pbwOrder_lt {x y : Letter (G ⊕ J)} :
    @LT.lt _ (pbwOrder g hg B lt).toLT x y ↔
      @LT.lt _ (letI : LinearOrder (G × ℤ) := ltOrder lt; inferInstance) (pbwKey g B x) (pbwKey g B y) :=
  Iff.rfl

omit [CommRing R] [Algebra ℚ R] in
/-- In the order `pbwOrder` the creation operators come first. -/
theorem creationFirst_pbwOrder : @CreationFirst (G ⊕ J) (pbwOrder g hg B lt) := by
  let : LinearOrder (G × ℤ) := ltOrder lt
  let := pbwOrder g hg B lt
  refine ⟨fun x y hxy hx => ?_⟩
  have h1 : decide (0 ≤ (ofLex x).1) ≤ decide (0 ≤ (ofLex y).1) :=
    Prod.Lex.monotone_fst _ _ (hxy : pbwKey g B x ≤ pbwKey g B y)
  rw [decide_eq_true hx] at h1
  exact of_decide_eq_true (top_le_iff.mp h1)

omit [CommRing R] [Algebra ℚ R] [LinearOrder γ] in
/-- The key of a creation operator of a field of `D`. -/
theorem pbwKey_inl (a : G) {m : ℤ} (hm : m < 0) : pbwKey g B (letter (.inl a) m : Letter (G ⊕ J)) =
    toLex (false, toLex (letterClass J B (letter (.inl a) m), toLex (letterKey J B (letter (.inl a) m),
      g (letter (.inl a) m)))) := by
  rw [pbwKey, ofLex_toLex, decide_eq_false hm.not_ge]

omit [CommRing R] [Algebra ℚ R] [LinearOrder γ] in
/-- The key of a letter `m_j₍₋₁₎`. -/
theorem pbwKey_inr (j : J) : pbwKey g B (letter (.inr j) (-1) : Letter (G ⊕ J)) =
    toLex (false, toLex (2, toLex (⊥, g (letter (.inr j) (-1))))) := rfl

omit [CommRing R] [Algebra ℚ R] in
/-- **The properties of the order `pbwOrder`.** -/
theorem isSplitOrder_pbwOrder (hB : ∀ y ∈ B, y.2 < 0) :
    @IsSplitOrder G J (pbwOrder g hg B lt) γ _ B lt g := by
  let : LinearOrder (G × ℤ) := ltOrder lt
  let := pbwOrder g hg B lt
  have key : ∀ x y : Letter (G ⊕ J), x < y ↔ pbwKey g B x < pbwKey g B y := fun _ _ => Iff.rfl
  refine ⟨fun a m j hm => ?_, fun y hy y' hy' => ?_, fun y hy y' hy'0 hy' => ?_, fun y y' h1 h2 h3 h4 => ?_⟩
  · rw [key, pbwKey_inl g B a hm, pbwKey_inr g B j, Prod.Lex.toLex_lt_toLex, Prod.Lex.toLex_lt_toLex]
    refine Or.inr ⟨rfl, Or.inl ?_⟩
    simp only [letterClass, letter, ofLex_toLex, Sum.elim_inl]
    by_cases h : (a, m) ∈ B <;> simp [h]
  · rw [key, pbwKey_inl g B _ (hB y hy), pbwKey_inl g B _ (hB y' hy'), Prod.Lex.toLex_lt_toLex,
      Prod.Lex.toLex_lt_toLex, Prod.Lex.toLex_lt_toLex]
    simp only [letterClass, letterKey, letter, ofLex_toLex, Sum.elim_inl, Prod.mk.eta, hy, hy', ite_true,
      lt_self_iff_false, false_or, true_and, WithBot.coe_lt_coe, WithBot.coe_inj]
    constructor
    · rintro (h | ⟨rfl, h⟩)
      · exact h
      · exact absurd h (lt_irrefl _)
    · exact fun h => Or.inl h
  · rw [key, pbwKey_inl g B _ (hB y hy), pbwKey_inl g B _ hy'0, Prod.Lex.toLex_lt_toLex,
      Prod.Lex.toLex_lt_toLex]
    simp [letterClass, letter, hy, hy']
  · rw [key, pbwKey_inl g B _ h1, pbwKey_inl g B _ h3, Prod.Lex.toLex_lt_toLex, Prod.Lex.toLex_lt_toLex,
      Prod.Lex.toLex_lt_toLex]
    simp only [letterClass, letterKey, letter, ofLex_toLex, Sum.elim_inl, Prod.mk.eta, h2, h4, ite_false,
      lt_self_iff_false, false_or, true_and]

end Order

/-! ### The theorems -/

/-- **The Weyl module is free over the enveloping algebra of a set of creation letters closed under the brackets.**
There is a set `W` of words `w m_j` in the creation letters outside of `B`, with the letter `m_j` in the mode `-1` at
the end, such that for every strict linear order of the letters the vectors `b · w m_j`, `b` a word in the letters of
`B` in PBW order, form a basis of the Weyl module. -/
theorem free_letters_weyl (hD : IsLie D) {B : Set (G × ℤ)} (hB : IsLetterSubalgebra D B) :
    ∃ W : Set (List (G × ℤ) × J), (∀ x ∈ W, ∀ y ∈ x.1, y.2 < 0 ∧ y ∉ B) ∧
      ∀ (lt : G × ℤ → G × ℤ → Prop) [IsStrictTotalOrder (G × ℤ) lt],
        LinearIndependent R (fun bw : {l : List (G × ℤ) // (∀ y ∈ l, y ∈ B) ∧ IsPBWWord D lt l} × W =>
          Voa.word (D.extend ρ) (weylList (bw.1.1 ++ bw.2.1.1) bw.2.1.2)) ∧
        Submodule.span R (Set.range fun bw : {l : List (G × ℤ) // (∀ y ∈ l, y ∈ B) ∧ IsPBWWord D lt l} × W =>
          Voa.word (D.extend ρ) (weylList (bw.1.1 ++ bw.2.1.1) bw.2.1.2)) = weyl ρ := by
  classical
  -- a fixed order of the letters outside `B`, which does not depend on `lt`
  obtain ⟨γ, _, g, hg⟩ : ∃ (γ : Type _) (_ : LinearOrder γ) (g : Letter (G ⊕ J) → γ), Function.Injective g :=
    ⟨Letter (G ⊕ J), WellOrderingRel.isWellOrder.linearOrder, id, Function.injective_id⟩
  refine ⟨{x | (∀ y ∈ x.1, y.2 < 0 ∧ y ∉ B) ∧ x.1.IsChain (OutsideRel D g)}, fun x hx => hx.1, fun lt _ => ?_⟩
  let := pbwOrder g hg B lt
  have : CreationFirst (G ⊕ J) := creationFirst_pbwOrder g hg B lt
  have hS : IsSplitOrder B lt g := isSplitOrder_pbwOrder g hg B lt hB.neg
  -- the words `b w` are the normal words with one letter at the end
  have hneg : ∀ bw : {l : List (G × ℤ) // (∀ y ∈ l, y ∈ B) ∧ IsPBWWord D lt l} ×
      {x : List (G × ℤ) × J | (∀ y ∈ x.1, y.2 < 0 ∧ y ∉ B) ∧ x.1.IsChain (OutsideRel D g)},
      ∀ y ∈ bw.1.1 ++ bw.2.1.1, y.2 < 0 := fun bw y hy => by
    rcases List.mem_append.mp hy with hy | hy
    · exact hB.neg y (bw.1.2.1 y hy)
    · exact (bw.2.2.1 y hy).1
  let ψ : {l : List (G × ℤ) // (∀ y ∈ l, y ∈ B) ∧ IsPBWWord D lt l} ×
      {x : List (G × ℤ) × J | (∀ y ∈ x.1, y.2 < 0 ∧ y ∉ B) ∧ x.1.IsChain (OutsideRel D g)} → WeylNormal ρ hD :=
    fun bw => ⟨(bw.1.1 ++ bw.2.1.1, bw.2.1.2), hneg bw, (isNormal_weylLetters_iff hD hS (hneg bw) _).mpr
      ⟨bw.1.1, bw.2.1.1, rfl, bw.1.2.1, bw.1.2.2, fun y hy => (bw.2.2.1 y hy).2, bw.2.2.2⟩⟩
  have hψ : Function.Bijective ψ := by
    constructor
    · rintro ⟨⟨b, hb⟩, ⟨⟨c, j⟩, hc⟩⟩ ⟨⟨b', hb'⟩, ⟨⟨c', j'⟩, hc'⟩⟩ h
      have h1 : b ++ c = b' ++ c' := congrArg (fun x : WeylNormal ρ hD => x.1.1) h
      have h2 : j = j' := congrArg (fun x : WeylNormal ρ hD => x.1.2) h
      -- the letters of `B` are the first ones
      have h3 := congrArg (List.filter fun y => decide (y ∈ B)) h1
      have h4 := congrArg (List.filter fun y => !decide (y ∈ B)) h1
      simp only [List.filter_append] at h3 h4
      have e1 : b.filter (fun y => decide (y ∈ B)) = b := List.filter_eq_self.mpr fun y hy => by simpa using hb.1 y hy
      have e2 : b'.filter (fun y => decide (y ∈ B)) = b' :=
        List.filter_eq_self.mpr fun y hy => by simpa using hb'.1 y hy
      have e3 : c.filter (fun y => decide (y ∈ B)) = [] :=
        List.filter_eq_nil_iff.mpr fun y hy => by simpa using (hc.1 y hy).2
      have e4 : c'.filter (fun y => decide (y ∈ B)) = [] :=
        List.filter_eq_nil_iff.mpr fun y hy => by simpa using (hc'.1 y hy).2
      have e5 : b.filter (fun y => !decide (y ∈ B)) = [] :=
        List.filter_eq_nil_iff.mpr fun y hy => by simpa using hb.1 y hy
      have e6 : b'.filter (fun y => !decide (y ∈ B)) = [] :=
        List.filter_eq_nil_iff.mpr fun y hy => by simpa using hb'.1 y hy
      have e7 : c.filter (fun y => !decide (y ∈ B)) = c :=
        List.filter_eq_self.mpr fun y hy => by simpa using (hc.1 y hy).2
      have e8 : c'.filter (fun y => !decide (y ∈ B)) = c' :=
        List.filter_eq_self.mpr fun y hy => by simpa using (hc'.1 y hy).2
      rw [e1, e2, e3, e4, List.append_nil, List.append_nil] at h3
      rw [e5, e6, e7, e8, List.nil_append, List.nil_append] at h4
      subst h2 h3 h4
      rfl
    · rintro ⟨⟨l, j⟩, hl, hn⟩
      obtain ⟨b, c, rfl, hb, hpb, hc, hcc⟩ := (isNormal_weylLetters_iff hD hS hl j).mp hn
      exact ⟨(⟨b, hb, hpb⟩, ⟨(c, j), fun y hy => ⟨hl y (by simp [hy]), hc y hy⟩, hcc⟩), rfl⟩
  have hfam : (fun bw : {l : List (G × ℤ) // (∀ y ∈ l, y ∈ B) ∧ IsPBWWord D lt l} ×
      {x : List (G × ℤ) × J | (∀ y ∈ x.1, y.2 < 0 ∧ y ∉ B) ∧ x.1.IsChain (OutsideRel D g)} =>
        Voa.word (D.extend ρ) (weylList (bw.1.1 ++ bw.2.1.1) bw.2.1.2)) =
      (fun x : WeylNormal ρ hD => Voa.word (D.extend ρ) (weylList x.1.1 x.1.2)) ∘ ψ := rfl
  rw [hfam]
  exact ⟨(linearIndependent_weylNormal hD).comp ψ hψ.1, (hψ.2.range_comp _).symm ▸ span_weylNormal hD hS.inr⟩

/-! ### Free over the polynomial algebra of the letters `e_i` -/

section Roots

omit [CommRing R] [Algebra ℚ R] in
variable (e) in
/-- The word `e^K` in the letters `e_i`: the letters `e_1, …, e_r` with the multiplicities `K_1, …, K_r`. -/
private def rootWord (K : Fin r → ℕ) : List (G × ℤ) := (List.ofFn fun i => List.replicate (K i) (e i)).flatten

omit [Algebra ℚ R] in
/-- The operators of the word `e^K` are the monomial `e^K`. -/
private theorem foldr_rootWord : ∀ {r : ℕ} (e : Fin r → G × ℤ) (K : Fin r → ℕ) (v : (D.extend ρ).Voa),
    ((rootWord e K).map fun x => ((.inl x.1 : G ⊕ J), x.2)).foldr (fun p w => Voa.op (D.extend ρ) p.1 p.2 w) v =
      rootPow ρ e K v
  | 0, e, K, v => by simp [rootWord, rootPow]
  | r + 1, e, K, v => by
    have h := foldr_rootWord (fun i => e i.succ) (fun i => K i.succ) v
    have h2 : rootPow ρ e K = rootOp ρ e 0 ^ K 0 * rootPow ρ (fun i => e i.succ) (fun i => K i.succ) := by
      rw [rootPow, List.ofFn_succ, List.prod_cons]
      rfl
    rw [rootWord] at h
    rw [rootWord, List.ofFn_succ, List.flatten_cons, List.map_append, List.foldr_append, h, h2,
      mul_apply_eq_comp]
    generalize rootPow ρ (fun i => e i.succ) (fun i => K i.succ) v = w
    generalize K 0 = k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, List.map_cons, List.foldr_cons, ih, pow_succ', mul_apply_eq_comp]
      rfl

omit [Algebra ℚ R] in
/-- **The word `e^K w m_j` is the monomial `e^K` applied to the word `w m_j`.** -/
private theorem word_rootWord (K : Fin r → ℕ) (w : List (G × ℤ)) (j : J) :
    Voa.word (D.extend ρ) (weylList (rootWord e K ++ w) j) = rootPow ρ e K (Voa.word (D.extend ρ) (weylList w j)) := by
  have h : weylList (rootWord e K ++ w) j =
      (rootWord e K).map (fun x => ((.inl x.1 : G ⊕ J), x.2)) ++ weylList w j := by
    simp [weylList]
  rw [h, Voa.word, List.foldr_append, foldr_rootWord]
  rfl

omit [CommRing R] [Algebra ℚ R] in
/-- The letters of the word `e^K` are letters `e_i`. -/
private theorem mem_rootWord {K : Fin r → ℕ} {y : G × ℤ} (hy : y ∈ rootWord e K) : ∃ i, e i = y := by
  simp only [rootWord, List.mem_flatten, List.mem_ofFn] at hy
  obtain ⟨_, ⟨i, rfl⟩, hy⟩ := hy
  exact ⟨i, (List.eq_of_mem_replicate hy).symm⟩

omit [CommRing R] [Algebra ℚ R] in
/-- The letter `e_i` occurs `K_i` times in the word `e^K`. -/
private theorem count_rootWord [DecidableEq (G × ℤ)] (he : Function.Injective e) (K : Fin r → ℕ) (i : Fin r) :
    (rootWord e K).count (e i) = K i := by
  simp only [rootWord, List.count_flatten, List.map_ofFn, List.sum_ofFn, Function.comp_def, List.count_replicate,
    beq_iff_eq, he.eq_iff]
  simp

/-- **`free_root_weyl`: the Weyl module is free over the polynomial algebra of the operators `e_i`.** There is a set
`W` of words `a₁₍ₘ₁₎ ⋯ aₛ₍ₘₛ₎ m_j` in creation operators of `D` that contain none of the letters `e_i`, with the
letter `m_j` in the mode `-1` at the end, such that the vectors `e^K w`, `K ∈ ℕ^r`, `w ∈ W`, form a basis of the Weyl
module. -/
theorem IsRootFamily.free_root_weyl (hD : IsLie D) (he : IsRootFamily D e) :
    ∃ W : Set (List (G × ℤ) × J), (∀ x ∈ W, ∀ y ∈ x.1, y.2 < 0 ∧ y ∉ Set.range e) ∧
      LinearIndependent R (fun Kx : (Fin r → ℕ) × W =>
        rootPow ρ e Kx.1 (Voa.word (D.extend ρ) (weylList Kx.2.1.1 Kx.2.1.2))) ∧
      Submodule.span R (Set.range fun Kx : (Fin r → ℕ) × W =>
        rootPow ρ e Kx.1 (Voa.word (D.extend ρ) (weylList Kx.2.1.1 Kx.2.1.2))) = weyl ρ := by
  classical
  -- the letters `e_i` are a set of letters closed under the brackets
  have hB : IsLetterSubalgebra D (Set.range e) := ⟨fun x ⟨i, hi⟩ => hi ▸ he.neg i, fun x ⟨i, hi⟩ y ⟨k, hk⟩ c hc => by
    subst hi hk
    rw [he.lin] at hc
    simp at hc⟩
  obtain ⟨W, hW, hbasis⟩ := free_letters_weyl (ρ := ρ) hD hB
  -- the order of the letters `e_i` by `i`
  obtain ⟨γ, _, g, hg⟩ : ∃ (γ : Type _) (_ : LinearOrder γ) (g : G × ℤ → γ), Function.Injective g :=
    ⟨G × ℤ, WellOrderingRel.isWellOrder.linearOrder, id, Function.injective_id⟩
  let idx : G × ℤ → ℕ := fun x => ((Function.partialInv e x).map fun i => (i : ℕ)).getD r
  have hidx : ∀ i, idx (e i) = i := fun i => by simp [idx, Function.partialInv_left he.inj]
  let o : LinearOrder (G × ℤ) := LinearOrder.lift' (fun x => toLex (idx x, g x))
    (fun x y h => hg (congrArg (fun z => (ofLex z).2) h))
  have hlt : ∀ i k, e i < e k ↔ i < k := fun i k => by
    change toLex (idx (e i), g (e i)) < toLex (idx (e k), g (e k)) ↔ i < k
    rw [Prod.Lex.toLex_lt_toLex, hidx, hidx, Fin.lt_def]
    constructor
    · rintro (h | ⟨h, h'⟩)
      · exact h
      · rw [show i = k from Fin.ext h] at h'
        exact absurd h' (lt_irrefl _)
    · exact Or.inl
  obtain ⟨hli, hsp⟩ := hbasis (· < ·)
  -- the words `e^K` are the PBW words in the letters `e_i`
  have hpbw : ∀ K, IsPBWWord D (· < ·) (rootWord e K) := fun K => by
    rw [IsPBWWord, rootWord, List.pairwise_flatten, List.pairwise_ofFn]
    refine ⟨fun l hl => ?_, fun i k hik x hx y hy => ?_⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
      exact List.pairwise_replicate.mpr (Or.inr (Or.inr ⟨rfl, he.even i⟩))
    · rw [List.eq_of_mem_replicate hx, List.eq_of_mem_replicate hy]
      exact Or.inl ((hlt i k).mpr hik)
  have hsorted : ∀ b : List (G × ℤ), (∀ y ∈ b, y ∈ Set.range e) → IsPBWWord D (· < ·) b →
      b = rootWord e fun i => b.count (e i) := by
    intro b hb hpb
    refine List.Perm.eq_of_pairwise (fun x y _ _ h1 h2 => ?_) hpb (hpbw _) ?_
    · rcases h1 with h1 | ⟨h1, -⟩
      · rcases h2 with h2 | ⟨h2, -⟩
        · exact absurd (h1.trans h2) (lt_irrefl _)
        · exact h2.symm
      · exact h1
    · rw [List.perm_iff_count]
      intro a
      by_cases ha : ∃ i, e i = a
      · obtain ⟨i, rfl⟩ := ha
        rw [count_rootWord he.inj]
      · rw [List.count_eq_zero_of_not_mem (fun h => ha (hb a h)),
          List.count_eq_zero_of_not_mem (fun h => ha (mem_rootWord h))]
  let φ : (Fin r → ℕ) × W → {l : List (G × ℤ) // (∀ y ∈ l, y ∈ Set.range e) ∧ IsPBWWord D (· < ·) l} × W :=
    fun Kx => (⟨rootWord e Kx.1, fun y hy => mem_rootWord hy, hpbw Kx.1⟩, Kx.2)
  have hφ : Function.Bijective φ := by
    constructor
    · rintro ⟨K, w⟩ ⟨K', w'⟩ h
      have h1 : rootWord e K = rootWord e K' := congrArg (fun x => x.1.1) h
      have h2 : w = w' := congrArg Prod.snd h
      have h3 : K = K' := funext fun i => by rw [← count_rootWord he.inj K i, h1, count_rootWord he.inj]
      rw [h2, h3]
    · rintro ⟨⟨b, hb, hpb⟩, w⟩
      refine ⟨(fun i => b.count (e i), w), ?_⟩
      have h := hsorted b hb hpb
      simp only [φ, Prod.mk.injEq, and_true]
      exact Subtype.ext h.symm
  have hfam : (fun Kx : (Fin r → ℕ) × W => rootPow ρ e Kx.1 (Voa.word (D.extend ρ) (weylList Kx.2.1.1 Kx.2.1.2))) =
      (fun bw : {l : List (G × ℤ) // (∀ y ∈ l, y ∈ Set.range e) ∧ IsPBWWord D (· < ·) l} × W =>
        Voa.word (D.extend ρ) (weylList (bw.1.1 ++ bw.2.1.1) bw.2.1.2)) ∘ φ :=
    funext fun Kx => (word_rootWord Kx.1 Kx.2.1.1 Kx.2.1.2).symm
  refine ⟨W, hW, ?_, ?_⟩
  · rw [hfam]
    exact hli.comp φ hφ.1
  · rw [hfam, hφ.2.range_comp]
    exact hsp

/-- **The same for the vectors of a given degree**, if the base ring is a field. Let the generators and the letters have
integral degrees that are compatible with the operator products, and let the `e_i` have the degree zero. Then the
vectors `e^K w` with `w ∈ W` of the degree `d` form a basis of the vectors of the Weyl module of the degree `d`. -/
theorem IsRootFamily.free_root_weyl_degSpan {K : Type*} [Field K] [Algebra ℚ K] {D : LinearOPE K G}
    {ρ : LetterRep D J} {e : Fin r → G × ℤ} (hD : IsLie D) (he : IsRootFamily D e) {g : G ⊕ J → ℤ}
    (hg : ModeAlg.IsDegree K (D.extend ρ) fun a _ => ((g a : ℤ) : K)) (hge : ∀ i, g (.inl (e i).1) = 0) (d : ℤ) :
    ∃ W : Set (List (G × ℤ) × J), (∀ x ∈ W, ∀ y ∈ x.1, y.2 < 0 ∧ y ∉ Set.range e) ∧
      (∀ x ∈ W, ((weylList x.1 x.2).map fun y => g y.1).sum = d) ∧
      LinearIndependent K (fun Kx : (Fin r → ℕ) × W =>
        rootPow ρ e Kx.1 (Voa.word (D.extend ρ) (weylList Kx.2.1.1 Kx.2.1.2))) ∧
      Submodule.span K (Set.range fun Kx : (Fin r → ℕ) × W =>
        rootPow ρ e Kx.1 (Voa.word (D.extend ρ) (weylList Kx.2.1.1 Kx.2.1.2))) =
          weyl ρ ⊓ degSpan (D.extend ρ) g d := by
  classical
  obtain ⟨W₀, hW₀, hli, hsp⟩ := he.free_root_weyl hD
  let deg : List (G × ℤ) × J → ℤ := fun x => ((weylList x.1 x.2).map fun y => g y.1).sum
  -- the vectors `e^K w` have the degree of `w`
  have hdeg' : ∀ (K' : Fin r → ℕ) (x : List (G × ℤ) × J), x ∈ W₀ →
      rootPow ρ e K' (Voa.word (D.extend ρ) (weylList x.1 x.2)) ∈ degSpan (D.extend ρ) g (deg x) := fun K' x hx => by
    rw [← word_rootWord]
    refine Submodule.subset_span ⟨_, fun y hy => ?_, ?_, rfl⟩
    · rw [weylList, List.mem_append, List.mem_map, List.mem_singleton] at hy
      rcases hy with ⟨z, hz, rfl⟩ | rfl
      · rcases List.mem_append.mp hz with hz | hz
        · obtain ⟨i, rfl⟩ := mem_rootWord hz
          exact he.neg i
        · exact (hW₀ _ hx z hz).1
      · exact neg_one_lt_zero
    · have h0 : ∀ y ∈ rootWord e K', g (.inl y.1) = 0 := fun y hy => by
        obtain ⟨i, rfl⟩ := mem_rootWord hy
        exact hge i
      simp only [deg, weylList, List.map_append, List.map_map, List.sum_append, Function.comp_def]
      rw [List.sum_eq_zero (fun z hz => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
        exact h0 y hy), zero_add]
  have hdeg : ∀ (Kx : (Fin r → ℕ) × W₀), rootPow ρ e Kx.1 (Voa.word (D.extend ρ) (weylList Kx.2.1.1 Kx.2.1.2)) ∈
      degSpan (D.extend ρ) g (deg Kx.2.1) := fun Kx => hdeg' Kx.1 Kx.2.1 Kx.2.2
  have hweyl : ∀ (Kx : (Fin r → ℕ) × W₀), rootPow ρ e Kx.1 (Voa.word (D.extend ρ) (weylList Kx.2.1.1 Kx.2.1.2)) ∈
      weyl ρ := fun Kx => hsp ▸ Submodule.subset_span ⟨Kx, rfl⟩
  refine ⟨{x | x ∈ W₀ ∧ deg x = d}, fun x hx => hW₀ x hx.1, fun x hx => hx.2, ?_, ?_⟩
  · -- a part of the family of the basis
    let ι : (Fin r → ℕ) × {x | x ∈ W₀ ∧ deg x = d} → (Fin r → ℕ) × W₀ := fun Kx => (Kx.1, ⟨Kx.2.1, Kx.2.2.1⟩)
    have hι : Function.Injective ι := fun a b h => by
      have h1 := congrArg Prod.fst h
      have h2 := congrArg (fun x => x.2.1) h
      exact Prod.ext h1 (Subtype.ext h2)
    exact hli.comp ι hι
  · refine le_antisymm (Submodule.span_le.mpr ?_) fun v hv => ?_
    · rintro _ ⟨Kx, rfl⟩
      have h := hdeg' Kx.1 Kx.2.1 Kx.2.2.1
      rw [show deg Kx.2.1 = d from Kx.2.2.2] at h
      exact ⟨hweyl (Kx.1, ⟨Kx.2.1, Kx.2.2.1⟩), h⟩
    -- decompose `v` by the degrees of the basis vectors
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (hsp.symm ▸ hv.1)
    set P : (Fin r → ℕ) × W₀ → Prop := fun Kx => deg Kx.2.1 = d
    set F : (Fin r → ℕ) × W₀ → (D.extend ρ).Voa :=
      fun Kx => rootPow ρ e Kx.1 (Voa.word (D.extend ρ) (weylList Kx.2.1.1 Kx.2.1.2))
    have hsum : c.sum (fun i a => a • F i) = (c.filter P).sum (fun i a => a • F i) +
        (c.filter fun i => ¬P i).sum (fun i a => a • F i) := by
      conv_lhs => rw [← Finsupp.filter_add_filter_not c P]
      exact Finsupp.sum_add_index' (fun i => zero_smul K (F i)) (fun i a b => add_smul a b (F i))
    have h1 : (c.filter P).sum (fun i a => a • F i) ∈ Submodule.span K (Set.range fun Kx :
        (Fin r → ℕ) × {x | x ∈ W₀ ∧ deg x = d} =>
          rootPow ρ e Kx.1 (Voa.word (D.extend ρ) (weylList Kx.2.1.1 Kx.2.1.2))) := by
      refine Submodule.finsuppSum_mem K _ _ _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      have hi' : P i := by_contra fun h => hi (Finsupp.filter_apply_neg P c h)
      exact ⟨(i.1, ⟨i.2.1, i.2.2, hi'⟩), rfl⟩
    have h2 : (c.filter fun i => ¬P i).sum (fun i a => a • F i) ∈ ⨆ (j : ℤ) (_ : j ≠ d), degSpan (D.extend ρ) g j := by
      refine Submodule.finsuppSum_mem K _ _ _ fun i hi => Submodule.smul_mem _ _ ?_
      have hi' : ¬P i := fun h => hi (Finsupp.filter_apply_neg (fun i => ¬P i) c (not_not.mpr h))
      exact (le_iSup₂ (f := fun (j : ℤ) (_ : j ≠ d) => degSpan (D.extend ρ) g j) (deg i.2.1) hi') (hdeg i)
    -- the part of the other degrees vanishes
    have h3 : (c.filter fun i => ¬P i).sum (fun i a => a • F i) ∈ degSpan (D.extend ρ) g d := by
      have h4 : (c.filter P).sum (fun i a => a • F i) ∈ degSpan (D.extend ρ) g d := by
        refine Submodule.finsuppSum_mem K _ _ _ fun i hi => Submodule.smul_mem _ _ ?_
        have hi' : P i := by_contra fun h => hi (Finsupp.filter_apply_neg P c h)
        have h7 := hdeg i
        rwa [show deg i.2.1 = d from hi'] at h7
      have h5 := Submodule.sub_mem _ hv.2 h4
      rwa [hsum, add_sub_cancel_left] at h5
    have h6 := Submodule.disjoint_def.mp ((iSupIndep_def.mp (iSupIndep_degSpan hg)) d) _ h3 h2
    rw [hsum, h6, add_zero]
    exact h1

end Roots

end W1Infinity.BRST.LinearOPE

/-! ### The roots of the reduction -/

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra LinearOPE

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} (p : I → Parity)
  (q : Fin n) (Ψ : K)

omit [Fintype I] [DecidableEq I] [Algebra ℚ K] in
/-- The hatted current `Ê_{u,r_q}` has the degree zero, so it belongs to the affine algebra of `𝔭`. -/
theorem deg_root (hq : (q : ℕ) = 0) (u : I) : deg q ((.inr u : Row n I), (.inl q : Row n I)) ≤ 0 := by
  simp [deg, col, hq]

/-- An enumeration of the pairs `(u, m)` of an even index `u ∈ I` and of `1 ≤ m ≤ α`. -/
def rootIndex (α : ℕ) : Fin (evenCount p * α) ≃ {u : I // p u = Parity.even} × Fin α :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Fintype.equivFinOfCardEq (by
    rw [evenCount, Fintype.card_subtype])).symm (Equiv.refl _))

/-- **The letters `e_{u,m} = Ê_{u,r₀}(-m)`**, `u ∈ I` even, `1 ≤ m ≤ α`, of the affine algebra of `𝔭`. -/
def negRoots (hq : (q : ℕ) = 0) (α : ℕ) (i : Fin (evenCount p * α)) : Neg I q × ℤ :=
  (⟨(.inr (rootIndex p α i).1.1, .inl q), deg_root q hq _⟩, -((rootIndex p α i).2.1 + 1 : ℕ))

/-- The letters `e_{u,m}` in the algebra of the hatted currents and the ghosts `c`. -/
def extRoots (hq : (q : ℕ) = 0) (α : ℕ) (i : Fin (evenCount p * α)) : (Neg I q ⊕ Pos I q) × ℤ :=
  (.inl (negRoots p q hq α i).1, (negRoots p q hq α i).2)

omit [Algebra ℚ K] in
/-- **The letters `e_{u,m}` are a family of commuting creation operators** of the affine algebra of `𝔭`
(`[E_{u r₀}, E_{v r₀}] = 0`). -/
theorem isRootFamily_negRoots (hq : (q : ℕ) = 0) (α : ℕ) : IsRootFamily (negOPE p q Ψ) (negRoots p q hq α) where
  neg i := by simp only [negRoots]; omega
  even i := by
    change p (rootIndex p α i).1.1 + Parity.even = Parity.even
    rw [(rootIndex p α i).1.2]
    rfl
  lin i j := by
    change (glBracket (rowParity (n := n) p) _ _).subtypeDomain _ = 0
    simp [glBracket, negRoots]
  inj i j h := by
    have h1 := congrArg (fun x : Neg I q × ℤ => x.1.1.1) h
    have h2 := congrArg Prod.snd h
    simp only [negRoots, Sum.inr.injEq] at h1 h2
    exact (rootIndex p α).injective (Prod.ext (Subtype.ext h1) (Fin.ext (by omega)))

omit [Algebra ℚ K] in
/-- The same in the algebra of the hatted currents and the ghosts `c`. -/
theorem isRootFamily_extRoots (hq : (q : ℕ) = 0) (α : ℕ) : IsRootFamily (extOPE p q Ψ) (extRoots p q hq α) where
  neg i := (isRootFamily_negRoots p q Ψ hq α).neg i
  even i := (isRootFamily_negRoots p q Ψ hq α).even i
  lin i j := by
    change ((negOPE p q Ψ).lin _ _).mapDomain Sum.inl = 0
    rw [(isRootFamily_negRoots p q Ψ hq α).lin i j, Finsupp.mapDomain_zero]
  inj i j h := by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact (isRootFamily_negRoots p q Ψ hq α).inj (Prod.ext (Sum.inl_injective h1) h2)

end W1Infinity.BRST.Hook
