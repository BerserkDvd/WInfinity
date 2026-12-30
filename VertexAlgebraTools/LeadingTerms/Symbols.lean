module

public import VertexAlgebraTools.LeadingTerms.SymbolAlgebra

/-!
# Symbols of vectors

Let `D` be a list of linear operator products that satisfies the Jacobi identity, and `ρ` a rank of the generators
(`IsRank`). If one exchanges two letters of a word in creation operators, the difference has a smaller rank. So up to
lower rank the words behave like monomials in supercommuting variables. This file makes this precise.

* `IsSymbol D ρ σ`: the linear maps `σ k` from `Voa D` to the algebra of symbols map every word of rank `k` to the
  same word in the supercommuting variables, whatever the order of the letters is. They vanish on the vectors of rank
  smaller than `k`, and every vector of rank `≤ k` that is annihilated by `σ k` has a rank smaller than `k`. The vector
  `σ k v` is called the symbol of rank `k` of `v`.
* `exists_isSymbol`: symbols exist.
* `IsSymbol.op`: the symbol of `a₍ₘ₎v`, `m < 0`, is `a₍ₘ₎` applied to the symbol of `v`.
* `rankLT_le_span_isNormal`: for every order of the letters in which the creation operators come first, the vectors of
  rank smaller than `k` are combinations of the normal words of rank smaller than `k` (`lrank`).

*Proof of the existence.* Choose a linear order of the creation operators. The ordered words are a basis of `Voa D`.
The map `σ k` is defined with this basis: it maps the ordered words of rank `k` to the same words in the algebra of
symbols, and the other ordered words to zero. The rule for the ordered words holds for all words, by induction on the
number of steps that are necessary to order the letters: in every step the additional terms have a lower rank.
Finally, the ordered words in the algebra of symbols are linearly independent, too. This gives the kernel of `σ k`.

*Source.* That the graded algebra is the algebra of polynomials is Proposition 4.7 of Li, arXiv:math/0209310, for the
vertex algebra of a vertex Lie algebra.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra

namespace LinearOPE

variable {R G : Type*} [CommRing R] [Algebra ℚ R]

/-- **Symbols.** The linear map `σ k` is the symbol of rank `k`. It maps the words of rank `k` to the same words in the
algebra of symbols, whatever the order of the letters is, and it vanishes on the vectors of rank smaller than `k`. A
vector of rank `≤ k` with the symbol zero has a rank smaller than `k`. -/
structure IsSymbol (D : LinearOPE R G) (ρ : G → ℕ) (σ : ℕ → D.Voa →ₗ[R] SymbolAlgebra R D.par) : Prop where
  /-- The symbols of the words. -/
  word : ∀ l : List (G × ℤ), (∀ x ∈ l, x.2 < 0) →
    σ (wordRank ρ l) (Voa.word D l) = Voa.word (commOPE R D.par) l
  /-- The symbol of rank `k` vanishes on the vectors of rank smaller than `k`. -/
  low : ∀ k, ∀ v ∈ rankLT D ρ k, σ k v = 0
  /-- The kernel of the symbol on the vectors of rank `≤ k`. -/
  ker : ∀ k, ∀ v ∈ rankLT D ρ (k + 1), σ k v = 0 → v ∈ rankLT D ρ k

variable {D : LinearOPE R G} {ρ : G → ℕ}

/-! ### Properties of symbols -/

namespace IsSymbol

variable {σ : ℕ → D.Voa →ₗ[R] SymbolAlgebra R D.par} (hσ : IsSymbol D ρ σ)
include hσ

/-- Two linear maps `f`, `g` with `f v = g (σ k v)` for all words `v` of rank `k` and `f = 0` on the vectors of rank
smaller than `k` satisfy this equation for all vectors of rank `≤ k`. -/
theorem eq_of_word {M : Type*} [AddCommGroup M] [Module R M] {k : ℕ} {f : D.Voa →ₗ[R] M}
    {g : SymbolAlgebra R D.par →ₗ[R] M} (h0 : ∀ v ∈ rankLT D ρ k, f v = 0)
    (h1 : ∀ l : List (G × ℤ), (∀ x ∈ l, x.2 < 0) → wordRank ρ l = k → f (Voa.word D l) = g (σ k (Voa.word D l)))
    {v : D.Voa} (hv : v ∈ rankLT D ρ (k + 1)) : f v = g (σ k v) := by
  refine LinearMap.mem_eqLocus.mp ((Submodule.span_le (p := LinearMap.eqLocus f (g ∘ₗ σ k))).mpr ?_ hv)
  rintro _ ⟨l, hl, hk, rfl⟩
  change f (Voa.word D l) = g (σ k (Voa.word D l))
  rcases (Nat.lt_succ_iff.mp hk).lt_or_eq with h2 | h2
  · rw [h0 _ (word_mem_rankLT hl h2), hσ.low k _ (word_mem_rankLT hl h2), map_zero]
  · exact h1 l hl h2

/-- **The symbol of `a₍ₘ₎v`** for a creation operator `a₍ₘ₎` is `a₍ₘ₎` applied to the symbol of `v`. -/
theorem op (a : G) {m : ℤ} (hm : m < 0) {k : ℕ} {v : D.Voa} (hv : v ∈ rankLT D ρ (k + 1)) :
    σ (ρ a + k) (Voa.op D a m v) = Voa.op (commOPE R D.par) a m (σ k v) := by
  refine hσ.eq_of_word (f := σ (ρ a + k) ∘ₗ Voa.op D a m) (g := Voa.op (commOPE R D.par) a m)
    (fun v hv => hσ.low _ _ (creation_mem_rankLT a hm hv)) (fun l hl hk => ?_) hv
  subst hk
  rw [hσ.word l hl]
  exact hσ.word ((a, m) :: l) (List.forall_mem_cons.mpr ⟨hm, hl⟩)

/-- The symbol of the vacuum. -/
theorem vac : σ 0 (Voa.vac D) = Voa.vac _ := hσ.word [] (by simp)

/-- The symbol of a linear combination of generators of the rank `k`. -/
theorem linComb {k : ℕ} {l : G →₀ R} (hl : ∀ c ∈ l.support, ρ c = k) :
    σ k (Finsupp.linearCombination R (Voa.gen D) l) = Finsupp.linearCombination R (Voa.gen (commOPE R D.par)) l := by
  rw [map_linComb, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
  refine Finsupp.sum_congr fun c hc => ?_
  have h := hσ.word [(c, -1)] (by simp)
  rw [wordRank_cons, wordRank_nil, Nat.add_zero, hl c hc] at h
  exact congrArg _ h

/-- The symbol of a word is homogeneous. -/
theorem word_homog {w : List (G × ℤ)} (hw : ∀ x ∈ w, x.2 < 0) :
    proj (𝕜 := R) (Voa.wordPar D w) (σ (wordRank ρ w) (Voa.word D w)) = σ (wordRank ρ w) (Voa.word D w) := by
  rw [hσ.word w hw]
  exact Voa.word_homog (commOPE R D.par) w

end IsSymbol

/-! ### Existence -/

section Letters

/-- The rank of a word of letters. -/
def lrank (ρ : G → ℕ) (l : List (Letter G)) : ℕ := (l.map fun x => ρ (ofLex x).2).sum

/-- The rank of a concatenated word of letters is the sum of the ranks. -/
theorem lrank_append (l l' : List (Letter G)) : lrank ρ (l ++ l') = lrank ρ l + lrank ρ l' := by
  rw [lrank, List.map_append, List.sum_append]; rfl

/-- The rank of a word of letters with a first letter `x`. -/
theorem lrank_cons (x : Letter G) (l : List (Letter G)) : lrank ρ (x :: l) = ρ (ofLex x).2 + lrank ρ l :=
  List.sum_cons

omit [Algebra ℚ R] in
/-- A word of creation operators of rank smaller than `k` belongs to `rankLT D ρ k`. -/
private theorem lword_mem_rankLT {k : ℕ} {l : List (Letter G)} (h1 : ∀ x ∈ l, (ofLex x).1 < 0) (h2 : lrank ρ l < k) :
    lword D l ∈ rankLT D ρ k := by
  rw [lword_eq_word]
  refine word_mem_rankLT (fun y hy => ?_) (by rw [wordRank, List.map_map]; exact h2)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  exact h1 x hx

/-- **The vectors of rank `< k` are combinations of the normal words of rank `< k`**, for every order of the letters
in which the creation operators come first: the reductions that order a word in creation operators do not raise the
rank. -/
theorem rankLT_le_span_isNormal [LinearOrder (Letter G)] (h : IsLie D) (hρ : IsRank D ρ) (k : ℕ) :
    rankLT D ρ k ≤ Submodule.span R
      {v | ∃ l : List (Letter G), ((∀ x ∈ l, (ofLex x).1 < 0) ∧ lrank ρ l < k) ∧ IsNormal h l ∧ v = lword D l} := by
  -- the words of creation operators of rank `< k` are stable under the reductions
  have hst : h.modes.rules.Stable fun w => (∀ x ∈ w, (ofLex x).1 < 0) ∧ lrank ρ w < k := by
    rintro p x y q u hr ⟨hw, hk⟩ hu
    have hx : (ofLex x).1 < 0 := hw x (by simp)
    have hy : (ofLex y).1 < 0 := hw y (by simp)
    refine ⟨(stable_neg h p x y q u hr ⟨hw, by simp⟩ hu).1, ?_⟩
    rw [lrank_append, lrank_cons, lrank_cons] at hk
    rw [lrank_append, lrank_append]
    rcases h.modes.mem_support_reduct hu with ⟨rfl, -⟩ | ⟨c, hc, rfl⟩ | ⟨-, hc⟩
    · rw [lrank_cons, lrank_cons]
      change _ + (_ + (_ + 0)) + _ < k
      omega
    · classical
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hc)
      have h2 := hρ.lin _ _ d hd
      rw [lrank_cons]
      change _ + (ρ d + 0) + _ < k
      omega
    · exact absurd (D.const_eq_zero_of_neg _ _ hx hy) hc
  rw [rankLT, Submodule.span_le]
  rintro _ ⟨l, hl, hk, rfl⟩
  rw [word_eq_lword]
  refine Submodule.span_mono ?_ (h.modes.rules.mem_span_of_good (lword_good h) hst _ ⟨fun y hy => ?_, ?_⟩)
  · rintro _ ⟨w, ⟨h2, h3⟩, rfl⟩
    exact ⟨w, h2, h3, rfl⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact hl x hx
  · rw [lrank, List.map_map]
    exact hk

variable [LinearOrder G] (h : IsLie D)

variable (ρ) in
/-- The symbol of rank `k`, defined with the ordered words. -/
private def symb (k : ℕ) : D.Voa →ₗ[R] SymbolAlgebra R D.par :=
  (basis h).constr R fun l => if lrank ρ l.1 = k then lword (commOPE R D.par) l.1 else 0

private theorem symb_normal (k : ℕ) {l : List (Letter G)} (h1 : ∀ x ∈ l, (ofLex x).1 < 0) (h2 : IsNormal h l) :
    symb ρ h k (lword D l) = if lrank ρ l = k then lword (commOPE R D.par) l else 0 := by
  rw [← basis_apply h ⟨l, h1, h2⟩]
  exact (basis h).constr_basis R _ _

/-- The symbol of rank `k` vanishes on the vectors of rank smaller than `k`. -/
private theorem symb_low (hρ : IsRank D ρ) (k : ℕ) {v : D.Voa} (hv : v ∈ rankLT D ρ k) : symb ρ h k v = 0 := by
  refine (Submodule.span_le (p := LinearMap.ker (symb ρ h k))).mpr ?_ (rankLT_le_span_isNormal h hρ k hv)
  rintro _ ⟨l, ⟨h1, h2⟩, h3, rfl⟩
  exact (symb_normal h k h1 h3).trans (ite_eq_right h2.ne)

/-- The rule for the ordered words of rank `k` holds for all words of rank `k`. -/
private theorem symb_lword (hρ : IsRank D ρ) {k : ℕ} (w : List (Letter G))
    (hw : (∀ x ∈ w, (ofLex x).1 < 0) ∧ lrank ρ w = k) : symb ρ h k (lword D w) = lword (commOPE R D.par) w := by
  refine eq_of_isNormal h _ _ (X := fun w => (∀ x ∈ w, (ofLex x).1 < 0) ∧ lrank ρ w = k)
    (fun w hw hn => (symb_normal h k hw.1 hn).trans (ite_eq_left hw.2)) (fun p x y q hr hw _ => ?_) w hw
  have hx := hw.1 x (by simp)
  have hy := hw.1 y (by simp)
  have hk := hw.2
  rw [lrank_append, lrank_cons, lrank_cons] at hk
  -- the terms with the bracket have a lower rank
  have h0 : symb ρ h k (LieData.put (lword D) p q (modeBr D x y)) = 0 := by
    refine symb_low h hρ k ?_
    rw [LieData.put_apply, show (modeBr D x y).2 = 0 from D.const_eq_zero_of_neg _ _ hx hy, zero_smul, add_zero,
      Finsupp.linearCombination_apply]
    refine Submodule.finsuppSum_mem _ _ _ _ fun c hc => Submodule.smul_mem _ _ ?_
    classical
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hc))
    refine lword_mem_rankLT (fun z hz => ?_) ?_
    · rcases List.mem_append.mp hz with hz | hz
      · exact hw.1 z (by simp [hz])
      · rcases List.mem_cons.mp hz with rfl | hz
        · exact add_neg hx hy
        · exact hw.1 z (by simp [hz])
    · have h2 := hρ.lin _ _ d hd
      rw [lrank_append, lrank_cons]
      change lrank ρ p + (ρ d + lrank ρ q) < k
      omega
  refine ⟨fun _ => ⟨fun z hz => hw.1 z (by simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto), ?_⟩, ?_⟩
  · rw [lrank_append, lrank_cons, lrank_cons]; omega
  · -- the exchange of the two letters in the algebra of symbols
    have hbr : modeBr (commOPE R D.par) x y = 0 := Prod.ext
      (Finsupp.mapDomain_zero (f := fun c : G => letter c ((ofLex x).1 + (ofLex y).1)))
      ((commOPE R D.par).const_eq_zero_of_neg _ _ hx hy)
    have e := lword_pair (D := commOPE R D.par) p q x y
    rwa [hbr, map_zero, ← h0] at e

end Letters

/-- **Existence of symbols.** If `D` satisfies the Jacobi identity, then there are symbols for every rank of the
generators. -/
theorem exists_isSymbol (h : IsLie D) (hρ : IsRank D ρ) :
    ∃ σ : ℕ → D.Voa →ₗ[R] SymbolAlgebra R D.par, IsSymbol D ρ σ := by
  let _ : LinearOrder G := WellOrderingRel.isWellOrder.linearOrder
  have h' := commOPE_isLie (R := R) D.par
  refine ⟨symb ρ h, fun l hl => ?_, fun k v => symb_low h hρ k, fun k v hv h0 => ?_⟩
  · rw [word_eq_lword, word_eq_lword]
    refine symb_lword h hρ _ ⟨fun y hy => ?_, by rw [lrank, List.map_map]; rfl⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact hl x hx
  · -- the ordered words can be recovered from their symbols
    let back : SymbolAlgebra R D.par →ₗ[R] D.Voa := (basis h').constr R fun l => lword D l.1
    have h1 : v - back (symb ρ h k v) ∈ rankLT D ρ k := by
      refine (Submodule.span_le (p := (rankLT D ρ k).comap (LinearMap.id - back ∘ₗ symb ρ h k))).mpr ?_
        (rankLT_le_span_isNormal h hρ (k + 1) hv)
      rintro _ ⟨l, ⟨h1, h2⟩, h3, rfl⟩
      change lword D l - back (symb ρ h k (lword D l)) ∈ rankLT D ρ k
      rw [symb_normal h k h1 h3]
      split_ifs with h4
      · have h5 : IsNormal h' l := (isNormal_iff h' l).mpr ((isNormal_iff h l).mp h3)
        have e : back (lword (commOPE R D.par) l) = lword D l := by
          rw [← basis_apply h' ⟨l, h1, h5⟩]
          exact (basis h').constr_basis R _ _
        rw [e, sub_self]
        exact zero_mem _
      · rw [map_zero, sub_zero]
        exact lword_mem_rankLT h1 (by omega)
    rwa [h0, map_zero, sub_zero] at h1

end LinearOPE

end VertexAlgebraTools
