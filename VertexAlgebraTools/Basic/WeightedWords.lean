module

public import VertexAlgebraTools.Basic.Words

/-!
# Creation words of bounded weight

Let `g : ι → V` be a family of vectors in a vertex algebra, and give `g i` a positive weight `wt i`. The letter
`(i, r)` of a creation word stands for the `r`-th derivative of `g i`, divided by `r!`, so its weight is `wt i + r`.
This file refines `VertexAlgebraTools.Basic.Words` in two ways.

* The weight of a word is recorded besides the sum of the weights `wt i` of its generators (`wtSpan`). Products respect
  the weight: `x₍ₙ₎y` has at most the weight `u + w - n - 1`, if `x` and `y` have at most the weights `u` and `w`.
* The assumption on the singular products `g i ₍ₙ₎ g j` is needed only for the pairs with `wt i + wt j ≤ Δ`
  (`WtBound`). Then the conclusions hold for words up to this bound: products of words are combinations of words
  (`WtBound.prod_mem`), and the letters of a word can be put into any order, up to words with a smaller sum of the
  weights of the generators (`WtBound.perm`). So the words with a chosen order of the letters span the same space
  (`WtBound.le_sorted`).

This is what one needs for an induction on the total weight of two generators.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra

variable {R V ι : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V]

/-! ### Words of bounded weight -/

/-- The conformal weight of a word: the letter `(i, r)` has the weight `wt i + r`. -/
def wordWt (wt : ι → ℕ) (l : List (ι × ℕ)) : ℕ := (l.map fun p => wt p.1 + p.2).sum

/-- The empty word has the weight zero. -/
@[simp] theorem wordWt_nil (wt : ι → ℕ) : wordWt wt [] = 0 := rfl

/-- The weight of a word with one more letter. -/
@[simp] theorem wordWt_cons (wt : ι → ℕ) (p : ι × ℕ) (l : List (ι × ℕ)) :
    wordWt wt (p :: l) = wt p.1 + p.2 + wordWt wt l := by simp [wordWt]

/-- The weight does not depend on the order of the letters. -/
theorem wordWt_perm (wt : ι → ℕ) {l l' : List (ι × ℕ)} (h : l.Perm l') : wordWt wt l = wordWt wt l' :=
  (h.map _).sum_eq

/-- The sum of the weights of the generators is at most the weight of the word. -/
theorem listDeg_le_wordWt (wt : ι → ℕ) (l : List (ι × ℕ)) : listDeg wt l ≤ wordWt wt l := by
  induction l with
  | nil => exact le_rfl
  | cons p l ih => rw [listDeg_cons, wordWt_cons]; omega

variable (R) in
/-- The span of the creation words of weight at most `w` for which the sum of the weights of the generators is at most
`d`. -/
def wtSpan (g : ι → V) (wt : ι → ℕ) (w : ℤ) (d : ℕ) : Submodule R V :=
  Submodule.span R {x | ∃ l, (wordWt wt l : ℤ) ≤ w ∧ listDeg wt l ≤ d ∧ x = modeWord R g l}

section Span

variable {g : ι → V} {wt : ι → ℕ} {w w' : ℤ} {d d' : ℕ}

/-- A word of bounded weight and degree lies in the span. -/
theorem word_mem_wtSpan {l : List (ι × ℕ)} (h : (wordWt wt l : ℤ) ≤ w) (h' : listDeg wt l ≤ d) :
    modeWord R g l ∈ wtSpan R g wt w d := Submodule.subset_span ⟨l, h, h', rfl⟩

/-- The spans grow with the bounds. -/
theorem wtSpan_mono (h : w ≤ w') (h' : d ≤ d') : wtSpan R g wt w d ≤ wtSpan R g wt w' d' :=
  Submodule.span_mono fun _ ⟨l, hl, hl', hx⟩ => ⟨l, hl.trans h, hl'.trans h', hx⟩

/-- A property of words that is preserved by linear combinations holds in `wtSpan`. -/
theorem wtSpan_le {M : Submodule R V}
    (h : ∀ l, (wordWt wt l : ℤ) ≤ w → listDeg wt l ≤ d → modeWord R g l ∈ M) : wtSpan R g wt w d ≤ M := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨l, hl, hl', rfl⟩
  exact h l hl hl'

/-- There are no words of negative weight. -/
theorem wtSpan_neg (hw : w < 0) : wtSpan R g wt w d = ⊥ :=
  eq_bot_iff.mpr (wtSpan_le fun l hl _ => absurd hl (by omega))

/-- The bound on the generators is no restriction if it is at least the weight. -/
theorem wtSpan_le_weight (h : w ≤ (d' : ℤ)) : wtSpan R g wt w d ≤ wtSpan R g wt w d' :=
  wtSpan_le fun l hl _ => word_mem_wtSpan hl (by have := listDeg_le_wordWt wt l; omega)

/-- The span `wtSpan` lies in the span `wordSpan` of `VertexAlgebraTools.Basic.Words`, which has only the bound on the
sum of the weights of the generators. -/
theorem wtSpan_le_wordSpan : wtSpan R g wt w d ≤ wordSpan R g wt d :=
  wtSpan_le fun _ _ hl => modeWord_mem hl

/-- The vacuum is the empty word. -/
theorem vac_mem_wtSpan (hw : 0 ≤ w) : vac (𝕜 := R) ∈ wtSpan R g wt w d :=
  word_mem_wtSpan (l := []) (by simpa using hw) (Nat.zero_le d)

/-- The generators are words. -/
theorem gen_mem_wtSpan (i : ι) (hw : (wt i : ℤ) ≤ w) (hd : wt i ≤ d) : g i ∈ wtSpan R g wt w d := by
  have h := word_mem_wtSpan (R := R) (g := g) (wt := wt) (w := w) (d := d) (l := [(i, 0)]) (by simpa using hw)
    (by simpa using hd)
  rwa [modeWord_cons, modeWord_nil, Nat.cast_zero, sub_zero, prod_vac_neg_one] at h

/-- A creation operator. -/
theorem creation_mem_wtSpan (i : ι) {n : ℤ} (hn : n < 0) {x : V} (hx : x ∈ wtSpan R g wt w d) :
    prod (𝕜 := R) n (g i) x ∈ wtSpan R g wt (wt i + w - n - 1) (wt i + d) := by
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, n = -1 - (r : ℤ) := ⟨(-1 - n).toNat, by omega⟩
  have h : wtSpan R g wt w d ≤ (wtSpan R g wt (wt i + w - (-1 - (r : ℤ)) - 1) (wt i + d)).comap
      (prod (𝕜 := R) (-1 - (r : ℤ)) (g i)) := wtSpan_le fun l hl hl' =>
    word_mem_wtSpan (l := (i, r) :: l) (by rw [wordWt_cons]; dsimp only; push_cast; omega)
      (by rw [listDeg_cons]; dsimp only; omega)
  exact h hx

private theorem T_word_mem (l : List (ι × ℕ)) :
    T (𝕜 := R) (modeWord R g l) ∈ wtSpan R g wt (wordWt wt l + 1) (listDeg wt l) := by
  induction l with
  | nil => rw [modeWord_nil, T_vac]; exact zero_mem _
  | cons p l ih =>
    rw [modeWord_cons, T_prod, prod_T_left, wordWt_cons, listDeg_cons]
    refine add_mem (Submodule.smul_mem _ _ ?_) ?_
    · refine wtSpan_mono ?_ le_rfl (creation_mem_wtSpan p.1 (by omega) (word_mem_wtSpan le_rfl le_rfl))
      push_cast; omega
    · refine wtSpan_mono ?_ le_rfl (creation_mem_wtSpan p.1 (by omega) ih)
      push_cast; omega

/-- The translation operator raises the weight by one. -/
theorem T_mem_wtSpan {x : V} (hx : x ∈ wtSpan R g wt w d) : T (𝕜 := R) x ∈ wtSpan R g wt (w + 1) d := by
  have h : wtSpan R g wt w d ≤ (wtSpan R g wt (w + 1) d).comap (T (𝕜 := R)) :=
    wtSpan_le fun l hl hl' => wtSpan_mono (by omega) hl' (T_word_mem l)
  exact h hx

/-- Derivatives raise the weight and do not change the degree. -/
theorem iter_T_mem_wtSpan (r : ℕ) {x : V} (hx : x ∈ wtSpan R g wt w d) :
    ((T (𝕜 := R))^[r]) x ∈ wtSpan R g wt (w + r) d := by
  induction r with
  | zero => simpa using hx
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    have h := T_mem_wtSpan ih
    rwa [add_assoc, ← Nat.cast_succ] at h

end Span

/-! ### Products of words -/

variable (R) in
/-- The generators have positive weights, and for the pairs with `wt i + wt j ≤ Δ` the singular products `g i ₍ₙ₎ g j`
are combinations of words of the weight `wt i + wt j - n - 1` (or less). -/
structure WtBound (g : ι → V) (wt : ι → ℕ) (Δ : ℕ) : Prop where
  /-- The weights are positive. -/
  pos : ∀ i, 0 < wt i
  /-- The singular products are combinations of words. -/
  pole : ∀ (i j : ι) (n : ℕ), wt i + wt j ≤ Δ →
    prod (𝕜 := R) (n : ℤ) (g i) (g j) ∈ wtSpan R g wt (wt i + wt j - n - 1) (wt i + wt j - 1)

namespace WtBound

variable {g : ι → V} {wt : ι → ℕ} {Δ : ℕ}

/-- The condition for a bound implies the condition for smaller bounds. -/
theorem mono {Δ' : ℕ} (hb : WtBound R g wt Δ) (h : Δ' ≤ Δ) : WtBound R g wt Δ' :=
  ⟨hb.pos, fun i j n hij => hb.pole i j n (hij.trans h)⟩

/-- The generators act on words as expected, up to the total weight `k` of the generators. -/
private def GenActs (g : ι → V) (wt : ι → ℕ) (k : ℕ) : Prop :=
  ∀ (i : ι) (n w : ℤ) (e : ℕ) (x : V), x ∈ wtSpan R g wt w e → wt i + e ≤ k →
    prod (𝕜 := R) n (g i) x ∈ wtSpan R g wt (wt i + w - n - 1) (wt i + e)

private theorem word_acts {k : ℕ} (h : GenActs (R := R) g wt k) (l : List (ι × ℕ)) :
    ∀ (n w : ℤ) (e : ℕ) (x : V), x ∈ wtSpan R g wt w e → listDeg wt l + e ≤ k →
      prod (𝕜 := R) n (modeWord R g l) x ∈ wtSpan R g wt (wordWt wt l + w - n - 1) (listDeg wt l + e) := by
  induction l with
  | nil =>
    intro n w e x hx _
    rw [modeWord_nil]
    by_cases hn : n = -1
    · rw [hn, vac_neg_one]
      exact wtSpan_mono (by simp) (by simp) hx
    · rw [vac_prod_ne n x hn]; exact zero_mem _
  | cons p l ih =>
    intro n w e x hx hk
    rw [listDeg_cons] at hk ⊢
    rw [modeWord_cons, iterate_formula, wordWt_cons]
    refine finiteSum_mem _ fun j => Submodule.smul_mem _ _ (sub_mem ?_ (Submodule.smul_mem _ _ ?_))
    · refine wtSpan_mono ?_ (by omega) (creation_mem_wtSpan (R := R) (g := g) (wt := wt) p.1
        (n := -1 - (p.2 : ℤ) - j) (by omega) (ih (n + j) w e x hx (by omega)))
      push_cast; omega
    · refine wtSpan_mono ?_ (by omega) (ih (n + (-1 - (p.2 : ℤ)) - j) _ _ (prod (𝕜 := R) (j : ℤ) (g p.1) x)
        (h p.1 j w e x hx (by omega)) (by omega))
      push_cast; omega

private theorem span_acts {k : ℕ} (h : GenActs (R := R) g wt k) {u w : ℤ} {d e : ℕ} (hk : d + e ≤ k) {z x : V}
    (hz : z ∈ wtSpan R g wt u d) (hx : x ∈ wtSpan R g wt w e) (n : ℤ) :
    prod (𝕜 := R) n z x ∈ wtSpan R g wt (u + w - n - 1) (d + e) := by
  have h1 : wtSpan R g wt u d ≤ (wtSpan R g wt (u + w - n - 1) (d + e)).comap ((prod (𝕜 := R) n).flip x) :=
    wtSpan_le fun l hl hl' => wtSpan_mono (by omega) (by omega) (word_acts h l n w e x hx (by omega))
  exact h1 hz

private theorem gen_acts (hb : WtBound R g wt Δ) (k : ℕ) (hk : k ≤ Δ) : GenActs (R := R) g wt k := by
  induction k with
  | zero => intro i n w e x _ hk; have := hb.pos i; omega
  | succ k ih =>
    have ih := ih (by omega)
    have key : ∀ (i : ι) (l : List (ι × ℕ)) (n : ℤ), wt i + listDeg wt l ≤ k + 1 →
        prod (𝕜 := R) n (g i) (modeWord R g l) ∈
          wtSpan R g wt (wt i + wordWt wt l - n - 1) (wt i + listDeg wt l) := by
      intro i l
      induction l with
      | nil =>
        intro n _
        by_cases hn : n < 0
        · exact creation_mem_wtSpan i hn (vac_mem_wtSpan (by simp))
        · rw [modeWord_nil, prod_vac_nonneg n _ (by omega)]; exact zero_mem _
      | cons p l ihl =>
        intro n hkl
        by_cases hn : n < 0
        · exact creation_mem_wtSpan i hn (word_mem_wtSpan le_rfl le_rfl)
        · rw [listDeg_cons] at hkl
          rw [listDeg_cons, wordWt_cons, modeWord_cons, comm_formula]
          refine add_mem ?_ (finiteSum_mem _ fun t => Submodule.smul_mem _ _ ?_)
          · refine wtSpan_mono ?_ (by omega) (creation_mem_wtSpan (R := R) (g := g) (wt := wt) p.1
              (n := -1 - (p.2 : ℤ)) (by omega) (ihl n (by omega)))
            push_cast; omega
          · have h1 := hb.pos i
            refine wtSpan_mono ?_ (by omega) (span_acts ih (by omega) (hb.pole i p.1 t (by omega))
              (word_mem_wtSpan (R := R) (g := g) (l := l) le_rfl le_rfl) _)
            push_cast; omega
    intro i n w e x hx hie
    have h1 : wtSpan R g wt w e ≤ (wtSpan R g wt (wt i + w - n - 1) (wt i + e)).comap (prod (𝕜 := R) n (g i)) :=
      wtSpan_le fun l hl hl' => wtSpan_mono (by omega) (by omega) (key i l n (by omega))
    exact h1 hx

/-- **Products of words are combinations of words**, up to the bound `Δ` for the sum of the weights of the generators.
The weights add up as usual. -/
theorem prod_mem (hb : WtBound R g wt Δ) {u w : ℤ} {d e : ℕ} (hde : d + e ≤ Δ) {x y : V}
    (hx : x ∈ wtSpan R g wt u d) (hy : y ∈ wtSpan R g wt w e) (n : ℤ) :
    prod (𝕜 := R) n x y ∈ wtSpan R g wt (u + w - n - 1) (d + e) :=
  span_acts (hb.gen_acts (d + e) hde) le_rfl hx hy n

/-- If the condition holds for all pairs of generators, the words span a subspace that is closed under all products, see
`VertexAlgebraTools.PoleBound`. -/
theorem poleBound (hb : ∀ Δ, WtBound R g wt Δ) : PoleBound R g wt where
  pos := (hb 0).pos
  pole i j n := wtSpan_le_wordSpan ((hb _).pole i j n le_rfl)

/-! ### Sorting -/

/-- The exchange of two adjacent letters. -/
theorem exchange (hb : WtBound R g wt Δ) (p q : ι × ℕ) (l : List (ι × ℕ)) (h : listDeg wt (p :: q :: l) ≤ Δ) :
    modeWord R g (p :: q :: l) - modeWord R g (q :: p :: l) ∈
      wtSpan R g wt (wordWt wt (p :: q :: l)) (listDeg wt (p :: q :: l) - 1) := by
  simp only [listDeg_cons] at h
  rw [modeWord_cons, modeWord_cons, modeWord_cons, modeWord_cons, comm_formula, add_sub_cancel_left]
  refine finiteSum_mem _ fun t => Submodule.smul_mem _ _ ?_
  have h1 := hb.pos p.1
  refine wtSpan_mono ?_ ?_ (hb.prod_mem (by omega) (hb.pole p.1 q.1 t (by omega))
    (word_mem_wtSpan (R := R) (g := g) (l := l) le_rfl le_rfl) _)
  · simp only [wordWt_cons]; push_cast; omega
  · simp only [listDeg_cons]; omega

/-- Two words with the same letters in a different order differ by a combination of words of at most the same weight
with a smaller sum of the weights of the generators. -/
theorem perm (hb : WtBound R g wt Δ) {l l' : List (ι × ℕ)} (h : l.Perm l') (hl : listDeg wt l ≤ Δ) :
    modeWord R g l - modeWord R g l' ∈ wtSpan R g wt (wordWt wt l) (listDeg wt l - 1) := by
  induction h with
  | nil => rw [sub_self]; exact zero_mem _
  | @cons p l l' h ih =>
    rw [modeWord_cons, modeWord_cons, ← map_sub]
    cases l with
    | nil => rw [List.nil_perm.mp h, sub_self, map_zero]; exact zero_mem _
    | cons q t =>
      have h1 := hb.pos q.1
      rw [listDeg_cons] at hl
      refine wtSpan_mono ?_ ?_ (creation_mem_wtSpan p.1 (n := -1 - (p.2 : ℤ)) (by omega) (ih (by omega)))
      · simp only [wordWt_cons]; push_cast; omega
      · simp only [listDeg_cons]; omega
  | swap p q l => exact hb.exchange q p l hl
  | @trans l₁ l₂ l₃ h₁ _ ih₁ ih₂ =>
    rw [← sub_add_sub_cancel _ (modeWord R g l₂)]
    rw [← listDeg_perm wt h₁, ← wordWt_perm wt h₁] at ih₂
    exact add_mem (ih₁ hl) (ih₂ hl)

variable (R) in
/-- The span of the words with a chosen order of the letters: `can l` is a rearrangement of `l`. -/
def _root_.VertexAlgebraTools.sortedSpan (g : ι → V) (wt : ι → ℕ) (can : List (ι × ℕ) → List (ι × ℕ)) (w : ℤ) (d : ℕ) :
    Submodule R V :=
  Submodule.span R {x | ∃ l, (wordWt wt l : ℤ) ≤ w ∧ listDeg wt l ≤ d ∧ x = modeWord R g (can l)}

/-- **Sorting.** The words with a chosen order of the letters have the same span as all words, up to the bound `Δ`. -/
theorem le_sorted (hb : WtBound R g wt Δ) {can : List (ι × ℕ) → List (ι × ℕ)} (hcan : ∀ l, (can l).Perm l) {w : ℤ}
    {d : ℕ} (hd : d ≤ Δ) : wtSpan R g wt w d ≤ sortedSpan R g wt can w d := by
  induction d with
  | zero =>
    refine wtSpan_le fun l hl hl' => ?_
    have hnil : l = [] := by
      cases l with
      | nil => rfl
      | cons p t => rw [listDeg_cons] at hl'; have := hb.pos p.1; omega
    subst hnil
    exact Submodule.subset_span ⟨[], hl, hl', by rw [List.perm_nil.mp (hcan [])]⟩
  | succ d ih =>
    refine wtSpan_le fun l hl hl' => ?_
    have h1 := hb.perm (hcan l).symm (by omega)
    have h2 := ih (by omega) (wtSpan_mono hl (by omega) h1)
    rw [← sub_add_cancel (modeWord R g l) (modeWord R g (can l))]
    refine add_mem (Submodule.span_mono ?_ h2) (Submodule.subset_span ⟨l, hl, hl', rfl⟩)
    rintro y ⟨l', h, h', rfl⟩
    exact ⟨l', h, by omega, rfl⟩

/-- The words with a chosen order of the letters are words. -/
theorem _root_.VertexAlgebraTools.sortedSpan_le {g : ι → V} {wt : ι → ℕ} {can : List (ι × ℕ) → List (ι × ℕ)}
    (hcan : ∀ l, (can l).Perm l) {w : ℤ} {d : ℕ} : sortedSpan R g wt can w d ≤ wtSpan R g wt w d := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨l, hl, hl', rfl⟩
  exact word_mem_wtSpan (by rwa [wordWt_perm wt (hcan l)]) (by rwa [listDeg_perm wt (hcan l)])

end WtBound

/-! ### Rescaled and vanishing generators -/

/-- Rescaling the generators rescales a word by the product of the factors. -/
theorem modeWord_smul (x : ι → R) (g : ι → V) (l : List (ι × ℕ)) :
    modeWord R (fun i => x i • g i) l = (l.map fun p => x p.1).prod • modeWord R g l := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [modeWord_cons, modeWord_cons, ih, map_smul, map_smul, LinearMap.smul_apply, List.map_cons, List.prod_cons,
      smul_smul, mul_comm]

/-- A word that contains a generator equal to zero is zero. -/
theorem modeWord_eq_zero {g : ι → V} {l : List (ι × ℕ)} {p : ι × ℕ} (hp : p ∈ l) (h : g p.1 = 0) :
    modeWord R g l = 0 := by
  induction l with
  | nil => exact absurd hp List.not_mem_nil
  | cons q l ih =>
    rw [modeWord_cons]
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [h, map_zero, LinearMap.zero_apply]
    · rw [ih hp, map_zero]

/-! ### Homomorphisms -/

/-- The image of a space of words under a homomorphism. -/
theorem map_mem_wtSpan {R S V W ι : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] {σ : R →+* S}
    [AddCommGroup V] [Module R V] [VertexAlgebra R V] [AddCommGroup W] [Module S W] [VertexAlgebra S W] {φ : V →ₛₗ[σ] W}
    (hφ : IsVertexHom φ) {g : ι → V} {wt : ι → ℕ} {w : ℤ} {d : ℕ} {x : V} (hx : x ∈ wtSpan R g wt w d) :
    φ x ∈ wtSpan S (fun i => φ (g i)) wt w d := by
  have h : wtSpan R g wt w d ≤ (wtSpan S (fun i => φ (g i)) wt w d).comap φ := wtSpan_le fun l hl hl' => by
    rw [Submodule.mem_comap, hφ.map_modeWord]
    exact word_mem_wtSpan hl hl'
  exact h hx

/-- Membership in a space of words can be checked after an injective homomorphism. -/
theorem mem_wtSpan_of_map {R V W ι : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V]
    [AddCommGroup W] [Module R W] [VertexAlgebra R W] {φ : V →ₗ[R] W} (hφ : IsVertexHom φ) (hinj : Function.Injective φ)
    {g : ι → V} {wt : ι → ℕ} {w : ℤ} {d : ℕ} {x : V} (hx : φ x ∈ wtSpan R (fun i => φ (g i)) wt w d) :
    x ∈ wtSpan R g wt w d := by
  have h : wtSpan R (fun i => φ (g i)) wt w d ≤ (wtSpan R g wt w d).map φ := wtSpan_le fun l hl hl' =>
    ⟨modeWord R g l, word_mem_wtSpan hl hl', hφ.map_modeWord g l⟩
  obtain ⟨y, hy, hyx⟩ := h hx
  rwa [← hinj hyx]

end VertexAlgebraTools
