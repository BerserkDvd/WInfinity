module

public import VertexAlgebraTools.Basic.Words

/-!
# Creation words of bounded weight

Let `g : ι → V` be a family of vectors in a vertex superalgebra, and give `g i` a positive weight `wt i`. The letter
`(i, r)` of a creation word stands for the `r`-th derivative of `g i`, divided by `r!`, so its weight is `wt i + r`.
This file refines `VertexAlgebraTools.Basic.Words` in three ways.

* The weight of a word is recorded besides the sum of the weights `wt i` of its generators (`wtSpan`). Products respect
  the weight: `x₍ₙ₎y` has at most the weight `u + w - n - 1`, if `x` and `y` have at most the weights `u` and `w`.
* The assumption on the singular products `g i ₍ₙ₎ g j` is needed only for the pairs with `wt i + wt j ≤ Δ`
  (`WtBound`). Then the conclusions hold for words up to this bound. In an algebra without odd vectors, products of
  words are combinations of words (`WtBound.prod_mem`), and the letters of a word can be put into any order, up to words
  with a smaller sum of the weights of the generators (`WtBound.perm`). So the words with a chosen order of the letters
  span the same space (`WtBound.le_sorted`).
* The generators can be even or odd (`IsHomogeneous`). Then products of words are combinations of words as well
  (`WtBound.prod_mem_of_homogeneous`), and the letters can be put into any order up to a sign
  (`WtBound.perm_of_homogeneous`). A word with a repeated odd letter is a combination of words with a smaller sum of the
  weights of the generators. So the words with a chosen order of the letters and without repeated odd letters
  (`OddNodup`) span the same space (`WtBound.le_oddNodup`, `WtBound.span_oddNodup`).

This is what one needs for an induction on the total weight of two generators.

*Proof.* Induction on the sum of the weights of the generators. The formula for the modes of a product reduces the modes
of a word to those of its letters. A mode `(g i)₍ₙ₎` with `n ≥ 0` can be moved through a word to the vacuum, which it
annihilates. The commutators with the letters are modes of singular products `(g i)₍ₜ₎(g j)`, and these are combinations
of words with a smaller sum of the weights. For odd vectors the two formulas contain signs, but for a statement on spans
only the existence of a sign matters (`IsHomogeneous.exists_iterate_sign`, `IsHomogeneous.exists_comm_sign`). If an odd
letter occurs twice, the exchange of the two copies shows that the word is equal to minus itself, up to words with a
smaller sum of the weights.

*Sources.* Without the bound for the conformal weight, and under the assumption for all pairs of generators, the
statements are contained in Lemmas 6.5 and 6.6 of A. De Sole and V. Kac, *Freely generated vertex algebras and
non-linear Lie conformal algebras*, arXiv:math-ph/0312042, for vertex superalgebras over `ℂ`.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra

variable {R V ι : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V]

/-! ### Even and odd vectors -/

variable (R) in
/-- The vector `v` is even or odd. -/
abbrev IsHomogeneous (v : V) : Prop := ∃ q : Parity, proj (𝕜 := R) q v = v

/-- The vacuum is even. -/
theorem isHomogeneous_vac : IsHomogeneous R (vac (𝕜 := R) : V) := ⟨.even, proj_vac⟩

/-- In an algebra without odd vectors all vectors are even. -/
theorem isHomogeneous_of_vertexAlgebra {V : Type*} [AddCommGroup V] [Module R V] [VertexAlgebra R V] (v : V) :
    IsHomogeneous R v := ⟨.even, VertexAlgebra.proj_even_eq v⟩

namespace IsHomogeneous

variable {x y : V}

/-- The products of two vectors that are even or odd are even or odd. -/
protected theorem prod (hx : IsHomogeneous R x) (hy : IsHomogeneous R y) (n : ℤ) :
    IsHomogeneous R (prod (𝕜 := R) n x y) := by
  obtain ⟨p, hp⟩ := hx
  obtain ⟨q, hq⟩ := hy
  exact ⟨p + q, isHomog_prod n hp hq⟩

/-- The multiples of an even or odd vector are even or odd. -/
protected theorem smul (hx : IsHomogeneous R x) (c : R) : IsHomogeneous R (c • x) :=
  hx.imp fun q hq => by rw [map_smul, hq]

/-- **The commutator formula** `x₍ₘ₎(y₍ₙ₎z) = κ y₍ₙ₎(x₍ₘ₎z) + ∑ⱼ C(m,j) (x₍ⱼ₎y)₍ₘ₊ₙ₋ⱼ₎z` for vectors `x` and `y` that
are even or odd. The sign `κ` depends only on `x` and `y`. -/
theorem exists_comm_sign (hx : IsHomogeneous R x) (hy : IsHomogeneous R y) : ∃ κ : R, κ * κ = 1 ∧
    ∀ (z : V) (m n : ℤ), prod (𝕜 := R) m x (prod (𝕜 := R) n y z) = κ • prod (𝕜 := R) n y (prod (𝕜 := R) m x z) +
      finiteSum (fun j => genChoose (m : R) j • prod (𝕜 := R) (m + n - j) (prod (𝕜 := R) j x y) z) := by
  obtain ⟨p, hp⟩ := hx
  obtain ⟨q, hq⟩ := hy
  exact ⟨_, Parity.koszulSign_mul_self R p q, fun z m n => by
    rw [← borcherds_comm (𝕜 := R) z m n hp hq, add_sub_cancel]⟩

/-- **The modes of a product** `(x₍ₖ₎y)₍ₙ₎z = ∑ⱼ (-1)ʲ C(k,j) (x₍ₖ₋ⱼ₎(y₍ₙ₊ⱼ₎z) - (-1)ᵏ κ y₍ₙ₊ₖ₋ⱼ₎(x₍ⱼ₎z))` of vectors
`x` and `y` that are even or odd. The sign `κ` depends only on `x` and `y`. -/
theorem exists_iterate_sign (hx : IsHomogeneous R x) (hy : IsHomogeneous R y) : ∃ κ : R, κ * κ = 1 ∧
    ∀ (z : V) (k n : ℤ), prod (𝕜 := R) n (prod (𝕜 := R) k x y) z =
      finiteSum (fun j => ((-1 : R) ^ j * genChoose (k : R) j) • (prod (𝕜 := R) (k - j) x (prod (𝕜 := R) (n + j) y z) -
        (intSign R k * κ) • prod (𝕜 := R) (n + k - j) y (prod (𝕜 := R) j x z))) := by
  obtain ⟨p, hp⟩ := hx
  obtain ⟨q, hq⟩ := hy
  exact ⟨_, Parity.koszulSign_mul_self R p q, fun z k n => borcherds_iterate (𝕜 := R) z k n hp hq⟩

/-- **The zero mode** of an even or odd vector is a derivation of all products up to a sign:
`x₍₀₎(y₍ₙ₎z) = (x₍₀₎y)₍ₙ₎z + κ y₍ₙ₎(x₍₀₎z)`, if `y` is even or odd as well. The sign `κ` depends only on `x` and `y`. -/
theorem exists_leibniz_sign (hx : IsHomogeneous R x) (hy : IsHomogeneous R y) : ∃ κ : R, κ * κ = 1 ∧
    ∀ (z : V) (n : ℤ), prod (𝕜 := R) 0 x (prod (𝕜 := R) n y z) =
      prod (𝕜 := R) n (prod (𝕜 := R) 0 x y) z + κ • prod (𝕜 := R) n y (prod (𝕜 := R) 0 x z) := by
  obtain ⟨p, hp⟩ := hx
  obtain ⟨q, hq⟩ := hy
  exact ⟨_, Parity.koszulSign_mul_self R p q, fun z n => prod_zero_deriv (𝕜 := R) z n hp hq⟩

/-- **Skew-symmetry** `x₍ₖ₎y = κ ∑ⱼ (-1)^(k+1+j)/j! Tʲ(y₍ₖ₊ⱼ₎x)` for vectors `x` and `y` that are even or odd. The sign
`κ` depends only on `x` and `y`. -/
theorem exists_skew_sign (hx : IsHomogeneous R x) (hy : IsHomogeneous R y) : ∃ κ : R, κ * κ = 1 ∧
    ∀ k : ℤ, prod (𝕜 := R) k x y = κ • finiteSum (fun j => (intSign R (k + 1 + j) * invFact R j) •
      ((T (𝕜 := R))^[j]) (prod (𝕜 := R) (k + j) y x)) := by
  obtain ⟨p, hp⟩ := hx
  obtain ⟨q, hq⟩ := hy
  exact ⟨_, Parity.koszulSign_mul_self R p q, fun k => skew_symmetry (𝕜 := R) k hp hq⟩

end IsHomogeneous

/-- A subspace that is spanned by even and odd vectors contains the even and the odd part of each of its vectors. -/
theorem proj_mem_span {s : Set V} (hs : ∀ x ∈ s, IsHomogeneous R x) (q : Parity) {x : V}
    (hx : x ∈ Submodule.span R s) : proj (𝕜 := R) q x ∈ Submodule.span R s := by
  refine (Submodule.span_le (p := (Submodule.span R s).comap (proj (𝕜 := R) q))).mpr (fun y hy => ?_) hx
  obtain ⟨r, hr⟩ := hs y hy
  rw [SetLike.mem_coe, Submodule.mem_comap, ← hr, proj_comp]
  split_ifs with h
  · rw [h, hr]; exact Submodule.subset_span hy
  · exact zero_mem _

/-- The parity of a word in generators of the parities `par i`: the sum of the parities of its letters. -/
def wordParity (par : ι → Parity) : List (ι × ℕ) → Parity
  | [] => .even
  | x :: l => par x.1 + wordParity par l

/-- The parity of a word does not depend on the order of the letters. -/
theorem wordParity_perm (par : ι → Parity) {l l' : List (ι × ℕ)} (h : l.Perm l') :
    wordParity par l = wordParity par l' := by
  induction h with
  | nil => rfl
  | cons x _ ih => exact congrArg (par x.1 + ·) ih
  | swap x y l => simp only [wordParity, ← Parity.add_assoc, Parity.add_comm (par x.1)]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

/-- **A word has the parity** `wordParity par l`, if the generators `g i` have the parities `par i`. -/
theorem proj_modeWord {g : ι → V} {par : ι → Parity} (hg : ∀ i, proj (𝕜 := R) (par i) (g i) = g i)
    (l : List (ι × ℕ)) : proj (𝕜 := R) (wordParity par l) (modeWord R g l) = modeWord R g l := by
  induction l with
  | nil => exact proj_vac
  | cons x l ih => exact isHomog_prod _ (hg x.1) ih

/-- The words in even and odd vectors are even or odd. -/
theorem isHomogeneous_modeWord {g : ι → V} (hg : ∀ i, IsHomogeneous R (g i)) (l : List (ι × ℕ)) :
    IsHomogeneous R (modeWord R g l) := by
  choose par hpar using hg
  exact ⟨_, proj_modeWord hpar l⟩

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

/-- The even and the odd part of a combination of words in even and odd vectors are such combinations. -/
theorem proj_mem_wtSpan (hg : ∀ i, IsHomogeneous R (g i)) (q : Parity) {x : V} (hx : x ∈ wtSpan R g wt w d) :
    proj (𝕜 := R) q x ∈ wtSpan R g wt w d :=
  proj_mem_span (by rintro _ ⟨l, -, -, rfl⟩; exact isHomogeneous_modeWord hg l) q hx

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

variable (R) in
/-- The span of the words with a chosen order of the letters: `can l` is a rearrangement of `l`. -/
def sortedSpan (g : ι → V) (wt : ι → ℕ) (can : List (ι × ℕ) → List (ι × ℕ)) (w : ℤ) (d : ℕ) : Submodule R V :=
  Submodule.span R {x | ∃ l, (wordWt wt l : ℤ) ≤ w ∧ listDeg wt l ≤ d ∧ x = modeWord R g (can l)}

/-- The words with a chosen order of the letters are words. -/
theorem sortedSpan_le {can : List (ι × ℕ) → List (ι × ℕ)} (hcan : ∀ l, (can l).Perm l) :
    sortedSpan R g wt can w d ≤ wtSpan R g wt w d := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨l, hl, hl', rfl⟩
  exact word_mem_wtSpan (by rwa [wordWt_perm wt (hcan l)]) (by rwa [listDeg_perm wt (hcan l)])

end Span

/-! ### Words without repeated odd letters -/

section OddNodup

variable {par : ι → Parity} {m m' : Multiset (ι × ℕ)}

/-- **No odd letter is repeated**: the odd letters of the multiset `m` are pairwise different. Here `par i` is the
parity of the letters `(i, r)`. -/
def OddNodup (par : ι → Parity) (m : Multiset (ι × ℕ)) : Prop := (m.filter fun x => par x.1 = .odd).Nodup

/-- No odd letter is repeated in a list if and only if two equal letters at different places are always even. -/
theorem oddNodup_coe {l : List (ι × ℕ)} :
    OddNodup par (l : Multiset (ι × ℕ)) ↔ l.Pairwise fun x y => x = y → par x.1 = .even := by
  rw [OddNodup, Multiset.filter_coe, Multiset.coe_nodup, List.nodup_iff_pairwise_ne, List.pairwise_filter]
  refine List.Pairwise.iff fun x y => ⟨fun h hxy => ?_, fun h hx _ hxy => ?_⟩
  · subst hxy
    cases hx : par x.1
    · rfl
    · exact absurd rfl (h (decide_eq_true hx) (decide_eq_true hx))
  · rw [h hxy] at hx
    exact absurd hx (by decide)

/-- If all letters are different, no odd letter is repeated. -/
theorem oddNodup_of_nodup (h : m.Nodup) : OddNodup par m := h.filter _

/-- If all letters are even, no odd letter is repeated. -/
theorem oddNodup_of_even (h : ∀ x ∈ m, par x.1 = .even) : OddNodup par m := by
  rw [OddNodup, Multiset.filter_eq_nil.mpr fun x hx => by rw [h x hx]; decide]
  exact Multiset.nodup_zero

/-- The empty multiset has no repeated odd letters. -/
@[simp] theorem oddNodup_zero : OddNodup par 0 := oddNodup_of_nodup Multiset.nodup_zero

/-- A multiset with one letter has no repeated odd letters. -/
@[simp] theorem oddNodup_singleton (x : ι × ℕ) : OddNodup par {x} := oddNodup_of_nodup (Multiset.nodup_singleton x)

/-- If no odd letter is repeated in `m`, the same holds for every multiset that is contained in `m`. -/
theorem OddNodup.of_le (h : OddNodup par m) (hle : m' ≤ m) : OddNodup par m' :=
  Multiset.nodup_of_le (Multiset.filter_le_filter _ hle) h

/-- Let `f` be an injective map of letters that preserves the parity. No odd letter is repeated in the image of `m` if
and only if none is repeated in `m`. -/
theorem oddNodup_map_iff {κ : Type*} {par' : κ → Parity} {f : ι × ℕ → κ × ℕ} (hf : Function.Injective f)
    (hpar : ∀ x, par' (f x).1 = par x.1) : OddNodup par' (m.map f) ↔ OddNodup par m := by
  rw [OddNodup, Multiset.filter_map, Multiset.nodup_map_iff_of_injective hf]
  simp only [Function.comp_def, hpar, OddNodup]

variable (R) in
/-- The span of the words without repeated odd letters and with a chosen order of the letters: `can l` is a
rearrangement of `l`. -/
def oddNodupSpan (par : ι → Parity) (g : ι → V) (wt : ι → ℕ) (can : List (ι × ℕ) → List (ι × ℕ)) (w : ℤ) (d : ℕ) :
    Submodule R V :=
  Submodule.span R {x | ∃ l : List (ι × ℕ), OddNodup par (l : Multiset (ι × ℕ)) ∧ (wordWt wt l : ℤ) ≤ w ∧
    listDeg wt l ≤ d ∧ x = modeWord R g (can l)}

/-- Without the condition on the odd letters one obtains the span of all words with the chosen order. -/
theorem oddNodupSpan_le_sortedSpan {g : ι → V} {wt : ι → ℕ} {can : List (ι × ℕ) → List (ι × ℕ)} {w : ℤ} {d : ℕ} :
    oddNodupSpan R par g wt can w d ≤ sortedSpan R g wt can w d :=
  Submodule.span_mono fun _ ⟨l, _, h⟩ => ⟨l, h⟩

/-- The words without repeated odd letters are words. -/
theorem oddNodupSpan_le {g : ι → V} {wt : ι → ℕ} {can : List (ι × ℕ) → List (ι × ℕ)} (hcan : ∀ l, (can l).Perm l)
    {w : ℤ} {d : ℕ} : oddNodupSpan R par g wt can w d ≤ wtSpan R g wt w d :=
  oddNodupSpan_le_sortedSpan.trans (sortedSpan_le hcan)

/-- If the order is given by a list `ord m` for every multiset `m` of letters, the words in the span are labelled by the
multisets without repeated odd letters. -/
theorem oddNodupSpan_eq_span_image {g : ι → V} {wt : ι → ℕ} {ord : Multiset (ι × ℕ) → List (ι × ℕ)}
    (hord : ∀ m, (ord m : Multiset (ι × ℕ)) = m) (w : ℤ) (d : ℕ) :
    oddNodupSpan R par g wt (fun l => ord l) w d = Submodule.span R ((fun m => modeWord R g (ord m)) ''
      {m | OddNodup par m ∧ (wordWt wt (ord m) : ℤ) ≤ w ∧ listDeg wt (ord m) ≤ d}) := by
  have hperm (l : List (ι × ℕ)) : (ord l).Perm l := Multiset.coe_eq_coe.mp (hord l)
  refine congrArg _ (Set.ext fun x => ⟨?_, ?_⟩)
  · rintro ⟨l, h0, h1, h2, rfl⟩
    exact ⟨l, ⟨h0, by rwa [wordWt_perm wt (hperm l)], by rwa [listDeg_perm wt (hperm l)]⟩, rfl⟩
  · rintro ⟨m, ⟨h0, h1, h2⟩, rfl⟩
    exact ⟨ord m, by rwa [hord], h1, h2, congrArg (fun m => modeWord R g (ord m)) (hord m).symm⟩

end OddNodup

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

section Super

variable {g : ι → V} {wt : ι → ℕ} {Δ : ℕ}

/-- The condition for a bound implies the condition for smaller bounds. -/
theorem mono {Δ' : ℕ} (hb : WtBound R g wt Δ) (h : Δ' ≤ Δ) : WtBound R g wt Δ' :=
  ⟨hb.pos, fun i j n hij => hb.pole i j n (hij.trans h)⟩

/-- If the condition holds for all pairs of generators, the weights satisfy the condition
`VertexAlgebraTools.PoleBound`. In an algebra without odd vectors the words then span a subspace that is closed under
all products. -/
theorem poleBound (hb : ∀ Δ, WtBound R g wt Δ) : PoleBound R g wt where
  pos := (hb 0).pos
  pole i j n := wtSpan_le_wordSpan ((hb _).pole i j n le_rfl)

/-- The generators act on words as expected, up to the total weight `k` of the generators. -/
private def GenActs (g : ι → V) (wt : ι → ℕ) (k : ℕ) : Prop :=
  ∀ (i : ι) (n w : ℤ) (e : ℕ) (x : V), x ∈ wtSpan R g wt w e → wt i + e ≤ k →
    prod (𝕜 := R) n (g i) x ∈ wtSpan R g wt (wt i + w - n - 1) (wt i + e)

private theorem word_acts (hg : ∀ i, IsHomogeneous R (g i)) {k : ℕ} (h : GenActs (R := R) g wt k)
    (l : List (ι × ℕ)) : ∀ (n w : ℤ) (e : ℕ) (x : V), x ∈ wtSpan R g wt w e → listDeg wt l + e ≤ k →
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
    obtain ⟨κ, -, hκ⟩ := (hg p.1).exists_iterate_sign (isHomogeneous_modeWord hg l)
    rw [modeWord_cons, hκ, wordWt_cons]
    refine finiteSum_mem _ fun j => Submodule.smul_mem _ _ (sub_mem ?_ (Submodule.smul_mem _ _ ?_))
    · refine wtSpan_mono ?_ (by omega) (creation_mem_wtSpan (R := R) (g := g) (wt := wt) p.1
        (n := -1 - (p.2 : ℤ) - j) (by omega) (ih (n + j) w e x hx (by omega)))
      push_cast; omega
    · refine wtSpan_mono ?_ (by omega) (ih (n + (-1 - (p.2 : ℤ)) - j) _ _ (prod (𝕜 := R) (j : ℤ) (g p.1) x)
        (h p.1 j w e x hx (by omega)) (by omega))
      push_cast; omega

private theorem span_acts (hg : ∀ i, IsHomogeneous R (g i)) {k : ℕ} (h : GenActs (R := R) g wt k) {u w : ℤ}
    {d e : ℕ} (hk : d + e ≤ k) {z x : V} (hz : z ∈ wtSpan R g wt u d) (hx : x ∈ wtSpan R g wt w e) (n : ℤ) :
    prod (𝕜 := R) n z x ∈ wtSpan R g wt (u + w - n - 1) (d + e) := by
  have h1 : wtSpan R g wt u d ≤ (wtSpan R g wt (u + w - n - 1) (d + e)).comap ((prod (𝕜 := R) n).flip x) :=
    wtSpan_le fun l hl hl' => wtSpan_mono (by omega) (by omega) (word_acts hg h l n w e x hx (by omega))
  exact h1 hz

private theorem gen_acts (hb : WtBound R g wt Δ) (hg : ∀ i, IsHomogeneous R (g i)) (k : ℕ) (hk : k ≤ Δ) :
    GenActs (R := R) g wt k := by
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
          obtain ⟨κ, -, hκ⟩ := (hg i).exists_comm_sign (hg p.1)
          rw [listDeg_cons, wordWt_cons, modeWord_cons, hκ]
          refine add_mem (Submodule.smul_mem _ _ ?_) (finiteSum_mem _ fun t => Submodule.smul_mem _ _ ?_)
          · refine wtSpan_mono ?_ (by omega) (creation_mem_wtSpan (R := R) (g := g) (wt := wt) p.1
              (n := -1 - (p.2 : ℤ)) (by omega) (ihl n (by omega)))
            push_cast; omega
          · have h1 := hb.pos i
            refine wtSpan_mono ?_ (by omega) (span_acts hg ih (by omega) (hb.pole i p.1 t (by omega))
              (word_mem_wtSpan (R := R) (g := g) (l := l) le_rfl le_rfl) _)
            push_cast; omega
    intro i n w e x hx hie
    have h1 : wtSpan R g wt w e ≤ (wtSpan R g wt (wt i + w - n - 1) (wt i + e)).comap (prod (𝕜 := R) n (g i)) :=
      wtSpan_le fun l hl hl' => wtSpan_mono (by omega) (by omega) (key i l n (by omega))
    exact h1 hx

/-- **Products of words are combinations of words**, up to the bound `Δ` for the sum of the weights of the generators,
if the generators are even or odd. The weights add up as usual. -/
theorem prod_mem_of_homogeneous (hb : WtBound R g wt Δ) (hg : ∀ i, IsHomogeneous R (g i)) {u w : ℤ} {d e : ℕ}
    (hde : d + e ≤ Δ) {x y : V} (hx : x ∈ wtSpan R g wt u d) (hy : y ∈ wtSpan R g wt w e) (n : ℤ) :
    prod (𝕜 := R) n x y ∈ wtSpan R g wt (u + w - n - 1) (d + e) :=
  span_acts hg (hb.gen_acts hg (d + e) hde) le_rfl hx hy n

/-- If the condition holds for all pairs of generators, and the generators are even or odd, then the words span a
subspace that is closed under all products. -/
theorem allWords_prod_mem_of_homogeneous (hb : ∀ Δ, WtBound R g wt Δ) (hg : ∀ i, IsHomogeneous R (g i)) {x y : V}
    (hx : x ∈ allWords R g) (hy : y ∈ allWords R g) (n : ℤ) : prod (𝕜 := R) n x y ∈ allWords R g := by
  refine LinearMap.BilinMap.apply_apply_mem_of_mem_span _ _ _ (prod (𝕜 := R) n) ?_ x y hx hy
  rintro _ ⟨l, rfl⟩ _ ⟨l', rfl⟩
  exact wordSpan_le_allWords _ (wtSpan_le_wordSpan ((hb _).prod_mem_of_homogeneous hg le_rfl
    (word_mem_wtSpan le_rfl le_rfl) (word_mem_wtSpan le_rfl le_rfl) n))

/-! ### Sorting -/

/-- **The exchange of two adjacent letters** `p` and `q`, up to the sign `(-1)^{|p||q|}`. Here `par i` is the parity of
the generator `g i`. -/
theorem exchange_of_homogeneous (hb : WtBound R g wt Δ) {par : ι → Parity}
    (hg : ∀ i, proj (𝕜 := R) (par i) (g i) = g i) (p q : ι × ℕ) (l : List (ι × ℕ))
    (h : listDeg wt (p :: q :: l) ≤ Δ) :
    modeWord R g (p :: q :: l) - Parity.koszulSign R (par p.1) (par q.1) • modeWord R g (q :: p :: l) ∈
      wtSpan R g wt (wordWt wt (p :: q :: l)) (listDeg wt (p :: q :: l) - 1) := by
  simp only [listDeg_cons] at h
  rw [modeWord_cons, modeWord_cons, modeWord_cons, modeWord_cons, borcherds_comm (𝕜 := R) _ _ _ (hg p.1) (hg q.1)]
  refine finiteSum_mem _ fun t => Submodule.smul_mem _ _ ?_
  have h1 := hb.pos p.1
  refine wtSpan_mono ?_ ?_ (hb.prod_mem_of_homogeneous (fun i => ⟨_, hg i⟩) (by omega)
    (hb.pole p.1 q.1 t (by omega)) (word_mem_wtSpan (R := R) (g := g) (l := l) le_rfl le_rfl) _)
  · simp only [wordWt_cons]; push_cast; omega
  · simp only [listDeg_cons]; omega

/-- Two words with the same letters in a different order differ, up to a sign `κ` with `κ² = 1`, by a combination of
words of at most the same weight with a smaller sum of the weights of the generators. The sign is `1` if all letters are
even. -/
theorem perm_of_homogeneous (hb : WtBound R g wt Δ) {par : ι → Parity} (hg : ∀ i, proj (𝕜 := R) (par i) (g i) = g i)
    {l l' : List (ι × ℕ)} (h : l.Perm l') (hl : listDeg wt l ≤ Δ) :
    ∃ κ : R, κ * κ = 1 ∧ ((∀ x ∈ l, par x.1 = .even) → κ = 1) ∧
      modeWord R g l - κ • modeWord R g l' ∈ wtSpan R g wt (wordWt wt l) (listDeg wt l - 1) := by
  induction h with
  | nil => exact ⟨1, one_mul 1, fun _ => rfl, by rw [one_smul, sub_self]; exact zero_mem _⟩
  | @cons p l l' h ih =>
    cases l with
    | nil =>
      exact ⟨1, one_mul 1, fun _ => rfl, by rw [List.nil_perm.mp h, one_smul, sub_self]; exact zero_mem _⟩
    | cons q t =>
      have h1 := hb.pos q.1
      rw [listDeg_cons] at hl
      obtain ⟨κ, h2, h3, hκ⟩ := ih (by omega)
      refine ⟨κ, h2, fun he => h3 fun x hx => he x (List.mem_cons_of_mem _ hx), ?_⟩
      rw [modeWord_cons, modeWord_cons (l := l'), ← map_smul, ← map_sub]
      refine wtSpan_mono ?_ ?_ (creation_mem_wtSpan p.1 (n := -1 - (p.2 : ℤ)) (by omega) hκ)
      · simp only [wordWt_cons]; push_cast; omega
      · simp only [listDeg_cons]; omega
  | swap p q l =>
    exact ⟨_, Parity.koszulSign_mul_self R _ _, fun he => by
      rw [he q List.mem_cons_self, Parity.koszulSign_even_left], hb.exchange_of_homogeneous hg q p l hl⟩
  | @trans l₁ l₂ l₃ h₁ _ ih₁ ih₂ =>
    rw [← listDeg_perm wt h₁, ← wordWt_perm wt h₁] at ih₂
    obtain ⟨κ, h2, h3, hκ⟩ := ih₁ hl
    obtain ⟨μ, h4, h5, hμ⟩ := ih₂ hl
    refine ⟨κ * μ, by rw [mul_mul_mul_comm, h2, h4, one_mul], fun he => by
      rw [h3 he, h5 fun x hx => he x (h₁.mem_iff.mpr hx), one_mul], ?_⟩
    have h6 := add_mem hκ (Submodule.smul_mem _ κ hμ)
    rwa [smul_sub, smul_smul, sub_add_sub_cancel] at h6

/-- **A word with a repeated odd letter** is a combination of words of at most the same weight with a smaller sum of the
weights of the generators: the exchange of the two copies of the letter changes the sign. -/
theorem modeWord_mem_of_not_oddNodup (hb : WtBound R g wt Δ) {par : ι → Parity}
    (hg : ∀ i, proj (𝕜 := R) (par i) (g i) = g i) {l : List (ι × ℕ)}
    (h : ¬OddNodup par (l : Multiset (ι × ℕ))) (hl : listDeg wt l ≤ Δ) :
    modeWord R g l ∈ wtSpan R g wt (wordWt wt l) (listDeg wt l - 1) := by
  rw [oddNodup_coe, List.pairwise_iff_forall_sublist] at h
  push Not at h
  obtain ⟨x, _, hs, rfl, hx⟩ := h
  have hodd : par x.1 = .odd := by
    cases hp : par x.1
    · exact absurd hp hx
    · rfl
  obtain ⟨t, ht⟩ : ∃ t, l.Perm (x :: x :: t) := hs.exists_perm_append
  have h1 := hb.exchange_of_homogeneous hg x x t (by rwa [← listDeg_perm wt ht])
  rw [hodd, Parity.koszulSign_odd_odd, neg_one_smul, sub_neg_eq_add, ← two_smul R, ← wordWt_perm wt ht,
    ← listDeg_perm wt ht] at h1
  obtain ⟨κ, -, -, h2⟩ := hb.perm_of_homogeneous hg ht hl
  have h3 := add_mem h2 (Submodule.smul_mem _ κ
    (mem_of_natCast_smul_mem (R := R) (n := 2) two_ne_zero (by rwa [Nat.cast_ofNat])))
  rwa [sub_add_cancel] at h3

/-- **Sorting.** The words without repeated odd letters and with a chosen order of the letters have the same span as all
words, up to the bound `Δ`. -/
theorem le_oddNodup (hb : WtBound R g wt Δ) {par : ι → Parity} (hg : ∀ i, proj (𝕜 := R) (par i) (g i) = g i)
    {can : List (ι × ℕ) → List (ι × ℕ)} (hcan : ∀ l, (can l).Perm l) {w : ℤ} {d : ℕ} (hd : d ≤ Δ) :
    wtSpan R g wt w d ≤ oddNodupSpan R par g wt can w d := by
  induction d with
  | zero =>
    refine wtSpan_le fun l hl hl' => ?_
    obtain rfl : l = [] := by
      cases l with
      | nil => rfl
      | cons p t => rw [listDeg_cons] at hl'; have := hb.pos p.1; omega
    exact Submodule.subset_span ⟨[], oddNodup_zero, hl, hl', by rw [List.perm_nil.mp (hcan [])]⟩
  | succ d ih =>
    refine wtSpan_le fun l hl hl' => ?_
    have hlow : wtSpan R g wt (wordWt wt l) (listDeg wt l - 1) ≤ oddNodupSpan R par g wt can w (d + 1) :=
      (wtSpan_mono hl (by omega)).trans ((ih (by omega)).trans (Submodule.span_mono (by
        rintro _ ⟨l', h, h', h'', rfl⟩
        exact ⟨l', h, h', by omega, rfl⟩)))
    by_cases h : OddNodup par (l : Multiset (ι × ℕ))
    · obtain ⟨κ, -, -, h1⟩ := hb.perm_of_homogeneous hg (hcan l).symm (by omega)
      rw [← sub_add_cancel (modeWord R g l) (κ • modeWord R g (can l))]
      exact add_mem (hlow h1) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, h, hl, hl', rfl⟩))
    · exact hlow (hb.modeWord_mem_of_not_oddNodup hg h (by omega))

/-- **Sorting.** If the condition holds for all pairs of generators, then the words without repeated odd letters and
with a chosen order of the letters span all words. The order is given by a list `ord m` for every multiset `m` of
letters. -/
theorem span_oddNodup (hb : ∀ Δ, WtBound R g wt Δ) {par : ι → Parity} (hg : ∀ i, proj (𝕜 := R) (par i) (g i) = g i)
    {ord : Multiset (ι × ℕ) → List (ι × ℕ)} (hord : ∀ m, (ord m : Multiset (ι × ℕ)) = m) :
    Submodule.span R (Set.range fun m : {m // OddNodup par m} => modeWord R g (ord m)) = allWords R g := by
  refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨m, rfl⟩
    exact ⟨ord m, rfl⟩
  · rintro _ ⟨l, rfl⟩
    refine Submodule.span_mono ?_ ((hb (listDeg wt l)).le_oddNodup hg (can := fun l => ord l)
      (fun l => Multiset.coe_eq_coe.mp (hord l)) le_rfl (word_mem_wtSpan (R := R) (l := l) le_rfl le_rfl))
    rintro _ ⟨l', h, -, -, rfl⟩
    exact ⟨⟨l', h⟩, rfl⟩

/-- **Sorting.** The words with a chosen order of the letters have the same span as all words, up to the bound `Δ`, if
the generators are even or odd. -/
theorem le_sorted_of_homogeneous (hb : WtBound R g wt Δ) (hg : ∀ i, IsHomogeneous R (g i))
    {can : List (ι × ℕ) → List (ι × ℕ)} (hcan : ∀ l, (can l).Perm l) {w : ℤ} {d : ℕ} (hd : d ≤ Δ) :
    wtSpan R g wt w d ≤ sortedSpan R g wt can w d := by
  choose par hpar using hg
  exact (hb.le_oddNodup hpar hcan hd).trans oddNodupSpan_le_sortedSpan

end Super

/-! ### Algebras without odd vectors -/

section Even

variable {V : Type*} [AddCommGroup V] [Module R V] [VertexAlgebra R V] {g : ι → V} {wt : ι → ℕ} {Δ : ℕ}

/-- **Products of words are combinations of words**, up to the bound `Δ` for the sum of the weights of the generators.
The weights add up as usual. -/
theorem prod_mem (hb : WtBound R g wt Δ) {u w : ℤ} {d e : ℕ} (hde : d + e ≤ Δ) {x y : V}
    (hx : x ∈ wtSpan R g wt u d) (hy : y ∈ wtSpan R g wt w e) (n : ℤ) :
    prod (𝕜 := R) n x y ∈ wtSpan R g wt (u + w - n - 1) (d + e) :=
  hb.prod_mem_of_homogeneous (fun _ => isHomogeneous_of_vertexAlgebra _) hde hx hy n

/-- The exchange of two adjacent letters. -/
theorem exchange (hb : WtBound R g wt Δ) (p q : ι × ℕ) (l : List (ι × ℕ)) (h : listDeg wt (p :: q :: l) ≤ Δ) :
    modeWord R g (p :: q :: l) - modeWord R g (q :: p :: l) ∈
      wtSpan R g wt (wordWt wt (p :: q :: l)) (listDeg wt (p :: q :: l) - 1) := by
  have h1 := hb.exchange_of_homogeneous (par := fun _ => .even) (fun _ => VertexAlgebra.proj_even_eq _) p q l h
  rwa [Parity.koszulSign_even_left, one_smul] at h1

/-- Two words with the same letters in a different order differ by a combination of words of at most the same weight
with a smaller sum of the weights of the generators. -/
theorem perm (hb : WtBound R g wt Δ) {l l' : List (ι × ℕ)} (h : l.Perm l') (hl : listDeg wt l ≤ Δ) :
    modeWord R g l - modeWord R g l' ∈ wtSpan R g wt (wordWt wt l) (listDeg wt l - 1) := by
  obtain ⟨κ, -, hκ, h1⟩ :=
    hb.perm_of_homogeneous (par := fun _ => .even) (fun _ => VertexAlgebra.proj_even_eq _) h hl
  rwa [hκ fun _ _ => rfl, one_smul] at h1

/-- **Sorting.** The words with a chosen order of the letters have the same span as all words, up to the bound `Δ`. -/
theorem le_sorted (hb : WtBound R g wt Δ) {can : List (ι × ℕ) → List (ι × ℕ)} (hcan : ∀ l, (can l).Perm l) {w : ℤ}
    {d : ℕ} (hd : d ≤ Δ) : wtSpan R g wt w d ≤ sortedSpan R g wt can w d :=
  hb.le_sorted_of_homogeneous (fun _ => isHomogeneous_of_vertexAlgebra _) hcan hd

end Even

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
    [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V] [AddCommGroup W] [Module S W] [VertexSuperAlgebra S W]
    {φ : V →ₛₗ[σ] W} (hφ : IsVertexHom φ) {g : ι → V} {wt : ι → ℕ} {w : ℤ} {d : ℕ} {x : V}
    (hx : x ∈ wtSpan R g wt w d) : φ x ∈ wtSpan S (fun i => φ (g i)) wt w d := by
  have h : wtSpan R g wt w d ≤ (wtSpan S (fun i => φ (g i)) wt w d).comap φ := wtSpan_le fun l hl hl' => by
    rw [Submodule.mem_comap, hφ.map_modeWord]
    exact word_mem_wtSpan hl hl'
  exact h hx

/-- Membership in a space of words can be checked after an injective homomorphism. -/
theorem mem_wtSpan_of_map {R V W ι : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V]
    [VertexSuperAlgebra R V] [AddCommGroup W] [Module R W] [VertexSuperAlgebra R W] {φ : V →ₗ[R] W}
    (hφ : IsVertexHom φ) (hinj : Function.Injective φ) {g : ι → V} {wt : ι → ℕ} {w : ℤ} {d : ℕ} {x : V}
    (hx : φ x ∈ wtSpan R (fun i => φ (g i)) wt w d) : x ∈ wtSpan R g wt w d := by
  have h : wtSpan R (fun i => φ (g i)) wt w d ≤ (wtSpan R g wt w d).map φ := wtSpan_le fun l hl hl' =>
    ⟨modeWord R g l, word_mem_wtSpan hl hl', hφ.map_modeWord g l⟩
  obtain ⟨y, hy, hyx⟩ := h hx
  rwa [← hinj hyx]

end VertexAlgebraTools
