module

public import VertexAlgebraTools.OperatorProducts.Basis

import VertexAlgebraTools.Basic.EvenAlgebras

/-!
# Ranks

Let `D` be a list of linear operator products. A *rank* gives every generator `a` a natural number `ρ(a)` such that the
generators in the simple pole of `a(z)b(w)` have ranks smaller than `ρ(a) + ρ(b)`, and such that this number is positive
if the operator product contains the vacuum (`IsRank`), for example the rank one for all generators (`isRank_one`). The
rank of a word is the sum of the ranks of its letters, and `rankLT D ρ k` is the span of the words in creation operators
of rank smaller than `k`.

* `exists_mem_rankLT`: every vector has a rank.
* `op_mem_rankLT`, `op_nonneg_mem_rankLT`: the operators `a₍ₘ₎` raise the rank at most by `ρ(a)`, and at most by
  `ρ(a) - 1` if `m ≥ 0`.
* `prod_mem_rankLT`, `prod_nonneg_mem_rankLT`: the rank of a product `x₍ₙ₎y` is at most the sum of the ranks, and it is
  smaller than the sum if `n ≥ 0`. The derivative does not raise the rank (`T_mem_rankLT`).

The first statements follow from the commutation relations of the operators `a₍ₘ₎`. For the last one, let `x` be a word
`a₍ₘ₎x'`. The iterate formula writes `(a₍ₘ₎x')₍ₙ₎y` as a combination of the vectors `a₍ₘ₋ⱼ₎(x'₍ₙ₊ⱼ₎y)` and
`x'₍ₘ₊ₙ₋ⱼ₎(a₍ⱼ₎y)` with `j ≥ 0`, and one can use induction on the length of the word.

*Source.* For generators of positive rank this is a special case of Theorem 4.6 of Li, arXiv:math/0209310.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra

namespace LinearOPE

variable {R G : Type*} [CommRing R]

/-- A **rank** of the generators: the generators in the simple pole of the operator product of `a` and `b` have ranks
smaller than `ρ(a) + ρ(b)`, and this number is positive if the operator product contains the vacuum. -/
structure IsRank (D : LinearOPE R G) (ρ : G → ℕ) : Prop where
  /-- The ranks of the generators in the simple poles. -/
  lin : ∀ a b, ∀ c ∈ (D.lin a b).support, ρ c < ρ a + ρ b
  /-- The ranks of the generators whose operator product contains the vacuum. -/
  const : ∀ a b, D.simple a b ≠ 0 ∨ D.double a b ≠ 0 → 0 < ρ a + ρ b

/-- The rank of a word. -/
def wordRank (ρ : G → ℕ) (l : List (G × ℤ)) : ℕ := (l.map fun x => ρ x.1).sum

/-- The empty word has the rank zero. -/
@[simp] theorem wordRank_nil (ρ : G → ℕ) : wordRank ρ [] = 0 := rfl

/-- The rank of a word with a first letter `x`. -/
@[simp] theorem wordRank_cons (ρ : G → ℕ) (x : G × ℤ) (l : List (G × ℤ)) :
    wordRank ρ (x :: l) = ρ x.1 + wordRank ρ l := List.sum_cons

/-- The span of the words in creation operators of rank smaller than `k`. -/
def rankLT (D : LinearOPE R G) (ρ : G → ℕ) (k : ℕ) : Submodule R D.Voa :=
  Submodule.span R {v | ∃ l : List (G × ℤ), (∀ x ∈ l, x.2 < 0) ∧ wordRank ρ l < k ∧ v = Voa.word D l}

variable {D : LinearOPE R G} {ρ : G → ℕ}

/-- A word in creation operators belongs to `rankLT D ρ k` if its rank is smaller than `k`. -/
theorem word_mem_rankLT {k : ℕ} {l : List (G × ℤ)} (hl : ∀ x ∈ l, x.2 < 0) (h : wordRank ρ l < k) :
    Voa.word D l ∈ rankLT D ρ k := Submodule.subset_span ⟨l, hl, h, rfl⟩

/-- There are no vectors of negative rank. -/
theorem rankLT_zero : rankLT D ρ 0 = ⊥ := by
  rw [rankLT, Submodule.span_eq_bot]
  rintro _ ⟨l, _, h, _⟩
  exact absurd h (Nat.not_lt_zero _)

/-- The spaces `rankLT D ρ k` increase with `k`. -/
theorem rankLT_mono : Monotone (rankLT D ρ) := fun _ _ hkl => Submodule.span_mono
  fun _ ⟨l, hl, h, e⟩ => ⟨l, hl, h.trans_le hkl, e⟩

/-- A creation operator `a₍ₘ₎` raises the rank by `ρ(a)`. -/
theorem creation_mem_rankLT (a : G) {m : ℤ} (hm : m < 0) {k : ℕ} {v : D.Voa} (hv : v ∈ rankLT D ρ k) :
    Voa.op D a m v ∈ rankLT D ρ (ρ a + k) := by
  refine (Submodule.span_le (p := (rankLT D ρ (ρ a + k)).comap (Voa.op D a m))).mpr ?_ hv
  rintro _ ⟨l, hl, h, rfl⟩
  exact word_mem_rankLT (l := (a, m) :: l) (List.forall_mem_cons.mpr ⟨hm, hl⟩)
    (by rw [wordRank_cons]; exact Nat.add_lt_add_left h _)

/-- A linear combination of generators of the rank `k` has the rank `≤ k`. -/
theorem linComb_mem_rankLT {k : ℕ} {l : G →₀ R} (hl : ∀ c ∈ l.support, ρ c = k) :
    Finsupp.linearCombination R (Voa.gen D) l ∈ rankLT D ρ (k + 1) := by
  rw [Finsupp.linearCombination_apply]
  refine Submodule.finsuppSum_mem _ _ _ _ fun c hc => Submodule.smul_mem _ _ ?_
  refine word_mem_rankLT (l := [(c, -1)]) (by simp) ?_
  rw [wordRank_cons, wordRank_nil, hl c (Finsupp.mem_support_iff.mpr hc)]
  exact Nat.lt_succ_self k

/-- Every vector has a rank. -/
theorem exists_mem_rankLT (v : D.Voa) : ∃ k, v ∈ rankLT D ρ k := by
  have hv : v ∈ Submodule.span R {v | ∃ l : List (G × ℤ), (∀ x ∈ l, x.2 < 0) ∧ v = Voa.word D l} :=
    (Voa.span_word D).ge Submodule.mem_top
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl, rfl⟩ := hx
    exact ⟨_, word_mem_rankLT hl (Nat.lt_succ_self _)⟩
  | zero => exact ⟨0, zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨k, hx⟩ := hx
    obtain ⟨l, hy⟩ := hy
    exact ⟨max k l, add_mem (rankLT_mono (le_max_left _ _) hx) (rankLT_mono (le_max_right _ _) hy)⟩
  | smul r x _ hx => exact hx.imp fun _ h => Submodule.smul_mem _ _ h

/-- An annihilation operator `a₍ₘ₎`, applied to a word. -/
private theorem annihilation_word (hρ : IsRank D ρ) : ∀ (l : List (G × ℤ)), (∀ x ∈ l, x.2 < 0) →
    ∀ (a : G) (m : ℤ), 0 ≤ m → Voa.op D a m (Voa.word D l) ∈ rankLT D ρ (ρ a + wordRank ρ l) := by
  intro l
  induction l with
  | nil => intro _ a m hm; rw [Voa.word_nil, Voa.op_vac D a hm]; exact zero_mem _
  | cons x l ih =>
    intro hl a m hm
    have hx := hl x (by simp)
    have hl' : ∀ y ∈ l, y.2 < 0 := fun y hy => hl y (by simp [hy])
    rw [Voa.word_cons, Voa.op_op, wordRank_cons]
    refine add_mem (add_mem (Submodule.smul_mem _ _ ?_) ?_) ?_
    · exact rankLT_mono (by omega) (creation_mem_rankLT x.1 hx (ih hl' a m hm))
    · rw [Finsupp.linearCombination_apply]
      refine Submodule.finsuppSum_mem _ _ _ _ fun c hc => Submodule.smul_mem _ _ ?_
      have h1 := hρ.lin a x.1 c (Finsupp.mem_support_iff.mpr hc)
      rcases lt_or_ge (m + x.2) 0 with h2 | h2
      · exact rankLT_mono (by omega) (creation_mem_rankLT c h2 (word_mem_rankLT hl' (Nat.lt_succ_self _)))
      · exact rankLT_mono (by omega) (ih hl' c _ h2)
    · by_cases h1 : D.const a x.1 m x.2 = 0
      · rw [h1, zero_smul]; exact zero_mem _
      · refine Submodule.smul_mem _ _ (word_mem_rankLT hl' ?_)
        have h2 : 0 < ρ a + ρ x.1 := hρ.const a x.1 (by
          by_contra h3
          push Not at h3
          exact h1 (by simp [LinearOPE.const, h3.1, h3.2]))
        omega

/-- An annihilation operator `a₍ₘ₎`, `m ≥ 0`, raises the rank at most by `ρ(a) - 1`. -/
theorem op_nonneg_mem_rankLT (hρ : IsRank D ρ) (a : G) {m : ℤ} (hm : 0 ≤ m) {k : ℕ} {v : D.Voa}
    (hv : v ∈ rankLT D ρ (k + 1)) : Voa.op D a m v ∈ rankLT D ρ (ρ a + k) := by
  refine (Submodule.span_le (p := (rankLT D ρ (ρ a + k)).comap (Voa.op D a m))).mpr ?_ hv
  rintro _ ⟨l, hl, h, rfl⟩
  exact rankLT_mono (by omega) (annihilation_word hρ l hl a m hm)

/-- Every operator `a₍ₘ₎` raises the rank at most by `ρ(a)`. -/
theorem op_mem_rankLT (hρ : IsRank D ρ) (a : G) (m : ℤ) {k : ℕ} {v : D.Voa} (hv : v ∈ rankLT D ρ k) :
    Voa.op D a m v ∈ rankLT D ρ (ρ a + k) := by
  rcases lt_or_ge m 0 with hm | hm
  · exact creation_mem_rankLT a hm hv
  · exact op_nonneg_mem_rankLT hρ a hm (rankLT_mono (Nat.le_succ k) hv)

/-! ### Products -/

section Products

variable [Algebra ℚ R]

/-- The rank of a product `x₍ₙ₎y`, for a word `x`. -/
private theorem prod_word_mem (hρ : IsRank D ρ) (w : List (G × ℤ)) : ∀ (n : ℤ) (l : ℕ) (y : D.Voa),
    y ∈ rankLT D ρ (l + 1) → prod (𝕜 := R) n (Voa.word D w) y ∈ rankLT D ρ (wordRank ρ w + l + 1) ∧
      (0 ≤ n → prod (𝕜 := R) n (Voa.word D w) y ∈ rankLT D ρ (wordRank ρ w + l)) := by
  induction w with
  | nil =>
    intro n l y hy
    rw [Voa.word_nil, ← Voa.vac_eq, wordRank_nil, Nat.zero_add]
    refine ⟨?_, fun hn => ?_⟩
    · by_cases h : n = -1
      · rw [h, vac_neg_one]; exact hy
      · rw [vac_prod_ne _ _ h]; exact zero_mem _
    · rw [vac_prod_ne _ _ (by omega)]; exact zero_mem _
  | cons c w ih =>
    intro n l y hy
    obtain ⟨a, m⟩ := c
    rw [Voa.word_cons, ← Voa.prod_gen, borcherds_iterate (𝕜 := R) y m n (Voa.gen_homog D a) (Voa.word_homog D w),
      show wordRank ρ ((a, m) :: w) = ρ a + wordRank ρ w from wordRank_cons ρ _ _]
    -- the terms `x'₍ᵢ₎(a₍ⱼ₎y)` with `j ≥ 0` have a smaller rank
    have h2 : ∀ (i : ℤ) (j : ℕ), prod (𝕜 := R) i (Voa.word D w) (prod (𝕜 := R) (j : ℤ) (Voa.gen D a) y) ∈
        rankLT D ρ (ρ a + wordRank ρ w + l) := fun i j => by
      have h3 : prod (𝕜 := R) (j : ℤ) (Voa.gen D a) y ∈ rankLT D ρ (ρ a + l) := by
        rw [Voa.prod_gen]; exact op_nonneg_mem_rankLT hρ a (Int.natCast_nonneg j) hy
      rcases h4 : ρ a + l with _ | k
      · rw [h4, rankLT_zero, Submodule.mem_bot] at h3
        rw [h3, map_zero]; exact zero_mem _
      · rw [h4] at h3
        exact rankLT_mono (by omega) (ih i k _ h3).1
    refine ⟨finiteSum_mem _ fun j => Submodule.smul_mem _ _ (sub_mem ?_ (Submodule.smul_mem _ _ ?_)),
      fun hn => finiteSum_mem _ fun j => Submodule.smul_mem _ _ (sub_mem ?_ (Submodule.smul_mem _ _ (h2 _ j)))⟩
    · rw [Voa.prod_gen]
      exact rankLT_mono (by omega) (op_mem_rankLT hρ a _ (ih (n + j) l y hy).1)
    · exact rankLT_mono (Nat.le_succ _) (h2 _ j)
    · rw [Voa.prod_gen]
      exact rankLT_mono (by omega) (op_mem_rankLT hρ a _ ((ih (n + j) l y hy).2 (by omega)))

/-- **The ranks add up in a product** `x₍ₙ₎y`. -/
theorem prod_mem_rankLT (hρ : IsRank D ρ) {k l : ℕ} {x y : D.Voa} (hx : x ∈ rankLT D ρ k) (hy : y ∈ rankLT D ρ (l + 1))
    (n : ℤ) : prod (𝕜 := R) n x y ∈ rankLT D ρ (k + l) := by
  refine (Submodule.span_le (p := (rankLT D ρ (k + l)).comap ((prod (𝕜 := R) n).flip y))).mpr ?_ hx
  rintro _ ⟨w, -, h, rfl⟩
  exact rankLT_mono (by omega) (prod_word_mem hρ w n l y hy).1

/-- A product `x₍ₙ₎y` with `n ≥ 0` has a rank smaller than the sum of the ranks. -/
theorem prod_nonneg_mem_rankLT (hρ : IsRank D ρ) {k l : ℕ} {x y : D.Voa} (hx : x ∈ rankLT D ρ (k + 1))
    (hy : y ∈ rankLT D ρ (l + 1)) {n : ℤ} (hn : 0 ≤ n) : prod (𝕜 := R) n x y ∈ rankLT D ρ (k + l) := by
  refine (Submodule.span_le (p := (rankLT D ρ (k + l)).comap ((prod (𝕜 := R) n).flip y))).mpr ?_ hx
  rintro _ ⟨w, -, h, rfl⟩
  exact rankLT_mono (by omega) ((prod_word_mem hρ w n l y hy).2 hn)

end Products

end LinearOPE

/-! ### The rank one, and derivatives -/

section Examples

open LinearOPE

variable {R G : Type*} [CommRing R] {D : LinearOPE R G}

/-- For every list of operator products one can give the rank one to all generators. -/
theorem isRank_one : IsRank D fun _ => 1 where
  lin _ _ _ _ := Nat.one_lt_two
  const _ _ _ := Nat.two_pos

/-- The derivative does not raise the rank. -/
theorem T_mem_rankLT [Algebra ℚ R] {ρ : G → ℕ} (hρ : IsRank D ρ) {k : ℕ} {v : D.Voa} (hv : v ∈ rankLT D ρ k) :
    T (𝕜 := R) v ∈ rankLT D ρ k := by
  rw [← prod_neg_two_vac]
  exact prod_mem_rankLT hρ hv (l := 0) (word_mem_rankLT (l := []) (by simp) Nat.zero_lt_one) _

end Examples

end VertexAlgebraTools
