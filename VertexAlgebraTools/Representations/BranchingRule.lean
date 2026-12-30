module

public import VertexAlgebraTools.Representations.PolynomialRepresentations
import VertexAlgebraTools.Representations.CasimirValues

/-!
# The branching rule from `𝔤𝔩(M+1|L)` to `𝔤𝔩(M|L)`

Let `I'` be an index set with `M` even and `L` odd indices. Let the index set `I` consist of the image of an injective
map `e : I' → I` and of one more even index `z`. Let `ρ` be a representation of `𝔤𝔩(I)` of covariant type `r`.

* `IsCovariant.restrict`: **the restriction of `ρ` to `𝔤𝔩(I')` is a direct sum of representations of covariant types
  `k`, without repetition. All these diagrams arise from `r` by removing a horizontal strip.** The matrix unit `E_zz`
  multiplies the summand of type `k` by the number `|r| - |k|` of the cells that are removed.

The field has characteristic zero. That every such diagram `k` in the hook occurs is a separate theorem,
`IsCovariant.mem_of_restrict` in `VertexAlgebraTools.Representations.BranchingExistence`.

*Proof.* The restriction is polynomial, so it is a direct sum of representations of covariant types. Let `u` be the
highest vector of a summand of type `k` for an order of `I'`. Put the index `z` at the end of the order. The products of
the operators `E_az`, `a ∈ I'`, applied to `u`, span a subspace that is mapped to itself by all `E_ab` with `a` before
`b`. By `IsHighest.eq_bot` the basis vectors in the highest vector of `ρ` occur in one of these products. The weights
give `r - k = ∑ ε_a` for the readings of `r` and `k`, where the sum runs over the factors `E_az` of the product. An odd
index `a` occurs at most once, because `E_az² = 0`. If the even indices of `I'` come first, this gives `k_i ≤ r_i` for
the first `M` rows. If the odd indices come first, it gives `r'_j - 1 ≤ k'_j ≤ r'_j` for the first `L` columns, where
`r'_j` and `k'_j` are the lengths of the columns. Now put `z` at the beginning of the order, before the even indices of
`I'`. In the same way, with the operators `E_za`, one obtains `r_{i+1} ≤ k_i`.

The factors of the product are determined by the weight, up to their order. So `u` is determined by its weight up to a
factor, and there are no repetitions.

*Sources.* The branching rule is a case of Theorem 5.14 of A. Berele and A. Regev, Adv. Math. 64 (1987) 118. For every
order of the indices it is Theorem 3.1.1 of S. Clark, Y.-N. Peng and S. K. Thamrongpairoj, arXiv:1301.0174.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open LinearOPE

universe u

namespace GlRep

/-! ### Products of supercommuting operators -/

section Words

variable {K : Type*} [Field K] {A V : Type*} [AddCommGroup V] [Module K V] (x : A → Module.End K V)

/-- The vector `x_{a_1} x_{a_2} ⋯ x_{a_m} v`. -/
private def word (ω : List A) (v : V) : V := ω.foldr (fun a v => x a v) v

private theorem word_cons (a : A) (ω : List A) (v : V) : word x (a :: ω) v = x a (word x ω v) := rfl

variable {x}

/-- If the operators commute up to factors different from zero, then a permutation of the operators in a product changes
the product by a factor different from zero. -/
private theorem word_perm (hx : ∀ a b, ∃ c : K, c ≠ 0 ∧ ∀ v, x a (x b v) = c • x b (x a v)) {ω ω' : List A}
    (h : ω.Perm ω') : ∃ c : K, c ≠ 0 ∧ ∀ v, word x ω v = c • word x ω' v := by
  induction h with
  | nil => exact ⟨1, one_ne_zero, fun v => (one_smul K _).symm⟩
  | cons a _ ih =>
    obtain ⟨c, hc, h⟩ := ih
    exact ⟨c, hc, fun v => by rw [word_cons, word_cons, h, map_smul]⟩
  | swap a b ω =>
    obtain ⟨c, hc, h⟩ := hx b a
    exact ⟨c, hc, fun v => h _⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨c, hc, h⟩ := ih₁
    obtain ⟨c', hc', h'⟩ := ih₂
    exact ⟨c * c', mul_ne_zero hc hc', fun v => by rw [h, h', mul_smul]⟩

/-- An operator with square zero occurs at most once in a product that is different from zero. -/
private theorem count_le_one [DecidableEq A] (hx : ∀ a b, ∃ c : K, c ≠ 0 ∧ ∀ v, x a (x b v) = c • x b (x a v)) {a : A}
    (ha : ∀ v, x a (x a v) = 0) {ω : List A} {v : V} (h : word x ω v ≠ 0) : ω.count a ≤ 1 := by
  by_contra h1
  have h2 : List.Sublist [a, a] ω := List.replicate_sublist_iff.mpr (by omega : 2 ≤ ω.count a)
  obtain ⟨ω', h3⟩ := h2.exists_perm_append
  obtain ⟨c, -, h4⟩ := word_perm hx h3
  refine h ?_
  rw [h4]
  change c • x a (x a (word x ω' v)) = 0
  rw [ha, smul_zero]

/-- The span of all products applied to a vector. -/
private def wordSpan (x : A → Module.End K V) (v : V) : Submodule K V :=
  Submodule.span K (Set.range fun ω => word x ω v)

private theorem mem_wordSpan (ω : List A) (v : V) : word x ω v ∈ wordSpan x v := Submodule.subset_span ⟨ω, rfl⟩

/-- The span is stable under the operators `x_a`. -/
private theorem op_mem_wordSpan (a : A) {v u : V} (hu : u ∈ wordSpan x v) : x a u ∈ wordSpan x v := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨ω, rfl⟩ := hu
    exact mem_wordSpan (a :: ω) v
  | zero => rw [map_zero]; exact zero_mem _
  | add u u' _ _ h h' => rw [map_add]; exact add_mem h h'
  | smul c u _ h => rw [map_smul]; exact Submodule.smul_mem _ c h

/-- Let `v` be an eigenvector of the operator `D`, and let `D x_a = c x_a D + c' x_b` hold for every `a`, with numbers
`c`, `c'` and an index `b` that depend on `a`. Then the span is stable under `D`. -/
private theorem map_mem_wordSpan {D : Module.End K V}
    (hD : ∀ a, ∃ (c c' : K) (b : A), ∀ u, D (x a u) = c • x a (D u) + c' • x b u) {v : V} {c : K} (hv : D v = c • v)
    {u : V} (hu : u ∈ wordSpan x v) : D u ∈ wordSpan x v := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨ω, rfl⟩ := hu
    induction ω with
    | nil => exact (hv.symm ▸ Submodule.smul_mem _ c (mem_wordSpan [] v) : D v ∈ _)
    | cons a ω ih =>
      obtain ⟨c, c', b, h⟩ := hD a
      dsimp only at ih ⊢
      rw [word_cons, h]
      exact add_mem (Submodule.smul_mem _ _ (op_mem_wordSpan a ih))
        (Submodule.smul_mem _ _ (mem_wordSpan (b :: ω) v))
  | zero => rw [map_zero]; exact zero_mem _
  | add u u' _ _ h h' => rw [map_add]; exact add_mem h h'
  | smul c u _ h => rw [map_smul]; exact Submodule.smul_mem _ c h

end Words

/-! ### Orders with one more index -/

section Orders

variable {I I' : Type*} {e : I' → I} {z : I}

/-- The order of `I` in which the additional index `z` is the last one. -/
private theorem isOrder_append (he : Function.Injective e) (hz : ∀ i, i ≠ z ↔ i ∈ Set.range e) {o : List I'}
    (ho : IsOrder o) : IsOrder (o.map e ++ [z]) := by
  refine ⟨List.nodup_append.mpr ⟨ho.nodup.map he, List.nodup_singleton z, ?_⟩, fun i => ?_⟩
  · rintro a ha b hb rfl
    rw [List.mem_singleton] at hb
    obtain ⟨a', -, h⟩ := List.mem_map.mp ha
    exact (hz a).mpr ⟨a', h⟩ hb
  · by_cases h : i = z
    · simp [h]
    · obtain ⟨i', rfl⟩ := (hz i).mp h
      exact List.mem_append_left _ (List.mem_map_of_mem (ho.mem i'))

/-- The order of `I` in which the additional index `z` is the first one. -/
private theorem isOrder_cons (he : Function.Injective e) (hz : ∀ i, i ≠ z ↔ i ∈ Set.range e) {o : List I'}
    (ho : IsOrder o) : IsOrder (z :: o.map e) := by
  have h : (o.map e ++ [z]).Perm (z :: o.map e) := List.perm_append_singleton z _
  exact ⟨h.nodup_iff.mp (isOrder_append he hz ho).nodup, fun i => h.mem_iff.mp ((isOrder_append he hz ho).mem i)⟩

end Orders

/-! ### The leading component for the two orders -/

section Leading

variable {K : Type*} [Field K] [CharZero K] {I I' : Type*} [DecidableEq I] [DecidableEq I'] {p : I → Parity}
  {J : Type*} {ρ : GlRep K p J} {e : I' → I} {z : I}

omit [DecidableEq I'] in
/-- **A product in which a given basis vector occurs.** Let `v` be a highest vector of an irreducible representation
with a finite basis, and `j` a basis vector that occurs in `v`. Let `u ≠ 0` be a vector such that the span of the
products of the operators `x_a`, applied to `u`, is mapped to itself by all `E_ab` with `a` before or equal `b`. Then
`j` occurs in one of these products. -/
private theorem exists_word_apply_ne_zero [Finite J] (hρ : ρ.IsIrreducible) {o : List I} (ho : IsOrder o) {w₀ : I → ℤ}
    {u v : J →₀ K} (hv : ρ.IsHighest o w₀ v) {j : J} (hj : v j ≠ 0) (h0 : u ≠ 0) {x : I' → Module.End K (J →₀ K)}
    (hdiag : ∀ i, ∀ y ∈ wordSpan x u, ρ.op (i, i) y ∈ wordSpan x u)
    (hraise : ∀ a b, o.idxOf a < o.idxOf b → ∀ y ∈ wordSpan x u, ρ.op (a, b) y ∈ wordSpan x u) :
    ∃ ω, word x ω u j ≠ 0 := by
  by_contra hne
  push Not at hne
  have h1 : wordSpan x u = ⊥ := hv.eq_bot hρ ho hj hdiag hraise fun y hy => by
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨ω, rfl⟩ := hy; exact hne ω
    | zero => rfl
    | add y y' _ _ h h' => rw [Finsupp.add_apply, h, h', add_zero]
    | smul c y _ h => rw [Finsupp.smul_apply, h, smul_zero]
  have h2 : u ∈ wordSpan x u := mem_wordSpan [] u
  rw [h1, Submodule.mem_bot] at h2
  exact h0 h2

omit [CharZero K] in
/-- The weight of a product, if every factor `x_a` changes the weight for the index `a` by the number `s`. -/
private theorem exists_weight_word {x : I' → Module.End K (J →₀ K)} {s : ℤ}
    (hx : ∀ a w v, ρ.HasWeight w v → ∃ w', ρ.HasWeight w' (x a v) ∧ ∀ i, w' (e i) = w (e i) + if i = a then s else 0)
    {w : I → ℤ} {u : J →₀ K} (hw : ρ.HasWeight w u) (ω : List I') :
    ∃ w', ρ.HasWeight w' (word x ω u) ∧ ∀ i, w' (e i) = w (e i) + s * ω.count i := by
  induction ω with
  | nil => exact ⟨w, hw, fun i => by simp⟩
  | cons a ω ih =>
    obtain ⟨w₁, h1, h2⟩ := ih
    obtain ⟨w₂, h3, h4⟩ := hx a w₁ _ h1
    refine ⟨w₂, h3, fun i => ?_⟩
    rw [h4, h2]
    by_cases h5 : i = a
    · subst h5
      rw [ite_eq_left rfl, List.count_cons_self]
      push_cast
      ring
    · rw [ite_eq_right h5, List.count_cons_of_ne (Ne.symm h5), add_zero]

omit [CharZero K] [DecidableEq I'] in
/-- The operators `E_az` with a fixed index `z` commute up to factors different from zero. -/
private theorem op_last_comm (hz : ∀ i, i ≠ z ↔ i ∈ Set.range e) (a b : I') : ∃ c : K, c ≠ 0 ∧
    ∀ v, ρ.op (e a, z) (ρ.op (e b, z) v) = c • ρ.op (e b, z) (ρ.op (e a, z) v) := by
  have hez : ∀ a, e a ≠ z := fun a => (hz _).mpr ⟨a, rfl⟩
  refine ⟨glSign K p (e a, z) (e b, z), left_ne_zero_of_mul_eq_one (glSign_mul_self p _ _), fun v => ?_⟩
  rw [op_op]
  dsimp only
  rw [ite_eq_right (hez b).symm, ite_eq_right (hez a).symm, smul_zero, sub_zero, add_zero]

omit [CharZero K] in
/-- The commutator of `E_ii` and `E_ab` is a multiple of `E_ab`. -/
private theorem op_diag_op (i a b : I) (v : J →₀ K) : ρ.op (i, i) (ρ.op (a, b) v) =
    (1 : K) • ρ.op (a, b) (ρ.op (i, i) v) +
      ((if i = a then 1 else 0) - (if b = i then 1 else 0) : K) • ρ.op (a, b) v := by
  rw [op_op, glSign_of_eq p rfl]
  dsimp only
  by_cases h1 : i = a <;> by_cases h2 : b = i
  · subst h1; subst h2; simp
  · subst h1; simp [h2]
  · subst h2; simp [h1]
  · simp [h1, h2]

/-- **The additional index at the end of the order.** In an irreducible representation with a finite basis, let `u ≠ 0`
be a weight vector that is annihilated by the matrix units `E_ab` with `a` before `b` in `I'`, and let `j` be a basis
vector that occurs in the highest vector for the order in which `z` is the last index. Then `j` occurs in a product of
operators `E_az` applied to `u`. The number of the factors `E_az` is the difference of the weights of the two vectors
for the index `a`. It is at most one if `a` is odd. -/
private theorem exists_word_last [Finite J] (hρ : ρ.IsIrreducible) (he : Function.Injective e)
    (hz : ∀ i, i ≠ z ↔ i ∈ Set.range e) (hpz : p z = .even) {o : List I'} (ho : IsOrder o) {w w₀ : I → ℤ}
    {u v : J →₀ K} (hv : ρ.IsHighest (o.map e ++ [z]) w₀ v) {j : J} (hj : v j ≠ 0) (hw : ρ.HasWeight w u)
    (hu : o.Pairwise fun a b => ρ.op (e a, e b) u = 0) (h0 : u ≠ 0) :
    ∃ ω : List I', word (fun a => ρ.op (e a, z)) ω u j ≠ 0 ∧
      ∀ i, w₀ (e i) = w (e i) + ω.count i ∧ (p (e i) = .odd → ω.count i ≤ 1) := by
  have hez : ∀ a, e a ≠ z := fun a => (hz _).mpr ⟨a, rfl⟩
  have hoI := isOrder_append he hz ho
  -- the span of the products is stable under the operators `E_ab` with `a` before `b`
  obtain ⟨ω, hω⟩ : ∃ ω, word (fun a => ρ.op (e a, z)) ω u j ≠ 0 := by
    refine exists_word_apply_ne_zero hρ hoI hv hj h0 (fun i y hy => ?_) fun a b hab y hy => ?_
    · exact map_mem_wordSpan (fun a => ⟨1, _, a, fun u => op_diag_op i (e a) z u⟩) (hw i) hy
    · have ha : a ≠ z := by
        rintro rfl
        by_cases hb : b = a
        · subst hb; exact lt_irrefl _ hab
        · obtain ⟨b', rfl⟩ := (hz b).mp hb
          rw [List.idxOf_append_of_mem (List.mem_map_of_mem (ho.mem b')), List.idxOf_append_of_notMem (by
            rintro h; obtain ⟨a', -, h⟩ := List.mem_map.mp h; exact hez a' h)] at hab
          have h2 := List.idxOf_lt_length_of_mem (List.mem_map_of_mem (f := e) (ho.mem b'))
          omega
      obtain ⟨a', rfl⟩ := (hz a).mp ha
      by_cases hb : b = z
      · subst hb
        exact op_mem_wordSpan a' hy
      · obtain ⟨b', rfl⟩ := (hz b).mp hb
        have h2 : ρ.op (e a', e b') u = 0 := by
          have h3 : (o.map e ++ [z]).Pairwise fun a b => ∀ a' b', a = e a' → b = e b' → ρ.op (a, b) u = 0 := by
            rw [List.pairwise_append, List.pairwise_map]
            refine ⟨hu.imp fun {a b} h a' b' ha hb => h, List.pairwise_singleton _ _, fun a _ b hb a' b' _ h => ?_⟩
            rw [List.mem_singleton] at hb
            exact absurd (h.symm.trans hb) (hez b')
          exact hoI.pairwise_iff.mp h3 _ _ hab a' b' rfl rfl
        refine map_mem_wordSpan (D := ρ.op (e a', e b')) (c := 0) (fun a => ⟨glSign K p (e a', e b') (e a, z),
          if e b' = e a then 1 else 0, a', fun u => ?_⟩) (by rw [h2, zero_smul]) hy
        rw [op_op]
        dsimp only
        rw [ite_eq_right (hez a').symm, smul_zero, sub_zero]
        split_ifs <;> simp
  -- the weight of the product
  obtain ⟨w', h1, h2⟩ := exists_weight_word (e := e) (x := fun a => ρ.op (e a, z)) (s := 1) (fun a w v h =>
    ⟨_, h.op (a := e a) (b := z) fun c => rfl, fun i => by
      rw [ite_eq_right (hez i), sub_zero]; simp only [he.eq_iff]⟩) hw ω
  refine ⟨ω, hω, fun i => ⟨?_, fun hi => ?_⟩⟩
  · rw [← one_mul (ω.count i : ℤ), ← h2, ← hasWeight_iff.mp h1 j hω, hasWeight_iff.mp hv.weight j hj]
  · refine count_le_one (x := fun a => ρ.op (e a, z)) (op_last_comm hz) (fun v => ?_) (fun h => hω (by rw [h]; rfl))
    exact op_op_self (by rw [hpz, hi]; exact Parity.noConfusion) v

/-- **The additional index at the beginning of the order.** Let `u ≠ 0` be as in `exists_word_last`, and let `j` be a
basis vector that occurs in the highest vector of the representation for the order in which `z` is the first index. Then
`j` occurs in a product of operators `E_za` applied to `u`. The number of the factors `E_za` is the difference of the
weights of the two vectors for the index `a`. -/
private theorem exists_word_first [Finite J] (hρ : ρ.IsIrreducible) (he : Function.Injective e)
    (hz : ∀ i, i ≠ z ↔ i ∈ Set.range e) {o : List I'} (ho : IsOrder o) {w w₀ : I → ℤ}
    {u v : J →₀ K} (hv : ρ.IsHighest (z :: o.map e) w₀ v) {j : J} (hj : v j ≠ 0) (hw : ρ.HasWeight w u)
    (hu : o.Pairwise fun a b => ρ.op (e a, e b) u = 0) (h0 : u ≠ 0) :
    ∃ ω : List I', word (fun a => ρ.op (z, e a)) ω u j ≠ 0 ∧ ∀ i, w₀ (e i) = w (e i) - ω.count i := by
  have hez : ∀ a, e a ≠ z := fun a => (hz _).mpr ⟨a, rfl⟩
  have hoI := isOrder_cons he hz ho
  -- the span of the products is stable under the operators `E_ab` with `a` before `b`
  obtain ⟨ω, hω⟩ : ∃ ω, word (fun a => ρ.op (z, e a)) ω u j ≠ 0 := by
    refine exists_word_apply_ne_zero hρ hoI hv hj h0 (fun i y hy => ?_) fun a b hab y hy => ?_
    · exact map_mem_wordSpan (fun a => ⟨1, _, a, fun u => op_diag_op i z (e a) u⟩) (hw i) hy
    · have hb : b ≠ z := by
        rintro rfl
        rw [List.idxOf_cons_self] at hab
        exact Nat.not_lt_zero _ hab
      obtain ⟨b', rfl⟩ := (hz b).mp hb
      by_cases ha : a = z
      · subst ha
        exact op_mem_wordSpan b' hy
      · obtain ⟨a', rfl⟩ := (hz a).mp ha
        have h2 : ρ.op (e a', e b') u = 0 := by
          have h3 : (z :: o.map e).Pairwise fun a b => ∀ a' b', a = e a' → b = e b' → ρ.op (a, b) u = 0 := by
            rw [List.pairwise_cons, List.pairwise_map]
            exact ⟨fun b _ a' b' h => absurd h.symm (hez a'), hu.imp fun {a b} h a' b' ha hb => h⟩
          exact hoI.pairwise_iff.mp h3 _ _ hab a' b' rfl rfl
        refine map_mem_wordSpan (D := ρ.op (e a', e b')) (c := 0) (fun a => ⟨glSign K p (e a', e b') (z, e a),
          if e a = e a' then -glSign K p (e a', e b') (z, e a) else 0, b', fun u => ?_⟩) (by rw [h2, zero_smul]) hy
        rw [op_op]
        dsimp only
        rw [ite_eq_right (hez b'), zero_sub]
        split_ifs <;> simp
  -- the weight of the product
  obtain ⟨w', h1, h2⟩ := exists_weight_word (e := e) (x := fun a => ρ.op (z, e a)) (s := -1) (fun a w v h =>
    ⟨_, h.op (a := z) (b := e a) fun c => rfl, fun i => by
      rw [ite_eq_right (hez i), add_zero]; simp only [he.eq_iff]; split_ifs <;> ring⟩) hw ω
  refine ⟨ω, hω, fun i => ?_⟩
  rw [sub_eq_add_neg, ← neg_one_mul (ω.count i : ℤ), ← h2, ← hasWeight_iff.mp h1 j hω, hasWeight_iff.mp hv.weight j hj]

/-- **There are no repetitions**: in an irreducible representation with a finite basis two weight vectors of the same
weight that are annihilated by the matrix units `E_ab` with `a` before `b` in `I'` are proportional. -/
private theorem exists_smul_of_highest [Finite J] (hρ : ρ.IsIrreducible) (he : Function.Injective e)
    (hz : ∀ i, i ≠ z ↔ i ∈ Set.range e) (hpz : p z = .even) {o : List I'} (ho : IsOrder o) {w w₀ : I → ℤ}
    {u u' v : J →₀ K} (hv : ρ.IsHighest (o.map e ++ [z]) w₀ v) (hw : ρ.HasWeight w u) (hw' : ρ.HasWeight w u')
    (hu : o.Pairwise fun a b => ρ.op (e a, e b) u = 0) (hu' : o.Pairwise fun a b => ρ.op (e a, e b) u' = 0)
    (h0 : u ≠ 0) : ∃ c : K, u' = c • u := by
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp hv.ne_zero
  have hlin : ∀ (ω : List I') (c : K) (a b : J →₀ K), word (fun a => ρ.op (e a, z)) ω (a - c • b) =
      word (fun a => ρ.op (e a, z)) ω a - c • word (fun a => ρ.op (e a, z)) ω b := fun ω c a b => by
    induction ω with
    | nil => rfl
    | cons i ω ih => rw [word_cons, ih, map_sub, map_smul]; rfl
  obtain ⟨ω, h1, h2⟩ := exists_word_last hρ he hz hpz ho hv hj hw hu h0
  let c : K := word (fun a => ρ.op (e a, z)) ω u' j / word (fun a => ρ.op (e a, z)) ω u j
  refine ⟨c, ?_⟩
  by_contra hne
  -- otherwise `j` occurs in a product for the vector `u' - c u`, and this product has the same factors
  obtain ⟨ω', h3, h4⟩ := exists_word_last hρ he hz hpz ho hv hj (w := w) (u := u' - c • u) (fun i => by
      rw [map_sub, map_smul, hw' i, hw i, smul_sub, smul_comm c]) ((hu.and hu').imp fun {a b} h => by
      rw [map_sub, map_smul, h.1, h.2, smul_zero, sub_zero]) (sub_ne_zero.mpr hne)
  have h5 : ω'.Perm ω := List.perm_iff_count.mpr fun i => by
    have h6 := (h2 i).1
    have h7 := (h4 i).1
    omega
  obtain ⟨d, -, h6⟩ := word_perm (x := fun a => ρ.op (e a, z)) (op_last_comm hz) h5
  refine h3 ?_
  rw [h6, hlin, Finsupp.smul_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
    div_mul_cancel₀ _ h1, sub_self, mul_zero]

end Leading

/-! ### The branching rule -/

section Branching

variable {K : Type*} [Field K] [CharZero K] {I I' : Type u} [DecidableEq I] [Fintype I] [DecidableEq I'] [Fintype I']
  {p : I → Parity} {J J' : Type*} {ρ : GlRep K p J} {e : I' → I} {z : I} {r k : YoungDiagram}

omit [DecidableEq I'] in
/-- A sum over the index set `I` is the sum of the term for the index `z` and of the sum over `I'`. -/
private theorem sum_extra (he : Function.Injective e) (hz : ∀ i, i ≠ z ↔ i ∈ Set.range e) (g : I → ℤ) :
    ∑ i, g i = g z + ∑ i, g (e i) := by
  have h1 : (Finset.univ : Finset I) = insert z (Finset.univ.image e) := by
    ext i
    by_cases h : i = z
    · simp [h]
    · simpa [h] using (hz i).mp h
  have h2 : z ∉ Finset.univ.image e := fun h => by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
    exact (hz z).mpr ⟨i, hi⟩ rfl
  rw [h1, Finset.sum_insert h2, Finset.sum_image he.injOn]

/-- If `z` is even, then `I` contains one even index more than `I'` and the same number of odd indices. -/
theorem count_add_one {I I' : Type*} [Fintype I] [Fintype I'] {p : I → Parity} {e : I' → I}
    (he : Function.Injective e) {z : I} (hz : ∀ i, i ≠ z ↔ i ∈ Set.range e) (hpz : p z = .even) :
    evenCount p = evenCount (p ∘ e) + 1 ∧ oddCount p = oddCount (p ∘ e) := by
  have ho := isOrder_evenOdd (p ∘ e)
  rw [← countPar_even (isOrder_cons he hz ho), ← countPar_even ho, ← countPar_odd (isOrder_cons he hz ho),
    ← countPar_odd ho]
  simp [countPar, List.countP_map, Function.comp_def, hpz]

/-- **The additional diagonal matrix unit.** Let `ρ` be of covariant type `r`, and let `f` be an equivariant map from a
representation of covariant type `k` to the restriction of `ρ`. Then `E_zz` acts by the number `|r| - |k|` on the image
of `f`. -/
private theorem IsCovariant.op_extra (hρ : ρ.IsCovariant r) (he : Function.Injective e)
    (hz : ∀ i, i ≠ z ↔ i ∈ Set.range e) {σ : GlRep K (p ∘ e) J'} (hσ : σ.IsCovariant k)
    {f : (J' →₀ K) →ₗ[K] (J →₀ K)} (hf : ∀ x v, f (σ.op x v) = (ρ.restrict he).op x (f v)) (v : J' →₀ K) :
    ρ.op (z, z) (f v) = ((r.card : K) - k.card) • f v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add, map_add, hu, hv, smul_add]
  | single j c =>
    ext l
    rw [op_diag_apply, Finsupp.smul_apply, smul_eq_mul]
    by_cases h1 : f (Finsupp.single j c) l = 0
    · rw [h1, mul_zero, mul_zero]
    · have h2 : (ρ.restrict he).HasWeight (σ.wt j) (f (Finsupp.single j c)) := (hasWeight_single j c).map hf
      have h3 := hρ.sum_wt l
      rw [sum_extra he hz] at h3
      have h4 : ∑ i, ρ.wt l (e i) = k.card := by
        rw [← hσ.sum_wt j]
        exact Finset.sum_congr rfl fun i _ => congrFun (hasWeight_iff.mp h2 l h1) i
      have h5 : ρ.wt l z = r.card - k.card := by omega
      rw [h5]
      push_cast
      rfl

/-- A highest vector `u` of the restriction is a weight vector for `𝔤𝔩(I)`. Its weight for the index `z` is `|r|` minus
the sum of the weights for the other indices. -/
private theorem exists_weight (hρ : ρ.IsCovariant r) (he : Function.Injective e)
    (hz : ∀ i, i ≠ z ↔ i ∈ Set.range e) {o : List I'} {w : I' → ℤ} {u : J →₀ K}
    (hu : (ρ.restrict he).IsHighest o w u) : ∃ w' : I → ℤ, ρ.HasWeight w' u ∧ (∀ i, w' (e i) = w i) ∧
      w' z = r.card - ∑ i, w i := by
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp hu.ne_zero
  have h1 : ∀ l, u l ≠ 0 → (∀ i, ρ.wt l (e i) = w i) ∧ ρ.wt l z = r.card - ∑ i, w i := fun l hl => by
    have h2 : ∀ i, ρ.wt l (e i) = w i := fun i => congrFun (hasWeight_iff.mp hu.weight l hl) i
    refine ⟨h2, ?_⟩
    have h3 := hρ.sum_wt l
    rw [sum_extra he hz] at h3
    simp only [h2] at h3
    omega
  refine ⟨ρ.wt j, hasWeight_iff.mpr fun l hl => funext fun i => ?_, (h1 j hj).1, (h1 j hj).2⟩
  by_cases h : i = z
  · rw [h, (h1 l hl).2, (h1 j hj).2]
  · obtain ⟨i', rfl⟩ := (hz i).mp h
    rw [(h1 l hl).1, (h1 j hj).1]

/-- **The types of the summands.** Let `ρ` be of covariant type `r`, and let `σ` be a representation of covariant type
`k` that is contained in the restriction of `ρ`. Then `k` arises from `r` by removing a horizontal strip. -/
private theorem IsCovariant.isHorizontalStrip_of_restrict (hρ : ρ.IsCovariant r) (he : Function.Injective e)
    (hz : ∀ i, i ≠ z ↔ i ∈ Set.range e) (hpz : p z = .even) {σ : GlRep K (p ∘ e) J'} (hσ : σ.IsCovariant k)
    {f : (J' →₀ K) →ₗ[K] (J →₀ K)} (hf : ∀ x v, f (σ.op x v) = (ρ.restrict he).op x (f v))
    (hi : Function.Injective f) : IsHorizontalStrip k r := by
  have := hρ.finite
  have hez : ∀ a, e a ≠ z := fun a => (hz _).mpr ⟨a, rfl⟩
  have hnot : ∀ (o : List I'), z ∉ o.map e := fun o h => by
    obtain ⟨i, -, hi⟩ := List.mem_map.mp h
    exact hez i hi
  have hN : (parList (p ∘ e) .even).length = evenCount (p ∘ e) := length_parList_even
  have hL : (parList (p ∘ e) .odd).length = oddCount (p ∘ e) := length_parList_odd
  -- the comparison of the readings for the two positions of the additional index
  have hlast : ∀ {o : List I'}, IsOrder o → ∃ c : I' → ℕ, ∀ i,
      diagramReading (p ∘ e) r o i = diagramReading (p ∘ e) k o i + c i ∧ (p (e i) = .odd → c i ≤ 1) := by
    intro o ho
    obtain ⟨-, x, hx⟩ := hσ.exists_isHighest ho
    obtain ⟨-, v, hv⟩ := hρ.exists_isHighest (isOrder_append he hz ho)
    obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp hv.ne_zero
    have hu := hx.map (σ := ρ.restrict he) hf fun h => hx.ne_zero ((map_eq_zero_iff f hi).mp h)
    obtain ⟨w, h1, h2, -⟩ := exists_weight hρ he hz hu
    obtain ⟨ω, -, h3⟩ := exists_word_last hρ.1 he hz hpz ho hv hj h1 hu.raise hu.ne_zero
    refine ⟨fun i => ω.count i, fun i => ⟨?_, (h3 i).2⟩⟩
    have h4 := (h3 i).1
    rw [h2, diagramReading_append_left p (List.mem_map_of_mem (ho.mem i)), diagramReading_map p he] at h4
    exact_mod_cast h4
  have hfirst : ∀ {o : List I'}, IsOrder o → ∀ i,
      diagramReading (p ∘ e) (innerPart r 1 0) o i ≤ diagramReading (p ∘ e) k o i := by
    intro o ho i
    obtain ⟨-, x, hx⟩ := hσ.exists_isHighest ho
    obtain ⟨-, v, hv⟩ := hρ.exists_isHighest (isOrder_cons he hz ho)
    obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp hv.ne_zero
    have hu := hx.map (σ := ρ.restrict he) hf fun h => hx.ne_zero ((map_eq_zero_iff f hi).mp h)
    obtain ⟨w, h1, h2, -⟩ := exists_weight hρ he hz hu
    obtain ⟨ω, -, h3⟩ := exists_word_first hρ.1 he hz ho hv hj h1 hu.raise hu.ne_zero
    have h4 := h3 i
    rw [h2, diagramReading_cons_of_ne p (hez i), hpz, diagramReading_map p he] at h4
    change ((diagramReading (p ∘ e) (innerPart r 1 0) o i : ℕ) : ℤ) = _ at h4
    omega
  have hr := hρ.inHook
  rw [InHook, (count_add_one he hz hpz).1, (count_add_one he hz hpz).2] at hr
  obtain ⟨c, hc⟩ := hlast (isOrder_evenOdd (p ∘ e))
  obtain ⟨c', hc'⟩ := hlast (isOrder_oddEven (p ∘ e))
  refine isHorizontalStrip_of_hook hr (fun j hj => ?_) (fun i hi => ?_) fun i hi => ?_
  · -- the columns, from the order with the odd indices first
    obtain ⟨h1, h2⟩ := hc' ((parList (p ∘ e) .odd)[j]'(by omega))
    have h3 := h2 (par_getElem_parList (p := p ∘ e) (by omega))
    rw [diagramReading_oddEven_odd, diagramReading_oddEven_odd] at h1
    omega
  · -- the rows, from the order with the even indices first
    have h1 : i < evenCount (p ∘ e) := by
      by_contra h1
      exact hσ.inHook (k.up_left_mem (not_lt.mp h1) le_rfl hi)
    have h2 := (hc ((parList (p ∘ e) .even)[i]'(by omega))).1
    rw [diagramReading_evenOdd_even, diagramReading_evenOdd_even] at h2
    omega
  · -- the next rows of `r`, from the order in which `z` is the first index
    have h1 := hfirst (isOrder_evenOdd (p ∘ e)) ((parList (p ∘ e) .even)[i]'(by omega))
    rwa [diagramReading_evenOdd_even, diagramReading_evenOdd_even, rowLen_innerPart] at h1

/-- **The branching rule.** Let the index set `I` consist of the image of `I'` and of one more even index `z`, and let
`ρ` be a representation of `𝔤𝔩(I)` of covariant type `r`. The restriction to `𝔤𝔩(I')` is a direct sum of
representations `X_k` of covariant types `k`, without repetition. Every `k` arises from `r` by removing a horizontal
strip, and the matrix unit `E_zz` multiplies `X_k` by the number `|r| - |k|` of the cells of this strip. -/
theorem IsCovariant.restrict (hρ : ρ.IsCovariant r) (he : Function.Injective e)
    (hz : ∀ i, i ≠ z ↔ i ∈ Set.range e) (hpz : p z = .even) :
    ∃ T : Finset YoungDiagram, (∀ k ∈ T, IsHorizontalStrip k r) ∧ ∃ (d : T → ℕ)
      (X : ∀ k : T, GlRep K (p ∘ e) (Fin (d k))) (Φ : (J →₀ K) ≃ₗ[K] ((Σ k, Fin (d k)) →₀ K)),
        (∀ k, (X k).IsCovariant k) ∧ (ρ.restrict he).IsHom (sigma X) Φ ∧
          ∀ v s, Φ (ρ.op (z, z) v) s = ((r.card : K) - s.1.1.card) * Φ v s := by
  have := hρ.finite
  have hodd : ∀ i, p i = .odd → i ∈ Set.range e := fun i hi => (hz i).mp fun h => by
    rw [h, hpz] at hi
    exact Parity.noConfusion hi
  obtain ⟨n, t, ht⟩ := (hρ.isPolynomial.restrict he hodd).exists_isSumCovariant
  have ho := isOrder_evenOdd (p ∘ e)
  obtain ⟨T, hT⟩ := ht.exists_finset ho fun {w u u'} hu hu' => by
    obtain ⟨-, v, hv⟩ := hρ.exists_isHighest (isOrder_append he hz ho)
    obtain ⟨w₁, h1, h2, h3⟩ := exists_weight hρ he hz hu
    obtain ⟨w₂, h1', h2', h3'⟩ := exists_weight hρ he hz hu'
    have h4 : w₂ = w₁ := funext fun i => by
      by_cases h : i = z
      · rw [h, h3, h3']
      · obtain ⟨i', rfl⟩ := (hz i).mp h
        rw [h2, h2']
    exact exists_smul_of_highest hρ.1 he hz hpz ho hv h1 (h4 ▸ h1') hu.raise hu'.raise hu.ne_zero
  refine ⟨T, fun k hk => ?_, ?_⟩
  · obtain ⟨d, X, f, h1, h2, h3⟩ := hT.exists_hom ⟨k, hk⟩
    exact hρ.isHorizontalStrip_of_restrict he hz hpz h1 h2.map_op h3
  · obtain ⟨d, X, h1, Φ, hΦ⟩ := hT
    refine ⟨d, X, Φ, h1, hΦ, apply_of_forall_sigmaIncl Φ (ρ.op (z, z)) (fun k : T => (r.card : K) - k.1.card)
      fun k u => ?_⟩
    exact hρ.op_extra he hz (h1 k) (f := Φ.symm.toLinearMap ∘ₗ sigmaIncl K (fun k => Fin (d k)) k)
      (hΦ.symm.comp (isHom_sigmaIncl X k)).map_op u

end Branching

end GlRep

end VertexAlgebraTools
