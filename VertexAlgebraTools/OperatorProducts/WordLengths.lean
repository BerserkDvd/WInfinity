module

public import VertexAlgebraTools.OperatorProducts.UniversalAlgebra

/-!
# The number of letters of words in free fields

Let `D` be a list of operator products without linear terms, so that the commutators of the modes of the generators are
numbers. Free bosons, free fermions and free pairs are examples. In `Voa D` let `wordSpanLE D d` be the span of the
words with at most `d` creation operators `a₍ₘ₎`, `m < 0`, applied to the vacuum.

* `exists_mem_wordSpanLE`: every vector is a combination of words of bounded length. This holds for every list `D`.
* `op_mem_wordSpanLE`: **the annihilation operators** `a₍ₘ₎`, `m ≥ 0`, **lower the number of letters by one.**
* `exists_pow_op_eq_zero`: so they are locally nilpotent.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra LinearOPE

namespace LinearOPE

section Words

variable {R G : Type*} [CommRing R] (D : LinearOPE R G)

/-- **The span of the words in at most `d` creation operators** `a₍ₘ₎`, `m < 0`, applied to the vacuum. -/
def wordSpanLE (d : ℕ) : Submodule R D.Voa :=
  Submodule.span R {v | ∃ l : List (G × ℤ), (∀ x ∈ l, x.2 < 0) ∧ l.length ≤ d ∧ v = Voa.word D l}

variable {D}

/-- The spans of the words of bounded length increase with the bound. -/
theorem wordSpanLE_mono {d d' : ℕ} (h : d ≤ d') : wordSpanLE D d ≤ wordSpanLE D d' :=
  Submodule.span_mono fun _ ⟨l, hl, hd, hv⟩ => ⟨l, hl, hd.trans h, hv⟩

/-- A word in creation operators lies in the span of the words of its length. -/
theorem word_mem_wordSpanLE {l : List (G × ℤ)} (hl : ∀ x ∈ l, x.2 < 0) : Voa.word D l ∈ wordSpanLE D l.length :=
  Submodule.subset_span ⟨l, hl, le_rfl, rfl⟩

/-- A creation operator raises the number of letters by one. -/
theorem op_mem_wordSpanLE_succ {a : G} {m : ℤ} (hm : m < 0) {d : ℕ} {v : D.Voa} (hv : v ∈ wordSpanLE D d) :
    Voa.op D a m v ∈ wordSpanLE D (d + 1) := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨l, hl, hd, rfl⟩ := hv
    refine Submodule.subset_span ⟨(a, m) :: l, fun x hx => ?_, by simpa using hd, rfl⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hm
    · exact hl x hx
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

/-- The annihilation operators annihilate the vacuum and its multiples. -/
theorem op_eq_zero_of_mem_wordSpanLE_zero {a : G} {m : ℤ} (hm : 0 ≤ m) {v : D.Voa} (hv : v ∈ wordSpanLE D 0) :
    Voa.op D a m v = 0 := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨l, -, hd, rfl⟩ := hv
    rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hd), Voa.word_nil, Voa.op_vac D a hm]
  | zero => rw [map_zero]
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul c x _ hx => rw [map_smul, hx, smul_zero]

/-- On words: an annihilation operator maps a word with at most `d + 1` letters into the span of the words with at most
`d` letters, if the operator products have no linear terms. -/
theorem op_word_mem_wordSpanLE (hlin : ∀ a b, D.lin a b = 0) {a : G} {m : ℤ} (hm : 0 ≤ m) :
    ∀ (l : List (G × ℤ)), (∀ x ∈ l, x.2 < 0) → ∀ d, l.length ≤ d + 1 →
      Voa.op D a m (Voa.word D l) ∈ wordSpanLE D d
  | [], _, d, _ => by rw [Voa.word_nil, Voa.op_vac D a hm]; exact zero_mem _
  | x :: l, hl, d, hd => by
    have hl' : ∀ y ∈ l, y.2 < 0 := fun y hy => hl y (List.mem_cons_of_mem _ hy)
    have hd' : l.length ≤ d := by simp only [List.length_cons] at hd; omega
    -- the commutator with the first letter is a scalar
    rw [Voa.word_cons, Voa.op_op, hlin, map_zero, add_zero]
    refine add_mem (Submodule.smul_mem _ _ ?_)
      (Submodule.smul_mem _ _ ((wordSpanLE_mono hd') (word_mem_wordSpanLE hl')))
    rcases d with _ | d
    · rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hd'), Voa.word_nil, Voa.op_vac D a hm, map_zero]
      exact zero_mem _
    · exact op_mem_wordSpanLE_succ (hl x List.mem_cons_self) (op_word_mem_wordSpanLE hlin hm l hl' d hd')

/-- **An annihilation operator lowers the number of letters by one**, if the operator products have no linear
terms. -/
theorem op_mem_wordSpanLE (hlin : ∀ a b, D.lin a b = 0) {a : G} {m : ℤ} (hm : 0 ≤ m) {d : ℕ} {v : D.Voa}
    (hv : v ∈ wordSpanLE D (d + 1)) : Voa.op D a m v ∈ wordSpanLE D d := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨l, hl, hd, rfl⟩ := hv
    exact op_word_mem_wordSpanLE hlin hm l hl d hd
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

variable (D) in
/-- **Every vector is a combination of words of bounded length.** -/
theorem exists_mem_wordSpanLE (v : D.Voa) : ∃ d, v ∈ wordSpanLE D d := by
  have hv : v ∈ Submodule.span R {v | ∃ l : List (G × ℤ), (∀ p ∈ l, p.2 < 0) ∧ v = Voa.word D l} := by
    rw [Voa.span_word]; exact Submodule.mem_top
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨l, hl, rfl⟩ := hv
    exact ⟨l.length, word_mem_wordSpanLE hl⟩
  | zero => exact ⟨0, zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨d, hd⟩ := hx
    obtain ⟨d', hd'⟩ := hy
    exact ⟨max d d', add_mem (wordSpanLE_mono (le_max_left _ _) hd) (wordSpanLE_mono (le_max_right _ _) hd')⟩
  | smul c x _ hx =>
    obtain ⟨d, hd⟩ := hx
    exact ⟨d, Submodule.smul_mem _ c hd⟩

/-- **Products of `r` annihilation operators of one generator map words with at most `r + e` letters to combinations of
words with at most `e` letters**, if the operator products have no linear terms. -/
theorem foldr_op_mem_wordSpanLE (hlin : ∀ a b, D.lin a b = 0) (a : G) :
    ∀ (l : List ℕ) (e : ℕ) {v : D.Voa}, v ∈ wordSpanLE D (l.length + e) →
      l.foldr (fun (j : ℕ) w => Voa.op D a j w) v ∈ wordSpanLE D e
  | [], _, _, hv => by simpa using hv
  | j :: l, e, v, hv => by
    rw [List.foldr_cons]
    exact op_mem_wordSpanLE hlin (Int.natCast_nonneg j)
      (foldr_op_mem_wordSpanLE hlin a l (e + 1) (by simpa [Nat.add_assoc, Nat.add_comm 1 e] using hv))

/-- **An annihilation operator is locally nilpotent**, if the operator products have no linear terms. -/
theorem exists_pow_op_eq_zero (hlin : ∀ a b, D.lin a b = 0) {a : G} {m : ℤ} (hm : 0 ≤ m) (v : D.Voa) :
    ∃ N : ℕ, (Voa.op D a m ^ N) v = 0 := by
  obtain ⟨d, hd⟩ := exists_mem_wordSpanLE D v
  have h : ∀ N e, v ∈ wordSpanLE D (N + e) → (Voa.op D a m ^ N) v ∈ wordSpanLE D e := by
    intro N
    induction N with
    | zero => intro e h; simpa using h
    | succ N ih =>
      intro e h
      rw [pow_succ', mul_apply_eq_comp]
      exact op_mem_wordSpanLE hlin hm (ih (e + 1) (by rwa [show N + (e + 1) = N + 1 + e by omega]))
  refine ⟨d + 1, ?_⟩
  rw [pow_succ', mul_apply_eq_comp]
  exact op_eq_zero_of_mem_wordSpanLE_zero hm (h d 0 hd)

end Words

end LinearOPE

end VertexAlgebraTools
