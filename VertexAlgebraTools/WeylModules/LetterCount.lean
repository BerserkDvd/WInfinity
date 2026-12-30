module

public import VertexAlgebraTools.WeylModules.Definition

/-!
# The number of letters

Let `D.extend ρ` be a list of operator products with the letters `m_j` (see `WeylModules.Definition`). This file sorts
the vectors of the vertex superalgebra `Voa (D.extend ρ)` by the number of letters.

* `letterPart ρ k` is the span of the words with exactly `k` letters, in arbitrary modes and at arbitrary places, and
  `oneLetter ρ` is the case `k = 1`. It contains the Weyl module (`weyl_le_oneLetter`). Every vector is a sum of vectors
  with a given number of letters (`iSup_letterPart`).
* `op_inl_mem_letterPart`, `op_inr_mem_letterPart`, `transl_mem_letterPart`, `prod_extendHom_mem_letterPart`: the modes
  of the elements of `Voa D` and the translation operator preserve the number of letters, and the modes of a letter
  raise it by one.
* `letterPart_zero_le`, `oneLetter_le`: induction for the vectors without letters and for the vectors with one letter.
* `letterPart_eq_wtSpace`: over a field of characteristic zero the vectors with `k` letters are the eigenvectors with
  the eigenvalue `k` of the operator that counts the letters. So the sum of the spaces `letterPart ρ k` is direct
  (`iSupIndep_letterPart`), and the numbers of letters add up in the products `x₍ₙ₎y` (`prod_mem_letterPart`).

*Proof of the last statements.* The operator products of the list are homogeneous for the number of letters: a field of
`D` and a letter give a combination of letters, and two letters give zero. So the number of letters is a grading of the
algebra (`letterWeight`).
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.LinearOPE

open VertexSuperAlgebra

/-! ### Words with a given number of letters -/

section Count

variable {R G J : Type*} [CommRing R] {D : LinearOPE R G}

/-- The number of the letters `m_j` in a word. -/
def letterCount (l : List ((G ⊕ J) × ℤ)) : ℕ := l.countP fun x => x.1.isRight

/-- The empty word has no letters. -/
@[simp] theorem letterCount_nil : letterCount ([] : List ((G ⊕ J) × ℤ)) = 0 := rfl

/-- A field of `D` does not change the number of letters. -/
@[simp] theorem letterCount_cons_inl (a : G) (m : ℤ) (l : List ((G ⊕ J) × ℤ)) :
    letterCount ((.inl a, m) :: l) = letterCount l := List.countP_cons_of_neg (by simp)

/-- A letter raises the number of letters by one. -/
@[simp] theorem letterCount_cons_inr (j : J) (m : ℤ) (l : List ((G ⊕ J) × ℤ)) :
    letterCount ((.inr j, m) :: l) = letterCount l + 1 := List.countP_cons_of_pos (by simp)

variable (ρ : LetterRep D J)

/-- The span of the words with exactly `k` letters, in arbitrary modes and at arbitrary places. -/
def letterPart (k : ℕ) : Submodule R (D.extend ρ).Voa :=
  Submodule.span R {v | ∃ l, letterCount l = k ∧ v = Voa.word (D.extend ρ) l}

/-- **The space of the vectors with exactly one letter**, in an arbitrary mode and at an arbitrary place of the words.
-/
abbrev oneLetter : Submodule R (D.extend ρ).Voa := letterPart ρ 1

variable {ρ} {k : ℕ}

/-- The modes of the fields of `D` preserve the number of letters. -/
theorem op_inl_mem_letterPart (a : G) (m : ℤ) {v : (D.extend ρ).Voa} (hv : v ∈ letterPart ρ k) :
    Voa.op (D.extend ρ) (.inl a) m v ∈ letterPart ρ k := by
  refine (Submodule.span_le (p := (letterPart ρ k).comap (Voa.op _ (.inl a) m))).mpr ?_ hv
  rintro _ ⟨l, hl, rfl⟩
  exact Submodule.subset_span ⟨(.inl a, m) :: l, by rw [letterCount_cons_inl, hl], rfl⟩

/-- The modes of a letter raise the number of letters by one. -/
theorem op_inr_mem_letterPart (j : J) (m : ℤ) {v : (D.extend ρ).Voa} (hv : v ∈ letterPart ρ k) :
    Voa.op (D.extend ρ) (.inr j) m v ∈ letterPart ρ (k + 1) := by
  refine (Submodule.span_le (p := (letterPart ρ (k + 1)).comap (Voa.op _ (.inr j) m))).mpr ?_ hv
  rintro _ ⟨l, hl, rfl⟩
  exact Submodule.subset_span ⟨(.inr j, m) :: l, by rw [letterCount_cons_inr, hl], rfl⟩

/-- The vacuum contains no letters. -/
theorem vac_mem_letterPart : Voa.vac (D.extend ρ) ∈ letterPart ρ 0 := Submodule.subset_span ⟨[], rfl, rfl⟩

/-- **Induction for the vectors without letters**: a subspace that contains the vacuum and is stable under the modes of
the fields of `D` contains all vectors without letters. -/
theorem letterPart_zero_le {S : Submodule R (D.extend ρ).Voa} (h0 : Voa.vac (D.extend ρ) ∈ S)
    (hS : ∀ a m v, v ∈ S → Voa.op (D.extend ρ) (.inl a) m v ∈ S) : letterPart ρ 0 ≤ S := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨l, hl, rfl⟩
  induction l with
  | nil => exact h0
  | cons x l ih =>
    obtain ⟨a | j, m⟩ := x
    · exact hS a m _ (ih (by rwa [letterCount_cons_inl] at hl))
    · rw [letterCount_cons_inr] at hl; omega

/-- **Induction for the vectors with one letter**: a subspace contains all vectors with one letter, if it contains the
vectors `m_j₍ₙ₎u` with vectors `u` without letters and is stable under the modes of the fields of `D` on the vectors
with one letter. -/
theorem oneLetter_le {S : Submodule R (D.extend ρ).Voa}
    (h0 : ∀ j n, ∀ u ∈ letterPart ρ 0, Voa.op (D.extend ρ) (.inr j) n u ∈ S)
    (hS : ∀ a m, ∀ v ∈ oneLetter ρ, v ∈ S → Voa.op (D.extend ρ) (.inl a) m v ∈ S) : oneLetter ρ ≤ S := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨l, hl, rfl⟩
  induction l with
  | nil => simp at hl
  | cons x l ih =>
    obtain ⟨a | j, m⟩ := x
    · rw [letterCount_cons_inl] at hl
      exact hS a m _ (Submodule.subset_span ⟨l, hl, rfl⟩) (ih hl)
    · rw [letterCount_cons_inr] at hl
      exact h0 j m _ (Submodule.subset_span ⟨l, by omega, rfl⟩)

/-- The vectors of the Weyl module have exactly one letter. -/
theorem weyl_le_oneLetter : weyl ρ ≤ oneLetter ρ :=
  weyl_le ρ (fun j => op_inr_mem_letterPart j (-1) vac_mem_letterPart) fun a m _ _ hv => op_inl_mem_letterPart a m hv

/-- **Every vector is a sum of vectors with a given number of letters.** -/
theorem iSup_letterPart : ⨆ k, letterPart ρ k = ⊤ := by
  rw [eq_top_iff, ← Voa.span_word (D.extend ρ), Submodule.span_le]
  rintro _ ⟨l, -, rfl⟩
  exact Submodule.mem_iSup_of_mem _ (Submodule.subset_span ⟨l, rfl, rfl⟩)

/-- The translation operator preserves the number of letters. -/
theorem transl_mem_letterPart {v : (D.extend ρ).Voa} (hv : v ∈ letterPart ρ k) :
    Voa.transl (D.extend ρ) v ∈ letterPart ρ k := by
  refine (Submodule.span_le (p := (letterPart ρ k).comap (Voa.transl _))).mpr ?_ hv
  rintro _ ⟨l, hl, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap]
  clear hv
  induction l generalizing k with
  | nil => rw [Voa.word_nil, Voa.transl_vac]; exact zero_mem _
  | cons x l ih =>
    -- `T x₍ₘ₎ = x₍ₘ₎ T - m x₍ₘ₋₁₎`
    rw [Voa.word_cons, sub_eq_iff_eq_add.mp (Voa.transl_op (D.extend ρ) x.1 x.2 (Voa.word _ l))]
    obtain ⟨a | j, m⟩ := x
    · rw [letterCount_cons_inl] at hl
      exact add_mem (Submodule.smul_mem _ _ (op_inl_mem_letterPart a _ (Submodule.subset_span ⟨l, hl, rfl⟩)))
        (op_inl_mem_letterPart a m (ih hl))
    · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by rw [letterCount_cons_inr] at hl; omega⟩
      have hl' : letterCount l = k := by rw [letterCount_cons_inr] at hl; omega
      exact add_mem (Submodule.smul_mem _ _ (op_inr_mem_letterPart j _ (Submodule.subset_span ⟨l, hl', rfl⟩)))
        (op_inr_mem_letterPart j m (ih hl'))

variable [Algebra ℚ R]

/-- The modes of the elements of `Voa D` preserve the number of letters. -/
theorem prod_extendHom_mem_letterPart {k : ℕ} (u : D.Voa) (n : ℤ) {v : (D.extend ρ).Voa} (hv : v ∈ letterPart ρ k) :
    prod (𝕜 := R) n (extendHom ρ u) v ∈ letterPart ρ k :=
  (extend_inl_hasOPE ρ).prod_lift_mem (fun a n v hv => by rw [Voa.prod_gen]; exact op_inl_mem_letterPart a n hv) u n hv

/-- The elements of `Voa D` contain no letters. -/
theorem extendHom_mem_letterPart (u : D.Voa) : extendHom ρ u ∈ letterPart ρ 0 := by
  have h := prod_extendHom_mem_letterPart (ρ := ρ) u (-1) (v := vac (𝕜 := R)) vac_mem_letterPart
  rwa [prod_vac_neg_one] at h

end Count

/-! ### The number of letters as an eigenvalue -/

section Weight

variable {R G J : Type*} [CommRing R] {D : LinearOPE R G} (ρ : LetterRep D J)

/-- **The number of letters as a grading**: the fields of `D` and the translation operator have the weight zero, and the
letters have the weight one. -/
def letterWeight : Weight (D.extend ρ) where
  scale := 0
  wt := Sum.elim (fun _ => 0) fun _ => 1
  lin x y z hz := by
    rcases of_mem_support_extend_lin ρ hz with ⟨a, b, rfl, rfl, c, -, rfl⟩ | ⟨a, j, h, i, -, rfl⟩
    · rfl
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  simple := by
    rintro (a | i) (b | j) h
    · exact absurd rfl h
    all_goals rfl
  double := by
    rintro (a | i) (b | j) h
    · exact absurd rfl h
    all_goals rfl

/-- The energy operator for this weight counts the letters of a word. -/
theorem letterWeight_word (l : List ((G ⊕ J) × ℤ)) :
    (letterWeight ρ).energy (Voa.word _ l) = (letterCount l : R) • Voa.word _ l := by
  have hd : ∀ x m, (letterWeight ρ).deg x m = Sum.elim (fun _ => 0) (fun _ => 1) x := by
    rintro (a | j) m <;> simp [Weight.deg, letterWeight]
  have h : wordDeg (letterWeight ρ).deg l = letterCount l := by
    induction l with
    | nil => rfl
    | cons x l ih => obtain ⟨a | j, m⟩ := x <;> simp [hd, ih, add_comm]
  rw [Weight.energy_word, h, Int.cast_natCast]

section Field

variable {K : Type*} [Field K] [CharZero K] {D : LinearOPE K G} (ρ : LetterRep D J)

/-- **The vectors with `k` letters** are the vectors of the weight `k` for this grading, that is, the eigenvectors with
the eigenvalue `k` of the operator that counts the letters. -/
theorem letterPart_eq_wtSpace (k : ℕ) : letterPart ρ k = (letterWeight ρ).wtSpace k := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨l, rfl, rfl⟩
    exact (letterWeight ρ).mem_wtSpace.mpr (letterWeight_word ρ l)
  · rw [Weight.wtSpace_eq_span, Submodule.span_le]
    rintro _ ⟨l, ⟨-, hl⟩, rfl⟩
    by_cases h0 : Voa.word (D.extend ρ) l = 0
    · rw [h0]; exact zero_mem _
    · refine Submodule.subset_span ⟨l, ?_, rfl⟩
      have h1 := letterWeight_word ρ l
      rw [Weight.energy_word, hl, ← sub_eq_zero, ← sub_smul] at h1
      have h2 := sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right h0)
      exact (by exact_mod_cast h2 : k = letterCount l).symm

/-- The sum of the spaces of the vectors with `k` letters is direct. -/
theorem iSupIndep_letterPart : iSupIndep (letterPart ρ) := by
  rw [funext (letterPart_eq_wtSpace ρ)]
  exact (Module.End.eigenspaces_iSupIndep _).comp Nat.cast_injective

/-- The numbers of letters add up in a product `x₍ₙ₎y`. -/
theorem prod_mem_letterPart [Algebra ℚ K] {ρ : LetterRep D J} {k l : ℕ} {x y : (D.extend ρ).Voa}
    (hx : x ∈ letterPart ρ k) (hy : y ∈ letterPart ρ l) (n : ℤ) : prod (𝕜 := K) n x y ∈ letterPart ρ (k + l) := by
  rw [letterPart_eq_wtSpace] at hx hy ⊢
  exact (letterWeight ρ).prod_mem_wtSpace hx hy (by simp [letterWeight])

end Field

end Weight

end VertexAlgebraTools.LinearOPE
