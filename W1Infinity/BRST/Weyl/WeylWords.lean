module

public import W1Infinity.BRST.Weyl.LettersVanishing

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Weyl modules and ranks

Let `D.extend ρ` be a list of linear operator products with letters `m_j`. The Weyl module `weyl ρ` is the span of the
words `a₁₍ₘ₁₎ ⋯ aᵣ₍ₘᵣ₎ m_j` in creation operators, where the `aᵢ` are fields of `D`. Let the fields and the letters have
ranks. An element of the Weyl module whose rank is smaller than `k` is a combination of words of rank smaller than `k`,
but in these words the letter can be at any place and in any mode. This file shows that one can also choose words with
the letter in the mode `-1` at the end.

* `weylSpan D S`: the span of the words `a₁₍ₘ₁₎ ⋯ aᵣ₍ₘᵣ₎ m_j` in creation operators that satisfy a condition `S`.
* `mem_weylSpan_of_mem_rankLT`: **an element of the Weyl module of rank smaller than `k` is a combination of words
  `a₁₍ₘ₁₎ ⋯ aᵣ₍ₘᵣ₎ m_j` of rank smaller than `k`.** `mem_weylSpan_of_mem_degSpan` is the version for the elements of a
  given degree.
* `IsSymbol.mem_weylSpan`, `IsSymbol.exists_weylSpan`: the symbols of these elements are the combinations of the
  monomials `a₁₍ₘ₁₎ ⋯ aᵣ₍ₘᵣ₎ m_j₍₋₁₎` with exactly one letter `m_j`, and with this letter in the mode `-1`.

So one can use induction on the rank for elements of the Weyl module, without leaving the Weyl module. This is necessary
for operators that do not commute with the translation operator `T`, because the projection to the Weyl module
(`weylProj`) contains the operator `T`.

*Proof.* Let `F_k` be the span of the words `a₁₍ₘ₁₎ ⋯ aᵣ₍ₘᵣ₎ m_j` of rank smaller than `k`, and `M_k = ∑ᵢ TⁱF_k`. The
relation `a₍ₘ₎T = Ta₍ₘ₎ + m a₍ₘ₋₁₎` shows that a creation operator `a₍ₘ₎` maps `M_k` to `M_{k+ρ(a)}`. If one moves a
letter in a word to the right end, then the commutators have a lower rank, and `m_j₍₋₁₋ᵢ₎|0⟩ = Tⁱm_j/i!`. So `M_k`
contains all words with one letter whose rank is smaller than `k`. Let `S` be the operator that raises the mode of the
letters by one (`letterShift`). It annihilates the Weyl module, and `[S, T] = 1` on the vectors with one letter. So `TS`
has the eigenvalue `i` on `TⁱF_k`. An element of the Weyl module has the eigenvalue zero. If it belongs to `M_k`, then
it belongs to `F_k`, because the sum of the eigenspaces is direct.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.LinearOPE

open W1Infinity.VOA VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact

/-! ### Words with one letter at the end -/

section Words

variable {R G J : Type*} [CommRing R]

/-- The word `a₁₍ₘ₁₎ ⋯ aᵣ₍ₘᵣ₎ m_j` as a list of operators, with the letter `m_j` in the mode `-1`. -/
def weylList (l : List (G × ℤ)) (j : J) : List ((G ⊕ J) × ℤ) := (l.map fun x => (.inl x.1, x.2)) ++ [(.inr j, -1)]

/-- The operators in the word `a₁₍ₘ₁₎ ⋯ aᵣ₍ₘᵣ₎ m_j` are creation operators, if `mᵢ < 0`. -/
theorem weylList_neg {l : List (G × ℤ)} (hl : ∀ x ∈ l, x.2 < 0) (j : J) : ∀ x ∈ weylList l j, x.2 < 0 := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact hl y hy
  · rw [List.mem_singleton.mp hx]; exact neg_one_lt_zero

/-- **The words with one letter at the end that satisfy a condition**: the span of the words `a₁₍ₘ₁₎ ⋯ aᵣ₍ₘᵣ₎ m_j` in
creation operators that satisfy the condition `S`. The letter `m_j` has the mode `-1`. -/
def weylSpan (D : LinearOPE R (G ⊕ J)) (S : List ((G ⊕ J) × ℤ) → Prop) : Submodule R D.Voa :=
  Submodule.span R {v | ∃ l j, (∀ x ∈ l, x.2 < 0) ∧ S (weylList l j) ∧ v = Voa.word D (weylList l j)}

variable {D : LinearOPE R (G ⊕ J)} {S S' : List ((G ⊕ J) × ℤ) → Prop}

/-- A word that satisfies the condition belongs to the span. -/
theorem word_mem_weylSpan {l : List (G × ℤ)} (hl : ∀ x ∈ l, x.2 < 0) {j : J} (h : S (weylList l j)) :
    Voa.word D (weylList l j) ∈ weylSpan D S := Submodule.subset_span ⟨l, j, hl, h, rfl⟩

/-- A weaker condition defines a larger space. -/
theorem weylSpan_mono (h : ∀ w, S w → S' w) : weylSpan D S ≤ weylSpan D S' :=
  Submodule.span_mono fun _ ⟨l, j, hl, hS, e⟩ => ⟨l, j, hl, h _ hS, e⟩

/-- The creation operators of the fields of `D` on these spaces. -/
theorem creation_mem_weylSpan {a : G} {m : ℤ} (hm : m < 0) (h : ∀ w, S w → S' ((.inl a, m) :: w)) {v : D.Voa}
    (hv : v ∈ weylSpan D S) : Voa.op D (.inl a) m v ∈ weylSpan D S' := by
  refine (Submodule.span_le (p := (weylSpan D S').comap (Voa.op D (.inl a) m))).mpr ?_ hv
  rintro _ ⟨l, j, hl, hS, rfl⟩
  exact word_mem_weylSpan (l := (a, m) :: l) (List.forall_mem_cons.mpr ⟨hm, hl⟩) (h _ hS)

/-- These spaces are contained in the Weyl module. -/
theorem weylSpan_le_weyl {D : LinearOPE R G} (ρ : LetterRep D J) : weylSpan (D.extend ρ) S ≤ weyl ρ :=
  Submodule.span_mono fun _ ⟨l, j, hl, _, e⟩ => ⟨l, j, hl, e⟩

/-- The words of rank smaller than `k` are vectors of rank smaller than `k`. -/
theorem weylSpan_le_rankLT {r : G ⊕ J → ℕ} {k : ℕ} : weylSpan D (fun w => wordRank r w < k ∧ S w) ≤ rankLT D r k :=
  Submodule.span_le.mpr fun _ ⟨_, j, hl, h, e⟩ => e ▸ word_mem_rankLT (weylList_neg hl j) h.1

/-- The words of the degree `e` are vectors of the degree `e`. -/
theorem weylSpan_le_degSpan {g : G ⊕ J → ℤ} {e : ℤ} :
    weylSpan D (fun w => S w ∧ (w.map fun x => g x.1).sum = e) ≤ degSpan D g e :=
  Submodule.span_le.mpr fun _ ⟨_, j, hl, h, e⟩ => Submodule.subset_span ⟨_, weylList_neg hl j, h.2, e⟩

/-- A word without letters `m_j` is a word in the fields of `D`. -/
private theorem exists_eq_map_of_letterCount {l : List ((G ⊕ J) × ℤ)} (h : letterCount l = 0) :
    ∃ l' : List (G × ℤ), l = l'.map fun x => ((.inl x.1 : G ⊕ J), x.2) := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons x l ih =>
    obtain ⟨a | j, m⟩ := x
    · rw [letterCount_cons_inl] at h
      obtain ⟨l', rfl⟩ := ih h
      exact ⟨(a, m) :: l', rfl⟩
    · rw [letterCount_cons_inr] at h
      exact absurd h (Nat.succ_ne_zero _)

end Words

/-! ### Elements of the Weyl module of a given rank -/

variable {K G J : Type*} [Field K] [Algebra ℚ K] {D : LinearOPE K G} {ρ : LetterRep D J} {r : G ⊕ J → ℕ}

/-- **The elements of the Weyl module of rank smaller than `k`** are combinations of words `a₁₍ₘ₁₎ ⋯ aᵣ₍ₘᵣ₎ m_j` of rank
smaller than `k`, with the letter in the mode `-1` at the end. -/
theorem mem_weylSpan_of_mem_rankLT (hr : IsRank (D.extend ρ) r) {k : ℕ} {v : (D.extend ρ).Voa} (hv : v ∈ weyl ρ)
    (hk : v ∈ rankLT (D.extend ρ) r k) : v ∈ weylSpan (D.extend ρ) fun w => wordRank r w < k := by
  have : CharZero K := algebraRat.charZero K
  set T := Voa.transl (D.extend ρ) with hTdef
  let F : ℕ → Submodule K (D.extend ρ).Voa := fun k => weylSpan (D.extend ρ) fun w => wordRank r w < k
  let M : ℕ → Submodule K (D.extend ρ).Voa := fun k => ⨆ i : ℕ, (F k).map (T ^ i)
  have hF : ∀ {k l}, k ≤ l → F k ≤ F l := fun h => weylSpan_mono fun _ h1 => h1.trans_le h
  have hM : ∀ {k l}, k ≤ l → M k ≤ M l := fun h => iSup_mono fun i => Submodule.map_mono (hF h)
  have hT : ∀ k, ∀ v ∈ M k, T v ∈ M k := fun k v hv => by
    refine (iSup_le fun i => ?_ : M k ≤ (M k).comap T) hv
    rintro _ ⟨w, hw, rfl⟩
    exact Submodule.mem_iSup_of_mem (i + 1) ⟨w, hw, by rw [pow_succ', mul_apply_eq_comp]⟩
  -- the creation operators of the fields of `D`
  have hop : ∀ a m, m < 0 → ∀ k, ∀ v ∈ M k, Voa.op _ (.inl a) m v ∈ M (r (.inl a) + k) := fun a m hm k v hv => by
    refine (iSup_le fun i => ?_ : M k ≤ (M (r (.inl a) + k)).comap (Voa.op _ (.inl a) m)) hv
    rintro _ ⟨w, hw, rfl⟩
    rw [Submodule.mem_comap]
    induction i generalizing m with
    | zero =>
      refine Submodule.mem_iSup_of_mem 0 ⟨_, creation_mem_weylSpan hm (fun w hw => ?_) hw, rfl⟩
      rw [wordRank_cons]; exact Nat.add_lt_add_left hw _
    | succ i ih =>
      have h := Voa.transl_op (D.extend ρ) (.inl a) m ((T ^ i) w)
      have e : Voa.op _ (.inl a) m ((T ^ (i + 1)) w) =
          T (Voa.op _ (.inl a) m ((T ^ i) w)) + (m : K) • Voa.op _ (.inl a) (m - 1) ((T ^ i) w) := by
        rw [pow_succ', mul_apply_eq_comp]
        linear_combination (norm := module) -h
      rw [e]
      exact add_mem (hT _ _ (ih m hm)) (Submodule.smul_mem _ _ (ih (m - 1) (by omega)))
  -- the vectors `m_j₍ₙ₎|0⟩`
  have hvac : ∀ j n, n < 0 → Voa.op (D.extend ρ) (.inr j) n (Voa.vac _) ∈ M (r (.inr j) + 1) := fun j n hn => by
    obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = -1 - i := ⟨(-1 - n).toNat, by omega⟩
    clear hn
    induction i with
    | zero =>
      refine Submodule.mem_iSup_of_mem 0 ⟨_, word_mem_weylSpan (l := []) (by simp) (j := j) ?_, by simp [weylList]⟩
      simp [weylList]
    | succ i ih =>
      have h := Voa.transl_op (D.extend ρ) (.inr j) (-1 - (i : ℤ)) (Voa.vac _)
      rw [Voa.transl_vac, map_zero, sub_zero] at h
      have hu : IsUnit (-((-1 - (i : ℤ) : ℤ) : K)) := by rw [← Int.cast_neg]; exact isUnit_intCast (by omega)
      obtain ⟨c, hc⟩ := hu.exists_left_inv
      have h2 := Submodule.smul_mem _ c (h ▸ hT _ _ ih)
      rw [smul_smul, hc, one_smul] at h2
      rwa [show (-1 : ℤ) - ((i + 1 : ℕ) : ℤ) = -1 - i - 1 by push_cast; ring]
  -- a letter on the left side of a word can be moved to the right end
  have hj : ∀ l : List (G × ℤ), (∀ x ∈ l, x.2 < 0) → ∀ j n, n < 0 →
      Voa.op (D.extend ρ) (.inr j) n (Voa.word _ (l.map fun x => (.inl x.1, x.2))) ∈
        M (r (.inr j) + wordRank r (l.map fun x => ((.inl x.1 : G ⊕ J), x.2)) + 1) := by
    intro l
    induction l with
    | nil => exact fun _ j n hn => hvac j n hn
    | cons x l ih =>
      intro hl j n hn
      obtain ⟨hx, hl'⟩ := List.forall_mem_cons.mp hl
      have h0 : (D.extend ρ).const (.inr j) (.inl x.1) n x.2 = 0 := by simp [LinearOPE.const, LinearOPE.extend]
      rw [List.map_cons, Voa.word_cons, Voa.op_op, h0, zero_smul, add_zero, wordRank_cons]
      refine add_mem (Submodule.smul_mem _ _ (hM (by dsimp only; omega) (hop _ _ hx _ _ (ih hl' j n hn)))) ?_
      rw [Finsupp.linearCombination_apply]
      refine Submodule.finsuppSum_mem _ _ _ _ fun c hc => Submodule.smul_mem _ _ ?_
      have hc' := Finsupp.mem_support_iff.mpr hc
      have h1 := hr.lin _ _ c hc'
      rcases of_mem_support_extend_lin ρ hc' with ⟨_, _, h, -⟩ | ⟨_, _, -, i, -, rfl⟩
      · exact absurd h Sum.inr_ne_inl
      · exact hM (by dsimp only at h1 ⊢; omega) (ih hl' i _ (by dsimp only; omega))
  -- the words with one letter
  have hw : ∀ l : List ((G ⊕ J) × ℤ), (∀ x ∈ l, x.2 < 0) → letterCount l = 1 →
      Voa.word (D.extend ρ) l ∈ M (wordRank r l + 1) := by
    intro l
    induction l with
    | nil => intro _ h; simp at h
    | cons x l ih =>
      intro hl h
      obtain ⟨hx, hl'⟩ := List.forall_mem_cons.mp hl
      obtain ⟨a | j, m⟩ := x
      · rw [letterCount_cons_inl] at h
        rw [Voa.word_cons, wordRank_cons, add_assoc]
        exact hop a m hx _ _ (ih hl' h)
      · rw [letterCount_cons_inr] at h
        obtain ⟨l', rfl⟩ := exists_eq_map_of_letterCount (Nat.succ_injective h)
        rw [Voa.word_cons, wordRank_cons]
        exact hj l' (fun x hx => hl' _ (List.mem_map_of_mem hx)) j m hx
  -- so the space `M k` contains `v`
  have hv1 : v ∈ M k := by
    let S : ℕ → Submodule K (D.extend ρ).Voa := fun i => Submodule.span K {v | ∃ l : List ((G ⊕ J) × ℤ),
      (∀ x ∈ l, x.2 < 0) ∧ letterCount l = i ∧ wordRank r l < k ∧ v = Voa.word _ l}
    have h1 : v ∈ S 1 := by
      refine mem_of_mem_iSup_of_le (iSupIndep_letterPart ρ) (S := S) (fun i => ?_) ?_ (weyl_le_oneLetter hv)
      · refine Submodule.span_mono ?_
        rintro _ ⟨l, -, h1, -, rfl⟩
        exact ⟨l, h1, rfl⟩
      · refine (Submodule.span_le (p := ⨆ i, S i)).mpr ?_ hk
        rintro _ ⟨l, h1, h2, rfl⟩
        exact Submodule.mem_iSup_of_mem _ (Submodule.subset_span ⟨l, h1, rfl, h2, rfl⟩)
    refine (Submodule.span_le (p := M k)).mpr ?_ h1
    rintro _ ⟨l, h1, h2, h3, rfl⟩
    exact hM h3 (hw l h1 h2)
  -- the space `TⁱF_k` consists of eigenvectors of `T ∘ letterShift` with the eigenvalue `i`
  have h1 : v ∈ (F k).map (T ^ 0) := by
    refine mem_of_mem_iSup_of_le (S := fun i : ℕ => (F k).map (T ^ i))
      ((Module.End.eigenspaces_iSupIndep (T ∘ₗ letterShift ρ)).comp (Nat.cast_injective (R := K))) (fun i => ?_) hv1
      (Module.End.mem_eigenspace_iff.mpr ?_)
    · rintro _ ⟨w, hw, rfl⟩
      have hw : w ∈ weyl ρ := weylSpan_le_weyl ρ hw
      have h2 : ∀ i, (T ^ i) w ∈ oneLetter ρ := fun i => by
        induction i with
        | zero => exact weyl_le_oneLetter hw
        | succ i ih => rw [pow_succ', mul_apply_eq_comp]; exact transl_mem_letterPart ih
      refine Module.End.mem_eigenspace_iff.mpr ?_
      change T (letterShift ρ ((T ^ i) w)) = (i : K) • (T ^ i) w
      induction i with
      | zero => rw [pow_zero]; change T (letterShift ρ w) = _; rw [letterShift_of_mem_weyl hw]; simp
      | succ i ih =>
        rw [pow_succ', mul_apply_eq_comp, letterShift_transl (h2 i), map_add, ih, map_smul, Nat.cast_succ, add_smul,
          one_smul]
    · change T (letterShift ρ v) = _
      rw [letterShift_of_mem_weyl hv]; simp
  obtain ⟨w, hw, rfl⟩ := h1
  exact hw

/-- **The elements of the Weyl module of rank smaller than `k` and of the degree `e`** are combinations of words
`a₁₍ₘ₁₎ ⋯ aᵣ₍ₘᵣ₎ m_j` of rank smaller than `k` and of the degree `e`, with the letter in the mode `-1` at the end. The
degree has to be compatible with the operator products. -/
theorem mem_weylSpan_of_mem_degSpan (hr : IsRank (D.extend ρ) r) {g : G ⊕ J → ℤ}
    (hg : ModeAlg.IsDegree K (D.extend ρ) fun a _ => ((g a : ℤ) : K)) {k : ℕ} {e : ℤ} {v : (D.extend ρ).Voa}
    (hv : v ∈ weyl ρ) (hk : v ∈ rankLT (D.extend ρ) r k) (he : v ∈ degSpan (D.extend ρ) g e) :
    v ∈ weylSpan (D.extend ρ) fun w => wordRank r w < k ∧ (w.map fun x => g x.1).sum = e := by
  let S : ℤ → Submodule K (D.extend ρ).Voa := fun e =>
    weylSpan (D.extend ρ) fun w => wordRank r w < k ∧ (w.map fun x => g x.1).sum = e
  refine mem_of_mem_iSup_of_le (iSupIndep_degSpan hg) (S := S) (fun e => weylSpan_le_degSpan) ?_ he
  refine (Submodule.span_le (p := ⨆ e, S e)).mpr ?_ (mem_weylSpan_of_mem_rankLT hr hv hk)
  rintro _ ⟨l, j, hl, h, rfl⟩
  exact Submodule.mem_iSup_of_mem _ (word_mem_weylSpan hl ⟨h, rfl⟩)

/-! ### Symbols -/

variable {S : List ((G ⊕ J) × ℤ) → Prop} {σ : ℕ → (D.extend ρ).Voa →ₗ[K] SymbolAlgebra K (D.extend ρ).par}

/-- **The symbol of rank `k`** of a combination of words `a₁₍ₘ₁₎ ⋯ aᵣ₍ₘᵣ₎ m_j` of rank `≤ k` is a combination of the
monomials of this form of rank `k`. A condition `S` on the words is preserved. -/
theorem IsSymbol.mem_weylSpan (hσ : IsSymbol (D.extend ρ) r σ) {k : ℕ} {v : (D.extend ρ).Voa}
    (hv : v ∈ weylSpan (D.extend ρ) fun w => wordRank r w < k + 1 ∧ S w) :
    σ k v ∈ weylSpan (commOPE K (D.extend ρ).par) fun w => wordRank r w = k ∧ S w := by
  refine (Submodule.span_le (p := (weylSpan (commOPE K (D.extend ρ).par) fun w => wordRank r w = k ∧ S w).comap
    (σ k))).mpr ?_ hv
  rintro _ ⟨l, j, hl, ⟨h1, h2⟩, rfl⟩
  have hl' := weylList_neg hl j
  rw [SetLike.mem_coe, Submodule.mem_comap]
  rcases (Nat.lt_succ_iff.mp h1).lt_or_eq with h | rfl
  · rw [hσ.low k _ (word_mem_rankLT hl' h)]; exact zero_mem _
  · rw [hσ.word _ hl']; exact word_mem_weylSpan hl ⟨rfl, h2⟩

/-- **Lifts of symbols.** Every combination of monomials `a₁₍ₘ₁₎ ⋯ aᵣ₍ₘᵣ₎ m_j₍₋₁₎` of rank `k` is the symbol of an
element of the Weyl module of rank `≤ k`. A condition `S` on the words is preserved. -/
theorem IsSymbol.exists_weylSpan (hσ : IsSymbol (D.extend ρ) r σ) {k : ℕ} {s : SymbolAlgebra K (D.extend ρ).par}
    (hs : s ∈ weylSpan (commOPE K (D.extend ρ).par) fun w => wordRank r w = k ∧ S w) :
    ∃ v ∈ weylSpan (D.extend ρ) (fun w => wordRank r w < k + 1 ∧ S w), σ k v = s := by
  refine (Submodule.span_le (p := (weylSpan (D.extend ρ) fun w => wordRank r w < k + 1 ∧ S w).map (σ k))).mpr ?_ hs
  rintro _ ⟨l, j, hl, ⟨rfl, h2⟩, rfl⟩
  exact ⟨_, word_mem_weylSpan hl ⟨Nat.lt_succ_self _, h2⟩, hσ.word _ (weylList_neg hl j)⟩

end W1Infinity.BRST.LinearOPE
