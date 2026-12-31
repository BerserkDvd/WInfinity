module

public import W1Infinity.BRST.SpectralFlow.Twist.TwistColumns
public import W1Infinity.BRST.SpectralFlow.Twist.TwistLowest

import W1Infinity.BRST.LineOperators.Columns.WeylWeights
import W1Infinity.BRST.SpectralFlow.Twist.TwistCrossWords

/-!
# Normal words and the projection to the last column

Let `ρ` be a representation of `𝔤𝔩(M+n|L)` and `V` the affine algebra of `𝔭` with the letters of `ρ`, with the basis of
the normal words for an order of the letters in which the creation operators come first. For `n + 1` columns let
`pr : ρ → ρ₁ ⊗ ρ₂` be a letter split for the last column and the other columns, and `splitNeg : V → V₁ ⊗ V₂` the
projection to the affine algebras of the two groups of columns with the letters of `ρ₁` and of `ρ₂`. This file collects
the statements on these words that the case of the lowest degree in `TwistLastLowest` and the projection of the lowest
vector in `TwistDiagonalLast` use.

* `exists_diagOp_basis`, `coord_diagOp`: **the zero modes of the diagonal currents are diagonal in the basis of the
  normal words**, and the coordinate at a normal word `u` of `diagOp y v` is the eigenvalue of `u` times the coordinate
  of `v`.
* `exists_weylLetters_of_coord_ne_zero`: **the coordinates of a vector of the Weyl module live on the normal words
  `b m_j`**, with one letter at the end.
* `diagOp_negWordOp_letterVec`, `deg_eq_zero_of_eigen_eq`: the word `b m_j` has the degree
  `letterCol j - ∑_{x ∈ b} deg x`; if this is the lowest degree `k₀` of the letters, then all letters of `b` have the
  degree zero and `m_j` has the degree `k₀`.
* `weylWord`, `basis_weylWord`, `coord_weylWord`: the normal word `b m_j` of a word `b` in PBW order, and the
  coordinates of the words `b' m_j'` at it.
* `lastLetterInl`, `lastLetterInr`, `lastProjInl`, `lastProjInr`: **the letters of the two groups** as letters of all
  columns, and the letter of a group that a letter of all columns comes from; `mem_range_lastLetter`: a letter of the
  degree zero belongs to one of the two groups.
* `eq_of_filterMap_lastProj`: **a word in PBW order in letters of the degree zero is determined by its letters of the
  two groups**, which are in PBW order (`isPBWWord_filterMap_lastProjInl`, `isPBWWord_filterMap_lastProjInr`).
* `twistLetter_castSucc`: the letters of the twist of all columns are the letters of the twist of the other columns.
* `splitWordOp`, `splitNeg_negWordOp`, `exists_splitWordOp_letterVec`: **the projection of a word in letters of the
  degree zero**, applied to a pair of letters, is up to a nonzero factor the tensor product of the words of the two
  groups applied to the letters.
* `splitNeg_diagOp`: **the projection is graded** for the degrees `∑_r col(r) Ê_rr₍₀₎`.
* `mul'_map_eigen`: a product of two eigenfunctionals is an eigenfunctional of the sum of the operators.
* `pr_op_eq_zero`: the kernel of `pr` is stable under the matrix units of degree `≤ 0`.
* `splitNeg_functional_eq_zero`: **`π(x) ∈ A₁ ⊗ R₊A'` on the representatives**, where `π = lastBase` is the projection
  of the reductions and `R₊A'` the span of the images of the operators `e_{u,m}` of the twist on the reduction of the
  other columns: every linear functional on `V₁ ⊗ V₂` that vanishes on the vectors `a ⊗ e_j b` vanishes on `splitNeg x`.

*Proofs.* A normal word is a word of modes applied to the vacuum, so it is a weight vector of the diagonal currents
(`diagOp_of_mem_rowWeight`), and the coordinate at it is an eigenfunctional. The Weyl module is spanned by the words in
PBW order in the creation operators applied to the letters `m_j` (`free_letters_weyl`), and in an order in which the
creation operators come before the letters these are normal words (`isNormal_weylLetters_iff`). The letters of the
currents do not lower the degree, so in a word `b m_j` of the lowest degree `k₀` all letters of `b` have the degree
zero. A letter of the degree zero has both indices in the last column or both in the other columns, so a word in such
letters is a permutation of the concatenation of its letters of the two groups (`perm_filterMap_lastProj`), and two
words in PBW order that are permutations of each other are equal. The projection maps the currents of the two groups
to `X ⊗ 1` and `1 ⊗ Y` (`ColumnSplit.splitNeg_neg_inl`, `ColumnSplit.splitNeg_neg_inr`), and a mode of `1 ⊗ Y` passes
the first factor with the sign of the exchange of the two parities.

*Proof of `splitNeg_functional_eq_zero`.* The isomorphisms `v ↦ [v]` of the closed vectors of the two groups and of
their reductions carry `e_j` on `A'` to the letter `e_j` on the closed vectors (`towerE_closedFlowClass`), and the
projection of the class of `x` is the class of `lastSplit x`, whose image in `V₁ ⊗ V₂` is `splitNeg x`. So a functional
`ψ` as above, composed with these maps, vanishes on the images of the operators `1 ⊗ e_j` of `A₁ ⊗ A'`
(`towerE_map_inr_tmul`).
-/

@[expose] public section

noncomputable section

universe u

namespace W1Infinity.BRST.Hook

open VertexAlgebraTools VertexSuperAlgebra LinearOPE
open Module.End (eigenspace mem_eigenspace_iff)
open scoped TensorProduct

variable {K : Type u} [Field K] [Algebra ℚ K] {I I₀ J J₁ J₂ : Type} [Fintype I] [DecidableEq I] [Fintype I₀]
  [DecidableEq I₀] [IsEmpty I₀] {p : I → Parity} {p₀ : I₀ → Parity}

/-! ### Words and their coordinates -/

section Words

variable {n : ℕ} {q : Fin n} {Ψ : K} {ρ : GlRep K (rowParity (n := n) p) J}

/-- Every word of operators applied to the vacuum is a vector of a weight. -/
private theorem word_mem_rowWeight (l : List ((Neg I q ⊕ J) × ℤ)) :
    Voa.word ((negOPE p q Ψ).extend (negRep q Ψ ρ)) l ∈
      rowWeight (negIncl q Ψ ρ) fun r => (l.map fun y => genRowWt K q ρ r y.1).sum := by
  rw [mem_rowWeight]
  intro r
  induction l with
  | nil =>
    rw [Voa.word_nil, ← Voa.vac_eq, prod_vac_nonneg _ _ le_rfl, List.map_nil, List.sum_nil, Int.cast_zero,
      zero_smul]
  | cons y l ih =>
    rw [Voa.word_cons, prod_neg_op, ih, map_smul, ← add_smul, List.map_cons, List.sum_cons, Int.cast_add, add_comm]

variable [LinearOrder (LinearOPE.Letter (Neg I q ⊕ J))] [CreationFirst (Neg I q ⊕ J)]
  (hD : IsLie ((negOPE p q Ψ).extend (negRep q Ψ ρ)))

/-- **The zero modes of the diagonal currents are diagonal in the basis of the normal words.** -/
theorem exists_diagOp_basis (y : Row n I → K) (u : NormalWord hD) :
    ∃ μ : K, diagOp (negIncl q Ψ ρ) y (basis hD u) = μ • basis hD u := by
  rw [basis_apply, lword_eq_word]
  exact ⟨_, diagOp_of_mem_rowWeight _ y (word_mem_rowWeight _)⟩

/-- **The coordinates of the zero mode of a diagonal current**: the coordinate at a normal word `u` of `diagOp y v` is
the eigenvalue of `u` times the coordinate of `v`. -/
theorem coord_diagOp (y : Row n I → K) (u : NormalWord hD) {μ : K}
    (hu : diagOp (negIncl q Ψ ρ) y (basis hD u) = μ • basis hD u) (v : NegExt q Ψ ρ) :
    (basis hD).coord u (diagOp (negIncl q Ψ ρ) y v) = μ * (basis hD).coord u v := by
  classical
  have h1 : (basis hD).coord u ∘ₗ diagOp (negIncl q Ψ ρ) y = μ • (basis hD).coord u := (basis hD).ext fun u' => by
    obtain ⟨μ', hμ'⟩ := exists_diagOp_basis hD y u'
    rw [LinearMap.comp_apply, hμ', map_smul, LinearMap.smul_apply, Module.Basis.coord_apply,
      Module.Basis.repr_self, smul_eq_mul, smul_eq_mul]
    by_cases e : u' = u
    · subst e
      have h2 : (μ' - μ) • basis hD u' = 0 := by rw [sub_smul, ← hμ', ← hu, sub_self]
      rw [smul_eq_zero, sub_eq_zero] at h2
      rcases h2 with h2 | h2
      · rw [h2]
      · exact absurd h2 ((basis hD).ne_zero u')
    · simp [e]
  exact LinearMap.congr_fun h1 v

omit [Algebra ℚ K] in
/-- The creation letters are closed under the brackets. -/
theorem isLetterSubalgebra_creation : IsLetterSubalgebra (negOPE p q Ψ) {y : Neg I q × ℤ | y.2 < 0} where
  neg _ hx := hx
  lin x hx y hy _ _ := show x.2 + y.2 < 0 from add_neg hx hy

/-- **The coordinates of a vector of the Weyl module live on the normal words with one letter at the end**, for an
order in which all creation operators are ordered by `lt` and come before the letters `m_j₍₋₁₎`. -/
theorem exists_weylLetters_of_coord_ne_zero {γ : Type*} [LinearOrder γ] {g₀ : LinearOPE.Letter (Neg I q ⊕ J) → γ}
    {lt : Neg I q × ℤ → Neg I q × ℤ → Prop} [IsStrictTotalOrder (Neg I q × ℤ) lt]
    (hS : IsSplitOrder {y : Neg I q × ℤ | y.2 < 0} lt g₀) {v : NegExt q Ψ ρ} (hv : v ∈ weyl (negRep q Ψ ρ))
    {u : NormalWord hD} (hu : (basis hD).coord u v ≠ 0) :
    ∃ (b : List (Neg I q × ℤ)) (j : J), u.1 = weylLetters b j ∧ IsPBWWord (negOPE p q Ψ) lt b := by
  classical
  obtain ⟨W, hW, hb⟩ := free_letters_weyl (ρ := negRep q Ψ ρ) (negOPE_isLie p q Ψ)
    (isLetterSubalgebra_creation (p := p) (q := q) (Ψ := Ψ))
  obtain ⟨-, hsp⟩ := hb lt
  let S : Set (NormalWord hD) :=
    {u | ∃ (b : List (Neg I q × ℤ)) (j : J), u.1 = weylLetters b j ∧ IsPBWWord (negOPE p q Ψ) lt b}
  have hle : weyl (negRep q Ψ ρ) ≤ Submodule.span K (basis hD '' S) := by
    rw [← hsp, Submodule.span_le]
    rintro _ ⟨bw, rfl⟩
    have hc : bw.2.1.1 = [] := List.eq_nil_iff_forall_not_mem.mpr fun y hy =>
      (hW _ bw.2.2 y hy).2 (hW _ bw.2.2 y hy).1
    have hneg : ∀ y ∈ bw.1.1, y.2 < 0 := bw.1.2.1
    let uN : NormalWord hD := ⟨weylLetters bw.1.1 bw.2.1.2, fun z hz => by
      rcases List.mem_append.mp hz with hz | hz
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
        exact hneg y hy
      · rw [List.mem_singleton.mp hz]
        exact neg_one_lt_zero,
      (isNormal_weylLetters_iff (negOPE_isLie p q Ψ) hS hneg _).mpr
        ⟨bw.1.1, [], (List.append_nil _).symm, bw.1.2.1, bw.1.2.2, by simp, List.isChain_nil⟩⟩
    refine Submodule.subset_span ⟨uN, ⟨bw.1.1, bw.2.1.2, rfl, bw.1.2.2⟩, ?_⟩
    rw [basis_apply, ← word_weylList_eq]
    change _ = Voa.word _ (weylList (bw.1.1 ++ bw.2.1.1) bw.2.1.2)
    rw [hc, List.append_nil]
  exact (Module.Basis.mem_span_image (basis hD)).mp (hle hv) (Finsupp.mem_support_iff.mpr hu)

omit [LinearOrder (LinearOPE.Letter (Neg I q ⊕ J))] [CreationFirst (Neg I q ⊕ J)] in
/-- **The zero mode of a diagonal current on the words `c m_j`**: the eigenvalue is
`∑_r y_r wt_j(r) + ∑_{x ∈ c} (y_{x₁} - y_{x₂})`. -/
theorem diagOp_negWordOp_letterVec (y : Row n I → K) (b : List (Neg I q × ℤ)) (j : J) :
    diagOp (negIncl q Ψ ρ) y (negWordOp q Ψ ρ b (letterVec (negRep q Ψ ρ) j)) =
      ((∑ r, y r * (ρ.wt j r : K)) + (b.map fun x => y x.1.1.1 - y x.1.1.2).sum) •
        negWordOp q Ψ ρ b (letterVec (negRep q Ψ ρ) j) :=
  negWordOp_eigen (diagOp (negIncl q Ψ ρ) y) (fun x => y x.1.1.1 - y x.1.1.2) (fun j => ∑ r, y r * (ρ.wt j r : K))
    (fun x m v => by rw [op_inl_eq, op_inl_eq, diagOp_neg]) (fun j => diagOp_letterVec q Ψ ρ y j) j b

omit [LinearOrder (LinearOPE.Letter (Neg I q ⊕ J))] [CreationFirst (Neg I q ⊕ J)] in
/-- **The words of the lowest degree**: if the degree `letterCol j + ∑_{x ∈ c} (col x₁ - col x₂)` of a word `c m_j` is
the lowest degree `k₀` of the letters, then all letters of `c` have the degree zero and `m_j` has the degree `k₀`. -/
theorem deg_eq_zero_of_eigen_eq {k₀ : ℤ} (hmin : ∀ j, k₀ ≤ letterCol q ρ j) {b : List (Neg I q × ℤ)} {j : J}
    (h : (∑ r, ((col q r : ℕ) : K) * (ρ.wt j r : K)) +
      (b.map fun x => ((col q x.1.1.1 : ℕ) : K) - ((col q x.1.1.2 : ℕ) : K)).sum = (k₀ : K)) :
    (∀ x ∈ b, deg q x.1.1 = 0) ∧ letterCol q ρ j = k₀ := by
  have : CharZero K := algebraRat.charZero K
  have e : ((letterCol q ρ j + (b.map fun x => -deg q x.1.1).sum : ℤ) : K) = (k₀ : K) := by
    rw [← h]
    push_cast [letterCol, deg, List.map_map]
    congr 1
    congr 1
    refine List.map_congr_left fun x _ => ?_
    simp only [Function.comp_apply]
    push_cast
    ring
  have e' := Int.cast_injective e
  have hnn : ∀ z ∈ b.map fun x => -deg q x.1.1, 0 ≤ z := fun z hz => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hz
    have := x.1.2
    omega
  have h0 : (b.map fun x => -deg q x.1.1).sum = 0 := by
    have := List.sum_nonneg hnn
    have := hmin j
    omega
  refine ⟨fun x hx => ?_, by omega⟩
  have h1 := List.single_le_sum hnn _ (List.mem_map_of_mem hx)
  have h2 := x.1.2
  omega

section WeylWord

variable {γ : Type*} [LinearOrder γ] {g₀ : LinearOPE.Letter (Neg I q ⊕ J) → γ}
  {lt : Neg I q × ℤ → Neg I q × ℤ → Prop} [IsStrictTotalOrder (Neg I q × ℤ) lt]
  (hS : IsSplitOrder {y : Neg I q × ℤ | y.2 < 0} lt g₀)

/-- **The normal word `b m_j`** for a word `b` of creation letters in PBW order. -/
def weylWord {b : List (Neg I q × ℤ)} (hb : ∀ y ∈ b, y.2 < 0) (hp : IsPBWWord (negOPE p q Ψ) lt b) (j : J) :
    NormalWord hD :=
  ⟨weylLetters b j, fun z hz => by
    rcases List.mem_append.mp hz with hz | hz
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
      exact hb y hy
    · rw [List.mem_singleton.mp hz]
      exact neg_one_lt_zero,
    (isNormal_weylLetters_iff (negOPE_isLie p q Ψ) hS hb j).mpr
      ⟨b, [], (List.append_nil _).symm, hb, hp, by simp, List.isChain_nil⟩⟩

/-- The basis vector of the normal word `b m_j` is the word `b` applied to the letter `m_j`. -/
theorem basis_weylWord {b : List (Neg I q × ℤ)} (hb : ∀ y ∈ b, y.2 < 0) (hp : IsPBWWord (negOPE p q Ψ) lt b)
    (j : J) : basis hD (weylWord hD hS hb hp j) = negWordOp q Ψ ρ b (letterVec (negRep q Ψ ρ) j) := by
  rw [basis_apply hD, ← word_weylList_eq_negWordOp, word_weylList_eq]
  rfl

open Classical in
/-- The coordinates of the words `b' m_j'` at the normal word `b m_j`. -/
theorem coord_weylWord {b b' : List (Neg I q × ℤ)} (hb : ∀ y ∈ b, y.2 < 0) (hp : IsPBWWord (negOPE p q Ψ) lt b)
    (j : J) (hb' : ∀ y ∈ b', y.2 < 0) (hp' : IsPBWWord (negOPE p q Ψ) lt b') (j' : J) :
    (basis hD).coord (weylWord hD hS hb hp j) (negWordOp q Ψ ρ b' (letterVec (negRep q Ψ ρ) j')) =
      if b' = b ∧ j' = j then 1 else 0 := by
  classical
  rw [← basis_weylWord hD hS hb' hp' j', Module.Basis.coord_apply, Module.Basis.repr_self]
  by_cases e : b' = b ∧ j' = j
  · obtain ⟨rfl, rfl⟩ := e
    rw [Finsupp.single_eq_same, ite_eq_left ⟨rfl, rfl⟩]
  · rw [ite_eq_right e]
    refine Finsupp.single_eq_of_ne fun e' => e ?_
    have e'' := weylLetters_injective (show (fun x : List (Neg I q × ℤ) × J => weylLetters x.1 x.2) (b', j') =
      (fun x : List (Neg I q × ℤ) × J => weylLetters x.1 x.2) (b, j) from congrArg Subtype.val e'.symm)
    exact Prod.mk.inj e''

end WeylWord

end Words

/-! ### The letters of the two groups -/

section SplitLetters

variable {n : ℕ} (q : Fin n)

variable (p p₀) in
/-- **The creation letters of the last column as letters of all columns.** -/
def lastLetterInl (y : Neg I₀ (0 : Fin 1) × ℤ) : Neg I q.castSucc × ℤ :=
  (⟨((ColumnSplit.last p p₀ q).rows (.inl y.1.1.1), (ColumnSplit.last p p₀ q).rows (.inl y.1.1.2)),
    ((ColumnSplit.last p p₀ q).deg_inl _ _).trans_le y.1.2⟩, y.2)

variable (p p₀) in
/-- **The creation letters of the other columns as letters of all columns.** -/
def lastLetterInr (y : Neg I q × ℤ) : Neg I q.castSucc × ℤ :=
  (⟨((ColumnSplit.last p p₀ q).rows (.inr y.1.1.1), (ColumnSplit.last p p₀ q).rows (.inr y.1.1.2)),
    ((ColumnSplit.last p p₀ q).deg_inr _ _).trans_le y.1.2⟩, y.2)

omit [Fintype I] [DecidableEq I] [Fintype I₀] [DecidableEq I₀] in
/-- The letters of the last column are different as letters of all columns. -/
theorem lastLetterInl_injective : Function.Injective (lastLetterInl p p₀ q) := by
  rintro ⟨⟨⟨r, s⟩, hrs⟩, m⟩ ⟨⟨⟨r', s'⟩, hrs'⟩, m'⟩ e
  simp only [lastLetterInl, Prod.mk.injEq, Subtype.mk.injEq] at e
  obtain ⟨⟨e1, e2⟩, rfl⟩ := e
  obtain rfl := Sum.inl_injective ((ColumnSplit.last p p₀ q).rows.injective e1)
  obtain rfl := Sum.inl_injective ((ColumnSplit.last p p₀ q).rows.injective e2)
  rfl

omit [Fintype I] [DecidableEq I] [Fintype I₀] [DecidableEq I₀] in
/-- The letters of the other columns are different as letters of all columns. -/
theorem lastLetterInr_injective : Function.Injective (lastLetterInr p p₀ q) := by
  rintro ⟨⟨⟨r, s⟩, hrs⟩, m⟩ ⟨⟨⟨r', s'⟩, hrs'⟩, m'⟩ e
  simp only [lastLetterInr, Prod.mk.injEq, Subtype.mk.injEq] at e
  obtain ⟨⟨e1, e2⟩, rfl⟩ := e
  obtain rfl := Sum.inr_injective ((ColumnSplit.last p p₀ q).rows.injective e1)
  obtain rfl := Sum.inr_injective ((ColumnSplit.last p p₀ q).rows.injective e2)
  rfl

omit [Fintype I] [DecidableEq I] [Fintype I₀] [DecidableEq I₀] in
/-- A letter of the last column is not a letter of the other columns. -/
theorem lastLetterInl_ne_lastLetterInr (y₁ : Neg I₀ (0 : Fin 1) × ℤ) (y₂ : Neg I q × ℤ) :
    lastLetterInl p p₀ q y₁ ≠ lastLetterInr p p₀ q y₂ := fun e => by
  simp only [lastLetterInl, lastLetterInr, Prod.mk.injEq, Subtype.mk.injEq] at e
  exact Sum.inl_ne_inr ((ColumnSplit.last p p₀ q).rows.injective e.1.1)

omit [Fintype I] [DecidableEq I] [Fintype I₀] [DecidableEq I₀] in
/-- **A letter of the degree zero belongs to one of the two groups.** -/
theorem mem_range_lastLetter (y : Neg I q.castSucc × ℤ) (hy : deg q.castSucc y.1.1 = 0) :
    y ∈ Set.range (lastLetterInl p p₀ q) ∨ y ∈ Set.range (lastLetterInr p p₀ q) := by
  obtain ⟨⟨⟨r, s⟩, hrs⟩, m⟩ := y
  obtain ⟨r, rfl⟩ := (ColumnSplit.last p p₀ q).rows.surjective r
  obtain ⟨s, rfl⟩ := (ColumnSplit.last p p₀ q).rows.surjective s
  rcases r with a | a <;> rcases s with b | b
  · exact Or.inl ⟨(⟨(a, b), ((ColumnSplit.last p p₀ q).deg_inl a b) ▸ hrs⟩, m), rfl⟩
  · exact absurd hy (ne_of_lt ((ColumnSplit.last p p₀ q).deg_inl_inr a b))
  · exact absurd hy (ne_of_gt ((ColumnSplit.last p p₀ q).deg_inr_inl a b))
  · exact Or.inr ⟨(⟨(a, b), ((ColumnSplit.last p p₀ q).deg_inr a b) ▸ hrs⟩, m), rfl⟩

omit [Algebra ℚ K] in
/-- A letter of the last column has the same parity as a letter of all columns. -/
theorem par_lastLetterInl {Ψ : K} (y : Neg I₀ (0 : Fin 1) × ℤ) :
    (negOPE p q.castSucc Ψ).par (lastLetterInl p p₀ q y).1 = (negOPE p₀ (0 : Fin 1) Ψ).par y.1 := by
  change rowParity p ((ColumnSplit.last p p₀ q).rows (.inl _)) +
    rowParity p ((ColumnSplit.last p p₀ q).rows (.inl _)) = _
  rw [(ColumnSplit.last p p₀ q).par_inl, (ColumnSplit.last p p₀ q).par_inl]
  rfl

omit [Algebra ℚ K] [Fintype I₀] [DecidableEq I₀] in
/-- A letter of the other columns has the same parity as a letter of all columns. -/
theorem par_lastLetterInr {Ψ : K} (y : Neg I q × ℤ) :
    (negOPE p q.castSucc Ψ).par (lastLetterInr p p₀ q y).1 = (negOPE p q Ψ).par y.1 := by
  change rowParity p ((ColumnSplit.last p p₀ q).rows (.inr _)) +
    rowParity p ((ColumnSplit.last p p₀ q).rows (.inr _)) = _
  rw [(ColumnSplit.last p p₀ q).par_inr, (ColumnSplit.last p p₀ q).par_inr]
  rfl

open Classical in
variable (p p₀) in
/-- The letter of the last column that a letter of all columns comes from, if any. -/
def lastProjInl (y : Neg I q.castSucc × ℤ) : Option (Neg I₀ (0 : Fin 1) × ℤ) :=
  if h : y ∈ Set.range (lastLetterInl p p₀ q) then some h.choose else none

open Classical in
variable (p p₀) in
/-- The letter of the other columns that a letter of all columns comes from, if any. -/
def lastProjInr (y : Neg I q.castSucc × ℤ) : Option (Neg I q × ℤ) :=
  if h : y ∈ Set.range (lastLetterInr p p₀ q) then some h.choose else none

omit [Fintype I] [DecidableEq I] [Fintype I₀] [DecidableEq I₀] in
/-- A letter of the last column comes from itself. -/
theorem lastProjInl_inl (y : Neg I₀ (0 : Fin 1) × ℤ) : lastProjInl p p₀ q (lastLetterInl p p₀ q y) = some y := by
  have h : lastLetterInl p p₀ q y ∈ Set.range (lastLetterInl p p₀ q) := ⟨y, rfl⟩
  rw [lastProjInl, dite_eq_left_of_eq_true (eq_true h)]
  exact congrArg some (lastLetterInl_injective q h.choose_spec)

omit [Fintype I] [DecidableEq I] [Fintype I₀] [DecidableEq I₀] in
/-- A letter of the other columns does not come from the last column. -/
theorem lastProjInl_inr (y : Neg I q × ℤ) : lastProjInl p p₀ q (lastLetterInr p p₀ q y) = none := by
  have h : lastLetterInr p p₀ q y ∉ Set.range (lastLetterInl p p₀ q) := fun ⟨y', e⟩ =>
    lastLetterInl_ne_lastLetterInr q y' y e
  rw [lastProjInl, dite_eq_right_of_eq_false (eq_false h)]

omit [Fintype I] [DecidableEq I] [Fintype I₀] [DecidableEq I₀] in
/-- A letter of the other columns comes from itself. -/
theorem lastProjInr_inr (y : Neg I q × ℤ) : lastProjInr p p₀ q (lastLetterInr p p₀ q y) = some y := by
  have h : lastLetterInr p p₀ q y ∈ Set.range (lastLetterInr p p₀ q) := ⟨y, rfl⟩
  rw [lastProjInr, dite_eq_left_of_eq_true (eq_true h)]
  exact congrArg some (lastLetterInr_injective q h.choose_spec)

omit [Fintype I] [DecidableEq I] [Fintype I₀] [DecidableEq I₀] in
/-- A letter of the last column does not come from the other columns. -/
theorem lastProjInr_inl (y : Neg I₀ (0 : Fin 1) × ℤ) : lastProjInr p p₀ q (lastLetterInl p p₀ q y) = none := by
  have h : lastLetterInl p p₀ q y ∉ Set.range (lastLetterInr p p₀ q) := fun ⟨y', e⟩ =>
    lastLetterInl_ne_lastLetterInr q y y' e.symm
  rw [lastProjInr, dite_eq_right_of_eq_false (eq_false h)]

omit [Fintype I] [DecidableEq I] [Fintype I₀] [DecidableEq I₀] in
/-- **A word in letters of the degree zero is a shuffle of its letters of the two groups.** -/
theorem perm_filterMap_lastProj : ∀ b : List (Neg I q.castSucc × ℤ), (∀ y ∈ b, deg q.castSucc y.1.1 = 0) →
    b.Perm ((b.filterMap (lastProjInl p p₀ q)).map (lastLetterInl p p₀ q) ++
      (b.filterMap (lastProjInr p p₀ q)).map (lastLetterInr p p₀ q))
  | [], _ => List.Perm.refl _
  | y :: b, hb => by
    have ih := perm_filterMap_lastProj b fun z hz => hb z (List.mem_cons_of_mem _ hz)
    rcases mem_range_lastLetter (p := p) (p₀ := p₀) q y (hb y List.mem_cons_self) with ⟨y₁, rfl⟩ | ⟨y₂, rfl⟩
    · rw [List.filterMap_cons, List.filterMap_cons, lastProjInl_inl, lastProjInr_inl, List.map_cons,
        List.cons_append]
      exact ih.cons _
    · rw [List.filterMap_cons, List.filterMap_cons, lastProjInl_inr, lastProjInr_inr, List.map_cons]
      exact (ih.cons _).trans List.perm_middle.symm

omit [Fintype I] [DecidableEq I] [Fintype I₀] [DecidableEq I₀] in
/-- A letter that comes from a letter of the last column is this letter. -/
theorem eq_lastLetterInl_of_lastProjInl {y : Neg I q.castSucc × ℤ} {z : Neg I₀ (0 : Fin 1) × ℤ}
    (h : lastProjInl p p₀ q y = some z) : y = lastLetterInl p p₀ q z := by
  unfold lastProjInl at h
  split_ifs at h with hy
  obtain rfl := Option.some_injective _ h
  exact hy.choose_spec.symm

omit [Fintype I] [DecidableEq I] [Fintype I₀] [DecidableEq I₀] in
/-- A letter that comes from a letter of the other columns is this letter. -/
theorem eq_lastLetterInr_of_lastProjInr {y : Neg I q.castSucc × ℤ} {z : Neg I q × ℤ}
    (h : lastProjInr p p₀ q y = some z) : y = lastLetterInr p p₀ q z := by
  unfold lastProjInr at h
  split_ifs at h with hy
  obtain rfl := Option.some_injective _ h
  exact hy.choose_spec.symm

omit [Algebra ℚ K] [Fintype I₀] [DecidableEq I₀] in
/-- **A word in letters of the degree zero is determined by its letters of the two groups**, if it is in PBW order. -/
theorem eq_of_filterMap_lastProj {Ψ : K} {lt : Neg I q.castSucc × ℤ → Neg I q.castSucc × ℤ → Prop}
    [IsStrictTotalOrder (Neg I q.castSucc × ℤ) lt] {b b' : List (Neg I q.castSucc × ℤ)}
    (hb : ∀ y ∈ b, deg q.castSucc y.1.1 = 0) (hb' : ∀ y ∈ b', deg q.castSucc y.1.1 = 0)
    (hp : IsPBWWord (negOPE p q.castSucc Ψ) lt b) (hp' : IsPBWWord (negOPE p q.castSucc Ψ) lt b')
    (h₁ : b.filterMap (lastProjInl p p₀ q) = b'.filterMap (lastProjInl p p₀ q))
    (h₂ : b.filterMap (lastProjInr p p₀ q) = b'.filterMap (lastProjInr p p₀ q)) : b = b' := by
  have hperm : b.Perm b' := by
    have e1 := perm_filterMap_lastProj (p := p) (p₀ := p₀) q b hb
    have e2 := perm_filterMap_lastProj (p := p) (p₀ := p₀) q b' hb'
    rw [h₁, h₂] at e1
    exact e1.trans e2.symm
  refine List.Perm.eq_of_pairwise (fun a c _ _ hac hca => ?_) hp hp' hperm
  rcases hac with hac | ⟨e, -⟩
  · rcases hca with hca | ⟨e, -⟩
    · exact absurd (trans_of lt hac hca) (irrefl_of lt a)
    · rw [e] at hac
      exact absurd hac (irrefl_of lt a)
  · exact e

omit [Algebra ℚ K] [Fintype I₀] [DecidableEq I₀] in
/-- The letters of the other columns of a word in PBW order are in PBW order. -/
theorem isPBWWord_filterMap_lastProjInr {Ψ : K} {lt : Neg I q.castSucc × ℤ → Neg I q.castSucc × ℤ → Prop}
    {b : List (Neg I q.castSucc × ℤ)} (hp : IsPBWWord (negOPE p q.castSucc Ψ) lt b) :
    IsPBWWord (negOPE p q Ψ) (fun y y' => lt (lastLetterInr p p₀ q y) (lastLetterInr p p₀ q y'))
      (b.filterMap (lastProjInr p p₀ q)) := by
  unfold IsPBWWord at hp ⊢
  rw [List.pairwise_filterMap]
  refine hp.imp fun {a c} hac z hz z' hz' => ?_
  obtain rfl := eq_lastLetterInr_of_lastProjInr q hz
  obtain rfl := eq_lastLetterInr_of_lastProjInr q hz'
  rcases hac with hac | ⟨e, he⟩
  · exact Or.inl hac
  · exact Or.inr ⟨lastLetterInr_injective q e, (par_lastLetterInr q z).symm.trans he⟩

omit [Algebra ℚ K] in
/-- The letters of the last column of a word in PBW order are in PBW order. -/
theorem isPBWWord_filterMap_lastProjInl {Ψ : K} {lt : Neg I q.castSucc × ℤ → Neg I q.castSucc × ℤ → Prop}
    {b : List (Neg I q.castSucc × ℤ)} (hp : IsPBWWord (negOPE p q.castSucc Ψ) lt b) :
    IsPBWWord (negOPE p₀ (0 : Fin 1) Ψ) (fun y y' => lt (lastLetterInl p p₀ q y) (lastLetterInl p p₀ q y'))
      (b.filterMap (lastProjInl p p₀ q)) := by
  unfold IsPBWWord at hp ⊢
  rw [List.pairwise_filterMap]
  refine hp.imp fun {a c} hac z hz z' hz' => ?_
  obtain rfl := eq_lastLetterInl_of_lastProjInl q hz
  obtain rfl := eq_lastLetterInl_of_lastProjInl q hz'
  rcases hac with hac | ⟨e, he⟩
  · exact Or.inl hac
  · exact Or.inr ⟨lastLetterInl_injective q e, (par_lastLetterInl q z).symm.trans he⟩

variable {q} (hq : (q : ℕ) = 0) (Ψ : K) (g : Fin (n + 1) → ℕ)

/-- All columns and the other columns have the same number of twist data. -/
theorem length_twistData_castSucc : (twistData p q.castSucc Ψ (castSucc_eq_zero hq) g).length =
    (twistData p q Ψ hq (g ∘ Fin.castSucc)).length := by
  rw [length_twistData, length_twistData]
  rfl

omit [Fintype I₀] [DecidableEq I₀] in
/-- **The letters of the twist of all columns are the letters of the twist of the other columns.** -/
theorem twistLetter_castSucc (j : Fin (twistData p q.castSucc Ψ (castSucc_eq_zero hq) g).length) :
    twistLetter (castSucc_eq_zero hq) Ψ j =
      lastLetterInr p p₀ q (twistLetter hq Ψ (j.cast (length_twistData_castSucc hq Ψ g))) := by
  have e : twistPair (castSucc_eq_zero hq) Ψ j = twistPair hq Ψ (j.cast (length_twistData_castSucc hq Ψ g)) := by
    simp only [twistPair, List.get_eq_getElem, Fin.val_cast]
    rfl
  simp only [twistLetter, lastLetterInr, e]
  rfl

end SplitLetters

/-! ### The projection on the words -/

section SplitNeg

variable {n : ℕ} {q : Fin n} {Ψ : K} {ρ : GlRep K (rowParity (n := n + 1) p) J}
  {ρ₁ : GlRep K (rowParity (n := 1) p₀) J₁} {ρ₂ : GlRep K (rowParity (n := n) p) J₂}
  {pr : (J →₀ K) →ₗ[K] (J₁ × J₂ →₀ K)} (h : (ColumnSplit.last p p₀ q).IsLetterSplit ρ ρ₁ ρ₂ pr)

/-- The projection of a current of the last column. -/
theorem splitNeg_gen_lastLetterInl (y : Neg I₀ (0 : Fin 1) × ℤ) :
    ColumnSplit.splitNeg Ψ h (Voa.gen ((negOPE p q.castSucc Ψ).extend (negRep q.castSucc Ψ ρ))
      (.inl (lastLetterInl p p₀ q y).1)) =
      Voa.gen ((negOPE p₀ (0 : Fin 1) Ψ).extend (negRep (0 : Fin 1) Ψ ρ₁)) (.inl y.1) ⊗ₜ vac (𝕜 := K) := by
  have e : Voa.gen ((negOPE p q.castSucc Ψ).extend (negRep q.castSucc Ψ ρ)) (.inl (lastLetterInl p p₀ q y).1) =
      negIncl q.castSucc Ψ ρ (neg p q.castSucc Ψ ((ColumnSplit.last p p₀ q).rows (.inl y.1.1.1))
        ((ColumnSplit.last p p₀ q).rows (.inl y.1.1.2))) := (negIncl_neg q.castSucc Ψ ρ _).symm
  rw [e, ColumnSplit.splitNeg_neg_inl, VertexAlgebraTools.tensorInlHom_apply, negIncl_neg (0 : Fin 1) Ψ ρ₁ y.1.2]

/-- The projection of a current of the other columns. -/
theorem splitNeg_gen_lastLetterInr (y : Neg I q × ℤ) :
    ColumnSplit.splitNeg Ψ h (Voa.gen ((negOPE p q.castSucc Ψ).extend (negRep q.castSucc Ψ ρ))
      (.inl (lastLetterInr p p₀ q y).1)) =
      vac (𝕜 := K) ⊗ₜ Voa.gen ((negOPE p q Ψ).extend (negRep q Ψ ρ₂)) (.inl y.1) := by
  have e : Voa.gen ((negOPE p q.castSucc Ψ).extend (negRep q.castSucc Ψ ρ)) (.inl (lastLetterInr p p₀ q y).1) =
      negIncl q.castSucc Ψ ρ (neg p q.castSucc Ψ ((ColumnSplit.last p p₀ q).rows (.inr y.1.1.1))
        ((ColumnSplit.last p p₀ q).rows (.inr y.1.1.2))) := (negIncl_neg q.castSucc Ψ ρ _).symm
  rw [e, ColumnSplit.splitNeg_neg_inr, VertexAlgebraTools.tensorInrHom_apply, negIncl_neg q Ψ ρ₂ y.1.2]

/-- **The operator of a word on the tensor product**: the product of the modes of the images of its letters. -/
def splitWordOp (b : List (Neg I q.castSucc × ℤ)) : Module.End K (NegExt (0 : Fin 1) Ψ ρ₁ ⊗[K] NegExt q Ψ ρ₂) :=
  (b.map fun y => prod (𝕜 := K) y.2 (ColumnSplit.splitNeg Ψ h
    (Voa.gen ((negOPE p q.castSucc Ψ).extend (negRep q.castSucc Ψ ρ)) (.inl y.1)))).prod

/-- The projection of a word applied to a vector is the operator of the word applied to the projection. -/
theorem splitNeg_negWordOp : ∀ (b : List (Neg I q.castSucc × ℤ)) (v : NegExt q.castSucc Ψ ρ),
    ColumnSplit.splitNeg Ψ h (negWordOp q.castSucc Ψ ρ b v) = splitWordOp h b (ColumnSplit.splitNeg Ψ h v)
  | [], v => rfl
  | y :: b, v => by
    rw [negWordOp_cons, ← Voa.prod_gen, VertexAlgHom.map_prod, splitNeg_negWordOp b v]
    rfl

omit [Algebra ℚ K] [Fintype I₀] [DecidableEq I₀] in
/-- The signs of the exchange of two homogeneous vectors are not zero. -/
theorem koszulSign_ne_zero (a b : Parity) : Parity.koszulSign K a b ≠ 0 := by
  cases a <;> cases b <;> simp [Parity.koszulSign]

/-- **The projection of a word in letters of the degree zero**: up to a nonzero factor it is the tensor product of the
word in the letters of the last column and of the word in the letters of the other columns. -/
theorem exists_splitWordOp_letterVec (j₁ : J₁) (j₂ : J₂) : ∀ b : List (Neg I q.castSucc × ℤ),
    (∀ y ∈ b, deg q.castSucc y.1.1 = 0) → ∃ ε : K, ε ≠ 0 ∧
      splitWordOp h b (letterVec (negRep (0 : Fin 1) Ψ ρ₁) j₁ ⊗ₜ letterVec (negRep q Ψ ρ₂) j₂) =
        ε • (negWordOp (0 : Fin 1) Ψ ρ₁ (b.filterMap (lastProjInl p p₀ q)) (letterVec (negRep (0 : Fin 1) Ψ ρ₁) j₁) ⊗ₜ
          negWordOp q Ψ ρ₂ (b.filterMap (lastProjInr p p₀ q)) (letterVec (negRep q Ψ ρ₂) j₂))
  | [], _ => ⟨1, one_ne_zero, by rw [one_smul]; rfl⟩
  | y :: b, hb => by
    obtain ⟨ε, hε, e⟩ := exists_splitWordOp_letterVec j₁ j₂ b fun z hz => hb z (List.mem_cons_of_mem _ hz)
    have hstep : splitWordOp h (y :: b) (letterVec (negRep (0 : Fin 1) Ψ ρ₁) j₁ ⊗ₜ letterVec (negRep q Ψ ρ₂) j₂) =
        prod (𝕜 := K) y.2 (ColumnSplit.splitNeg Ψ h
          (Voa.gen ((negOPE p q.castSucc Ψ).extend (negRep q.castSucc Ψ ρ)) (.inl y.1)))
          (splitWordOp h b (letterVec (negRep (0 : Fin 1) Ψ ρ₁) j₁ ⊗ₜ letterVec (negRep q Ψ ρ₂) j₂)) := by
      rfl
    rw [hstep, e, map_smul]
    rcases mem_range_lastLetter (p := p) (p₀ := p₀) q y (hb y List.mem_cons_self) with ⟨y₁, rfl⟩ | ⟨y₂, rfl⟩
    · refine ⟨ε, hε, ?_⟩
      rw [splitNeg_gen_lastLetterInl, VertexAlgebraTools.tensor_prod_vac_right_tmul, Voa.prod_gen, List.filterMap_cons,
        List.filterMap_cons, lastProjInl_inl, lastProjInr_inl, negWordOp_cons]
      rfl
    · have hA := Voa.word_homog ((negOPE p₀ (0 : Fin 1) Ψ).extend (negRep (0 : Fin 1) Ψ ρ₁))
        (weylList (b.filterMap (lastProjInl p p₀ q)) j₁)
      rw [word_weylList_eq_negWordOp] at hA
      refine ⟨ε * Parity.koszulSign K ((negOPE p q Ψ).par y₂.1) (Voa.wordPar ((negOPE p₀ (0 : Fin 1) Ψ).extend
        (negRep (0 : Fin 1) Ψ ρ₁)) (weylList (b.filterMap (lastProjInl p p₀ q)) j₁)),
        mul_ne_zero hε (koszulSign_ne_zero _ _), ?_⟩
      rw [splitNeg_gen_lastLetterInr, VertexAlgebraTools.tensor_prod_vac_left_homog_tmul _
        (Voa.gen_homog ((negOPE p q Ψ).extend (negRep q Ψ ρ₂)) (.inl y₂.1)) hA, Voa.prod_gen, smul_smul,
        List.filterMap_cons, List.filterMap_cons, lastProjInl_inr, lastProjInr_inr, negWordOp_cons]
      rfl

/-- **The projection is graded**: it maps the degree `∑_r col(r) Ê_rr₍₀₎` of all columns to the sum of the zero mode
of `∑_a col(a) Ê_aa` on the last column and the zero mode of `∑_b col(b) Ê_bb` on the other columns. -/
theorem splitNeg_diagOp (v : NegExt q.castSucc Ψ ρ) :
    ColumnSplit.splitNeg Ψ h (diagOp (negIncl q.castSucc Ψ ρ) (fun r => ((col q.castSucc r : ℕ) : K)) v) =
      TensorProduct.map (diagOp (negIncl (0 : Fin 1) Ψ ρ₁)
          fun a => ((col q.castSucc ((ColumnSplit.last p p₀ q).rows (.inl a)) : ℕ) : K)) LinearMap.id
          (ColumnSplit.splitNeg Ψ h v) +
        TensorProduct.map LinearMap.id (diagOp (negIncl q Ψ ρ₂)
          fun b => ((col q.castSucc ((ColumnSplit.last p p₀ q).rows (.inr b)) : ℕ) : K))
          (ColumnSplit.splitNeg Ψ h v) := by
  set y : Row (n + 1) I → K := fun r => ((col q.castSucc r : ℕ) : K)
  set X := negIncl (0 : Fin 1) Ψ ρ₁ (∑ a, y ((ColumnSplit.last p p₀ q).rows (.inl a)) • neg p₀ (0 : Fin 1) Ψ a a)
  set Y := negIncl q Ψ ρ₂ (∑ b, y ((ColumnSplit.last p p₀ q).rows (.inr b)) • neg p q Ψ b b)
  have ha : ColumnSplit.splitNeg Ψ h (negIncl q.castSucc Ψ ρ (∑ r, y r • neg p q.castSucc Ψ r r)) =
      X ⊗ₜ (vac (𝕜 := K) : NegExt q Ψ ρ₂) + (vac (𝕜 := K) : NegExt (0 : Fin 1) Ψ ρ₁) ⊗ₜ Y := by
    rw [map_sum, map_sum, ← (ColumnSplit.last p p₀ q).rows.sum_comp, Fintype.sum_sum_type]
    simp only [map_smul, ColumnSplit.splitNeg_neg_inl, ColumnSplit.splitNeg_neg_inr,
      VertexAlgebraTools.tensorInlHom_apply, VertexAlgebraTools.tensorInrHom_apply, X, Y, map_sum,
      TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  have hX : prod (𝕜 := K) 0 (X ⊗ₜ (vac (𝕜 := K) : NegExt q Ψ ρ₂)) =
      TensorProduct.map (prod (𝕜 := K) 0 X) LinearMap.id :=
    TensorProduct.ext' fun c d => by
      rw [VertexAlgebraTools.tensor_prod_vac_right_tmul, TensorProduct.map_tmul, LinearMap.id_apply]
  have hY : prod (𝕜 := K) 0 ((vac (𝕜 := K) : NegExt (0 : Fin 1) Ψ ρ₁) ⊗ₜ Y) =
      TensorProduct.map LinearMap.id (prod (𝕜 := K) 0 Y) :=
    TensorProduct.ext' fun c d => by
      rw [VertexAlgebraTools.tensor_prod_vac_left_even_tmul _ (proj_even_diag (negIncl _ _ ρ₂) _),
        TensorProduct.map_tmul, LinearMap.id_apply]
  rw [diagOp, VertexAlgHom.map_prod, ha, map_add, LinearMap.add_apply, hX, hY]
  rfl

end SplitNeg

/-! ### Products of coordinates -/

section CoordPair

variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]

omit [Algebra ℚ K] [Fintype I₀] [DecidableEq I₀] in
/-- **A product of two eigenfunctionals is an eigenfunctional of the sum of the operators.** If `φ₁ ∘ A₁ = μ₁ φ₁` and
`φ₂ ∘ A₂ = μ₂ φ₂`, then the functional `a ⊗ c ↦ φ₁(a) φ₂(c)` satisfies `ψ ∘ (A₁ ⊗ 1 + 1 ⊗ A₂) = (μ₁ + μ₂) ψ`. -/
theorem mul'_map_eigen {φ₁ : V₁ →ₗ[K] K} {φ₂ : V₂ →ₗ[K] K} {A₁ : Module.End K V₁} {A₂ : Module.End K V₂}
    {μ₁ μ₂ : K} (h₁ : ∀ a, φ₁ (A₁ a) = μ₁ * φ₁ a) (h₂ : ∀ c, φ₂ (A₂ c) = μ₂ * φ₂ c) (t : V₁ ⊗[K] V₂) :
    (LinearMap.mul' K K ∘ₗ TensorProduct.map φ₁ φ₂)
      (TensorProduct.map A₁ LinearMap.id t + TensorProduct.map LinearMap.id A₂ t) =
      (μ₁ + μ₂) * (LinearMap.mul' K K ∘ₗ TensorProduct.map φ₁ φ₂) t := by
  have e : (LinearMap.mul' K K ∘ₗ TensorProduct.map φ₁ φ₂) ∘ₗ
      (TensorProduct.map A₁ LinearMap.id + TensorProduct.map LinearMap.id A₂) =
      (μ₁ + μ₂) • (LinearMap.mul' K K ∘ₗ TensorProduct.map φ₁ φ₂) := TensorProduct.ext' fun a c => by
    simp only [LinearMap.comp_apply, LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply, map_add,
      LinearMap.mul'_apply, LinearMap.smul_apply, h₁, h₂, smul_eq_mul]
    ring
  exact LinearMap.congr_fun e t

end CoordPair

/-! ### The projection of the classes -/

section Projection

variable {n : ℕ} {q : Fin n} (hq : (q : ℕ) = 0) {Ψ : K} {g : Fin (n + 1) → ℕ}
  {ρ : GlRep K (rowParity (n := n + 1) p) J} {ρ₁ : GlRep K (rowParity (n := 1) p₀) J₁}
  {ρ₂ : GlRep K (rowParity (n := n) p) J₂} {pr : (J →₀ K) →ₗ[K] (J₁ × J₂ →₀ K)}
  (h : (ColumnSplit.last p p₀ q).IsLetterSplit ρ ρ₁ ρ₂ pr) [Finite J] [Finite J₁] [Finite J₂]

omit [Algebra ℚ K] [Fintype I] [Fintype I₀] [Finite J] [Finite J₁] [Finite J₂] in
include h in
/-- The projection of the letter split commutes with the matrix units of `𝔭` up to operators of the two groups: it
maps the kernel of `pr` into itself under every matrix unit of degree `≤ 0`, because the matrix units with the first
row in the last column and the second row in the other columns are annihilated by `pr`. -/
theorem pr_op_eq_zero {x : Row (n + 1) I × Row (n + 1) I} (hx : deg q.castSucc x ≤ 0) {v : J →₀ K}
    (hv : pr v = 0) : pr (ρ.op x v) = 0 := by
  obtain ⟨r, s⟩ := x
  obtain ⟨r, rfl⟩ := (ColumnSplit.last p p₀ q).rows.surjective r
  obtain ⟨s, rfl⟩ := (ColumnSplit.last p p₀ q).rows.surjective s
  rcases r with a | a <;> rcases s with b | b
  · rw [h.left a b v, hv, map_zero]
  · exact h.cross a b v
  · exact absurd hx (not_le.mpr ((ColumnSplit.last p p₀ q).deg_inr_inl a b))
  · rw [h.right a b v, hv, map_zero]

/-- The operators `1 ⊗ e` of the data `1 ⊗ D` act on the second factor of a pure tensor. -/
theorem towerE_map_inr_tmul {V W : Type*} [AddCommGroup V] [Module K V] [VertexSuperAlgebra K V]
    [AddCommGroup W] [Module K W] [VertexSuperAlgebra K W] (Ds : List (ModeLocalization.TwistDatum K W))
    (X : ModeLocalization.BundledSignedModule K V) (Y : ModeLocalization.BundledSignedModule K W)
    (j : Fin (Ds.map (ModeLocalization.TwistDatum.inr V)).length) (x : X.carrier) (y : Y.carrier) :
    ModeLocalization.towerE (Ds.map (ModeLocalization.TwistDatum.inr V)) (X.tensor Y) j (x ⊗ₜ y) =
      x ⊗ₜ ModeLocalization.towerE Ds Y (j.cast (List.length_map _)) y := by
  have h : (Ds.map (ModeLocalization.TwistDatum.inr V)).get j =
      ModeLocalization.TwistDatum.inr V (Ds.get (j.cast (List.length_map _))) := by simp
  rw [ModeLocalization.towerE, ModeLocalization.towerE, h]
  exact ModeLocalization.tensor_act_vac_tmul X.sign Y.mod _ x y

/-- **The projection `π(x)` in `A₁ ⊗ R₊A'` on the representatives**, for `ρ`, `ρ₁`, `ρ₂` with finite bases: if the
projection of the class of a closed vector `x` lies in the sum of the images of the operators `1 ⊗ e_j` of the twist,
then every linear functional on `V₁ ⊗ V₂` that vanishes on the vectors `a ⊗ e_j b` vanishes on `splitNeg x`. The
isomorphisms `v ↦ [v]` of the closed vectors and the reductions map `e_j v` to `e_j [v]` (`towerE_closedFlowClass`). -/
theorem splitNeg_functional_eq_zero (hg : IsFlowShape q.castSucc g) {x : NegExt q.castSucc Ψ ρ}
    (hx : x ∈ closedFlow q.castSucc g Ψ ρ)
    (hπ : lastBase Ψ h hg (closedFlowClass q.castSucc g Ψ ρ ⟨x, hx⟩) ∈ ⨆ j, LinearMap.range (ModeLocalization.towerE
      ((twistData p q Ψ hq (g ∘ Fin.castSucc)).map (ModeLocalization.TwistDatum.inr (HookReduction p₀ (0 : Fin 1) Ψ)))
        ((flowBundled (0 : Fin 1) ![g (Fin.last n)] Ψ ρ₁).tensor (flowBundled q (g ∘ Fin.castSucc) Ψ ρ₂)) j))
    (ψ : (NegExt (0 : Fin 1) Ψ ρ₁ ⊗[K] NegExt q Ψ ρ₂) →ₗ[K] K)
    (hψ : ∀ (j : Fin (twistData p q Ψ hq (g ∘ Fin.castSucc)).length) (a : NegExt (0 : Fin 1) Ψ ρ₁)
      (b : NegExt q Ψ ρ₂), ψ (a ⊗ₜ Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ₂)) (.inl (twistLetter hq Ψ j).1)
        (twistLetter hq Ψ j).2 b) = 0) :
    ψ (ColumnSplit.splitNeg Ψ h x) = 0 := by
  set e₁ := closedFlowEquiv Ψ ρ₁ (isFlowShape_one (g (Fin.last n)))
  set e₂ := closedFlowEquiv Ψ ρ₂ hg.castSucc
  let Φ := ψ ∘ₗ TensorProduct.mapIncl (closedFlow (0 : Fin 1) ![g (Fin.last n)] Ψ ρ₁)
    (closedFlow q (g ∘ Fin.castSucc) Ψ ρ₂) ∘ₗ TensorProduct.map e₁.symm.toLinearMap e₂.symm.toLinearMap
  -- `Φ` maps the projection of `[x]` to `ψ (splitNeg x)`
  have h1 : Φ (lastBase Ψ h hg (closedFlowClass q.castSucc g Ψ ρ ⟨x, hx⟩)) = ψ (ColumnSplit.splitNeg Ψ h x) := by
    rw [lastBase_closedFlowClass]
    have e : TensorProduct.map e₁.symm.toLinearMap e₂.symm.toLinearMap (TensorProduct.map
        (closedFlowClass (0 : Fin 1) ![g (Fin.last n)] Ψ ρ₁) (closedFlowClass q (g ∘ Fin.castSucc) Ψ ρ₂)
          (lastSplit Ψ h ⟨x, hx⟩)) = lastSplit Ψ h ⟨x, hx⟩ := by
      rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
      have e1 : e₁.symm.toLinearMap ∘ₗ closedFlowClass (0 : Fin 1) ![g (Fin.last n)] Ψ ρ₁ = LinearMap.id :=
        LinearMap.ext fun y => e₁.symm_apply_apply y
      have e2 : e₂.symm.toLinearMap ∘ₗ closedFlowClass q (g ∘ Fin.castSucc) Ψ ρ₂ = LinearMap.id :=
        LinearMap.ext fun y => e₂.symm_apply_apply y
      rw [e1, e2, TensorProduct.map_id, LinearMap.id_apply]
    simp only [Φ, LinearMap.comp_apply]
    rw [e, mapIncl_lastSplit]
  -- `Φ` vanishes on the images of the operators `1 ⊗ e_j`
  have h2 : ∀ j, ∀ a b, Φ (ModeLocalization.towerE ((twistData p q Ψ hq (g ∘ Fin.castSucc)).map
      (ModeLocalization.TwistDatum.inr (HookReduction p₀ (0 : Fin 1) Ψ)))
        ((flowBundled (0 : Fin 1) ![g (Fin.last n)] Ψ ρ₁).tensor (flowBundled q (g ∘ Fin.castSucc) Ψ ρ₂)) j
          (a ⊗ₜ b)) = 0 := by
    intro j a b
    rw [towerE_map_inr_tmul]
    obtain ⟨y, rfl⟩ := e₂.surjective b
    have e3 : ModeLocalization.towerE (twistData p q Ψ hq (g ∘ Fin.castSucc)) (flowBundled q (g ∘ Fin.castSucc) Ψ ρ₂)
        (j.cast (List.length_map _)) (e₂ y) = e₂ ⟨Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ₂))
          (.inl (twistLetter hq Ψ (j.cast (List.length_map _))).1) (twistLetter hq Ψ (j.cast (List.length_map _))).2
            y.1, op_mem_closedFlow hq Ψ ρ₂ (twistLetter_mem hq Ψ _) y.2⟩ :=
      towerE_closedFlowClass hq Ψ ρ₂ _ y
    rw [e3]
    change ψ (TensorProduct.mapIncl _ _ (TensorProduct.map e₁.symm.toLinearMap e₂.symm.toLinearMap
      (a ⊗ₜ e₂ _))) = 0
    have e4 : TensorProduct.map e₁.symm.toLinearMap e₂.symm.toLinearMap (a ⊗ₜ e₂ ⟨Voa.op
        ((negOPE p q Ψ).extend (negRep q Ψ ρ₂)) (.inl (twistLetter hq Ψ (j.cast (List.length_map _))).1)
          (twistLetter hq Ψ (j.cast (List.length_map _))).2 y.1, op_mem_closedFlow hq Ψ ρ₂
            (twistLetter_mem hq Ψ _) y.2⟩) = e₁.symm a ⊗ₜ ⟨Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ₂))
              (.inl (twistLetter hq Ψ (j.cast (List.length_map _))).1)
                (twistLetter hq Ψ (j.cast (List.length_map _))).2 y.1,
                  op_mem_closedFlow hq Ψ ρ₂ (twistLetter_mem hq Ψ _) y.2⟩ := by
      erw [TensorProduct.map_tmul]
      rw [LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    erw [e4]
    rw [TensorProduct.mapIncl, TensorProduct.map_tmul, Submodule.subtype_apply, Submodule.subtype_apply]
    exact hψ _ _ _
  have h3 : (⨆ j, LinearMap.range (ModeLocalization.towerE ((twistData p q Ψ hq (g ∘ Fin.castSucc)).map
      (ModeLocalization.TwistDatum.inr (HookReduction p₀ (0 : Fin 1) Ψ)))
        ((flowBundled (0 : Fin 1) ![g (Fin.last n)] Ψ ρ₁).tensor (flowBundled q (g ∘ Fin.castSucc) Ψ ρ₂)) j)) ≤
      LinearMap.ker Φ :=
    iSup_le fun j => by
      have h4 : Φ ∘ₗ ModeLocalization.towerE ((twistData p q Ψ hq (g ∘ Fin.castSucc)).map
          (ModeLocalization.TwistDatum.inr (HookReduction p₀ (0 : Fin 1) Ψ)))
            ((flowBundled (0 : Fin 1) ![g (Fin.last n)] Ψ ρ₁).tensor (flowBundled q (g ∘ Fin.castSucc) Ψ ρ₂)) j = 0 :=
        TensorProduct.ext' fun a b => h2 j a b
      rintro _ ⟨t, rfl⟩
      exact LinearMap.congr_fun h4 t
  rw [← h1]
  exact h3 hπ

end Projection

end W1Infinity.BRST.Hook
