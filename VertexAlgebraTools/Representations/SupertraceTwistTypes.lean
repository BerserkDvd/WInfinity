module

public import VertexAlgebraTools.Representations.SupertraceTwist
public import VertexAlgebraTools.Representations.Existence

/-!
# The labels of representations with a multiple of the supertrace

Let `𝔤𝔩(M|L)` be given by a finite set of indices with `M` even and `L` odd elements, and let `μ` be a representation of
covariant type `m`, where `m` is a Young diagram. The cells of a Young diagram are the pairs `(r, s)` = (row, column),
counted from zero, and `(M, L)` is not a cell of `m`. Let `k` be a natural number, and let `μ ⊗ (k · str)` be the
representation in which a matrix unit `E` acts by `μ(E) + k str(E)` (`GlRep.addStr`). This file contains its label.

* `addStrLabel M k m`: the Young diagram `m'` with the cells

      (r, s)  with  r < M  and  (s < k  or  (r, s - k) ∈ m),        (r, s)  with  r ≥ M  and  (r + k, s) ∈ m.

  So each of the first `M` rows gets `k` additional cells, and below them the first `k` rows are removed.
* `GlRep.IsCovariant.addStr`: **`μ ⊗ (k · str)` is of the covariant type `m'`**, if `k = 0` or if the cells
  `(M + k - 1, s)`, `s < L`, belong to `m`. The second condition is empty for `L = 0`. In this case `μ ⊗ (k · str)` is
  the tensor product of `μ` with the `k`-th power of the determinant, and `m'` is `m` with `k` additional columns of the
  length `M`.
* `GlRep.IsCovariant.exists_isCovariant_addStr_iff`: this condition is necessary. If it is not satisfied, then
  `μ ⊗ (k · str)` is not of covariant type. In both statements the field has characteristic zero.

*Proof.* A highest vector of `μ` for the order in which all even indices come first is also a highest vector of
`μ ⊗ (k · str)`. Its weight is the length `m_r` of the row `r` for the even index with the number `r < M`, and the
number `c_s = max(m^t_s - M, 0)` of the cells of the column `s` below the first `M` rows for the odd index with the
number `s < L`. The multiple of the supertrace changes `m_r` to `m_r + k` and `c_s` to `c_s - k`. If `c_s ≥ k` for all
`s < L`, then these are the numbers for `m'`. If one of the numbers `c_s - k` is negative, then `μ ⊗ (k · str)` is not
of covariant type, because the weights of the representations of covariant type are not negative.

*Source.* The theorem is a form of the lemma in §4.1 of A. Sergeev, arXiv:math/9810113.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open LinearOPE

/-! ### The Young diagram -/

/-- **The label of `μ ⊗ (k · str)`** for a representation `μ` of `𝔤𝔩(M|L)` with the label `m`, if `μ ⊗ (k · str)` is of
covariant type (see `GlRep.IsCovariant.addStr`): the Young diagram that arises from `m` if one adds `k` cells to each of
the first `M` rows and removes the rows `M, …, M + k - 1`. Its cells are the pairs `(r, s)` with `r < M` and (`s < k` or
`(r, s - k) ∈ m`), and the pairs `(r, s)` with `r ≥ M` and `(r + k, s) ∈ m`. For `L = 0` the diagram `m` has at most `M`
rows, and one adds `k` columns of the length `M`. -/
def addStrLabel (M k : ℕ) (m : YoungDiagram) : YoungDiagram where
  cells := (Finset.range (M + m.colLen 0) ×ˢ Finset.range (k + m.rowLen 0)).filter fun x =>
    (x.1 < M ∧ (x.2 < k ∨ (x.1, x.2 - k) ∈ m)) ∨ (M ≤ x.1 ∧ (x.1 + k, x.2) ∈ m)
  isLowerSet := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨h1, h2⟩ h
    dsimp only at h1 h2
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h
    obtain ⟨h5, h6⟩ := Finset.mem_product.mp h3
    rw [Finset.mem_range] at h5 h6
    dsimp only at h4 h5 h6
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
      Finset.mem_range.mpr (by dsimp only; omega)⟩, ?_⟩
    dsimp only
    by_cases h7 : a' < M
    · refine .inl ⟨h7, or_iff_not_imp_left.mpr fun h8 => ?_⟩
      rcases h4 with ⟨-, h9 | h9⟩ | ⟨-, h9⟩
      · omega
      · exact m.up_left_mem h1 (by omega) h9
      · exact m.up_left_mem (by omega) (by omega) h9
    · refine .inr ⟨by omega, ?_⟩
      rcases h4 with ⟨h9, -⟩ | ⟨-, h9⟩
      · omega
      · exact m.up_left_mem (by omega) h2 h9

variable {M k : ℕ} {m : YoungDiagram}

/-- The cells of the label of `μ ⊗ (k · str)`. -/
theorem mem_addStrLabel {r s : ℕ} : (r, s) ∈ addStrLabel M k m ↔
    (r < M ∧ (s < k ∨ (r, s - k) ∈ m)) ∨ (M ≤ r ∧ (r + k, s) ∈ m) := by
  refine ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ?_, h⟩⟩
  rw [Finset.mem_range, Finset.mem_range]
  dsimp only
  rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2⟩
  · omega
  · have h3 := YoungDiagram.mem_iff_lt_rowLen.mp (m.up_left_mem (Nat.zero_le _) le_rfl h2)
    omega
  · have h3 := YoungDiagram.mem_iff_lt_rowLen.mp (m.up_left_mem (Nat.zero_le _) le_rfl h2)
    have h4 := YoungDiagram.mem_iff_lt_colLen.mp (m.up_left_mem le_rfl (Nat.zero_le _) h2)
    omega

/-- Each of the first `M` rows has `k` additional cells. -/
theorem rowLen_addStrLabel {r : ℕ} (hr : r < M) : (addStrLabel M k m).rowLen r = m.rowLen r + k := by
  refine eq_of_forall_lt_iff fun s => ?_
  rw [← YoungDiagram.mem_iff_lt_rowLen, mem_addStrLabel, YoungDiagram.mem_iff_lt_rowLen]
  omega

/-- The numbers of the cells of the columns below the first `M` rows: `k` cells are removed. -/
theorem colLen_addStrLabel_sub (s : ℕ) : (addStrLabel M k m).colLen s - M = m.colLen s - M - k := by
  refine eq_of_forall_lt_iff fun r => ?_
  rw [Nat.lt_sub_iff_add_lt, ← YoungDiagram.mem_iff_lt_colLen, mem_addStrLabel,
    YoungDiagram.mem_iff_lt_colLen (i := r + M + k)]
  refine ⟨?_, fun h => .inr (by omega)⟩
  rintro (⟨h, -⟩ | ⟨-, h⟩) <;> omega

/-- If `(M, L)` is not a cell of `m`, then it is not a cell of the label of `μ ⊗ (k · str)`. -/
theorem notMem_addStrLabel {L : ℕ} (h : (M, L) ∉ m) : (M, L) ∉ addStrLabel M k m := fun h1 => by
  rcases mem_addStrLabel.mp h1 with ⟨h2, -⟩ | ⟨-, h2⟩
  · exact lt_irrefl M h2
  · exact h (m.up_left_mem (Nat.le_add_right M k) le_rfl h2)

/-! ### The type of the representation -/

namespace GlRep

variable {K : Type*} [Field K] [CharZero K] {I : Type*} [DecidableEq I] [Fintype I] {p : I → Parity} {J : Type*}
  {μ : GlRep K p J}

omit [CharZero K] [Fintype I] in
/-- A highest vector of `μ` is a highest vector of `μ ⊗ (t · str)`. The weight changes by `t` for the even indices and
by `-t` for the odd indices. -/
theorem IsHighest.addStr {o : List I} (ho : IsOrder o) {w : I → ℤ} {v : J →₀ K} (hv : μ.IsHighest o w v) (t : ℤ) :
    (μ.addStr t).IsHighest o (fun i => w i + t * sgn ℤ (p i)) v where
  ne_zero := hv.ne_zero
  weight i := by
    rw [addStr_op, hv.weight i, strace, ite_eq_left rfl, ← add_smul]
    refine congrArg (· • v) ?_
    change _ = ((w i + t * sgn ℤ (p i) : ℤ) : K)
    cases p i <;> simp [sgn_even, sgn_odd]
  raise := ho.pairwise_iff.mpr fun a b hab => by
    have h : a ≠ b := fun h => hab.ne (congrArg (List.idxOf · o) h)
    rw [addStr_op, ho.pairwise_iff.mp hv.raise a b hab, strace, ite_eq_right h, mul_zero, zero_smul, add_zero]

/-- **The type of `μ ⊗ (k · str)`.** Let `μ` be a representation of `𝔤𝔩(M|L)` of the covariant type `m`, and let `k` be
a natural number. Suppose that `k = 0`, or that the cells `(M + k - 1, s)`, `s < L`, belong to `m`. Then `μ ⊗ (k · str)`
is of the covariant type `addStrLabel M k m`. For `L = 0` there is no condition. -/
theorem IsCovariant.addStr (hμ : μ.IsCovariant m)
    (hk : k = 0 ∨ ∀ s < oddCount p, (evenCount p + k - 1, s) ∈ m) :
    (μ.addStr k).IsCovariant (addStrLabel (evenCount p) k m) := by
  obtain ⟨h1, h2, v, hv⟩ := isCovariant_iff_evenOdd.mp hμ
  refine isCovariant_iff_evenOdd.mpr ⟨isIrreducible_addStr.mpr h1, notMem_addStrLabel h2, v, ?_⟩
  convert hv.addStr (isOrder_evenOdd p) k using 1
  -- the weight is the reading of the new diagram
  funext i
  refine forall_index (p := p) (P := fun i => ((diagramReading p (addStrLabel (evenCount p) k m) (evenOdd p) i : ℕ) : ℤ)
    =
    diagramReading p m (evenOdd p) i + (k : ℤ) * sgn ℤ (p i)) (fun r hr => ?_) (fun s hs => ?_) i
  · rw [diagramReading_evenOdd_even, diagramReading_evenOdd_even, par_getElem_parList (p := p), sgn_even,
      rowLen_addStrLabel (by rwa [length_parList_even] at hr)]
    push_cast
    ring
  · rw [diagramReading_evenOdd_odd, diagramReading_evenOdd_odd, par_getElem_parList (p := p), sgn_odd,
      colLen_addStrLabel_sub]
    rw [length_parList_odd] at hs
    have h3 : k ≤ m.colLen s - evenCount p := by
      rcases hk with rfl | hk
      · exact Nat.zero_le _
      · have h4 := YoungDiagram.mem_iff_lt_colLen.mp (hk s hs)
        omega
    push_cast [h3]
    ring

/-- **When is `μ ⊗ (k · str)` of covariant type?** Let `μ` be a representation of `𝔤𝔩(M|L)` of the covariant type `m`.
Then `μ ⊗ (k · str)` is of covariant type if and only if `k = 0` or the cells `(M + k - 1, s)`, `s < L`, belong to `m`.
The reason is that the weights of a representation of covariant type are not negative. -/
theorem IsCovariant.exists_isCovariant_addStr_iff (hμ : μ.IsCovariant m) :
    (∃ m', (μ.addStr k).IsCovariant m') ↔ k = 0 ∨ ∀ s < oddCount p, (evenCount p + k - 1, s) ∈ m := by
  refine ⟨fun ⟨m', h⟩ => or_iff_not_imp_left.mpr fun hk s hs => ?_, fun h => ⟨_, hμ.addStr h⟩⟩
  obtain ⟨-, -, v, hv⟩ := isCovariant_iff_evenOdd.mp hμ
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp hv.ne_zero
  rw [← length_parList_odd] at hs
  have h1 := h.wt_nonneg j (parList p .odd)[s]
  rw [hasWeight_iff.mp (hv.addStr (isOrder_evenOdd p) k).weight j hj] at h1
  dsimp only at h1
  rw [diagramReading_evenOdd_odd, par_getElem_parList (p := p), sgn_odd] at h1
  exact YoungDiagram.mem_iff_lt_colLen.mpr (by omega)

end GlRep

end VertexAlgebraTools
