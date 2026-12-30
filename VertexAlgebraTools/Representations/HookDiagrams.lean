module

public import VertexAlgebraTools.OperatorProducts.Commutants
public import VertexAlgebraTools.Representations.Weights
public import VertexAlgebraTools.Representations.DiagramReadings

/-!
# Hooks and the standard orders

Let `I` be a finite set of even and odd indices, with `M = evenCount p` even and `L = oddCount p` odd indices. The cells
of a Young diagram are pairs `(row, column)`, counted from zero. A Young diagram `l` belongs to the `(M|L)`-hook if it
does not contain the cell `(M, L)` (`InHook p l`). This is the condition that nothing is left of `l` after the last
index in a reading along an order of `I` (`diagramRest_eq_bot_iff_inHook`).

There are two standard orders: all even indices `e_0, …, e_{M-1}` first, and all odd indices `o_0, …, o_{L-1}` first.

* `evenOdd p`: the reading gives to `e_i` the length `l_i` of the row `i`, and to `o_j` the number `max(l'_j - M, 0)` of
  the cells of the column `j` below the first `M` rows, where `l'_j` is the length of the column
  (`diagramReading_evenOdd_even`, `diagramReading_evenOdd_odd`).
* `oddEven p`: the reading gives to `o_j` the length `l'_j` of the column `j`, and to `e_i` the number `max(l_i - L, 0)`
  of the cells of the row `i` to the right of the first `L` columns (`diagramReading_oddEven_odd`,
  `diagramReading_oddEven_even`).
* `exists_hookDiagram`: let `r_0 ≥ ⋯ ≥ r_{M-1}` and `c_0 ≥ ⋯ ≥ c_{L-1}` be natural numbers such that `c_j > 0` implies
  `r_i > j`. There is a diagram in the hook with these lengths `r_i` of the first `M` rows, and with `c_j` cells in the
  column `j` below these rows. So every function on `I` with the values `r_i` at `e_i` and `c_j` at `o_j` is a reading
  along `evenOdd p`.
* `exists_diagramStrip`: the step for inductions over the diagrams in a hook. One can remove a set of `k ≥ 1` cells such
  that the reading along a suitable order decreases by one for the first `k` indices of the order, which have the same
  parity, and does not change for the other indices.
* `isHorizontalStrip_of_hook`: a criterion for horizontal strips (`IsHorizontalStrip`) in a hook, in terms of the
  lengths of the first `L` columns and of rows.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools


/-! ### The standard orders -/

section Standard

variable {I : Type*} [Fintype I] (p : I → Parity)

/-- **The Young diagrams in the hook** of `𝔤𝔩(M|L)`: the cell in the row `M` and the column `L`, counted from zero, does
not belong to the diagram. Here `M` is the number of the even indices, and `L` is the number of the odd indices. -/
def InHook (l : YoungDiagram) : Prop := (evenCount p, oddCount p) ∉ l

/-- The list of the indices of a given parity, in an arbitrary order. -/
def parList (q : Parity) : List I := (Finset.univ.filter fun i => p i = q).toList

variable {p}

/-- The elements of the list of the indices of a given parity. -/
theorem mem_parList {q : Parity} {i : I} : i ∈ parList p q ↔ p i = q := by simp [parList]

/-- The elements of the list of the indices of the parity `q` have this parity. -/
theorem par_getElem_parList {q : Parity} {k : ℕ} (hk : k < (parList p q).length) : p (parList p q)[k] = q :=
  mem_parList.mp (List.getElem_mem hk)

/-- No index occurs twice in the list. -/
theorem nodup_parList (q : Parity) : (parList p q).Nodup := Finset.nodup_toList _

/-- The length of the list of the even indices is their number. -/
theorem length_parList_even : (parList p .even).length = evenCount p := Finset.length_toList _

/-- The length of the list of the odd indices is their number. -/
theorem length_parList_odd : (parList p .odd).length = oddCount p := Finset.length_toList _

variable (p)

/-- The order in which all even indices come before all odd indices. -/
def evenOdd : List I := parList p .even ++ parList p .odd

/-- The order in which all odd indices come before all even indices. -/
def oddEven : List I := parList p .odd ++ parList p .even

/-- An even index is not equal to an odd one. -/
private theorem disjoint_parList : ∀ i ∈ parList p .even, ∀ j ∈ parList p .odd, i ≠ j := by
  rintro i hi _ hj rfl
  rw [mem_parList] at hi hj
  rw [hi] at hj
  exact Parity.noConfusion hj

/-- The list `evenOdd p` contains every index exactly once. -/
theorem isOrder_evenOdd : IsOrder (evenOdd p) :=
  ⟨List.nodup_append.mpr ⟨nodup_parList _, nodup_parList _, disjoint_parList p⟩, fun i => by
    rw [evenOdd, List.mem_append, mem_parList, mem_parList]
    cases p i <;> simp⟩

/-- The list `oddEven p` contains every index exactly once. -/
theorem isOrder_oddEven : IsOrder (oddEven p) :=
  ⟨List.nodup_append.mpr ⟨nodup_parList _, nodup_parList _, fun i hi j hj h => disjoint_parList p j hj i hi h.symm⟩,
    fun i => by
      rw [oddEven, List.mem_append, mem_parList, mem_parList]
      cases p i <;> simp⟩

variable {p} [DecidableEq I] {l : YoungDiagram}

omit [DecidableEq I] in
/-- The number of the indices of a given parity in an order. -/
private theorem countPar_eq {o : List I} (ho : IsOrder o) (q : Parity) :
    countPar p q o = (Finset.univ.filter fun i => p i = q).card := by
  classical
  rw [countPar, List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (ho.nodup.filter _)]
  congr 1
  ext i
  simp [ho.mem i]

omit [DecidableEq I] in
/-- The number of the even indices in an order is the number of all even indices. -/
theorem countPar_even {o : List I} (ho : IsOrder o) : countPar p .even o = evenCount p := countPar_eq ho _

omit [DecidableEq I] in
/-- The number of the odd indices in an order is the number of all odd indices. -/
theorem countPar_odd {o : List I} (ho : IsOrder o) : countPar p .odd o = oddCount p := countPar_eq ho _

omit [DecidableEq I] in
/-- **Nothing is left of a diagram** after the last index if and only if the diagram belongs to the hook. -/
theorem diagramRest_eq_bot_iff_inHook {o : List I} (ho : IsOrder o) : diagramRest p l o = ⊥ ↔ InHook p l := by
  rw [diagramRest_eq_bot_iff, countPar_even ho, countPar_odd ho]
  rfl

/-- The reading for the even index with the number `k`, if all even indices come first: the length of the row `k`. -/
theorem diagramReading_evenOdd_even (l : YoungDiagram) {k : ℕ} (hk : k < (parList p .even).length) :
    diagramReading p l (evenOdd p) (parList p .even)[k] = l.rowLen k := by
  rw [evenOdd, diagramReading_append_left p (List.getElem_mem hk),
    diagramReading_getElem_even p (nodup_parList _) (fun i hi => mem_parList.mp hi) l hk]

/-- The reading for the odd index with the number `k`, if all even indices come first: the number of the cells of the
column `k` below the first `M` rows. -/
theorem diagramReading_evenOdd_odd (l : YoungDiagram) {k : ℕ} (hk : k < (parList p .odd).length) :
    diagramReading p l (evenOdd p) (parList p .odd)[k] = l.colLen k - evenCount p := by
  have h1 : (parList p .odd)[k] ∉ parList p .even := fun h => disjoint_parList p _ h _ (List.getElem_mem hk) rfl
  rw [evenOdd, diagramReading_append_right p h1, diagramRest_of_even p fun i hi => mem_parList.mp hi,
    diagramReading_getElem_odd p (nodup_parList _) (fun i hi => mem_parList.mp hi) _ hk, colLen_innerPart,
    length_parList_even]
  rfl

/-- The reading for the odd index with the number `k`, if all odd indices come first: the length of the column `k`. -/
theorem diagramReading_oddEven_odd (l : YoungDiagram) {k : ℕ} (hk : k < (parList p .odd).length) :
    diagramReading p l (oddEven p) (parList p .odd)[k] = l.colLen k := by
  rw [oddEven, diagramReading_append_left p (List.getElem_mem hk),
    diagramReading_getElem_odd p (nodup_parList _) (fun i hi => mem_parList.mp hi) l hk]

/-- The reading for the even index with the number `k`, if all odd indices come first: the number of the cells of the
row `k` to the right of the first `L` columns. -/
theorem diagramReading_oddEven_even (l : YoungDiagram) {k : ℕ} (hk : k < (parList p .even).length) :
    diagramReading p l (oddEven p) (parList p .even)[k] = l.rowLen k - oddCount p := by
  have h1 : (parList p .even)[k] ∉ parList p .odd := fun h => disjoint_parList p _ (List.getElem_mem hk) _ h rfl
  rw [oddEven, diagramReading_append_right p h1, diagramRest_of_odd p fun i hi => mem_parList.mp hi,
    diagramReading_getElem_even p (nodup_parList _) (fun i hi => mem_parList.mp hi) _ hk, rowLen_innerPart,
    length_parList_odd]
  rfl

omit [DecidableEq I] in
/-- A property holds for all indices if it holds for the elements of the list of the even indices and for those of the
list of the odd indices. -/
theorem forall_index {P : I → Prop} (he : ∀ k (hk : k < (parList p .even).length), P (parList p .even)[k])
    (ho : ∀ k (hk : k < (parList p .odd).length), P (parList p .odd)[k]) (i : I) : P i := by
  cases h : p i
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (mem_parList.mpr h)
    exact he k hk
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (mem_parList.mpr h)
    exact ho k hk

end Standard

/-! ### Constructions of diagrams -/

section Diagrams

/-- The Young diagram without the column `s`. -/
private def removeCol (l : YoungDiagram) (s : ℕ) : YoungDiagram where
  cells := (Finset.range (l.colLen 0) ×ˢ Finset.range (l.rowLen 0)).filter
    fun c => (c.1, if c.2 < s then c.2 else c.2 + 1) ∈ l
  isLowerSet := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨h1, h2⟩ h
    dsimp only at h1 h2
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h
    obtain ⟨h5, h6⟩ := Finset.mem_product.mp h3
    rw [Finset.mem_range] at h5 h6
    dsimp only at h4 h5 h6
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
      Finset.mem_range.mpr (by dsimp only; omega)⟩, l.up_left_mem h1 ?_ h4⟩
    dsimp only
    split_ifs <;> omega

/-- The cells of the diagram without the column `s`. -/
private theorem mem_removeCol {l : YoungDiagram} {s i j : ℕ} :
    (i, j) ∈ removeCol l s ↔ (i, if j < s then j else j + 1) ∈ l := by
  refine ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨?_, h⟩⟩
  have h1 : j ≤ if j < s then j else j + 1 := by split_ifs <;> omega
  exact Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (YoungDiagram.mem_iff_lt_colLen.mp (l.up_left_mem le_rfl (Nat.zero_le _) h)),
      Finset.mem_range.mpr (YoungDiagram.mem_iff_lt_rowLen.mp (l.up_left_mem (Nat.zero_le _) h1 h))⟩

/-- The lengths of the rows of the diagram without the column `s`. -/
private theorem rowLen_removeCol (l : YoungDiagram) (s i : ℕ) :
    (removeCol l s).rowLen i = if s < l.rowLen i then l.rowLen i - 1 else l.rowLen i := by
  refine eq_of_forall_lt_iff fun j => ?_
  rw [← YoungDiagram.mem_iff_lt_rowLen, mem_removeCol, YoungDiagram.mem_iff_lt_rowLen]
  split_ifs <;> omega

/-- The lengths of the columns of the diagram without the column `s`. -/
private theorem colLen_removeCol (l : YoungDiagram) (s j : ℕ) :
    (removeCol l s).colLen j = l.colLen (if j < s then j else j + 1) := by
  refine eq_of_forall_lt_iff fun i => ?_
  rw [← YoungDiagram.mem_iff_lt_colLen, mem_removeCol, YoungDiagram.mem_iff_lt_colLen]

/-- **Diagrams in the hook with given rows and columns.** Let `r_0 ≥ r_1 ≥ ⋯ ≥ r_{N-1}` and `c_0 ≥ c_1 ≥ ⋯ ≥ c_{L-1}` be
natural numbers such that `c_j > 0` implies `r_i > j` for all `i < N`. There is a diagram in the `(N|L)`-hook whose rows
`i < N` have the lengths `r_i`, and that has `c_j` cells in the column `j`, `j < L`, below the first `N` rows. -/
theorem exists_hookDiagram {N L : ℕ} {r c : ℕ → ℕ} (hr : ∀ i, i + 1 < N → r (i + 1) ≤ r i)
    (hc : ∀ j, j + 1 < L → c (j + 1) ≤ c j) (hrc : ∀ i j, i < N → j < L → 0 < c j → j < r i) :
    ∃ l : YoungDiagram, (N, L) ∉ l ∧ (∀ i, i < N → l.rowLen i = r i) ∧ ∀ j, j < L → l.colLen j - N = c j := by
  classical
  have hr' : ∀ i i', i ≤ i' → i' < N → r i' ≤ r i := fun i i' h => by
    induction i', h using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ k _ ih => exact fun hk => (hr k hk).trans (ih (by omega))
  have hc' : ∀ j j', j ≤ j' → j' < L → c j' ≤ c j := fun j j' h => by
    induction j', h using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ k _ ih => exact fun hk => (hc k hk).trans (ih (by omega))
  -- the cells in the first `N` rows, and the cells below these rows
  let P : ℕ × ℕ → Prop := fun x => (x.1 < N ∧ x.2 < r x.1) ∨ (N ≤ x.1 ∧ x.2 < L ∧ x.1 - N < c x.2)
  let l : YoungDiagram :=
    { cells := (Finset.range (N + ∑ j ∈ Finset.range L, c j) ×ˢ
        Finset.range (L + ∑ i ∈ Finset.range N, r i)).filter P
      isLowerSet := by
        rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨h1, h2⟩ h
        dsimp only at h1 h2
        obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h
        obtain ⟨h5, h6⟩ := Finset.mem_product.mp h3
        rw [Finset.mem_range] at h5 h6
        dsimp only at h5 h6
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
          Finset.mem_range.mpr (by dsimp only; omega)⟩, ?_⟩
        change (a < N ∧ b < r a) ∨ (N ≤ a ∧ b < L ∧ a - N < c b) at h4
        change (a' < N ∧ b' < r a') ∨ (N ≤ a' ∧ b' < L ∧ a' - N < c b')
        rcases h4 with ⟨h7, h8⟩ | ⟨h7, h8, h9⟩
        · have h10 := hr' a' a h1 h7
          exact Or.inl ⟨by omega, by omega⟩
        · have h10 := hc' b' b h2 h8
          -- a cell above a cell below the first `N` rows can belong to these rows; here the last assumption is used
          by_cases h11 : a' < N
          · have h12 := hrc a' b h11 h8 (by omega)
            exact Or.inl ⟨h11, by omega⟩
          · exact Or.inr ⟨by omega, by omega, by omega⟩ }
  -- the bounds for the rows and columns in the definition of `l` are satisfied by all cells with the property `P`
  have hl : ∀ i j, (i, j) ∈ l ↔ (i < N ∧ j < r i) ∨ (N ≤ i ∧ j < L ∧ i - N < c j) := by
    intro i j
    refine ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ?_, h⟩⟩
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · have h4 : r i ≤ ∑ i ∈ Finset.range N, r i :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr h1)
      exact ⟨Finset.mem_range.mpr (by dsimp only; omega), Finset.mem_range.mpr (by dsimp only; omega)⟩
    · have h4 : c j ≤ ∑ j ∈ Finset.range L, c j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr h2)
      exact ⟨Finset.mem_range.mpr (by dsimp only; omega), Finset.mem_range.mpr (by dsimp only; omega)⟩
  refine ⟨l, fun h => ?_, fun i hi => ?_, fun j hj => ?_⟩
  · rw [hl] at h
    omega
  · refine eq_of_forall_lt_iff fun j => ?_
    rw [← YoungDiagram.mem_iff_lt_rowLen, hl]
    omega
  · refine eq_of_forall_lt_iff fun i => ?_
    rw [Nat.lt_sub_iff_add_lt, ← YoungDiagram.mem_iff_lt_colLen, hl, Nat.add_sub_cancel]
    omega

end Diagrams

/-! ### Removing a strip -/

section RemoveStrip

variable {I : Type*} [Fintype I] [DecidableEq I] {p : I → Parity} {l : YoungDiagram}

/-- **Induction over the diagrams in a hook.** Let `l` be a diagram in the hook that is not empty. There is a diagram
`l'` in the hook, an order of the indices, and a set `A` of indices of one parity at the beginning of this order, such
that the reading of `l` is the reading of `l'` plus one for the indices in `A`. The set `A` is not empty, and `l` has
`|A|` cells more than `l'`.

If the cell `(0, L)` belongs to `l`, then `l'` is `l` without the column `L`, and `A` consists of the first even
indices. Otherwise `l` has at most `L` columns, `l'` is `l` without the first row, and `A` consists of the first odd
indices. -/
theorem exists_diagramStrip (hl : InHook p l) (h0 : l ≠ ⊥) : ∃ (l' : YoungDiagram) (A B : List I) (q : Parity),
    InHook p l' ∧
    IsOrder (A ++ B) ∧ A ≠ [] ∧ (∀ i ∈ A, p i = q) ∧
      (∀ i, diagramReading p l (A ++ B) i = diagramReading p l' (A ++ B) i + if i ∈ A then 1 else 0) ∧
        l.card = l'.card + A.length := by
  have hN : (parList p .even).length = evenCount p := length_parList_even
  have hL : (parList p .odd).length = oddCount p := length_parList_odd
  have h0' : (0, 0) ∈ l := by_contra fun h => h0 (eq_bot_iff_notMem.mpr h)
  -- the numbers of the cells follow from the readings
  have hcard : ∀ {l' : YoungDiagram} {A B : List I}, InHook p l' → IsOrder (A ++ B) →
      (∀ i, diagramReading p l (A ++ B) i = diagramReading p l' (A ++ B) i + if i ∈ A then 1 else 0) →
        l.card = l'.card + A.length := fun {l' A B} hl' ho h => by
    have h1 := sum_diagramReading p ho.nodup l
    have h2 := sum_diagramReading p ho.nodup l'
    have h3 : (⊥ : YoungDiagram).card = 0 := rfl
    rw [(diagramRest_eq_bot_iff_inHook ho).mpr hl, h3, add_zero] at h1
    rw [(diagramRest_eq_bot_iff_inHook ho).mpr hl', h3, add_zero] at h2
    have hA : A.Nodup := (List.nodup_append.mp ho.nodup).1
    have h4 : (A ++ B).toFinset.filter (· ∈ A) = A.toFinset := by
      ext i
      rw [Finset.mem_filter, List.mem_toFinset, List.mem_toFinset, List.mem_append]
      tauto
    rw [← h1, ← h2, ← List.toFinset_card_of_nodup hA, ← h4, Finset.card_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => h i
  by_cases h3 : (0, oddCount p) ∈ l
  · -- remove the column with the number `L`
    have h4 : l.colLen (oddCount p) ≤ evenCount p := by
      by_contra h5
      exact hl (YoungDiagram.mem_iff_lt_colLen.mpr (not_le.mp h5))
    have hl' : InHook p (removeCol l (oddCount p)) := fun h6 => by
      rw [mem_removeCol] at h6
      exact hl (l.up_left_mem le_rfl (by split_ifs <;> omega) h6)
    have h5 := YoungDiagram.mem_iff_lt_colLen.mp h3
    let A := (parList p .even).take (l.colLen (oddCount p))
    have hA' : ∀ i ∈ A, p i = .even := fun i hi => mem_parList.mp (List.mem_of_mem_take hi)
    have ho : evenOdd p = A ++ ((parList p .even).drop (l.colLen (oddCount p)) ++ parList p .odd) := by
      rw [← List.append_assoc, List.take_append_drop]; rfl
    have hr : ∀ i, diagramReading p l (evenOdd p) i = diagramReading p (removeCol l (oddCount p)) (evenOdd p) i +
        if i ∈ A then 1 else 0 := by
      refine forall_index (p := p) (fun k hk => ?_) fun k hk => ?_
      · rw [diagramReading_evenOdd_even, diagramReading_evenOdd_even, rowLen_removeCol]
        have h10 : (parList p .even)[k] ∈ A ↔ oddCount p < l.rowLen k := by
          rw [List.mem_take_iff_idxOf_lt (List.getElem_mem hk), (nodup_parList _).idxOf_getElem,
            ← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen]
        simp only [h10]
        split_ifs <;> omega
      · have h10 : (parList p .odd)[k] ∉ A := fun h => by
          have h11 := hA' _ h
          rw [par_getElem_parList (p := p)] at h11
          exact Parity.noConfusion h11
        rw [diagramReading_evenOdd_odd, diagramReading_evenOdd_odd, colLen_removeCol, ite_eq_left (by omega),
          ite_eq_right h10, add_zero]
    refine ⟨_, A, _, .even, hl', ho ▸ isOrder_evenOdd p, fun h => ?_, hA', ho ▸ hr,
      hcard hl' (ho ▸ isOrder_evenOdd p) (ho ▸ hr)⟩
    have h6 : A.length = min (l.colLen (oddCount p)) (parList p .even).length := List.length_take
    rw [h, List.length_nil] at h6
    omega
  · -- remove the first row
    have h4 : l.rowLen 0 ≤ oddCount p := by
      by_contra h5
      exact h3 (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
    have hl' : InHook p (innerPart l 1 0) := fun h6 =>
      hl (l.up_left_mem (Nat.le_add_right _ _) le_rfl (mem_innerPart.mp h6))
    have h5 := YoungDiagram.mem_iff_lt_rowLen.mp h0'
    let A := (parList p .odd).take (l.rowLen 0)
    have hA' : ∀ i ∈ A, p i = .odd := fun i hi => mem_parList.mp (List.mem_of_mem_take hi)
    have ho : oddEven p = A ++ ((parList p .odd).drop (l.rowLen 0) ++ parList p .even) := by
      rw [← List.append_assoc, List.take_append_drop]; rfl
    have hr : ∀ i, diagramReading p l (oddEven p) i = diagramReading p (innerPart l 1 0) (oddEven p) i +
        if i ∈ A then 1 else 0 := by
      refine forall_index (p := p) (fun k hk => ?_) fun k hk => ?_
      · have h10 : (parList p .even)[k] ∉ A := fun h => by
          have h11 := hA' _ h
          rw [par_getElem_parList (p := p)] at h11
          exact Parity.noConfusion h11
        have h11 := l.rowLen_anti 0 k (Nat.zero_le _)
        have h12 := l.rowLen_anti 0 (k + 1) (Nat.zero_le _)
        rw [diagramReading_oddEven_even, diagramReading_oddEven_even, rowLen_innerPart, ite_eq_right h10]
        omega
      · rw [diagramReading_oddEven_odd, diagramReading_oddEven_odd, colLen_innerPart]
        have h10 : (parList p .odd)[k] ∈ A ↔ 0 < l.colLen k := by
          rw [List.mem_take_iff_idxOf_lt (List.getElem_mem hk), (nodup_parList _).idxOf_getElem,
            ← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen]
        simp only [h10, Nat.add_zero]
        split_ifs <;> omega
    refine ⟨_, A, _, .odd, hl', ho ▸ isOrder_oddEven p, fun h => ?_, hA', ho ▸ hr,
      hcard hl' (ho ▸ isOrder_oddEven p) (ho ▸ hr)⟩
    have h6 : A.length = min (l.rowLen 0) (parList p .odd).length := List.length_take
    rw [h, List.length_nil] at h6
    omega

end RemoveStrip

/-! ### Horizontal strips -/

section Strips

variable {l m : YoungDiagram}

/-- **A criterion for horizontal strips in a hook.** Let `m` belong to the `(N|L)`-hook. Suppose that
`l'_j ≤ m'_j ≤ l'_j + 1` holds for the lengths of the first `L` columns of `l` and `m`, that every row of `l` that meets
the column `L` is not longer than the same row of `m`, and that `m_{i+1} ≤ l_i` holds for the lengths of the rows, if
`i + 1 < N`. Then `m/l` is a horizontal strip. -/
theorem isHorizontalStrip_of_hook {N L : ℕ} (hm : (N, L) ∉ m)
    (h1 : ∀ j < L, l.colLen j ≤ m.colLen j ∧ m.colLen j ≤ l.colLen j + 1)
    (h2 : ∀ i, (i, L) ∈ l → l.rowLen i ≤ m.rowLen i) (h3 : ∀ i, i + 1 < N → m.rowLen (i + 1) ≤ l.rowLen i) :
    IsHorizontalStrip l m := by
  refine ⟨fun ⟨i, j⟩ hc => ?_, fun j => ?_⟩
  · have h4 : (i, j) ∈ l := hc
    by_cases hj : j < L
    · exact YoungDiagram.mem_iff_lt_colLen.mpr ((YoungDiagram.mem_iff_lt_colLen.mp h4).trans_le (h1 j hj).1)
    · exact YoungDiagram.mem_iff_lt_rowLen.mpr ((YoungDiagram.mem_iff_lt_rowLen.mp h4).trans_le
        (h2 i (l.up_left_mem le_rfl (not_lt.mp hj) h4)))
  · by_cases hj : j < L
    · exact (h1 j hj).2
    · by_contra h4
      have h5 : (l.colLen j + 1, j) ∈ m := YoungDiagram.mem_iff_lt_colLen.mpr (not_le.mp h4)
      have h6 : (l.colLen j, j) ∉ l := fun h => lt_irrefl _ (YoungDiagram.mem_iff_lt_colLen.mp h)
      have h7 : l.colLen j + 1 < N := by
        by_contra h7
        exact hm (m.up_left_mem (not_lt.mp h7) (not_lt.mp hj) h5)
      have h8 := h3 _ h7
      rw [YoungDiagram.mem_iff_lt_rowLen] at h5 h6
      omega

end Strips

end VertexAlgebraTools
