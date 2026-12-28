module

public import W1Infinity.Foundation.VertexAlgebra
public import W1Infinity.Boxes.YoungDiagrams

/-!
# Readings of Young diagrams along an order of even and odd indices

The cells of a Young diagram are pairs `(row, column)`, counted from zero. Let `o` be a list of indices, each of which
is even or odd. The reading of a Young diagram `l` along `o` is a function on the set of the indices. If the first index
of the list is even, then it takes the length of the first row and removes this row. If it is odd, then it takes the
length of the first column and removes this column. Then the next index does the same with the remaining diagram, and so
on (`reading`). The indices that are not in the list get the value zero. The diagram that is left after the last index
is `rest p l o`, where `p` is the parity of the indices.

If the list contains every index exactly once and nothing is left, then the reading is the highest weight of an
irreducible finite dimensional representation of `𝔤𝔩(N|L)`, where `N` and `L` are the numbers of the even and of the odd
indices. The list gives the Borel subalgebra, and `l` is the type of the representation (`GlRep.IsCovariant` in
`W1Infinity.BRST.Representations.GlOrders`).

* `rest_eq`: the diagram `rest p l o` is `innerPart l r s`, that is, `l` without the first `r` rows and the first `s`
  columns, where `r` and `s` are the numbers of the even and of the odd indices in `o`. So it does not depend on the
  order of the indices, and it is empty if and only if the cell in the row `r` and the column `s` does not belong to
  `l` (`rest_eq_bot_iff`).
* `reading_append_left`, `reading_append_right`: the reading along the composition of two lists. The second list reads
  the diagram that the first one leaves.
* `reading_getElem_even`, `reading_getElem_odd`: along a list of different even indices `e_0, e_1, …` the index `e_i`
  takes the length of the row `i`, and along a list of different odd indices `o_0, o_1, …` the index `o_j` takes the
  length of the column `j`.
* `reading_congr`: the reading depends only on the cells that are removed.
* `eq_of_reading_eq`: a diagram with nothing left is determined by its reading along a list without repetitions.
* `sum_reading`: for a list without repetitions the sum of the values of the reading is the number of the removed cells.
-/

@[expose] public section

namespace W1Infinity.BRST

open W1Infinity.VOA

/-! ### Equality of diagrams -/

variable {l l' : YoungDiagram} {r s : ℕ}

/-- Two Young diagrams are equal if they have the same cells. -/
theorem diagram_ext (h : ∀ i j, (i, j) ∈ l ↔ (i, j) ∈ l') : l = l' := SetLike.ext fun c => h c.1 c.2

/-- A diagram is empty if and only if it does not contain the cell `(0, 0)`. -/
theorem eq_bot_iff_notMem : l = ⊥ ↔ (0, 0) ∉ l := by
  rw [← innerPart_eq_bot_iff, innerPart_zero]

/-! ### One index -/

/-- The length of the first row for an even index, and of the first column for an odd index. -/
def firstLen : Parity → YoungDiagram → ℕ
  | .even, l => l.rowLen 0
  | .odd, l => l.colLen 0

/-- The diagram without the first row for an even index, and without the first column for an odd index. -/
def strip : Parity → YoungDiagram → YoungDiagram
  | .even, l => innerPart l 1 0
  | .odd, l => innerPart l 0 1

/-- If two rows or columns are removed one after the other, their order does not matter. -/
theorem strip_strip (q q' : Parity) (l : YoungDiagram) : strip q' (strip q l) = strip q (strip q' l) := by
  cases q <;> cases q' <;> simp only [strip, innerPart_innerPart]

/-- If the first row is removed, then the next one is not longer. The same holds for the columns. -/
theorem firstLen_strip_le (q : Parity) (l : YoungDiagram) : firstLen q (strip q l) ≤ firstLen q l := by
  cases q
  · rw [strip, firstLen, firstLen, rowLen_innerPart]
    exact (Nat.sub_le _ _).trans (l.rowLen_anti _ _ (Nat.zero_le _))
  · rw [strip, firstLen, firstLen, colLen_innerPart]
    exact (Nat.sub_le _ _).trans (l.colLen_anti _ _ (Nat.zero_le _))

/-- If the first row is removed, then the first column becomes shorter by one cell, and if the first column is removed,
then the first row does. (An empty row or column stays empty.) -/
theorem firstLen_strip_of_ne {q q' : Parity} (h : q ≠ q') (l : YoungDiagram) :
    firstLen q' (strip q l) = firstLen q' l - 1 := by
  cases q <;> cases q'
  · exact absurd rfl h
  · rw [strip, firstLen, firstLen, colLen_innerPart]
  · rw [strip, firstLen, firstLen, rowLen_innerPart]
  · exact absurd rfl h

/-- The first row or column is empty if and only if the diagram is empty. -/
theorem firstLen_eq_zero_iff {q : Parity} : firstLen q l = 0 ↔ l = ⊥ := by
  rw [eq_bot_iff_notMem]
  cases q
  · rw [firstLen, YoungDiagram.mem_iff_lt_rowLen, not_lt, Nat.le_zero]
  · rw [firstLen, YoungDiagram.mem_iff_lt_colLen, not_lt, Nat.le_zero]

/-- A diagram is determined by the length of the first row and the diagram without this row. The same holds for the
columns. -/
theorem eq_of_firstLen_eq {q : Parity} (h1 : firstLen q l = firstLen q l') (h2 : strip q l = strip q l') : l = l' := by
  cases q
  · refine diagram_ext fun i j => ?_
    cases i with
    | zero => rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen]; exact (congrArg (j < ·) h1).to_iff
    | succ i =>
      have h3 : (i, j) ∈ innerPart l 1 0 ↔ (i, j) ∈ innerPart l' 1 0 := (congrArg ((i, j) ∈ ·) h2).to_iff
      rwa [mem_innerPart, mem_innerPart] at h3
  · refine diagram_ext fun i j => ?_
    cases j with
    | zero => rw [YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_colLen]; exact (congrArg (i < ·) h1).to_iff
    | succ j =>
      have h3 : (i, j) ∈ innerPart l 0 1 ↔ (i, j) ∈ innerPart l' 0 1 := (congrArg ((i, j) ∈ ·) h2).to_iff
      rwa [mem_innerPart, mem_innerPart] at h3

/-- The number of the cells of the first row or column and the number of the other cells add up to the number of all
cells. -/
theorem firstLen_add_card (q : Parity) (l : YoungDiagram) : firstLen q l + (strip q l).card = l.card := by
  cases q
  · simpa [YoungDiagram.card, firstLen, strip] using (sum_cells_row l fun _ => (1 : ℕ)).symm
  · simpa [YoungDiagram.card, firstLen, strip] using (sum_cells_col l fun _ => (1 : ℕ)).symm

/-! ### Readings -/

variable {I : Type*} (p : I → Parity)

/-- **The diagram that is left after the last index** of the list `o`: every even index removes the first row, and every
odd index the first column. -/
def rest : YoungDiagram → List I → YoungDiagram
  | l, [] => l
  | l, i :: o => rest (strip (p i) l) o

/-- The number of the indices of the parity `q` in a list. -/
def countPar (q : Parity) (o : List I) : ℕ := o.countP fun i => p i = q

/-- **The remaining diagram** is the diagram without the first `r` rows and the first `s` columns, where `r` and `s` are
the numbers of the even and of the odd indices in the list. -/
theorem rest_eq (l : YoungDiagram) (o : List I) :
    rest p l o = innerPart l (countPar p .even o) (countPar p .odd o) := by
  induction o generalizing l with
  | nil => exact innerPart_zero.symm
  | cons i o ih =>
    rw [rest, ih]
    cases h : p i <;> simp [strip, innerPart_innerPart, countPar, h, Nat.add_comm]

/-- **Nothing is left** if and only if the cell in the row `r` and the column `s` does not belong to the diagram, where
`r` and `s` are the numbers of the even and of the odd indices in the list. -/
theorem rest_eq_bot_iff {o : List I} : rest p l o = ⊥ ↔ (countPar p .even o, countPar p .odd o) ∉ l := by
  rw [rest_eq, innerPart_eq_bot_iff]

/-- The remaining diagram does not depend on the order of the indices. -/
theorem rest_perm {o o' : List I} (h : o.Perm o') (l : YoungDiagram) : rest p l o = rest p l o' := by
  rw [rest_eq, rest_eq, countPar, countPar, countPar, countPar, h.countP_eq, h.countP_eq]

/-- The remaining diagram for two lists, one after the other. -/
theorem rest_append (l : YoungDiagram) (o o' : List I) : rest p l (o ++ o') = rest p (rest p l o) o' := by
  induction o generalizing l with
  | nil => rfl
  | cons i o ih => exact ih _

variable [DecidableEq I]

/-- **The reading of a Young diagram along a list of indices.** An even index takes the length of the first row and
removes this row, an odd index takes the length of the first column and removes this column. Indices that are not in the
list get the value zero. -/
def reading : YoungDiagram → List I → I → ℕ
  | _, [], _ => 0
  | l, i :: o, j => if j = i then firstLen (p i) l else reading (strip (p i) l) o j

/-- The reading for the first index of the list. -/
theorem reading_cons_self (l : YoungDiagram) (i : I) (o : List I) : reading p l (i :: o) i = firstLen (p i) l := by
  rw [reading, ite_eq_left rfl]

/-- The reading for the other indices of the list. -/
theorem reading_cons_of_ne {i j : I} (h : j ≠ i) (l : YoungDiagram) (o : List I) :
    reading p l (i :: o) j = reading p (strip (p i) l) o j := by
  rw [reading, ite_eq_right h]

/-- The reading for an index in the first of two lists. -/
theorem reading_append_left {j : I} {o : List I} (h : j ∈ o) (l : YoungDiagram) (o' : List I) :
    reading p l (o ++ o') j = reading p l o j := by
  induction o generalizing l with
  | nil => simp at h
  | cons i o ih =>
    rw [List.cons_append]
    by_cases hj : j = i
    · subst hj
      rw [reading_cons_self, reading_cons_self]
    · rw [reading_cons_of_ne p hj, reading_cons_of_ne p hj, ih ((List.mem_cons.mp h).resolve_left hj)]

/-- The reading for an index that is not in the first of two lists: the second list reads the diagram that the first one
leaves. -/
theorem reading_append_right {j : I} {o : List I} (h : j ∉ o) (l : YoungDiagram) (o' : List I) :
    reading p l (o ++ o') j = reading p (rest p l o) o' j := by
  induction o generalizing l with
  | nil => rfl
  | cons i o ih =>
    rw [List.mem_cons, not_or] at h
    rw [List.cons_append, reading_cons_of_ne p h.1, ih h.2]
    rfl

/-- The reading of the empty diagram is zero. -/
theorem reading_bot (o : List I) (j : I) : reading p ⊥ o j = 0 := by
  induction o with
  | nil => rfl
  | cons i o ih =>
    have h1 : strip (p i) ⊥ = ⊥ := by
      cases p i <;> exact innerPart_eq_bot_iff.mpr (YoungDiagram.notMem_bot _)
    by_cases h : j = i
    · subst h
      rw [reading_cons_self]
      exact firstLen_eq_zero_iff.mpr rfl
    · rw [reading_cons_of_ne p h, h1, ih]

variable {p} in
/-- **A diagram with nothing left is determined by its reading.** Let `o` be a list without repetitions. If two diagrams
have the same reading along `o`, and if nothing is left of them after the last index, then they are equal. -/
theorem eq_of_reading_eq {o : List I} (ho : o.Nodup) (h : ∀ i ∈ o, reading p l o i = reading p l' o i)
    (hl : rest p l o = ⊥) (hl' : rest p l' o = ⊥) : l = l' := by
  induction o generalizing l l' with
  | nil => exact hl.trans hl'.symm
  | cons i o ih =>
    refine eq_of_firstLen_eq (q := p i) ?_ (ih ho.of_cons (fun j hj => ?_) hl hl')
    · have h1 := h i List.mem_cons_self
      rwa [reading_cons_self, reading_cons_self] at h1
    · have h1 := h j (List.mem_cons_of_mem _ hj)
      have h2 : j ≠ i := fun e => (List.nodup_cons.mp ho).1 (e ▸ hj)
      rwa [reading_cons_of_ne p h2, reading_cons_of_ne p h2] at h1

/-- **The sum of the values of the reading** along a list without repetitions is the number of the cells that are
removed: together with the number of the remaining cells it is the number of all cells. -/
theorem sum_reading {o : List I} (ho : o.Nodup) (l : YoungDiagram) :
    ∑ i ∈ o.toFinset, reading p l o i + (rest p l o).card = l.card := by
  induction o generalizing l with
  | nil => simp [rest]
  | cons i o ih =>
    have h1 : i ∉ o := (List.nodup_cons.mp ho).1
    have h2 : ∑ j ∈ o.toFinset, reading p l (i :: o) j = ∑ j ∈ o.toFinset, reading p (strip (p i) l) o j :=
      Finset.sum_congr rfl fun j hj => reading_cons_of_ne p (fun e => h1 (by simpa [e] using hj)) _ _
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using h1), reading_cons_self, add_assoc, h2,
      ← firstLen_add_card (p i) l]
    exact congrArg _ (ih ho.of_cons (strip (p i) l))

/-- Readings along the image of a list under an injective map `e`: the index `e i` has the same value as `i`, if the
parity of `i` is the one of `e i`. -/
theorem reading_map {I' : Type*} [DecidableEq I'] {e : I' → I} (he : Function.Injective e) (l : YoungDiagram)
    (o : List I') (i : I') : reading p l (o.map e) (e i) = reading (p ∘ e) l o i := by
  induction o generalizing l with
  | nil => rfl
  | cons j o ih =>
    rw [List.map_cons]
    by_cases h : i = j
    · subst h
      rw [reading_cons_self, reading_cons_self]
      rfl
    · rw [reading_cons_of_ne p (fun h' => h (he h')), reading_cons_of_ne _ h, ih]
      rfl

omit [DecidableEq I] in
/-- The remaining diagram for the image of a list under a map. -/
theorem rest_map {I' : Type*} (e : I' → I) (l : YoungDiagram) (o : List I') :
    rest p l (o.map e) = rest (p ∘ e) l o := by
  induction o generalizing l with
  | nil => rfl
  | cons j o ih => exact ih _

/-! ### The cells that are removed -/

/-- The reading depends only on the cells that are removed: if two diagrams have the same cells in the first `r` rows
and in the first `s` columns, where `r` and `s` are the numbers of the even and of the odd indices in the list, then
they have the same reading. -/
theorem reading_congr {o : List I} (h : ∀ i j, i < countPar p .even o ∨ j < countPar p .odd o →
    ((i, j) ∈ l ↔ (i, j) ∈ l')) (k : I) : reading p l o k = reading p l' o k := by
  induction o generalizing l l' with
  | nil => rfl
  | cons i o ih =>
    have h1 : countPar p .even (i :: o) = countPar p .even o + if p i = .even then 1 else 0 := by
      simp [countPar, List.countP_cons]
    have h2 : countPar p .odd (i :: o) = countPar p .odd o + if p i = .odd then 1 else 0 := by
      simp [countPar, List.countP_cons]
    rw [h1, h2] at h
    by_cases hk : k = i
    · subst hk
      rw [reading_cons_self, reading_cons_self]
      cases hp : p k
      · simp only [hp, ite_true] at h
        refine eq_of_forall_lt_iff fun j => ?_
        rw [firstLen, firstLen, ← YoungDiagram.mem_iff_lt_rowLen, ← YoungDiagram.mem_iff_lt_rowLen]
        exact h 0 j (Or.inl (Nat.succ_pos _))
      · simp only [hp, ite_true] at h
        refine eq_of_forall_lt_iff fun j => ?_
        rw [firstLen, firstLen, ← YoungDiagram.mem_iff_lt_colLen, ← YoungDiagram.mem_iff_lt_colLen]
        exact h j 0 (Or.inr (Nat.succ_pos _))
    · rw [reading_cons_of_ne p hk, reading_cons_of_ne p hk]
      refine ih fun a b hab => ?_
      cases hp : p i
      · simp only [hp, ite_true, reduceCtorEq, ite_false] at h
        rw [strip, strip, mem_innerPart, mem_innerPart]
        exact h _ _ (by omega)
      · simp only [hp, ite_true, reduceCtorEq, ite_false] at h
        rw [strip, strip, mem_innerPart, mem_innerPart]
        exact h _ _ (by omega)

/-! ### Explicit formulas -/

/-- Along a list of different even indices the index with the position `k` takes the length of the row `k`. Positions
are counted from zero. -/
theorem reading_getElem_even {o : List I} (ho : o.Nodup) (he : ∀ i ∈ o, p i = .even) (l : YoungDiagram) {k : ℕ}
    (hk : k < o.length) : reading p l o o[k] = l.rowLen k := by
  induction o generalizing l k with
  | nil => simp at hk
  | cons i o ih =>
    have hi := he i List.mem_cons_self
    cases k with
    | zero =>
      rw [List.getElem_cons_zero, reading_cons_self, hi]
      rfl
    | succ k =>
      have h1 : o[k]'(Nat.lt_of_succ_lt_succ hk) ≠ i := fun e => (List.nodup_cons.mp ho).1 (e ▸ List.getElem_mem _)
      rw [List.getElem_cons_succ, reading_cons_of_ne p h1, ih ho.of_cons fun j hj => he j (List.mem_cons_of_mem _ hj),
        hi, strip, rowLen_innerPart]
      rfl

/-- Along a list of different odd indices the index with the position `k` takes the length of the column `k`. Positions
are counted from zero. -/
theorem reading_getElem_odd {o : List I} (ho : o.Nodup) (he : ∀ i ∈ o, p i = .odd) (l : YoungDiagram) {k : ℕ}
    (hk : k < o.length) : reading p l o o[k] = l.colLen k := by
  induction o generalizing l k with
  | nil => simp at hk
  | cons i o ih =>
    have hi := he i List.mem_cons_self
    cases k with
    | zero =>
      rw [List.getElem_cons_zero, reading_cons_self, hi]
      rfl
    | succ k =>
      have h1 : o[k]'(Nat.lt_of_succ_lt_succ hk) ≠ i := fun e => (List.nodup_cons.mp ho).1 (e ▸ List.getElem_mem _)
      rw [List.getElem_cons_succ, reading_cons_of_ne p h1, ih ho.of_cons fun j hj => he j (List.mem_cons_of_mem _ hj),
        hi, strip, colLen_innerPart]
      rfl

omit [DecidableEq I] in
/-- A list of `k` even indices removes the first `k` rows. -/
theorem rest_of_even {o : List I} (he : ∀ i ∈ o, p i = .even) (l : YoungDiagram) :
    rest p l o = innerPart l o.length 0 := by
  have h1 : countPar p .even o = o.length := List.countP_eq_length.mpr (by simpa using he)
  have h2 : countPar p .odd o = 0 := List.countP_eq_zero.mpr fun i hi => by simp [he i hi]
  rw [rest_eq, h1, h2]

omit [DecidableEq I] in
/-- A list of `k` odd indices removes the first `k` columns. -/
theorem rest_of_odd {o : List I} (he : ∀ i ∈ o, p i = .odd) (l : YoungDiagram) :
    rest p l o = innerPart l 0 o.length := by
  have h1 : countPar p .odd o = o.length := List.countP_eq_length.mpr (by simpa using he)
  have h2 : countPar p .even o = 0 := List.countP_eq_zero.mpr fun i hi => by simp [he i hi]
  rw [rest_eq, h1, h2]

end W1Infinity.BRST
