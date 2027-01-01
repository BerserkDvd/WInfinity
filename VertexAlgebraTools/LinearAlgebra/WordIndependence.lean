module

public import VertexAlgebraTools.LinearAlgebra.WordSeparation

/-!
# Independence from tests of unbounded depth

If the leading words of a family have distinct multisets of letters, every
finite combination in the intersection of all test kernels has zero coefficients.
The vectors themselves may differ from these words by terms of lower cost.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.FilteredWords.Detector

variable {R A I J : Type*} [CommRing R] [Ring A] [Algebra R A] {F : FilteredWords R A I}
  (T : Detector F) [IsDomain R] [CharZero R] (w : J → List I) (v : J → A)
  (distinct : ∀ i j, (w i).Perm (w j) → i = j)
  (symbol : ∀ i, v i - F.word (w i) ∈ F.piece (F.cost (w i) - 1))

include distinct symbol

/-- Detection of the coefficient at a word of maximal cost suffices for every finite sum. -/
theorem coefficients {c : J →₀ R} (h : ∀ d, (Finsupp.linearCombination R v) c ∈ T.test d) :
    c = 0 := by
  classical
  by_contra hn
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image c.support (fun i => F.cost (w i))
    (Finsupp.support_nonempty_iff.mpr hn)
  apply Finsupp.mem_support_iff.mp hi
  apply T.leading (l := w i) (Nat.lt_succ_self _) (h _)
  rw [Finsupp.linearCombination_apply, Finsupp.sum, ← Finset.add_sum_erase _ _ hi,
    add_sub_right_comm, ← smul_sub]
  refine add_mem ((F.rest _).smul_mem _ (F.lower _ (symbol i))) ?_
  refine Submodule.sum_mem _ fun j hj => (F.rest _).smul_mem _ ?_
  obtain ⟨hne, hj⟩ := Finset.mem_erase.mp hj
  rw [← sub_add_cancel (v j) (F.word (w j))]
  have le := hmax j hj
  refine add_mem (F.lower _ (F.mono (by omega) (symbol j))) ?_
  rcases le.eq_or_lt with he | he
  · exact F.other he (fun p => hne (distinct _ _ p))
  · exact F.lower _ (F.mono (by omega) (F.word_mem _))

include T in
/-- If there is a detector, vectors whose leading words have different multisets of letters are linearly independent. -/
theorem independent : LinearIndependent R v := by
  refine linearIndependent_iff.mpr fun c hc => T.coefficients w v distinct symbol fun d => ?_
  rw [hc]
  exact zero_mem _

/-- A spanning family of distinct leading multisets makes the tests jointly faithful. -/
theorem faithful (span : Submodule.span R (Set.range v) = ⊤) {x : A}
    (h : ∀ d, x ∈ T.test d) : x = 0 := by
  have hx : x ∈ Submodule.span R (Set.range v) := by rw [span]; exact Submodule.mem_top
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
  have e : c = 0 := T.coefficients w v distinct symbol h
  rw [e, Finsupp.sum_zero_index]

end VertexAlgebraTools.FilteredWords.Detector
