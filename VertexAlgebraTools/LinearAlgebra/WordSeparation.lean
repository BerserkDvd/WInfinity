module

public import VertexAlgebraTools.LinearAlgebra.WordDerivative
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.Finset.Max

/-!
# Leading coefficients that vanish on the kernels of a family of tests

Let `F` be a filtration by the cost of words (`FilteredWords`), and let `test d`, `d = 0, 1, 2, …`, be submodules of
the algebra, for example the kernels of linear maps. Every letter has two natural numbers, its depth and its height;
the depth of a word is the sum over its letters. A `Detector` consists of two assumptions.
* `diagonal`: if all letters of a word `l` have the height zero, and if the depth of `l` is smaller than `d`, then the
  coefficient of `l` in the leading part of an element of `test d` is zero.
* `step`: for a letter of positive height there is a commutator that maps `test d` to some `test k` and replaces this
  letter by a letter of smaller height, whose cost is larger than that of the whole word.

Let the base ring be a domain of characteristic zero. By induction on the height the first assumption then holds for
all words of depth smaller than `d` (`Detector.leading`). So if words with different multisets of letters span the
algebra, and if a submodule `N` of `test d` contains those of depth at least `d`, then `N = test d`
(`Detector.exact_kernel`).
-/

@[expose] public section

namespace VertexAlgebraTools.FilteredWords

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R A I : Type*} [CommRing R] [Ring A] [Algebra R A] {F : FilteredWords R A I}

/-- Data for reducing the test on words to a test on a distinguished subalphabet. -/
structure Detector (F : FilteredWords R A I) where
  test : ℕ → Submodule R A
  depth : I → ℕ
  height : I → ℕ
  diagonal : ∀ {d l x c}, (∀ i ∈ l, height i = 0) → (l.map depth).sum < d →
    x ∈ test d → x - c • F.word l ∈ F.rest l → (c : R) = 0
  step : ∀ {d i l}, 0 < height i → ((i :: l).map depth).sum < d →
    ∃ (D : Replacement F) (k : ℕ), F.cost (i :: l) < F.deg (D.index i) ∧ D.coeff i ≠ 0 ∧
      height (D.index i) < height i ∧ ((D.index i :: l).map depth).sum < k ∧
      ∀ x ∈ test d, ⁅D.op, x⁆ ∈ test k

namespace Detector

variable (T : Detector F) [IsDomain R] [CharZero R]

/-- No leading coefficient of smaller depth survives the test. -/
theorem leading {l : List I} {d : ℕ} {x : A} {c : R} (hl : (l.map T.depth).sum < d)
    (hx : x ∈ T.test d) (hc : x - c • F.word l ∈ F.rest l) : c = 0 := by
  classical
  by_contra hn
  by_cases h : ∀ i ∈ l, T.height i = 0
  · exact hn (T.diagonal h hl hx hc)
  push Not at h
  obtain ⟨i, hi, he⟩ := h
  let b := l.erase i
  have hp : l.Perm (i :: b) := List.perm_cons_erase hi
  have e : F.rest l = F.rest (i :: b) := by
    unfold rest
    simp only [F.cost_perm hp, show ∀ m : List I, m.Perm l ↔ m.Perm (i :: b) from
      fun m => ⟨fun g => g.trans hp, fun g => g.trans hp.symm⟩]
  rw [e] at hc
  have hb : x - c • F.word (i :: b) ∈ F.rest (i :: b) := by
    have ha := (F.rest _).smul_mem c (F.lower _ (F.perm hp))
    rw [smul_sub] at ha
    simpa only [sub_add_sub_cancel] using add_mem hc ha
  rw [(hp.map T.depth).sum_eq] at hl
  obtain ⟨D, k, hD, ha, hh, hk, hs⟩ := T.step (Nat.pos_of_ne_zero he) hl
  have ht := D.select hD hb
  have hz : (((i :: b).count i : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.mpr (by simp)
  exact mul_ne_zero hn (mul_ne_zero hz ha) (leading hk (hs x hx) ht)
termination_by (l.map T.height).sum
decreasing_by
  rw [(hp.map T.height).sum_eq]
  simp only [List.map_cons, List.sum_cons]
  exact Nat.add_lt_add_right hh _

variable {J : Type*} (w : J → List I)

private theorem by_sum (unique : ∀ i j, (w i).Perm (w j) → i = j)
    {d : ℕ} {N : Submodule R A} (sub : N ≤ T.test d)
    (deep : ∀ i, d ≤ ((w i).map T.depth).sum → F.word (w i) ∈ N)
    (c : J → R) (s : Finset J) (hs : ∑ i ∈ s, c i • F.word (w i) ∈ T.test d) :
    ∑ i ∈ s, c i • F.word (w i) ∈ N := by
  classical
  by_cases h : s.Nonempty
  · obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image s (fun i => F.cost (w i)) h
    have hm : c i • F.word (w i) ∈ N := by
      by_cases hd : d ≤ ((w i).map T.depth).sum
      · exact N.smul_mem _ (deep i hd)
      have hr : (∑ j ∈ s, c j • F.word (w j)) - c i • F.word (w i) ∈ F.rest (w i) := by
        rw [← Finset.sum_erase_eq_sub hi]
        refine Submodule.sum_mem _ fun j hj => (F.rest _).smul_mem _ ?_
        obtain ⟨hne, hj⟩ := Finset.mem_erase.mp hj
        rcases (hmax j hj).eq_or_lt with he | he
        · exact F.other he (fun p => hne (unique _ _ p))
        · exact F.lower _ (F.mono (by omega) (F.word_mem _))
      rw [T.leading (lt_of_not_ge hd) hs hr, zero_smul]
      exact N.zero_mem
    rw [← Finset.add_sum_erase _ _ hi] at hs ⊢
    exact N.add_mem hm (by_sum unique sub deep c (s.erase i)
      (((T.test d).add_mem_iff_right (sub hm)).mp hs))
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]
termination_by s.card
decreasing_by
  classical
  exact Finset.card_erase_lt_of_mem hi

/-- If the normal words span, and each multiset has at most one normal representative,
the test kernel consists exactly of the prescribed submodule of deep words. -/
theorem exact_kernel (span : Submodule.span R (Set.range (fun j => F.word (w j))) = ⊤)
    (unique : ∀ i j, (w i).Perm (w j) → i = j)
    {d : ℕ} {N : Submodule R A} (sub : N ≤ T.test d)
    (deep : ∀ i, d ≤ ((w i).map T.depth).sum → F.word (w i) ∈ N) :
    T.test d = N := by
  apply le_antisymm _ sub
  intro x hx
  have h : x ∈ Submodule.span R (Set.range (fun j => F.word (w j))) := by rw [span]; exact Submodule.mem_top
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h
  exact T.by_sum w unique sub deep c c.support hx

end Detector

end VertexAlgebraTools.FilteredWords
