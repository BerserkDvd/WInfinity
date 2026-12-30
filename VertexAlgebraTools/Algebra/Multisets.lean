module

public import Mathlib.Data.Set.Card
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Data.Multiset.Interval
import Mathlib.Tactic.Ring

/-!
# Counting multisets of letters with weights

Let the letters `p` have positive weights `w p`, and let the weight of a multiset be the sum of the weights of its
letters. In a vertex algebra with a basis of ordered words the basis vectors are labelled by such multisets, so the
statements of this file give its character.

* `card_le_sum_map`, `finite_multisets`: a multiset of weight `d` has at most `d` letters, and there are finitely many
  multisets of weight `d` with letters in a finite set.
* `sum_map_toMultiset`: the weight in terms of the multiplicities of the letters.
* `mk_ncard_multisetsIn_mul_prod`: **the generating function.** For every finite set `F` of letters
  `(∑_d #{multisets of weight d with letters in F} q^d) ∏_{p ∈ F} (1 - q^{w p}) = 1`.

*Proof.* A multiset with letters in `F ∪ {p}` either does not contain `p`, or it is obtained by adding `p` to such a
multiset. The formula follows by induction on `F`.

*Source.* If there is one letter of every positive weight, this is Euler's generating function of the partitions. For
partitions with parts in a given set see R. Schneider, *Eulerian series, zeta functions and the arithmetic of
partitions*, arXiv:2008.04243v4, Section 4.1.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

/-! ### Multisets of given weight -/

/-- The weight of a multiset is the sum of the weights of the different letters times their multiplicities. -/
theorem sum_map_toMultiset {α : Type*} (w : α → ℕ) (m : α →₀ ℕ) :
    ((Finsupp.toMultiset m).map w).sum = m.sum fun p k => k * w p := by
  classical
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, Multiset.map_add, Multiset.sum_add, hf, hg, Finsupp.sum_add_index'] <;> simp [add_mul]
  | single a k => simp [Finsupp.toMultiset_single, Multiset.map_nsmul, Multiset.sum_nsmul]

section Multisets

variable {α : Type*} {w : α → ℕ} (hw : ∀ p, 0 < w p)
include hw

/-- If all letters have positive weights, the number of letters of a multiset is at most its weight. -/
theorem card_le_sum_map (m : Multiset α) : m.card ≤ (m.map w).sum := by
  have h := Multiset.card_nsmul_le_sum (s := m.map w) (a := 1) fun x hx => by
    obtain ⟨p, -, rfl⟩ := Multiset.mem_map.mp hx
    exact hw p
  simpa using h

/-- If all letters have positive weights, there are finitely many multisets of given weight with letters in a finite
set. -/
theorem finite_multisets {F : Set α} (hF : F.Finite) (d : ℕ) :
    {m : Multiset α | (∀ p ∈ m, p ∈ F) ∧ (m.map w).sum = d}.Finite := by
  classical
  -- every letter of `F` occurs at most `d` times
  refine (Set.finite_Icc 0 (d • hF.toFinset.val)).subset fun m ⟨hm, hd⟩ =>
    ⟨Multiset.zero_le m, Multiset.le_iff_count.mpr fun p => ?_⟩
  by_cases hp : p ∈ m
  · rw [Multiset.count_nsmul, Multiset.count_eq_one_of_mem hF.toFinset.nodup (hF.mem_toFinset.mpr (hm p hp)),
      mul_one, ← hd]
    exact (Multiset.count_le_card p m).trans (card_le_sum_map hw m)
  · rw [Multiset.count_eq_zero_of_notMem hp]
    exact Nat.zero_le _

end Multisets

/-! ### Counting multisets -/

section Count

variable {α : Type*} (w : α → ℕ)

/-- The multisets of weight `d` with letters in a finite set `F`. The weight of a multiset is the sum of the weights
`w p` of its letters. -/
def multisetsIn (F : Finset α) (d : ℕ) : Set (Multiset α) := {m | (∀ p ∈ m, p ∈ F) ∧ (m.map w).sum = d}

/-- The only multiset without letters is the empty one, and it has the weight zero. -/
theorem ncard_multisetsIn_empty (d : ℕ) : (multisetsIn w ∅ d).ncard = if d = 0 then 1 else 0 := by
  have h : ∀ {m : Multiset α}, m ∈ multisetsIn w ∅ d ↔ m = 0 ∧ d = 0 := fun {m} => by
    constructor
    · rintro ⟨h1, h2⟩
      obtain rfl := Multiset.eq_zero_of_forall_notMem fun p hp => Finset.notMem_empty p (h1 p hp)
      exact ⟨rfl, h2.symm⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨by simp, rfl⟩
  split
  · rename_i hd
    exact Set.ncard_eq_one.mpr ⟨0, Set.ext fun m => h.trans (and_iff_left hd)⟩
  · rename_i hd
    rw [Set.eq_empty_of_forall_notMem (s := multisetsIn w ∅ d) fun m hm => hd (h.mp hm).2, Set.ncard_empty]

variable {w}

/-- A multiset with letters in `F ∪ {p}` either does not contain `p`, or it is obtained by adding `p` to such a
multiset. -/
theorem multisetsIn_insert [DecidableEq α] (F : Finset α) (p : α) (d : ℕ) : multisetsIn w (insert p F) d =
    multisetsIn w F d ∪ (p ::ₘ ·) '' {m ∈ multisetsIn w (insert p F) (d - w p) | w p ≤ d} := by
  ext m
  constructor
  · rintro ⟨hm, hd⟩
    by_cases hpm : p ∈ m
    · refine Or.inr ⟨m.erase p, ?_, Multiset.cons_erase hpm⟩
      rw [← Multiset.cons_erase hpm, Multiset.map_cons, Multiset.sum_cons] at hd
      exact ⟨⟨fun q hq => hm q (Multiset.mem_of_mem_erase hq), by omega⟩, by omega⟩
    · exact Or.inl ⟨fun q hq => (Finset.mem_insert.mp (hm q hq)).resolve_left fun h => hpm (h ▸ hq), hd⟩
  · rintro (⟨hm, hd⟩ | ⟨m, ⟨⟨hm, hd⟩, hle⟩, rfl⟩)
    · exact ⟨fun q hq => Finset.mem_insert_of_mem (hm q hq), hd⟩
    · refine ⟨fun q hq => ?_, ?_⟩
      · rcases Multiset.mem_cons.mp hq with rfl | hq
        · exact Finset.mem_insert_self _ _
        · exact hm q hq
      · rw [Multiset.map_cons, Multiset.sum_cons, hd]
        omega

/-- The recursion for the number of multisets of weight `d`, for one more letter `p`. -/
theorem ncard_multisetsIn_insert [DecidableEq α] (hw : ∀ p, 0 < w p) {F : Finset α} {p : α} (hp : p ∉ F) (d : ℕ) :
    (multisetsIn w (insert p F) d).ncard =
      (multisetsIn w F d).ncard + if w p ≤ d then (multisetsIn w (insert p F) (d - w p)).ncard else 0 := by
  have hfin : ∀ (F : Finset α) (d : ℕ), (multisetsIn w F d).Finite := fun F d => finite_multisets hw F.finite_toSet d
  rw [multisetsIn_insert, Set.ncard_union_eq _ (hfin F d) (((hfin _ _).sep _).image _),
    Set.ncard_image_of_injective _ fun _ _ => (Multiset.cons_inj_right p).mp]
  · split <;> rename_i h <;> simp [h]
  · refine Set.disjoint_left.mpr ?_
    rintro _ ⟨hm, -⟩ ⟨m, -, rfl⟩
    exact hp (hm p (Multiset.mem_cons_self p m))

open PowerSeries in
/-- **The generating function of multisets.** Let the letters have positive weights `w p`. For every finite set `F` of
letters, `(∑_d #{multisets of weight d with letters in F} q^d) ∏_{p ∈ F} (1 - q^{w p}) = 1`. -/
theorem mk_ncard_multisetsIn_mul_prod (hw : ∀ p, 0 < w p) (F : Finset α) :
    (mk fun d => ((multisetsIn w F d).ncard : ℤ)) * ∏ p ∈ F, (1 - (X : PowerSeries ℤ) ^ w p) = 1 := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    ext d
    rw [Finset.prod_empty, mul_one, coeff_mk, ncard_multisetsIn_empty, coeff_one, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero]
  | insert p F hp ih =>
    have h : (mk fun d => ((multisetsIn w (insert p F) d).ncard : ℤ)) * (1 - (X : PowerSeries ℤ) ^ w p) =
        mk fun d => ((multisetsIn w F d).ncard : ℤ) := by
      ext d
      rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', coeff_mk, coeff_mk, coeff_mk, ncard_multisetsIn_insert hw hp d]
      split <;> push_cast <;> ring
    rw [Finset.prod_insert hp, ← mul_assoc, h, ih]

end Count

end VertexAlgebraTools
