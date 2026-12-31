module

public import Mathlib.Data.Set.Card
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Data.Multiset.Interval

/-!
# Counting multisets of letters with weights

Let the letters `p` have positive weights `w p`, and let the weight of a multiset be the sum of the weights of its
letters. In a vertex algebra with a basis of ordered words the basis vectors are labelled by such multisets, so the
statements of this file give its character.

* `range_multiset_map`: the images of multisets under a map `e` are the multisets with elements in the range of `e`.
* `card_le_sum_map`, `finite_multisets`: a multiset of weight `d` has at most `d` letters, and there are finitely many
  multisets of weight `d` with letters in a finite set.
* `sum_map_toMultiset`: the weight in terms of the multiplicities of the letters.
* `mk_ncard_multisetsIn_mul_prod`: **the generating function.** For every finite set `F` of letters
  `(∑_d #{multisets of weight d with letters in F} q^d) ∏_{p ∈ F} (1 - q^{w p}) = 1`.
* `mk_ncard_nodup_mul_prod`: the generating function of the multisets in which the letters of a certain kind are **not
  repeated**, like the odd letters in the words that are a basis of a vertex superalgebra. Such a letter `p` contributes
  the factor `1 + q^{w p}`, and every other letter the factor `(1 - q^{w p})⁻¹`.
* `coeff_mk_ncard_nodup_mul_prod`: the same for infinitely many letters. If there are `f n` letters of weight `n` that
  are not repeated and `e n` other letters of this weight, the generating function is
  `∏_{n ≥ 1} (1 + q^n)^{f n} / (1 - q^n)^{e n}`.

*Proof.* A multiset with letters in `F ∪ {p}` either does not contain `p`, or it is obtained by adding `p` to such a
multiset. If `p` is not repeated, it is added to a multiset with letters in `F`. The formulas for finite sets of letters
follow by induction on `F`. In a multiset of weight `d` all letters have weights at most `d`, so finitely many letters
determine the coefficient of `q^d`.

*Source.* If there is one letter of every positive weight, these are Euler's generating functions of the partitions and
of the partitions with different parts. For partitions with parts in a given set see R. Schneider, *Eulerian series,
zeta functions and the arithmetic of partitions*, arXiv:2008.04243v4, Section 4.1.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

/-! ### Images of multisets -/

/-- A multiset is the image of a multiset under `e` if and only if all its elements are in the range of `e`. -/
theorem range_multiset_map {α β : Type*} (e : α → β) :
    Set.range (Multiset.map e) = {m | ∀ p ∈ m, p ∈ Set.range e} := by
  refine Set.Subset.antisymm ?_ fun m hm => ?_
  · rintro _ ⟨m, rfl⟩ p hp
    obtain ⟨q, _, rfl⟩ := Multiset.mem_map.mp hp
    exact ⟨q, rfl⟩
  · obtain ⟨l, rfl⟩ := Quot.exists_rep m
    obtain ⟨l', rfl⟩ := (Set.range_list_map e).ge hm
    exact ⟨l', rfl⟩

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

/-! ### Letters that are not repeated -/

section Nodup

open PowerSeries

variable {α : Type*} {w : α → ℕ} (hw : ∀ x, 0 < w x) (o : α → Prop) [DecidablePred o]
include hw

/-- **The generating function of multisets in which some letters are not repeated.** Let the letters have positive
weights `w x`, let `o` be a property of letters, for example to be odd, and let `F` be a finite set of letters. If `N_d`
is the number of the multisets of weight `d` with letters in `F` in which no letter with the property `o` is repeated,
then `(∑_d N_d q^d) ∏ (1 - q^{w x}) = ∏ (1 + q^{w x})`. The product on the left is over the letters of `F` without the
property `o`, and the product on the right is over the letters of `F` with this property. -/
theorem mk_ncard_nodup_mul_prod (F : Finset α) :
    (mk fun d => ({m ∈ multisetsIn w F d | (m.filter o).Nodup}.ncard : ℤ)) *
        ∏ x ∈ F with ¬o x, (1 - (X : PowerSeries ℤ) ^ w x) =
      ∏ x ∈ F with o x, (1 + (X : PowerSeries ℤ) ^ w x) := by
  classical
  let N : Set (Multiset α) := {m | (m.filter o).Nodup}
  let G (F : Finset α) : PowerSeries ℤ := mk fun d => ((multisetsIn w F d ∩ N).ncard : ℤ)
  have hfin (F : Finset α) (d : ℕ) : (multisetsIn w F d).Finite := finite_multisets hw F.finite_toSet d
  change G F * _ = _
  simp only [Finset.prod_filter]
  induction F using Finset.induction_on with
  | empty =>
    have h (d : ℕ) : multisetsIn w ∅ d ∩ N = multisetsIn w ∅ d := Set.inter_eq_left.mpr fun m hm =>
      Multiset.eq_zero_of_forall_notMem (fun x hx => Finset.notMem_empty x (hm.1 x hx)) ▸ Multiset.nodup_zero
    simpa [G, h] using mk_ncard_multisetsIn_mul_prod hw ∅
  | insert p F hp ih =>
    -- the multisets without the letter `p`, and those that contain it
    have h {F' : Finset α} (hF : ∀ d, multisetsIn w (insert p F) d ∩ (p ::ₘ ·) ⁻¹' N = multisetsIn w F' d ∩ N) :
        G (insert p F) = G F + X ^ w p * G F' := by
      ext d
      rw [map_add, coeff_X_pow_mul', coeff_mk, coeff_mk, coeff_mk, ← hF, multisetsIn_insert,
        Set.union_inter_distrib_right, ← Set.image_inter_preimage, Set.ncard_union_eq ?_ ((hfin F d).inter_of_left N)
          ((((hfin _ _).subset (Set.sep_subset _ _)).inter_of_left _).image _),
        Set.ncard_image_of_injective _ fun _ _ => (Multiset.cons_inj_right p).mp]
      · split_ifs with hd <;> simp [hd]
      · refine Set.disjoint_left.mpr ?_
        rintro _ ⟨⟨hm, -⟩, -⟩ ⟨m, -, rfl⟩
        exact hp (hm p (Multiset.mem_cons_self p m))
    rw [Finset.prod_insert hp, Finset.prod_insert hp, ← ih]
    by_cases ho : o p
    · have h1 := h (F' := F) fun d => Set.ext fun m => by
        change _ ∧ (Multiset.filter o (p ::ₘ m)).Nodup ↔ _
        rw [Multiset.filter_cons_of_pos _ ho, Multiset.nodup_cons, Multiset.mem_filter]
        refine ⟨fun ⟨h, hn⟩ => ⟨⟨fun x hx => (Finset.mem_insert.mp (h.1 x hx)).resolve_left fun e => ?_, h.2⟩, hn.2⟩,
          fun ⟨h, hn⟩ => ⟨⟨fun x hx => Finset.mem_insert_of_mem (h.1 x hx), h.2⟩, fun h' => hp (h.1 p h'.1), hn⟩⟩
        exact hn.1 ⟨e ▸ hx, ho⟩
      simp only [h1, ho, not_true_eq_false, ite_true, ite_false]
      ring
    · have h1 := h (F' := insert p F) fun d => by simp [N, ho]
      simp only [ho, not_false_eq_true, ite_true, ite_false, one_mul]
      rw [← mul_assoc, mul_sub, mul_one, mul_comm _ (X ^ w p), sub_eq_iff_eq_add.mpr h1]

/-- **The generating function for infinitely many letters.** Let `S` be a set of letters with positive weights, and let
the finite set `A n` consist of the letters in `S` of weight `n + 1`. Let `f n` be the number of the letters in `A n`
with the property `o`, and `e n` the number of the other ones. If `N_d` is the number of the multisets of weight `d`
with letters in `S` in which no letter with the property `o` is repeated, then
`(∑_d N_d q^d) ∏_{n < N} (1 - q^{n+1})^{e n} = ∏_{n < N} (1 + q^{n+1})^{f n}` modulo `q^{N+1}`, for every `N`. -/
theorem coeff_mk_ncard_nodup_mul_prod {S : Set α} {A : ℕ → Finset α} (hA : ∀ {n x}, x ∈ A n ↔ x ∈ S ∧ w x = n + 1)
    {N d : ℕ} (hd : d ≤ N) :
    coeff d ((mk fun d =>
        ({m : Multiset α | (m.filter o).Nodup ∧ (∀ x ∈ m, x ∈ S) ∧ (m.map w).sum = d}.ncard : ℤ)) *
        ∏ n ∈ Finset.range N, (1 - (X : PowerSeries ℤ) ^ (n + 1)) ^ ((A n).filter (¬o ·)).card) =
      coeff d (∏ n ∈ Finset.range N, (1 + (X : PowerSeries ℤ) ^ (n + 1)) ^ ((A n).filter o).card) := by
  classical
  -- the letters of weight at most `N`, ordered by the weight
  let F := (Finset.range N).biUnion A
  have hF {x : α} : x ∈ F ↔ x ∈ S ∧ w x ≤ N := by
    simp only [F, Finset.mem_biUnion, Finset.mem_range, hA]
    have h := hw x
    exact ⟨fun ⟨n, hn, hx, h'⟩ => ⟨hx, by omega⟩, fun ⟨hx, h'⟩ => ⟨w x - 1, by omega, hx, by omega⟩⟩
  have h (P : α → Prop) [DecidablePred P] (f : ℕ → PowerSeries ℤ) :
      ∏ x ∈ F with P x, f (w x) = ∏ n ∈ Finset.range N, f (n + 1) ^ ((A n).filter P).card := by
    rw [Finset.prod_filter, Finset.prod_biUnion fun i _ j _ hij => Finset.disjoint_left.mpr fun x hi hj => hij ?_]
    · refine Finset.prod_congr rfl fun n _ => ?_
      rw [← Finset.prod_filter]
      exact Finset.prod_eq_pow_card fun x hx => congrArg f (hA.mp (Finset.mem_filter.mp hx).1).2
    · exact Nat.succ_injective ((hA.mp hi).2.symm.trans (hA.mp hj).2)
  have h1 := congrArg (coeff d) (mk_ncard_nodup_mul_prod hw o F)
  rw [h (¬o ·) fun n => 1 - X ^ n, h o fun n => 1 + X ^ n] at h1
  rw [← h1, coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [coeff_mk, coeff_mk]
  -- the letters of a multiset of weight `i ≤ N` have weights at most `N`
  congr 3
  ext m
  refine ⟨fun ⟨hn, hm, hi'⟩ => ⟨⟨fun x hx => hF.mpr ⟨hm x hx, ?_⟩, hi'⟩, hn⟩,
    fun ⟨⟨hm, hi'⟩, hn⟩ => ⟨hn, fun x hx => (hF.mp (hm x hx)).1, hi'⟩⟩
  exact (Multiset.le_sum_of_mem (Multiset.mem_map_of_mem w hx)).trans
    (hi'.trans_le ((Finset.HasAntidiagonal.antidiagonal.fst_le hi).trans hd))

end Nodup

end VertexAlgebraTools
