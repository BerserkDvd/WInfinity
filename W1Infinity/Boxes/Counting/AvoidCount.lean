module

public import W1Infinity.Boxes.Modules.BoxExtension

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import W1Infinity.Boxes.Legs.Asymptotics

/-!
# Counting states that avoid a box

A finite extension avoiding a given outside box lies in a union of three slabs.
In each slab it suffices to count boxes on lines close to the two boundaries.
Far from both boundaries a single box would force too large a rectangle.
-/

@[expose] public section

namespace W1Infinity.AvoidStates

open VertexAlgebraTools

variable {S : BoxSet} {N : Box} {C L d t : ℕ}

/-- All states avoiding the given box, up to and including the specified size. -/
abbrev UpTo (S : BoxSet) (N : Box) (d : ℕ) := {T : AvoidStates S N // T.1.size ≤ d}

private theorem two_small (hN : N ∉ S.boxes) (hL : ∀ i, N i ≤ L)
    (hC : ∀ a, S.IsAddable a → ∀ i, a i ≤ C) (hd : d < t ^ 2)
    (T : UpTo S N d) {x : Box} (hx : x ∈ T.1.1.added) :
    ∃ i j, i ≠ j ∧ x i < L ∧ x j < C + t := by
  have h : ¬ N ≤ x := fun e => (avoid_iff hN _).mp T.1.2 (T.1.1.isLowerSet e (.inr hx))
  obtain ⟨i, hi⟩ := not_forall.mp (show ¬ ∀ i, N i ≤ x i from h)
  obtain ⟨a, hax, ha⟩ := BoxSet.exists_isAddable_le (T.1.1.notMem x hx)
  have hsub : Finset.Icc a x ⊆ T.1.1.added := fun c hc => by
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hc
    exact (T.1.1.isLowerSet h2 (.inr hx)).resolve_left fun h => ha.1 (S.isLowerSet h1 h)
  have hlt := ((Finset.card_le_card hsub).trans T.2).trans_lt hd
  rw [Pi.card_Icc, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at hlt
  by_contra! he
  have hl : t ^ 2 ≤ ∏ j ∈ Finset.univ.erase i, (Finset.Icc (a j) (x j)).card := by
    have hcard : (Finset.univ.erase i).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    rw [← hcard, ← Finset.prod_const]
    refine Finset.prod_le_prod fun j hj => ?_
    have h1 := he i j (Finset.mem_erase.mp hj).1.symm ((not_le.mp hi).trans_le (hL i))
    have h2 := hC a ha j
    rw [Nat.card_Icc]
    omega
  have hp : 0 < (Finset.Icc (a i) (x i)).card := Finset.card_pos.mpr ⟨_, Finset.left_mem_Icc.mpr (hax i)⟩
  exact (hl.trans (Nat.le_mul_of_pos_left _ hp)).not_gt hlt

private theorem comparable {x y : Box} {i j : Fin 3} (h : i ≠ j) (hi : y i = x i) (hj : y j = x j) :
    y ≤ x ∨ x ≤ y := by
  fin_cases i <;> fin_cases j <;> simp_all [Pi.le_def, Fin.forall_fin_succ] <;> omega

private def line (T : SkewPartition S) (i : Fin 3) (q : ℕ) (j : Fin 3) (r : ℕ) :=
  T.added.filter fun x => x i = q ∧ x j = r

private def counts (L b : ℕ) (T : UpTo S N d) (z : Fin 3 × Fin L × Fin 3 × Fin b) : Fin (d + 1) :=
  ⟨(line T.1.1 z.1 z.2.1 z.2.2.1 z.2.2.2).card, Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans T.2)⟩

private theorem subset_of_counts (hN : N ∉ S.boxes) (hL : ∀ i, N i ≤ L)
    (hC : ∀ a, S.IsAddable a → ∀ i, a i ≤ C) (hd : d < t ^ 2)
    {T U : UpTo S N d} (h : counts L (C + t) T = counts L (C + t) U) :
    T.1.1.added ⊆ U.1.1.added := by
  intro x hx
  obtain ⟨i, j, hij, hi, hj⟩ := two_small hN hL hC hd T hx
  have hc : (line T.1.1 i (x i) j (x j)).card = (line U.1.1 i (x i) j (x j)).card :=
    congrArg Fin.val (congrFun h (i, ⟨x i, hi⟩, j, ⟨x j, hj⟩))
  by_contra hn
  have hsub : line U.1.1 i (x i) j (x j) ⊆ line T.1.1 i (x i) j (x j) := by
    intro y hy
    obtain ⟨hy', hyi, hyj⟩ := Finset.mem_filter.mp hy
    refine Finset.mem_filter.mpr ⟨?_, hyi, hyj⟩
    rcases comparable hij hyi hyj with e | e
    · exact (T.1.1.isLowerSet e (.inr hx)).resolve_left (U.1.1.notMem _ hy')
    · exact (hn ((U.1.1.isLowerSet e (.inr hy')).resolve_left (T.1.1.notMem _ hx))).elim
  have hm : x ∈ line T.1.1 i (x i) j (x j) := Finset.mem_filter.mpr ⟨hx, rfl, rfl⟩
  rw [← Finset.eq_of_subset_of_card_le hsub hc.le] at hm
  exact hn (Finset.mem_filter.mp hm).1

/-- For a box `N` outside of `S` there are numbers `L` and `C` such that for all `d < t²` at most `(d + 1)^(9L(C + t))`
finite extensions of `S` with at most `d` added boxes do not contain `N`. -/
theorem card_upTo (hN : N ∉ S.boxes) :
    ∃ L C : ℕ, ∀ d t : ℕ, d < t ^ 2 →
      Finite (UpTo S N d) ∧ Nat.card (UpTo S N d) ≤ (d + 1) ^ (9 * L * (C + t)) := by
  classical
  obtain ⟨B, hB⟩ := S.finite_isAddable.bddAbove
  let L := ∑ i, N i
  let C := ∑ i, B i
  have hL : ∀ i, N i ≤ L := fun i => Finset.single_le_sum (f := N) (by intros; omega) (Finset.mem_univ i)
  have hC : ∀ a, S.IsAddable a → ∀ i, a i ≤ C := fun a ha i =>
    (hB ha i).trans (Finset.single_le_sum (f := B) (by intros; omega) (Finset.mem_univ i))
  refine ⟨L, C, fun d t hd => ?_⟩
  have hinj : Function.Injective (counts (S := S) (N := N) (d := d) L (C + t)) := by
    intro T U h
    exact Subtype.ext (Subtype.ext (SkewPartition.ext (Finset.Subset.antisymm
      (subset_of_counts hN hL hC hd h) (subset_of_counts hN hL hC hd h.symm))))
  refine ⟨Finite.of_injective _ hinj, (Nat.card_le_card_of_injective _ hinj).trans ?_⟩
  simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
  rw [show 3 * (L * (3 * (C + t))) = 9 * L * (C + t) by ring]

end W1Infinity.AvoidStates
