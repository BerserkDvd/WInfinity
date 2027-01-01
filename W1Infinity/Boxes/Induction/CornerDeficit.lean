module

public import W1Infinity.Boxes.Counting.AvoidCount

import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The character deficit at a forbidden box

Take all square-free monomials supported on the first l by l square of letters.
Their weight is at most 2l³. For a large enough square they outnumber all the
extensions of that size or smaller which avoid the forbidden box.
-/

@[expose] public section

namespace W1Infinity.AvoidStates

open VertexAlgebraTools W1Infinity.Fock

variable {l : ℕ}

private noncomputable def square (s : Finset (Fin l × Fin l)) : WMonomial :=
  ∑ i ∈ s, Finsupp.single ((i.1 : ℕ), (i.2 : ℕ)) 1

private theorem square_apply (s : Finset (Fin l × Fin l)) (j : Fin l × Fin l) :
    square s (j.1, j.2) = if j ∈ s then 1 else 0 := by
  have h : ∀ i : Fin l × Fin l, ((i.1 : ℕ), (i.2 : ℕ)) = (j.1.val, j.2.val) ↔ i = j :=
    fun i => ⟨fun e => Prod.ext (Fin.ext (congrArg Prod.fst e)) (Fin.ext (congrArg Prod.snd e)),
      fun e => e ▸ rfl⟩
  simp only [square, Finsupp.finsetSum_apply, Finsupp.single_apply, h]
  simp

private theorem square_injective : Function.Injective (square (l := l)) := by
  intro s u e
  ext i
  have h := congrArg (fun m : WMonomial => m (i.1, i.2)) e
  simp only [square_apply] at h
  split_ifs at h <;> simp_all

private theorem square_weight (s : Finset (Fin l × Fin l)) : wMonWeight (square s) ≤ 2 * l ^ 3 := by
  have h : wMonWeight (square s) ≤ s.card * (2 * l) := by
    induction s using Finset.induction_on with
    | empty => simp [square, wMonWeight_zero]
    | @insert i s hi ih =>
      rw [Finset.card_insert_of_notMem hi, add_mul, one_mul, square, Finset.sum_insert hi,
        wMonWeight_add, wMonWeight_single, one_mul, ← square]
      have h1 := i.1.isLt
      have h2 := i.2.isLt
      omega
  refine h.trans ((Nat.mul_le_mul_right _ (Finset.card_le_univ s)).trans ?_)
  rw [Fintype.card_prod, Fintype.card_fin]
  exact le_of_eq (by ring)

private theorem square_count (l : ℕ) :
    2 ^ (l ^ 2) ≤ ∑ n : Fin (2 * l ^ 3 + 1), numMonomials n := by
  let f (s : Finset (Fin l × Fin l)) :
      Σ n : Fin (2 * l ^ 3 + 1), {m : WMonomial // wMonWeight m = n.val} :=
    ⟨⟨_, Nat.lt_succ_of_le (square_weight s)⟩, square s, rfl⟩
  have hf : Function.Injective f :=
    fun _ _ h => square_injective (congrArg (fun z => z.2.val) h)
  have h := Nat.card_le_card_of_injective _ hf
  rw [Nat.card_sigma, Nat.card_eq_fintype_card, Fintype.card_finset, Fintype.card_prod, Fintype.card_fin] at h
  rw [sq]
  exact h

private theorem binary_bound (k : ℕ) (hk : 5 ≤ k) : k ^ 2 < 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ 2 k]
    nlinarith

private theorem cutoff (L C : ℕ) :
    ∃ l t : ℕ, 2 * l ^ 3 < t ^ 2 ∧ (2 * l ^ 3 + 1) ^ (9 * L * (C + t)) < 2 ^ (l ^ 2) := by
  let M := 9 * L * (C + 2)
  let k := 8 * M + 5
  have hk : 5 ≤ k := by unfold k; omega
  have h : (6 * k + 2) * M < 2 ^ k := by
    refine lt_of_le_of_lt ?_ (binary_bound k hk)
    unfold k
    nlinarith
  refine ⟨2 ^ (2*k), 2 ^ (3*k+1), ?_, ?_⟩
  · rw [← pow_mul, ← pow_mul, ← pow_succ']
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have h1 : 2 * (2 ^ (2*k)) ^ 3 + 1 ≤ 2 ^ (6*k+2) := by
    rw [← pow_mul, show 2*k*3 = 6*k by omega, pow_succ, pow_succ]
    have hp : 0 < 2 ^ (6*k) := Nat.pow_pos (by decide)
    omega
  have h2 : 9 * L * (C + 2 ^ (3*k+1)) ≤ M * 2 ^ (3*k) := by
    unfold M
    rw [mul_assoc (9 * L) (C + 2), pow_succ, add_mul]
    have hp := Nat.le_mul_of_pos_right C (show 0 < 2 ^ (3*k) from Nat.pow_pos (by decide))
    exact Nat.mul_le_mul_left _ (by omega)
  refine lt_of_le_of_lt (Nat.pow_le_pow_left h1 _) ?_
  rw [← pow_mul, ← pow_mul]
  apply Nat.pow_lt_pow_right (by decide)
  refine (Nat.mul_le_mul_left _ h2).trans_lt ?_
  rw [← mul_assoc, show 2*k*2 = k + 3*k by omega, pow_add]
  exact Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos (by decide))

/-- Every outside box gives a strict character deficit in some degree,
even when the initial asymptotics have three legs. -/
theorem exists_deficit {S : BoxSet} {N : Box} (hN : N ∉ S.boxes) :
    ∃ d, Nat.card {T : AvoidStates S N // T.1.size = d} < numMonomials d := by
  obtain ⟨L, C, hc⟩ := card_upTo hN
  obtain ⟨l, t, ht, hl⟩ := cutoff L C
  obtain ⟨hfin, hbound⟩ := hc _ _ ht
  let D := 2 * l ^ 3
  let f (z : Σ n : Fin (D + 1), {T : AvoidStates S N // T.1.size = n.val}) : UpTo S N D :=
    ⟨z.2.1, z.2.2.le.trans (Nat.le_of_lt_succ z.1.isLt)⟩
  have hf : Function.Injective f := by
    rintro ⟨i, T, hT⟩ ⟨j, U, hU⟩ e
    have he : T = U := congrArg Subtype.val e
    subst U
    obtain rfl : i = j := Fin.ext (hT.symm.trans hU)
    rfl
  have hcard := Nat.card_le_card_of_injective _ hf
  rw [Nat.card_sigma] at hcard
  by_contra! h
  refine (hl.not_ge ((square_count l).trans (le_trans ?_ (hcard.trans hbound))))
  exact Finset.sum_le_sum fun i _ => h i

end W1Infinity.AvoidStates
