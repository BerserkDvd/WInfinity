module

public import W1Infinity.Boxes.Legs.Asymptotics

import Mathlib.Algebra.Order.Sub.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The function of three legs

Let `legs Λ` be the smallest set of boxes with the asymptotic Young diagrams `Λ 0`, `Λ 1`, `Λ 2`. This file contains two
theorems on the rational function that belongs to `legs Λ`.

**A product over bosons.** Let `N` be a box that does not belong to `legs Λ`. A step in the direction `i` is a pair of
boxes `x`, `x + eᵢ`.

* `exists_steps_legs`: there is a list of steps `x_a`, `x_a + e_{i(a)}`, in which every direction `i` occurs `Nᵢ` times,
  such that the function of `legs Λ` is

      (u + σ₃ψ)/(u - h_N) ∏_a (u - h_{x_a} - ε_{i(a)})/(u - h_{x_a}).

At the level with `σ₃ψ = -h_N` the first factor is one. So the function `ψ(u)` of the legs is the product of the
functions `(u - h_x - εᵢ)/(u - h_x)` of single bosons, with `N₁`, `N₂`, `N₃` bosons of the three kinds.

*Proof.* For a box `m ≤ N` let `S_m` be the union of `legs Λ` and of the set `avoiding m` of all boxes except those with
`b ≥ m`. Then `S₀ = legs Λ`. Since `N` does not belong to the legs, `S_N = avoiding N`, and the function of this set is
`(u + σ₃ψ)/(u - h_N)`. One goes from `N` to `0` in `N₁ + N₂ + N₃` steps from `m + eᵢ` to `m`. Suppose that the boxes
`b ≥ m` with `bᵢ = mᵢ` that do not belong to the legs are the boxes `b ≥ c` with `bᵢ = mᵢ`, for a box `c ≥ m` with
`cᵢ = mᵢ`. Then the function of `S_m` is the function of `S_{m+eᵢ}`, multiplied by `(u - h_c - εᵢ)/(u - h_c)`
(`BoxSet.pole_sup_avoiding`). This follows from the additivity of the order of the pole.

It remains to find for every `m ≠ N` a direction `i` with `mᵢ < Nᵢ` for which there is such a box `c`
(`exists_direction`). In the plane `bᵢ = mᵢ` the legs in the directions `i + 1` and `i + 2` are given by inequalities
`bᵢ₊₂ < B` and `bᵢ₊₁ < A`. So the box `c` with the coordinates `mᵢ`, `max(mᵢ₊₁, A)`, `max(mᵢ₊₂, B)` has the required
property, unless it belongs to the leg in the direction `i`. If this happens for `i` and for `i + 1`, one gets two
contradictory inequalities between the lengths of rows and columns of the Young diagrams. So it happens for at most one
direction. If this is the only direction with `mᵢ < Nᵢ`, then `(mᵢ₊₁, mᵢ₊₂) = (Nᵢ₊₁, Nᵢ₊₂)` belongs to `Λ i`, and `N`
belongs to the legs, which is excluded.

**The function determines the Young diagrams.**

* `pole_legs_injective`: if the functions of `legs Λ` and of `legs Λ'` have the same zeros and poles, then `Λ = Λ'`.

*Proof.* Let `δ(b)` be the difference of the depths of `b` with respect to the two sets. It depends only on the line of
`b`, and `δ(b - k eᵢ) = 0` for large `k`, because the legs extend only in the directions `eᵢ` (`VanishesFar`). Let
`(Dᵢf)(b) = f(b) - f(b + eᵢ)`. The difference of the orders of the poles is `D₁D₂D₃δ`. If `Dᵢf = 0` and
`f(b - k eᵢ) = 0` for large `k`, then `f = 0` (`VanishesFar.eq_zero`). This is applied three times
(`VanishesFar.eq_zero_of_sum_eq`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open BoxSet

/-- **One step.** Suppose that the boxes `b ≥ m` with `bᵢ = mᵢ` that do not belong to `S` are the boxes `b ≥ c` with
`bᵢ = mᵢ`, where `c ≥ m` and `cᵢ = mᵢ`. Then the functions of `S ∪ avoiding m` and of `S ∪ avoiding (m + eᵢ)` differ by
a pole at the weight of `c` and a zero at the weight of `c + eᵢ`. -/
theorem BoxSet.pole_sup_avoiding {S : BoxSet} {m c : Box} {i : Fin 3} (hc : m ≤ c) (hi : c i = m i)
    (h : ∀ b, m ≤ b → b i = m i → (c ≤ b ↔ b ∉ S.boxes)) (b : Box) :
    (S ⊔ avoiding m).pole b = (S ⊔ avoiding (m + Pi.single i 1)).pole b + (if SameLine b c then 1 else 0) -
      if SameLine b (c + Pi.single i 1) then 1 else 0 := by
  -- the additivity is applied twice
  have e1 : (S ⊔ avoiding m) ⊔ avoiding (m + Pi.single i 1) = S ⊔ avoiding (m + Pi.single i 1) := by
    rw [sup_assoc, avoiding_sup_avoiding, sup_eq_right.mpr (le_add_of_nonneg_right zero_le)]
  have e2 : (S ⊔ avoiding m) ⊓ avoiding (m + Pi.single i 1) = avoiding (m + Pi.single i 1) ⊓ avoiding c := by
    refine BoxSet.ext (Set.ext fun b => ?_)
    change (b ∈ S.boxes ∨ ¬m ≤ b) ∧ ¬m + Pi.single i 1 ≤ b ↔ ¬m + Pi.single i 1 ≤ b ∧ ¬c ≤ b
    rw [and_comm]
    refine and_congr_right fun h1 => ?_
    by_cases hb : m ≤ b
    · have h2 : b i = m i := by
        have h3 : m i ≤ b i := hb i
        rw [Pi.le_def, forall_fin_three i] at h1
        obtain ⟨-, -, -, -, v1, v2, -⟩ := fin_three_add i
        simp [hb (i + 1), hb (i + 2), v1, v2] at h1
        omega
      simp [hb, h b hb h2]
    · have h2 : ¬c ≤ b := fun h => hb (hc.trans h)
      simp [hb, h2]
  have e3 : avoiding (m + Pi.single i 1) ⊔ avoiding c = avoiding (c + Pi.single i 1) := by
    rw [avoiding_sup_avoiding]
    refine congrArg _ (funext fun l => ?_)
    have := hc l
    obtain rfl | hl := eq_or_ne l i
    · simp [hi]
    · simpa [hl] using this
  have h1 := pole_inf_add_pole_sup (S ⊔ avoiding m) (avoiding (m + Pi.single i 1)) b
  have h2 := pole_inf_add_pole_sup (avoiding (m + Pi.single i 1)) (avoiding c) b
  rw [e1, e2] at h1
  rw [e3, pole_avoiding c, pole_avoiding (c + _)] at h2
  linear_combination h2 - h1

variable {Λ : Fin 3 → YoungDiagram}

/-- **The choice of a direction.** Let `m ≤ N` with `m ≠ N`, where `N` does not belong to the legs. There is a direction
`i` with `mᵢ < Nᵢ` such that the boxes `b ≥ m` with `bᵢ = mᵢ` that do not belong to the legs are the boxes `b ≥ c` with
`bᵢ = mᵢ`, for a box `c`. -/
theorem exists_direction {m N : Box} (hm : m ≤ N) (hN : N ∉ (legs Λ).boxes) (hne : m ≠ N) : ∃ (i : Fin 3) (c : Box),
    m i < N i ∧ m ≤ c ∧ c i = m i ∧ ∀ b, m ≤ b → b i = m i → (c ≤ b ↔ b ∉ (legs Λ).boxes) := by
  -- in the plane `bᵢ = mᵢ` the other two legs are given by `bᵢ₊₁ < A i` and `bᵢ₊₂ < B i`
  let A : Fin 3 → ℕ := fun i => (Λ (i + 2)).rowLen (m i)
  let B : Fin 3 → ℕ := fun i => (Λ (i + 1)).colLen (m i)
  have hmem : ∀ i b, b i = m i →
      (b ∈ (legs Λ).boxes ↔ (b (i + 1), b (i + 2)) ∈ Λ i ∨ b (i + 2) < B i ∨ b (i + 1) < A i) := fun i b hb => by
    obtain ⟨v1, v2, v3, v4, -⟩ := fin_three_add i
    rw [mem_legs, exists_fin_three i, v1, v2, v3, v4, hb, YoungDiagram.mem_iff_lt_colLen (μ := Λ (i + 1)),
      YoungDiagram.mem_iff_lt_rowLen (μ := Λ (i + 2))]
  -- a direction with `mᵢ < Nᵢ` for which the corner given by these inequalities does not belong to the leg
  obtain ⟨i, hi, hgood⟩ : ∃ i, m i < N i ∧ (max (m (i + 1)) (A i), max (m (i + 2)) (B i)) ∉ Λ i := by
    by_contra! hbad
    have h1 : ∀ i, m i < N i → A i < B (i + 2) ∧ B i < A (i + 1) := fun i hi => by
      obtain ⟨-, v2, v3, -⟩ := fin_three_add i
      simp only [A, B, v2, v3]
      exact ⟨YoungDiagram.mem_iff_lt_colLen.mp ((Λ i).up_left_mem (le_max_right _ _) (le_max_left _ _) (hbad i hi)),
        YoungDiagram.mem_iff_lt_rowLen.mp ((Λ i).up_left_mem (le_max_left _ _) (le_max_right _ _) (hbad i hi))⟩
    -- the inequalities for `i` and for `i + 1` contradict each other
    have h2 : ∀ i, m i < N i → m (i + 1) = N (i + 1) := fun i hi => by
      by_contra h3
      have h4 := h1 i hi
      have h5 := h1 (i + 1) (lt_of_le_of_ne (hm _) h3)
      rw [(fin_three_add i).2.1] at h5
      omega
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    replace hi : m i < N i := lt_of_le_of_ne (hm i) hi
    have h3 : m (i + 2) = N (i + 2) := by
      by_contra h3
      have h4 := h2 (i + 2) (lt_of_le_of_ne (hm _) h3)
      rw [(fin_three_add i).2.2.1] at h4
      omega
    refine hN ⟨i, ?_⟩
    rw [← h2 i hi, ← h3]
    exact (Λ i).up_left_mem (le_max_left _ _) (le_max_left _ _) (hbad i hi)
  obtain ⟨-, -, -, -, v5, v6, v7⟩ := fin_three_add i
  refine ⟨i, fun l => if l = i then m i else if l = i + 1 then max (m (i + 1)) (A i) else max (m (i + 2)) (B i), hi,
    (forall_fin_three i).mpr (by simp [v5, v6, v7]), by simp, fun b hb hbi => ?_⟩
  have h1 := hb (i + 1); have h2 := hb (i + 2)
  rw [hmem i b hbi, Pi.le_def, forall_fin_three i]
  simp only [v5, v6, v7, ite_true, ite_false, max_le_iff, h1, h2, hbi, le_refl, true_and, not_or, not_lt]
  exact ⟨fun h => ⟨fun h' => hgood ((Λ i).up_left_mem (max_le h1 h.1) (max_le h2 h.2) h'), h.2, h.1⟩,
    fun h => ⟨h.2.2, h.2.1⟩⟩

/-- **The function of the legs as a product over bosons.** Let `N` be a box that does not belong to the legs. There is a
list of pairs `(i, x)`, in which every direction `i` occurs `Nᵢ` times, such that the function of the legs, without
the factor `u + σ₃ψ`, has the poles `h_N` and `h_x`, and the zeros `h_x + εᵢ`. -/
theorem exists_steps_legs {N : Box} (hN : N ∉ (legs Λ).boxes) : ∃ l : List (Fin 3 × Box),
    (l.map fun s => (Pi.single s.1 1 : Box)).sum = N ∧ (legs Λ).HasBoxDivisor
      (l.map fun s => s.2 + Pi.single s.1 1 : List Box) (N :: l.map Prod.snd : List Box) := by
  -- the statement for `legs Λ ∪ avoiding m`, by induction on the distance `d` of `m` and `N`
  have key : ∀ d m : Box, m + d = N → ∃ l : List (Fin 3 × Box), (l.map fun s => (Pi.single s.1 1 : Box)).sum = d ∧
      (legs Λ ⊔ avoiding m).HasBoxDivisor (l.map fun s => s.2 + Pi.single s.1 1 : List Box)
        (N :: l.map Prod.snd : List Box) := fun d m hd => by
    induction hn : ∑ i, d i generalizing d m with
    | zero =>
      obtain rfl : d = 0 := funext fun i => Finset.sum_eq_zero_iff.mp hn i (Finset.mem_univ i)
      obtain rfl : m = N := by rwa [add_zero] at hd
      rw [sup_eq_right.mpr (le_avoiding_iff.mpr hN)]
      exact ⟨[], rfl, hasBoxDivisor_avoiding m⟩
    | succ n ih =>
      obtain ⟨i, c, hi, hc, hci, h⟩ := exists_direction (m := m) (hd ▸ le_add_of_nonneg_right zero_le) hN fun h => by
        rw [h, add_eq_left] at hd
        simp [hd] at hn
      obtain ⟨d, rfl⟩ : ∃ d', d = d' + Pi.single i 1 := by
        refine ⟨d - Pi.single i 1, (tsub_add_cancel_of_le (update_le_iff.mpr ⟨?_, fun _ _ => zero_le⟩)).symm⟩
        have : m i + d i = N i := congrFun hd i
        omega
      obtain ⟨l, hl, h1, h2⟩ := ih d (m + Pi.single i 1) (by rw [← hd]; abel) (by
        simpa [Finset.sum_add_distrib] using hn)
      refine ⟨(i, c) :: l, by simp [hl, add_comm], by simp, fun b => ?_⟩
      rw [pole_sup_avoiding hc hci h, h2]
      simp only [List.map_cons, ← Multiset.cons_coe, Multiset.countP_cons]
      push_cast
      ring
  obtain ⟨l, h1, h2⟩ := key N 0 (zero_add N)
  rw [sup_eq_left.mpr fun b hb => (hb zero_le).elim] at h2
  exact ⟨l, h1, h2⟩

/-! ### The function determines the Young diagrams -/

/-- **Far away from the legs.** If one moves a box `b` by a large multiple of `-e_l`, considered modulo `(1,1,1)`, then
its depth with respect to the legs is the depth with respect to the empty set. For the legs are contained in a set
`avoiding a`, where the coordinate `a_l` is zero. -/
theorem exists_depth_legs_eq (Λ : Fin 3 → YoungDiagram) (b : Box) (l : Fin 3) : ∃ m : ℕ, ∀ k : ℕ, m ≤ k →
    (legs Λ).depth (b + k • (1 - Pi.single l 1 : Box)) = (∅ : BoxSet).depth (b + k • (1 - Pi.single l 1 : Box)) := by
  -- the box with the coordinates `M` in the other two directions does not belong to the legs, if `M` is large
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M • (1 - Pi.single l 1 : Box) ∉ (legs Λ).boxes := by
    obtain ⟨v1, v2, v3, v4, v5, v6, -⟩ := fin_three_add l
    refine ⟨(Λ l).colLen 0 + (Λ (l + 1)).colLen 0 + (Λ (l + 2)).rowLen 0, ?_⟩
    rw [mem_legs, exists_fin_three l, v1, v2, v3, v4]
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.one_apply, Pi.single_eq_same, Pi.single_eq_of_ne v5,
      Pi.single_eq_of_ne v6, tsub_zero, tsub_self, smul_eq_mul, mul_one, mul_zero]
    rintro (h | h | h)
    · have := YoungDiagram.mem_iff_lt_colLen.mp ((Λ l).up_left_mem le_rfl (Nat.zero_le _) h)
      omega
    · have := YoungDiagram.mem_iff_lt_colLen.mp h
      omega
    · have := YoungDiagram.mem_iff_lt_rowLen.mp h
      omega
  refine ⟨b l + M, fun k hk => le_antisymm ((depth_mono (le_avoiding_iff.mpr hM) _).trans ?_)
    (depth_mono (S := ∅) (fun _ h => h.elim) _)⟩
  rw [depth_avoiding, depth_empty, Box.minCoord]
  fin_cases l <;> simp at hk ⊢ <;> omega

/-- The function `f` depends only on the line of a box in the direction `(1,1,1)`, and `f(b - k e_l) = 0` for every box
`b`, every direction `l` and all large `k`. -/
structure VanishesFar (f : Box → ℤ) : Prop where
  /-- The function depends only on the line. -/
  add_one : ∀ b, f (b + 1) = f b
  /-- The function vanishes far away in the directions `-e_l`. -/
  exists_eq_zero : ∀ b l, ∃ m : ℕ, ∀ k : ℕ, m ≤ k → f (b + k • (1 - Pi.single l 1 : Box)) = 0

/-- The differences `f(b) - f(b + eᵢ)` have the same property. -/
theorem VanishesFar.sub {f : Box → ℤ} (h : VanishesFar f) (i : Fin 3) :
    VanishesFar fun b => f b - f (b + Pi.single i 1) where
  add_one b := by rw [add_right_comm, h.add_one, h.add_one]
  exists_eq_zero b l := by
    obtain ⟨m, hm⟩ := h.exists_eq_zero b l
    obtain ⟨m', hm'⟩ := h.exists_eq_zero (b + Pi.single i 1) l
    exact ⟨m + m', fun k hk => by rw [hm k (by omega), add_right_comm, hm' k (by omega), sub_zero]⟩

/-- If the differences `f(b) - f(b + e_l)` for one direction `l` are zero, then `f = 0`. -/
theorem VanishesFar.eq_zero {f : Box → ℤ} (h : VanishesFar f) (l : Fin 3)
    (h0 : ∀ b, f b - f (b + Pi.single l 1) = 0) (b : Box) : f b = 0 := by
  have h1 : ∀ k : ℕ, f (b + k • (1 - Pi.single l 1 : Box)) = f b := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [succ_nsmul, ← add_assoc, sub_eq_zero.mp (h0 _), add_assoc, add_comm (1 - _), Box.single_add_compl,
        h.add_one, ih]
  obtain ⟨m, hm⟩ := h.exists_eq_zero b l
  exact (h1 m).symm.trans (hm m le_rfl)

/-- Let the function `f` depend only on the line of a box in the direction `(1,1,1)`, and let it vanish far away in the
directions `-e_l`. If `∑ᵢ f(b + eⱼ + eₖ) = ∑ᵢ f(b + eᵢ)` for all boxes `b`, where `{i, j, k} = {1, 2, 3}`, then `f = 0`.
For the equation says that the third difference of `f` is zero. -/
theorem VanishesFar.eq_zero_of_sum_eq {f : Box → ℤ} (h : VanishesFar f)
    (h0 : ∀ b, ∑ i, f (b + (1 - Pi.single i 1)) = ∑ i, f (b + Pi.single i 1)) (b : Box) : f b = 0 := by
  refine h.eq_zero 0 ((h.sub 0).eq_zero 1 (((h.sub 0).sub 1).eq_zero 2 fun b => ?_)) b
  have e0 : (1 - Pi.single 0 1 : Box) = Pi.single 1 1 + Pi.single 2 1 := by decide
  have e1 : (1 - Pi.single 1 1 : Box) = Pi.single 0 1 + Pi.single 2 1 := by decide
  have e2 : (1 - Pi.single 2 1 : Box) = Pi.single 0 1 + Pi.single 1 1 := by decide
  have e3 : b + Pi.single 1 1 + Pi.single 2 1 + Pi.single 0 1 = b + 1 := by
    rw [add_assoc, add_assoc]
    exact congrArg _ (by decide)
  have h1 := h0 b
  simp only [Fin.sum_univ_three, e0, e1, e2, ← add_assoc] at h1
  simp only [add_right_comm b (Pi.single 2 1), add_right_comm b (Pi.single 1 1) (Pi.single 0 1), e3, h.add_one]
  linear_combination h1

/-- **The function of the legs determines the Young diagrams.** -/
theorem pole_legs_injective : Function.Injective fun Λ : Fin 3 → YoungDiagram => (legs Λ).pole := fun Λ Λ' h => by
  -- the difference of the depths is zero
  have h1 : VanishesFar fun b => (legs Λ).depth b - (legs Λ').depth b :=
    ⟨fun b => by rw [depth_add_one, depth_add_one]; ring, fun b l => by
      obtain ⟨m, hm⟩ := exists_depth_legs_eq Λ b l
      obtain ⟨m', hm'⟩ := exists_depth_legs_eq Λ' b l
      exact ⟨m + m', fun k hk => by rw [hm k (by omega), hm' k (by omega), sub_self]⟩⟩
  have h2 : ∀ b, (legs Λ).depth b - (legs Λ').depth b = 0 := h1.eq_zero_of_sum_eq fun b => by
    have h2 := congrFun h b
    simp only [pole, Finset.sum_sub_distrib] at h2 ⊢
    linear_combination h2
  have h3 : ∀ b, b ∈ (legs Λ).boxes ↔ b ∈ (legs Λ').boxes := fun b => by
    rw [← depth_pos_iff, ← depth_pos_iff, sub_eq_zero.mp (h2 b)]
  -- and the legs determine their cross sections
  refine funext fun i => SetLike.ext fun x => ?_
  obtain ⟨n, hn⟩ := hasAsymptotics_legs Λ i
  obtain ⟨n', hn'⟩ := hasAsymptotics_legs Λ' i
  obtain ⟨-, -, -, -, v5, v6, v7⟩ := fin_three_add i
  let b : Box := fun l => if l = i then n + n' else if l = i + 1 then x.1 else x.2
  have hb : b i = n + n' ∧ b (i + 1) = x.1 ∧ b (i + 2) = x.2 := by simp [b, v5, v6, v7]
  have h4 := hn b (by omega)
  have h5 := hn' b (by omega)
  rw [hb.2.1, hb.2.2] at h4 h5
  rw [← h4, ← h5, h3]

end W1Infinity
