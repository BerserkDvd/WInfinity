module

public import W1Infinity.Boxes.BoxExtension
public import W1Infinity.Boxes.FlowChains
public import W1Infinity.Boxes.FlowSizes

import Mathlib.Order.Fin.Clamp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Counting plane partitions with three legs by chains of horizontal strips

Let `g_0 ≤ ⋯ ≤ g_{n-1}` be natural numbers, and let `ν` be the Young diagram with the columns `g_{n-1}, …, g_0`
(`flowDiagram g`). Let `l` and `m` be Young diagrams. This file compares two sets.

* The finite chains `l = r_D, …, r_0 = s_0 ⊇ ⋯ ⊇ s_E = m` of horizontal strips for the gaps `γ_r = g_r + r`
  (`FlowChain (gaps g) l m D E`). They have the weight `∑_w w (|r_w| - |r_{w+1}|) + ∑_i (i + 1) (|s_i| - |s_{i+1}|)`.
* The plane partitions with the asymptotic Young diagrams `ν`, `l`, `mᵗ` in the directions 1, 2, 3.

The main statements are as follows. Let

    w_Λ = ∑_{(r,s) ∈ l} (r + 1 - n) + ∑_{(r,s) ∈ m} (r + n) - (overlap)

(`flowLegsWeight`), where a box that belongs to `k ≥ 2` of the three legs contributes `k - 1` to the overlap.

* `FlowChain.toSkewPartition`: the plane partition `legs ∪ T` of a chain.
* `FlowChain.toSkewPartition_injective`: different chains have different plane partitions.
* `FlowChain.size_toSkewPartition_add`: **the number of the boxes outside of the legs is `|T| = w - w_Λ`**, where `w` is
  the weight of the chain.
* `FlowChain.mem_toSkewPartition_iff`: the box `(L, M, M + n)` belongs to `legs ∪ T` if and only if the cell in the row
  `M` and the column `L` belongs to `r_0`.
* `flowLegsWeight_le`: **the weight of every chain is at least `w_Λ`.**
* `card_flowChain_le`: **the number of the chains of the weight `w_Λ + d` with `(M, L) ∉ r_0` is at most the number of
  the plane partitions** with these asymptotic Young diagrams that do not contain the box `(L, M, M + n)` and have `d`
  boxes outside of the legs.

*Proof.* Put `κ_{n-w} = r_w` and `κ_{n+i} = s_i`, and continue the chain by `κ_c = l` for `c ≤ n - D` and `κ_c = m` for
`c ≥ n + E` (`FlowChain.slice`). The step from `κ_c` to `κ_{c+1}` belongs to `w = n - 1 - c`. For `c ≥ n` the diagram
becomes smaller. For `c < n` it becomes smaller if `w` is a gap, and larger otherwise. By `mem_gaps_iff` the number `w`
is a gap if and only if `c = j - ν'_j` for a column `j` of `ν` of the length `ν'_j`. For `c ≥ n` this equation has the
solution `j = c`, because `ν` has at most `n` columns. So the diagrams `κ_c` form a chain of slices for the legs `ν`,
`l`, `mᵗ` (`FlowChain.toSliceChain`), and this chain has a set of boxes `legs ∪ T` (`SliceChain.boxSet`). The set of
boxes determines the chain (`SliceChain.boxSet_injective`). The box `(L, M, M + n)` is the cell `(M, L)` of the slice
`κ_n = r_0`.

Let `B` be large. Summation by parts gives

    ∑_{-B ≤ c < n} |κ_c| = ∑_{w < D} w (|r_w| - |r_{w+1}|) + (B + n)|l|,
    ∑_{n ≤ c < B} |κ_c| = ∑_{i < E} (i + 1) (|s_i| - |s_{i+1}|) + (B - n)|m|.

So `∑_{-B ≤ c < B} |κ_c| = w + (B + n)|l| + (B - n)|m|` (`FlowChain.sum_card_slice`). This and the formula
`SliceChain.size_add` for `|T|` give `|T| = w - w_Λ`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open Finset

variable {l m : YoungDiagram} {D E : ℕ}

/-! ### Constant continuations of finite sequences -/

/-- Let `t_0, …, t_N` be Young diagrams, and put `t_w = t_N` for `w > N`. If a reflexive relation holds for `t_w` and
`t_{w+1}` in the case `w < N`, then it holds for all `w`. -/
private theorem rel_clamp {N w : ℕ} {t : Fin (N + 1) → YoungDiagram} {R : YoungDiagram → YoungDiagram → Prop}
    (hR : ∀ μ, R μ μ) (h : ∀ i : Fin N, (i : ℕ) = w → R (t i.castSucc) (t i.succ)) :
    R (t (Fin.clamp w N)) (t (Fin.clamp (w + 1) N)) := by
  obtain h1 | h1 := lt_or_ge w N
  · convert h ⟨w, h1⟩ rfl using 2 <;> refine Fin.ext ?_ <;> simp <;> omega
  · rw [Fin.clamp_eq_last _ _ h1, Fin.clamp_eq_last _ _ (by omega)]
    exact hR _

/-- **Summation by parts.** Let `a_0, …, a_N` be integers, put `a_w = a_N` for `w > N`, and let `K ≥ N`. Then
`∑_{w < K} a_{w+1} = ∑_{i < N} i (a_i - a_{i+1}) + K a_N` and
`∑_{w < K} a_w = ∑_{i < N} (i + 1) (a_i - a_{i+1}) + K a_N`. -/
private theorem sum_clamp {N K : ℕ} (a : Fin (N + 1) → ℤ) (h : N ≤ K) :
    ∑ w ∈ range K, a (Fin.clamp (w + 1) N) = ∑ i : Fin N, (i : ℤ) * (a i.castSucc - a i.succ) + K * a (Fin.last N) ∧
      ∑ w ∈ range K, a (Fin.clamp w N) =
        ∑ i : Fin N, ((i : ℤ) + 1) * (a i.castSucc - a i.succ) + K * a (Fin.last N) := by
  -- the formulas for all `K`, with the sums over `w < K` on the right side
  have h1 : ∀ K : ℕ, ∑ w ∈ range K, a (Fin.clamp (w + 1) N) =
      ∑ w ∈ range K, (w : ℤ) * (a (Fin.clamp w N) - a (Fin.clamp (w + 1) N)) + K * a (Fin.clamp K N) ∧
      ∑ w ∈ range K, a (Fin.clamp w N) =
        ∑ w ∈ range K, ((w : ℤ) + 1) * (a (Fin.clamp w N) - a (Fin.clamp (w + 1) N)) + K * a (Fin.clamp K N) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, ih.1, ih.2]
      push_cast
      constructor <;> ring
  induction K, h using Nat.le_induction with
  | base =>
    have h0 : ∀ i : Fin N, Fin.clamp i N = i.castSucc ∧ Fin.clamp (i + 1) N = i.succ := fun i =>
      ⟨Fin.ext (by simp), Fin.ext (by simp)⟩
    have h2 := h1 N
    rw [Fin.clamp_eq_last _ _ le_rfl] at h2
    rw [h2.1, h2.2, sum_range, sum_range]
    simp only [(h0 _).1, (h0 _).2, and_self]
  | succ K hK ih =>
    rw [sum_range_succ, sum_range_succ, ih.1, ih.2, Fin.clamp_eq_last _ _ hK,
      Fin.clamp_eq_last _ _ (hK.trans K.le_succ)]
    push_cast
    constructor <;> ring

/-! ### The slices of a chain -/

namespace FlowChain

section Slices

variable {G : Finset ℕ} (F : FlowChain G l m D E) (n : ℕ) {c : ℤ}

/-- **The slices of a chain**: the diagrams `κ_c = r_{n-c}` for `n - D ≤ c ≤ n` and `κ_c = s_{c-n}` for `n ≤ c ≤ n + E`,
continued by `κ_c = l` for `c ≤ n - D` and `κ_c = m` for `c ≥ n + E`. -/
def slice (c : ℤ) : YoungDiagram :=
  if c ≤ n then F.right (Fin.clamp (n - c).toNat D) else F.left (Fin.clamp (c - n).toNat E)

/-- The slices `κ_c` for `c ≤ n`. -/
theorem slice_of_le (hc : c ≤ n) : F.slice n c = F.right (Fin.clamp (n - c).toNat D) := ite_eq_left hc

/-- The slices `κ_c` for `c ≥ n`. -/
theorem slice_of_ge (hc : n ≤ c) : F.slice n c = F.left (Fin.clamp (c - n).toNat E) := by
  obtain rfl | hc := hc.eq_or_lt
  · refine (F.slice_of_le n le_rfl).trans ?_
    convert F.zero using 2 <;> exact Fin.ext (by simp)
  · exact ite_eq_right hc.not_ge

/-- `κ_c = l` for `c ≤ n - D`. -/
theorem slice_eq_left (hc : c ≤ (n : ℤ) - D) : F.slice n c = l := by
  rw [F.slice_of_le n (by omega), Fin.clamp_eq_last _ _ (by omega), F.right_last]

/-- `κ_c = m` for `c ≥ n + E`. -/
theorem slice_eq_right (hc : (n : ℤ) + E ≤ c) : F.slice n c = m := by
  rw [F.slice_of_ge n (by omega), Fin.clamp_eq_last _ _ (by omega), F.left_last]

/-- `κ_{n-w} = r_w` for `w = 0, …, D`. -/
theorem slice_sub (w : Fin (D + 1)) : F.slice n (n - (w : ℕ)) = F.right w :=
  (F.slice_of_le n (by omega)).trans (congrArg _ (Fin.ext (by simp; omega)))

/-- `κ_{n+i} = s_i` for `i = 0, …, E`. -/
theorem slice_add (i : Fin (E + 1)) : F.slice n (n + (i : ℕ)) = F.left i :=
  (F.slice_of_ge n (by omega)).trans (congrArg _ (Fin.ext (by simp; omega)))

/-- **The weight of a chain in terms of the slices**: `∑_{-B ≤ c < B} |κ_c| = w + (B + n)|l| + (B - n)|m|` for
`B ≥ D - n` and `B ≥ n + E`. The summation variable in Lean is `k = c + B`. -/
theorem sum_card_slice {B : ℕ} (h1 : D ≤ B + n) (h2 : n + E ≤ B) :
    ∑ k ∈ range (2 * B), ((F.slice n (k - B)).card : ℤ) = F.weight + (B + n) * l.card + (B - n) * m.card := by
  -- the slices `c = n - 1 - w` with `w ≥ 0`
  have h3 : ∑ k ∈ range (B + n), ((F.slice n (k - B)).card : ℤ) =
      ∑ w : Fin D, (w : ℤ) * ((F.right w.castSucc).card - (F.right w.succ).card) + (B + n : ℕ) * l.card := by
    have h := (sum_clamp (K := B + n) (fun i => ((F.right i).card : ℤ)) h1).1
    rw [F.right_last] at h
    rw [← h, ← sum_range_reflect]
    refine sum_congr rfl fun w hw => ?_
    have hw := mem_range.mp hw
    rw [F.slice_of_le n (by omega), show (n - (((B + n - 1 - w : ℕ) : ℤ) - B)).toNat = w + 1 by omega]
  -- the slices `c = n + i` with `i ≥ 0`
  have h4 : ∑ i ∈ range (B - n), ((F.slice n ((B + n + i : ℕ) - B)).card : ℤ) =
      ∑ i : Fin E, ((i : ℤ) + 1) * ((F.left i.castSucc).card - (F.left i.succ).card) + (B - n : ℕ) * m.card := by
    have h := (sum_clamp (K := B - n) (fun i => ((F.left i).card : ℤ)) (by omega)).2
    rw [F.left_last] at h
    rw [← h]
    refine sum_congr rfl fun i _ => ?_
    rw [F.slice_of_ge n (by omega), show (((B + n + i : ℕ) : ℤ) - B - n).toNat = i by omega]
  rw [show 2 * B = B + n + (B - n) by omega, sum_range_add, h3, h4, weight]
  push_cast [Nat.cast_sub (show n ≤ B by omega)]
  ring

end Slices

variable {n : ℕ} {g : Fin n → ℕ} (hg : Monotone g) (F : FlowChain (gaps g) l m D E)

/-- **A finite chain for the gaps of `g` as a chain of slices** for the legs `ν`, `l`, `mᵗ`, where `ν` is the Young
diagram of `g`: the slices become smaller at the step from `κ_c` to `κ_{c+1}`, if `c ≥ n` or if `n - 1 - c` is a gap,
and these are the numbers `c` for which the diagonals `c` and `c + 1` leave `ν` in the same row. -/
def toSliceChain : SliceChain (flowDiagram g) l m where
  diagram := F.slice n
  strip_down c hc := by
    obtain h | h := lt_or_ge c n
    · have hw : ((n : ℤ) - 1 - c).toNat ∈ gaps g := by
        obtain ⟨j, hj⟩ := (exitRow_add_one_eq_iff _ _).mp hc
        exact (mem_gaps_iff hg).mpr ⟨j, by omega⟩
      rw [F.slice_of_le n (c := c + 1) (by omega), F.slice_of_le n h.le,
        show ((n : ℤ) - (c + 1)).toNat = (n - 1 - c).toNat by omega,
        show ((n : ℤ) - c).toNat = (n - 1 - c).toNat + 1 by omega]
      exact rel_clamp .refl fun i hi => F.strip_down i (hi ▸ hw)
    · rw [F.slice_of_ge n (c := c + 1) (by omega), F.slice_of_ge n h,
        show (c + 1 - n).toNat = (c - n).toNat + 1 by omega]
      exact rel_clamp (R := fun μ μ' => IsHorizontalStrip μ' μ) .refl fun i _ => F.strip_left i
  strip_up c hc := by
    have h : c < n := not_le.mp fun h => by
      rw [exitRow_of_rowLen_le ((Nat.cast_le.mpr (rowLen_flowDiagram_le g 0)).trans h)] at hc
      omega
    have hw : ((n : ℤ) - 1 - c).toNat ∉ gaps g := fun hw => by
      obtain ⟨j, hj⟩ := (mem_gaps_iff hg).mp hw
      have := (exitRow_add_one_eq_iff (flowDiagram g) c).mpr ⟨j, by omega⟩
      omega
    rw [F.slice_of_le n (c := c + 1) (by omega), F.slice_of_le n h.le,
      show ((n : ℤ) - (c + 1)).toNat = (n - 1 - c).toNat by omega,
      show ((n : ℤ) - c).toNat = (n - 1 - c).toNat + 1 by omega]
    exact rel_clamp (R := fun μ μ' => IsHorizontalStrip μ' μ) .refl fun i hi => F.strip_up i (hi ▸ hw)
  exists_left := ⟨D, fun c hc => F.slice_eq_left n (by omega)⟩
  exists_right := ⟨n + E, fun c hc => F.slice_eq_right n (by omega)⟩

/-- The diagrams of the chain of slices. -/
theorem toSliceChain_apply (c : ℤ) : F.toSliceChain hg c = F.slice n c := rfl

/-- Different finite chains give different chains of slices. -/
theorem toSliceChain_injective : Function.Injective (toSliceChain (l := l) (m := m) (D := D) (E := E) hg) :=
  fun F F' h => by
    have h1 : ∀ c, F.slice n c = F'.slice n c := fun c => congrArg (fun S : SliceChain (flowDiagram g) l m => S c) h
    exact FlowChain.ext (funext fun w => by rw [← F.slice_sub n, h1, F'.slice_sub n])
      (funext fun i => by rw [← F.slice_add n, h1, F'.slice_add n])

/-! ### The plane partition of a chain -/

/-- **The plane partition of a chain**: the finite set `T` of boxes outside of the legs `ν`, `l`, `mᵗ` such that
`legs ∪ T` is the set of boxes of the chain of slices. -/
def toSkewPartition : SkewPartition (legs ![flowDiagram g, l, m.transpose]) :=
  (hasAsymptotics_iff.mp (F.toSliceChain hg).hasAsymptotics_boxSet).choose

/-- The set `legs ∪ T` is the set of boxes of the chain of slices. -/
theorem toBoxSet_toSkewPartition : (F.toSkewPartition hg).toBoxSet = (F.toSliceChain hg).boxSet :=
  (hasAsymptotics_iff.mp (F.toSliceChain hg).hasAsymptotics_boxSet).choose_spec

/-- **Different chains have different plane partitions.** -/
theorem toSkewPartition_injective : Function.Injective (toSkewPartition (l := l) (m := m) (D := D) (E := E) hg) :=
  fun F F' h => toSliceChain_injective hg (SliceChain.boxSet_injective (by
    rw [← toBoxSet_toSkewPartition, h, toBoxSet_toSkewPartition]))

/-- The plane partition of a chain contains the box `(L, M, M + n)` if and only if the cell in the row `M` and the
column `L` belongs to `r_0`. -/
theorem mem_toSkewPartition_iff {L M : ℕ} :
    ![L, M, M + n] ∈ (F.toSkewPartition hg).toBoxSet.boxes ↔ (M, L) ∈ F.right 0 := by
  rw [toBoxSet_toSkewPartition, SliceChain.mem_boxSet]
  change (M, M + n) ∈ flowDiagram g ∨ (M - exitRow _ ((M + n : ℕ) - M), L) ∈ F.slice n ((M + n : ℕ) - M) ↔ _
  have h := rowLen_flowDiagram_le g 0
  rw [show ((M + n : ℕ) : ℤ) - M = n by omega, or_iff_right fun h => by have := (mem_flowDiagram.mp h).1; omega,
    exitRow_of_rowLen_le (by omega), Nat.sub_zero, ← F.slice_sub n 0]
  simp

end FlowChain

/-! ### The weight of the legs -/

variable {n : ℕ} {g : Fin n → ℕ}

/-- **The weight of the legs** `(ν, l, mᵗ)`, where `ν` is the Young diagram of `g_0 ≤ ⋯ ≤ g_{n-1}`: the number
`∑_{(r,s) ∈ l} (r + 1 - n) + ∑_{(r,s) ∈ m} (r + n)`, minus the overlap of the three legs. It can be negative. The weight
of every chain of horizontal strips from `l` to `m` for the gaps of `g` is at least this number
(`flowLegsWeight_le`). -/
def flowLegsWeight (g : Fin n → ℕ) (l m : YoungDiagram) : ℤ :=
  ∑ x ∈ l.cells, ((x.1 : ℤ) + 1 - n) + ∑ x ∈ m.cells, ((x.1 : ℤ) + n) - legsOverlap ![flowDiagram g, l, m.transpose]

/-- **The number of the boxes outside of the legs** in the plane partition of a chain is the weight of the chain minus
the weight of the legs. -/
theorem FlowChain.size_toSkewPartition_add (hg : Monotone g) (F : FlowChain (gaps g) l m D E) :
    ((F.toSkewPartition hg).size : ℤ) + flowLegsWeight g l m = F.weight := by
  let B : ℕ := n + D + E + (flowDiagram g).colLen 0 + l.colLen 0 + m.colLen 0
  have h0 := rowLen_flowDiagram_le g 0
  have h1 := congrArg (Nat.cast : ℕ → ℤ) ((F.toSliceChain hg).size_add (F.toBoxSet_toSkewPartition hg) (B := B)
    (fun c hc => F.slice_eq_left n (by omega)) (fun c hc => F.slice_eq_right n (by omega)) (by omega))
  have h2 := F.sum_card_slice n (B := B) (by omega) (by omega)
  have h3 : ∑ x ∈ l.cells, ((x.1 : ℤ) + B + 1) = ∑ x ∈ l.cells, ((x.1 : ℤ) + 1 - n) + (B + n) * l.card := by
    rw [sum_congr rfl fun x _ => show (x.1 : ℤ) + B + 1 = x.1 + 1 - n + (B + n) by ring, sum_add_distrib, sum_const,
      nsmul_eq_mul, mul_comm]
  have h4 : ∑ x ∈ m.cells, ((x.1 : ℤ) + B) = ∑ x ∈ m.cells, ((x.1 : ℤ) + n) + (B - n) * m.card := by
    rw [sum_congr rfl fun x _ => show (x.1 : ℤ) + B = x.1 + n + (B - n) by ring, sum_add_distrib, sum_const,
      nsmul_eq_mul, mul_comm]
  push_cast at h1
  simp only [FlowChain.toSliceChain_apply] at h1
  rw [flowLegsWeight]
  linear_combination h1 + h2 - h3 - h4

/-- **The weight of a chain is at least the weight of the legs.** -/
theorem flowLegsWeight_le (hg : Monotone g) (F : FlowChain (gaps g) l m D E) : flowLegsWeight g l m ≤ F.weight := by
  have := F.size_toSkewPartition_add hg
  omega

/-- **The chains of horizontal strips are not more numerous than the plane partitions with three legs.** Consider the
chains of the weight `w_Λ + d` for the gaps of `g_0 ≤ ⋯ ≤ g_{n-1}`, where `w_Λ` is the weight of the legs, such that the
cell in the row `M` and the column `L` does not belong to `r_0`. The number of the elements of a finite set of such
chains is at most the number of the plane partitions with the asymptotic Young diagrams `ν`, `l`, `mᵗ` that do not
contain the box `(L, M, M + n)` and have `d` boxes outside of the legs. -/
theorem card_flowChain_le (hg : Monotone g) {L M : ℕ} (d : ℕ)
    (s : Finset {F : FlowChain (gaps g) l m D E // F.weight = flowLegsWeight g l m + d ∧ (M, L) ∉ F.right 0}) :
    s.card ≤ Nat.card {T : AvoidStates (legs ![flowDiagram g, l, m.transpose]) ![L, M, M + n] // T.1.size = d} := by
  let f : s → {T : AvoidStates (legs ![flowDiagram g, l, m.transpose]) ![L, M, M + n] // T.1.size = d} := fun F =>
    ⟨⟨F.1.1.toSkewPartition hg, fun b hb e => F.1.2.2 ((F.1.1.mem_toSkewPartition_iff hg).mp (.inr (e ▸ hb)))⟩, by
      have h1 := F.1.1.size_toSkewPartition_add hg
      have h2 := F.1.2.1
      change (F.1.1.toSkewPartition hg).size = d
      omega⟩
  have hf : Function.Injective f := fun F F' h => Subtype.ext (Subtype.ext
    (FlowChain.toSkewPartition_injective hg (congrArg (fun T => T.1.1) h)))
  simpa using Nat.card_le_card_of_injective f hf

end W1Infinity
