module

public import Mathlib.Algebra.BigOperators.Finprod
public import W1Infinity.Boxes.Slices

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# The weight of a chain of horizontal strips

Let `l` and `m` be Young diagrams, and let `S` be a chain of horizontal strips from `l` to `m`:

    l = ⋯ = S_D ⊆ ⋯ ⊆ S_1 ⊆ S_0 ⊇ S_{-1} ⊇ ⋯ ⊇ S_{-E} = ⋯ = m.

By `W1Infinity.Boxes.Slices` these chains are the chains of the slices of the plane partitions `legs ∪ T` with the
asymptotic Young diagrams `∅`, `l`, `mᵗ`. This file expresses the number `|T|` of the boxes outside of the legs by the
chain. The number of the cells of a Young diagram `S_c` is denoted by `|S_c|`, and `|S_c/S_{c+1}| = |S_c| - |S_{c+1}|`.

* `StripChain.weight`: the weight `w = ∑_{c ≥ 0} (|S_c| - |l|) + ∑_{c < 0} (|S_c| - |m|)` of the chain.
* `StripChain.weight_eq_sum_steps`: `w = ∑_{i < D} (i + 1) |S_i/S_{i+1}| + ∑_{i < E} i |S_{-i}/S_{-i-1}|`, if `S_c = l`
  for `c ≥ D` and `S_c = m` for `c ≤ -E`.
* `SkewPartition.size_eq_finsum`: `|T| = ∑_c (|S_c| - |Λ_c|)`, where the `S_c` are the slices of `legs ∪ T`, and the
  `Λ_c` are the slices of the legs (`legsChain l m`).
* `SkewPartition.size_add_weight`: `|T| + w_Λ = w`, where `w` is the weight of the chain of `T`, and `w_Λ` is the weight
  of the chain of the legs.
* `weight_legsChain_le`, `weight_eq_weight_legsChain_iff`: `w_Λ` is the smallest weight of a chain from `l` to `m`, and
  the chain of the legs is the only chain of this weight.
* `two_mul_weight_legsChain`: `w_Λ = ½ ∑_p d_p (d_p - 1)`, where `d_p` is the length of the column `p` of `l` minus the
  length of the column `p` of `m`.
* `StripChain.apply_of_weight_le`, `StripChain.apply_of_weight_lt`: `S_c = l` for `c ≥ w`, and `S_c = m` for
  `c ≤ -(w + 1)`.

*Proof.* The boxes of `T` with `b₂ - b₃ = c` are the cells of `S_c` that do not belong to the slice `Λ_c` of the legs.
So there are `|S_c| - |Λ_c|` of them, and the sum over `c` is the formula for `|T|`. It shows that the chain of the
legs has the smallest weight. The formula in terms of the steps follows by summation by parts.

The slice `Λ_c` of the legs consists of the cells `(j, p)` with `(j, p) ∈ l` or `(j + c, p) ∈ m`, if `c ≥ 0`, and of
the cells `(j, p)` with `(j + |c|, p) ∈ l` or `(j, p) ∈ m`, if `c ≤ 0`. Let `l'_p` and `m'_p` be the lengths of the
columns. The column `p` of `Λ_c` has the length `max(l'_p, m'_p - c)` or `max(l'_p - |c|, m'_p)`. So the column `p`
contributes to `w_Λ` the number `∑_{c ≥ 0} max(-d_p - c, 0) + ∑_{c ≥ 1} max(d_p - c, 0) = ½ d_p (d_p - 1)`.

If `S_c ≠ l` for some `c ≥ 0`, then the numbers `|S_0| - |l|, …, |S_c| - |l|` are positive, and so `w ≥ c + 1`. If
`S_{-c} ≠ m` for some `c ≥ 1`, then the numbers `|S_{-1}| - |m|, …, |S_{-c}| - |m|` are positive, and so `w ≥ c`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open Finset

variable {l m : YoungDiagram}

/-! ### Sums over decreasing sequences -/

/-- Summation by parts: `∑_{i < D} (i + 1) (aᵢ - aᵢ₊₁) = ∑_{i < D} (aᵢ - a_D)` for a decreasing sequence `a`. -/
private theorem sum_succ_mul_sub {a : ℕ → ℕ} (ha : Antitone a) (D : ℕ) :
    ∑ i ∈ range D, (i + 1) * (a i - a (i + 1)) = ∑ i ∈ range D, (a i - a D) := by
  induction D with
  | zero => simp
  | succ D ih =>
    have h : ∀ i ∈ range D, a i - a (D + 1) = a i - a D + (a D - a (D + 1)) := fun i hi => by
      have h1 : a D ≤ a i := ha (mem_range.mp hi).le
      have h2 : a (D + 1) ≤ a D := ha D.le_succ
      omega
    rw [sum_range_succ, ih, sum_range_succ, sum_congr rfl h, sum_add_distrib, sum_const, card_range, smul_eq_mul]
    ring

/-- Summation by parts: `∑_{i < E} i (aᵢ - aᵢ₊₁) = ∑_{i < E} (aᵢ₊₁ - a_E)` for a decreasing sequence `a`. -/
private theorem sum_mul_sub_succ {a : ℕ → ℕ} (ha : Antitone a) (E : ℕ) :
    ∑ i ∈ range E, i * (a i - a (i + 1)) = ∑ i ∈ range E, (a (i + 1) - a E) := by
  induction E with
  | zero => simp
  | succ E ih =>
    have h : ∀ i ∈ range E, a (i + 1) - a (E + 1) = a (i + 1) - a E + (a E - a (E + 1)) := fun i hi => by
      have h1 : a E ≤ a (i + 1) := ha (mem_range.mp hi)
      have h2 : a (E + 1) ≤ a E := ha E.le_succ
      omega
    rw [sum_range_succ, ih, sum_range_succ, sum_congr rfl h, sum_add_distrib, sum_const, card_range, smul_eq_mul]
    simp

/-- If the first `k + 1` terms of a sum of `D > k` natural numbers are positive, then the sum is larger than `k`. -/
private theorem lt_sum_range {f : ℕ → ℕ} {k D : ℕ} (h : ∀ i ≤ k, 0 < f i) (hk : k < D) : k < ∑ i ∈ range D, f i :=
  calc k + 1 = ∑ i ∈ range (k + 1), 1 := by simp
    _ ≤ ∑ i ∈ range (k + 1), f i := sum_le_sum fun i hi => h i (Nat.le_of_lt_succ (mem_range.mp hi))
    _ ≤ _ := sum_le_sum_of_subset (range_subset_range.mpr hk)

/-- `∑_{i < D} max(a - i, 0) = ½ a (a + 1)` for `a ≤ D`. -/
private theorem two_mul_sum_range_sub {a D : ℕ} (h : a ≤ D) : 2 * ∑ i ∈ range D, (a - i) = a * (a + 1) := by
  induction D generalizing a with
  | zero => simp [Nat.le_zero.mp h]
  | succ D ih =>
    obtain _ | a := a
    · simp
    · rw [sum_range_succ', sum_congr rfl fun i _ => Nat.add_sub_add_right a 1 i, mul_add, ih (Nat.le_of_succ_le_succ h),
        Nat.sub_zero]
      ring

/-! ### The weight -/

namespace StripChain

variable (S : StripChain l m)

/-- **The weight of a chain of horizontal strips** from `l` to `m`: `∑_{c ≥ 0} (|S_c| - |l|) + ∑_{c < 0} (|S_c| - |m|)`.
The terms are not negative (`card_ends_le`), and only finitely many of them are not zero (`finite_support`). -/
def weight : ℕ := ∑ᶠ c : ℤ, ((S c).card - if 0 ≤ c then l.card else m.card)

/-- `|S_c| ≥ |l|` for `c ≥ 0`, and `|S_c| ≥ |m|` for `c < 0`. -/
theorem card_ends_le (c : ℤ) : (if 0 ≤ c then l.card else m.card) ≤ (S c).card := by
  split_ifs with h
  · exact card_le_card (S.right_le h)
  · exact card_le_card (S.left_le (le_of_not_ge h))

/-- Only finitely many terms of the sum in the definition of the weight are not zero. -/
theorem finite_support : (Function.support fun c : ℤ => (S c).card - if 0 ≤ c then l.card else m.card).Finite := by
  obtain ⟨D, hD⟩ := S.exists_right
  obtain ⟨E, hE⟩ := S.exists_left
  refine (Set.finite_Icc (-E : ℤ) D).subset fun c hc => ⟨not_lt.mp fun h => hc ?_, not_lt.mp fun h => hc ?_⟩
  · beta_reduce
    rw [hE c h.le, ite_eq_right (by omega), Nat.sub_self]
  · beta_reduce
    rw [hD c h.le, ite_eq_left (by omega), Nat.sub_self]

/-- The weight as a finite sum. If `S_c = l` for `c ≥ D` and `S_c = m` for `c ≤ -E`, then
`w = ∑_{i < D} (|S_i| - |l|) + ∑_{i < E} (|S_{-(i+1)}| - |m|)`. -/
theorem weight_eq_sum {D E : ℕ} (hD : ∀ c, (D : ℤ) ≤ c → S c = l) (hE : ∀ c, c ≤ -(E : ℤ) → S c = m) :
    S.weight = ∑ i ∈ range D, ((S i).card - l.card) + ∑ i ∈ range E, ((S (-(i + 1 : ℕ))).card - m.card) := by
  let f : ℕ ↪ ℤ := ⟨fun i => i, Nat.cast_injective⟩
  let g : ℕ ↪ ℤ := ⟨fun i => -(i + 1 : ℕ), fun i j h => by simpa using h⟩
  have hfg : Disjoint ((range D).map f) ((range E).map g) := Finset.disjoint_left.mpr fun c h1 h2 => by
    obtain ⟨i, -, rfl⟩ := mem_map.mp h1
    obtain ⟨j, -, h⟩ := mem_map.mp h2
    change -((j + 1 : ℕ) : ℤ) = i at h
    omega
  rw [weight, finsum_eq_sum_of_support_subset (s := (range D).map f ∪ (range E).map g), sum_union hfg, sum_map, sum_map]
  · refine congrArg₂ _ (sum_congr rfl fun i _ => ?_) (sum_congr rfl fun i _ => ?_)
    · change _ - (if (0 : ℤ) ≤ i then _ else _) = _
      rw [ite_eq_left (Int.natCast_nonneg i)]
      rfl
    · change _ - (if (0 : ℤ) ≤ -(i + 1 : ℕ) then _ else _) = _
      rw [ite_eq_right (by omega)]
      rfl
  · -- the other terms of the sum are zero
    intro c hc
    rw [coe_union, Set.mem_union, mem_coe, mem_coe, mem_map, mem_map]
    by_contra! h
    refine hc ?_
    beta_reduce
    obtain h0 | h0 := le_or_gt 0 c
    · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le h0
      rw [hD, ite_eq_left h0, Nat.sub_self]
      by_contra! hi
      exact h.1 i (mem_range.mpr (by omega)) rfl
    · rw [hE, ite_eq_right h0.not_ge, Nat.sub_self]
      by_contra! hi
      refine h.2 (-c - 1).toNat (mem_range.mpr (by omega)) ?_
      change -(((-c - 1).toNat + 1 : ℕ) : ℤ) = c
      omega

/-- **The weight in terms of the steps of the chain.** If `S_c = l` for `c ≥ D` and `S_c = m` for `c ≤ -E`, then
`w = ∑_{i < D} (i + 1) |S_i/S_{i+1}| + ∑_{i < E} i |S_{-i}/S_{-i-1}|`. Here `|S_i/S_{i+1}| = |S_i| - |S_{i+1}|`. -/
theorem weight_eq_sum_steps {D E : ℕ} (hD : ∀ c, (D : ℤ) ≤ c → S c = l) (hE : ∀ c, c ≤ -(E : ℤ) → S c = m) :
    S.weight = ∑ i ∈ range D, (i + 1) * ((S i).card - (S (i + 1 : ℕ)).card) +
      ∑ i ∈ range E, i * ((S (-(i : ℕ))).card - (S (-(i + 1 : ℕ))).card) := by
  have h1 := sum_succ_mul_sub (a := fun i => (S i).card) (fun i j h => card_le_card
    (S.le_of_nonneg (Int.natCast_nonneg i) (Int.ofNat_le.mpr h))) D
  have h2 := sum_mul_sub_succ (a := fun i => (S (-(i : ℕ))).card) (fun i j h => card_le_card
    (S.le_of_nonpos (by omega) (by omega))) E
  beta_reduce at h1 h2
  rw [S.weight_eq_sum hD hE, h1, h2, hD _ le_rfl, hE _ le_rfl]

/-- If the weight of the chain is at most `D`, then `S_c = l` for all `c ≥ D`. -/
theorem apply_of_weight_le {D : ℕ} (h : S.weight ≤ D) {c : ℤ} (hc : (D : ℤ) ≤ c) : S c = l := by
  obtain ⟨D', hD'⟩ := S.exists_right
  obtain ⟨E', hE'⟩ := S.exists_left
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le ((Int.natCast_nonneg D).trans hc)
  by_contra hne
  have h1 := S.weight_eq_sum (D := max D' (k + 1)) (fun c hc => hD' c (by omega)) hE'
  -- the diagrams `S_0, …, S_k` contain `l` and are different from `l`
  have h2 := lt_sum_range (f := fun i : ℕ => (S i).card - l.card) (k := k) (D := max D' (k + 1)) (fun i hi => ?_)
    (by omega)
  · omega
  · have h3 : l < S i := (lt_of_le_of_ne (S.right_le (Int.natCast_nonneg k)) (Ne.symm hne)).trans_le
      (S.le_of_nonneg (by omega) (by omega))
    exact Nat.sub_pos_of_lt (card_lt_card (YoungDiagram.cells_ssubset_iff.mpr h3))

/-- If the weight of the chain is smaller than `E`, then `S_c = m` for all `c ≤ -E`. -/
theorem apply_of_weight_lt {E : ℕ} (h : S.weight < E) {c : ℤ} (hc : c ≤ -(E : ℤ)) : S c = m := by
  obtain ⟨D', hD'⟩ := S.exists_right
  obtain ⟨E', hE'⟩ := S.exists_left
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, c = -(k + 1 : ℕ) := ⟨(-c - 1).toNat, by omega⟩
  by_contra hne
  have h1 := S.weight_eq_sum (E := max E' (k + 1)) hD' (fun c hc => hE' c (by omega))
  -- the diagrams `S_{-1}, …, S_{-(k+1)}` contain `m` and are different from `m`
  have h2 := lt_sum_range (f := fun i : ℕ => (S (-(i + 1 : ℕ))).card - m.card) (k := k) (D := max E' (k + 1))
    (fun i hi => ?_) (by omega)
  · omega
  · have h3 : m < S (-(i + 1 : ℕ)) := (lt_of_le_of_ne (S.left_le (by omega)) (Ne.symm hne)).trans_le
      (S.le_of_nonpos (by omega) (by omega))
    exact Nat.sub_pos_of_lt (card_lt_card (YoungDiagram.cells_ssubset_iff.mpr h3))

end StripChain

/-! ### The chain of the legs -/

/-- **The chain of the legs** `Λ = legs ![⊥, l, m.transpose]`: the slices of the smallest plane partition with the
asymptotic Young diagrams `∅`, `l`, `mᵗ`. -/
def legsChain (l m : YoungDiagram) : StripChain l m := SkewPartition.chain ∅

/-- The cells of the diagram `Λ_c` of the chain of the legs: `(j, p)` belongs to it if `(j, p) ∈ l` or `(j + c, p) ∈ m`,
for `c ≥ 0`, and if `(j + |c|, p) ∈ l` or `(j, p) ∈ m`, for `c ≤ 0`. -/
theorem mem_legsChain {c : ℤ} {j p : ℕ} :
    (j, p) ∈ legsChain l m c ↔ (j + (-c).toNat, p) ∈ l ∨ (j + c.toNat, p) ∈ m := by
  rw [legsChain, SkewPartition.chain_apply, SkewPartition.mem_slice, SkewPartition.mem_toBoxSet, mem_legs_bot_iff]
  exact or_iff_left (notMem_empty _)

/-- The lengths of the columns of the diagram `Λ_c` of the chain of the legs: if `l'_p` and `m'_p` are the lengths of
the column `p` of `l` and `m`, then this column of `Λ_c` has the length `max(l'_p, m'_p - c)`, for `c ≥ 0`, and
`max(l'_p - |c|, m'_p)`, for `c ≤ 0`. -/
theorem colLen_legsChain (c : ℤ) (p : ℕ) :
    (legsChain l m c).colLen p = max (l.colLen p - (-c).toNat) (m.colLen p - c.toNat) := by
  refine eq_of_forall_lt_iff fun j => ?_
  rw [← YoungDiagram.mem_iff_lt_colLen, mem_legsChain, YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_colLen]
  omega

/-- `Λ_c = l` if `c` is at least the number of the rows of `m`. -/
theorem legsChain_of_le {c : ℤ} (h : (m.colLen 0 : ℤ) ≤ c) : legsChain l m c = l := by
  refine SetLike.ext fun x => mem_legsChain.trans ?_
  rw [Int.toNat_eq_zero.mpr (by omega), add_zero]
  refine or_iff_left fun hx => ?_
  have h1 := YoungDiagram.mem_iff_lt_colLen.mp hx
  have h2 := m.colLen_anti 0 x.2 (Nat.zero_le _)
  omega

/-- `Λ_c = m` if `-c` is at least the number of the rows of `l`. -/
theorem legsChain_of_ge {c : ℤ} (h : c ≤ -(l.colLen 0 : ℤ)) : legsChain l m c = m := by
  refine SetLike.ext fun x => mem_legsChain.trans ?_
  rw [Int.toNat_eq_zero.mpr (by omega : c ≤ 0), add_zero]
  refine or_iff_right fun hx => ?_
  have h1 := YoungDiagram.mem_iff_lt_colLen.mp hx
  have h2 := l.colLen_anti 0 x.2 (Nat.zero_le _)
  omega

namespace SkewPartition

variable (T : SkewPartition (legs ![⊥, l, m.transpose]))

/-- The slices of the legs are contained in the slices of `legs ∪ T`. -/
theorem legsChain_le (c : ℤ) : legsChain l m c ≤ T.chain c :=
  fun _ hx => mem_slice.mpr (.inl ((mem_slice.mp hx).resolve_right (notMem_empty _)))

/-- The number of the boxes `b` of `T` with `b₂ - b₃ = c` is the difference of the numbers of the cells in the slices
of `legs ∪ T` and of the legs. -/
theorem card_filter_added (c : ℤ) :
    (T.added.filter fun b => (b 1 : ℤ) - b 2 = c).card = (T.chain c).card - (legsChain l m c).card := by
  have h : T.added.filter (fun b => (b 1 : ℤ) - b 2 = c) =
      ((T.chain c).cells \ (legsChain l m c).cells).map ⟨sliceBox c, sliceBox_injective c⟩ := by
    ext b
    simp only [mem_filter, mem_added, mem_map, mem_sdiff, YoungDiagram.mem_cells, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨h1, h2⟩, rfl⟩
      exact ⟨_, ⟨mem_iff_slice.mp h1, fun h => h2 ((mem_iff_slice.mpr h).resolve_right (notMem_empty _))⟩,
        sliceBox_eq_iff.mpr ⟨rfl, rfl⟩⟩
    · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨mem_slice.mp h1, fun h => h2 (mem_slice.mpr (.inl h))⟩, (sliceBox_eq_iff.mp rfl).1⟩
  rw [h, card_map, card_sdiff_of_subset (T.legsChain_le c)]

/-- The number of the boxes outside of the legs is `|T| = ∑_c (|S_c| - |Λ_c|)`. -/
theorem size_eq_finsum : T.size = ∑ᶠ c : ℤ, ((T.chain c).card - (legsChain l m c).card) := by
  have h : (Function.support fun c : ℤ => (T.added.filter fun b => (b 1 : ℤ) - b 2 = c).card) ⊆
      T.added.image fun b => (b 1 : ℤ) - b 2 := fun c hc => by
    obtain ⟨b, hb⟩ := card_pos.mp (Nat.pos_of_ne_zero hc)
    exact mem_coe.mpr (mem_image.mpr ⟨b, mem_filter.mp hb⟩)
  rw [← finsum_congr T.card_filter_added, finsum_eq_sum_of_support_subset _ h]
  exact card_eq_sum_card_image _ _

/-- **The number of the boxes outside of the legs** is the weight of the chain minus the weight of the chain of the
legs: `|T| + w_Λ = w`. -/
theorem size_add_weight : T.size + (legsChain l m).weight = T.chain.weight := by
  have h1 : ∀ c, (legsChain l m c).card ≤ (T.chain c).card := fun c => card_le_card (T.legsChain_le c)
  have h2 := (legsChain l m).card_ends_le
  rw [size_eq_finsum, StripChain.weight, StripChain.weight, ← finsum_add_distrib
    (T.chain.finite_support.subset fun c hc h => hc (by have := h1 c; have := h2 c; beta_reduce at h ⊢; omega))
    (legsChain l m).finite_support]
  refine finsum_congr fun c => ?_
  have := h1 c
  have := h2 c
  omega

end SkewPartition

/-- **The number of the boxes outside of the legs, for plane partitions without the box `(L, M, M + n)`.** Suppose that
this box does not belong to the legs. If the bijection `avoidEquiv` maps `T` to a chain of the weight `w`, then
`|T| + w_Λ = w`. -/
theorem size_add_weight_avoidEquiv {L M n : ℕ} (hN : ![L, M, M + n] ∉ (legs ![⊥, l, m.transpose]).boxes)
    (T : AvoidStates (legs ![⊥, l, m.transpose]) ![L, M, M + n]) :
    T.1.size + (legsChain l m).weight = (avoidEquiv hN T : StripChain l m).weight := T.1.size_add_weight

/-- **The chain of the legs has the smallest weight** of all chains of horizontal strips from `l` to `m`. -/
theorem weight_legsChain_le (S : StripChain l m) : (legsChain l m).weight ≤ S.weight := by
  obtain ⟨T, rfl⟩ := SkewPartition.bijective_chain.2 S
  exact (Nat.le_add_left _ _).trans T.size_add_weight.le

/-- The chain of the legs is the only chain with the smallest weight. -/
theorem weight_eq_weight_legsChain_iff {S : StripChain l m} :
    S.weight = (legsChain l m).weight ↔ S = legsChain l m := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  obtain ⟨T, rfl⟩ := SkewPartition.bijective_chain.2 S
  have h1 := T.size_add_weight
  rw [h, Nat.add_eq_right] at h1
  exact congrArg SkewPartition.chain (SkewPartition.ext (card_eq_zero.mp h1))

/-- **The weight of the chain of the legs**: `2 w_Λ = ∑_p d_p (d_p - 1)`, where `d_p` is the length of the column `p` of
`l` minus the length of the column `p` of `m`. The sum is over the columns `p < P`, where `P` is at least the length of
the first row of `l` and of `m`. -/
theorem two_mul_weight_legsChain {P : ℕ} (hl : l.rowLen 0 ≤ P) (hm : m.rowLen 0 ≤ P) :
    2 * ((legsChain l m).weight : ℤ) =
      ∑ p ∈ range P, ((l.colLen p : ℤ) - m.colLen p) * ((l.colLen p : ℤ) - m.colLen p - 1) := by
  have hc : ∀ c : ℤ, (legsChain l m c).card = ∑ p ∈ range P, max (l.colLen p - (-c).toNat) (m.colLen p - c.toNat) :=
    fun c => (youngDiagram_card_eq_sum_colLen (not_lt.mp fun h =>
      (mem_legsChain.mp (YoungDiagram.mem_iff_lt_rowLen.mpr h)).elim
        (fun h => (YoungDiagram.mem_iff_lt_rowLen.mp (l.up_left_mem (Nat.zero_le _) le_rfl h)).not_ge hl)
        fun h => (YoungDiagram.mem_iff_lt_rowLen.mp (m.up_left_mem (Nat.zero_le _) le_rfl h)).not_ge hm)).trans
          (sum_congr rfl fun p _ => colLen_legsChain c p)
  -- the numbers of the cells in the slices, column by column
  have h1 : ∀ i : ℕ, (legsChain l m i).card - l.card = ∑ p ∈ range P, (m.colLen p - l.colLen p - i) := fun i => by
    rw [hc, youngDiagram_card_eq_sum_colLen hl, ← sum_tsub_distrib _ fun p _ => by omega]
    exact sum_congr rfl fun p _ => by omega
  have h2 : ∀ i : ℕ, (legsChain l m (-(i + 1 : ℕ))).card - m.card =
      ∑ p ∈ range P, (l.colLen p - m.colLen p - 1 - i) := fun i => by
    rw [hc, youngDiagram_card_eq_sum_colLen hm, ← sum_tsub_distrib _ fun p _ => by omega]
    exact sum_congr rfl fun p _ => by omega
  rw [StripChain.weight_eq_sum _ (fun _ => legsChain_of_le) (fun _ => legsChain_of_ge), sum_congr rfl fun i _ => h1 i,
    sum_congr rfl fun i _ => h2 i, sum_comm, sum_comm (s := range (l.colLen 0)), ← sum_add_distrib, Nat.cast_sum,
    mul_sum]
  refine sum_congr rfl fun p _ => ?_
  -- the contribution of one column
  have h3 := two_mul_sum_range_sub (a := m.colLen p - l.colLen p) (D := m.colLen 0)
    (by have := m.colLen_anti 0 p (Nat.zero_le _); omega)
  have h4 := two_mul_sum_range_sub (a := l.colLen p - m.colLen p - 1) (D := l.colLen 0)
    (by have := l.colLen_anti 0 p (Nat.zero_le _); omega)
  rw [← Nat.cast_ofNat, ← Nat.cast_mul, mul_add, h3, h4]
  obtain h | h := le_or_gt (l.colLen p) (m.colLen p)
  · obtain ⟨k, hk⟩ := exists_add_of_le h
    simp [hk]
    ring
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt h
    rw [hk, show m.colLen p + k + 1 - m.colLen p - 1 = k by omega,
      show m.colLen p - (m.colLen p + k + 1) = 0 by omega]
    push_cast
    ring

end W1Infinity
