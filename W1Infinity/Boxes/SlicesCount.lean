module

public import Mathlib.SetTheory.Cardinal.Finite
public import W1Infinity.Boxes.SlicesWeight

import Mathlib.Order.Fin.Clamp
import Mathlib.Algebra.BigOperators.Fin
import W1Infinity.Boxes.SkewStates

/-!
# Counting plane partitions by finite chains of horizontal strips

Let `l` and `m` be Young diagrams, and let `L`, `M`, `n`, `d` be natural numbers. This file expresses the number of the
plane partitions with the asymptotic Young diagrams `∅`, `l`, `mᵗ` that do not contain the box `(L, M, M + n)` and have
`d` boxes outside of the legs as the number of certain finite sequences of Young diagrams.

* `FiniteChain l m D E`: the finite chains

      l = r_D ⊆ ⋯ ⊆ r_1 ⊆ r_0 = s_0 ⊇ s_1 ⊇ ⋯ ⊇ s_E = m

  of Young diagrams such that all differences `r_i/r_{i+1}` and `s_i/s_{i+1}` are horizontal strips
  (`IsHorizontalStrip`).
* `FiniteChain.weight`: the weight `∑_{i < D} (i + 1) |r_i/r_{i+1}| + ∑_{i < E} i |s_i/s_{i+1}|` of a finite chain. It
  is at least the weight `w_Λ` of the chain of the legs (`FiniteChain.weight_legsChain_le`), which is given by
  `two_mul_weight_legsChain`.
* `card_avoidStates_eq_card_finiteChain`: **these plane partitions are counted by the finite chains of the weight
  `d + w_Λ` such that the cell in the row `M` and the column `L` does not belong to `s_n`.** Here the box
  `(L, M, M + n)` does not belong to the legs, and the numbers of steps satisfy `D ≥ d + w_Λ`, `E > d + w_Λ` and
  `E ≥ n`.
* `card_avoidStates_eq_card_stripChain`: the same statement for the infinite chains of `W1Infinity.Boxes.Slices`.
* `card_finiteChain_le`: for all `D` and all `E ≥ n` the number of the finite chains of the weight `d + w_Λ` such that
  the cell `(M, L)` does not belong to `s_n` is at most the number of these plane partitions.
* `isEmpty_finiteChain`: if the box `(L, M, M + n)` belongs to the legs, then there are no finite chains such that the
  cell `(M, L)` does not belong to `s_n`.
* `finite_stripChain`, `finite_finiteChain`: there are finitely many chains, and finitely many finite chains, of a given
  weight. The number of the plane partitions with `d` boxes outside of the legs is finite by
  `SkewPartition.finite_size`.

The condition `E > d + w_Λ` cannot be replaced by `E ≥ d + w_Λ`. For example, let `l` be the Young diagram with one
cell, and let `m = ∅` and `d = 0`. Then `w_Λ = 0`, and there is one plane partition with `d` boxes outside of the legs.
But for `D = E = 0` there is no finite chain, because `r_0 = l` is different from `s_0 = m`.

*Proof.* A finite chain is extended to the chain `S_c`, `c ∈ ℤ`, with `S_c = r_c` for `0 ≤ c ≤ D`, `S_c = l` for
`c ≥ D`, `S_{-c} = s_c` for `0 ≤ c ≤ E` and `S_{-c} = m` for `c ≥ E` (`FiniteChain.toStripChain`). This chain has the
same weight, and it is the chain of the slices of a plane partition (`chainEquiv`). So the finite chains are mapped
injectively to the plane partitions. The image consists of the plane partitions with `S_c = l` for `c ≥ D` and
`S_c = m` for `c ≤ -E`. These conditions hold if the weight is at most `D` and smaller than `E`
(`StripChain.apply_of_weight_le`, `StripChain.apply_of_weight_lt`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open Finset

variable {l m : YoungDiagram} {D E : ℕ}

/-! ### Finite chains -/

/-- **A finite chain of horizontal strips** from `l` to `m` with `D` steps on the right and `E` steps on the left:
Young diagrams

    l = r_D ⊆ ⋯ ⊆ r_1 ⊆ r_0 = s_0 ⊇ s_1 ⊇ ⋯ ⊇ s_E = m

such that all differences `r_i/r_{i+1}` and `s_i/s_{i+1}` are horizontal strips. -/
@[ext] structure FiniteChain (l m : YoungDiagram) (D E : ℕ) where
  /-- The Young diagrams `r_0, …, r_D`. -/
  right : Fin (D + 1) → YoungDiagram
  /-- The Young diagrams `s_0, …, s_E`. -/
  left : Fin (E + 1) → YoungDiagram
  /-- `r_0 = s_0`. -/
  zero : right 0 = left 0
  /-- `r_D = l`. -/
  right_last : right (Fin.last D) = l
  /-- `s_E = m`. -/
  left_last : left (Fin.last E) = m
  /-- The difference `r_i/r_{i+1}` is a horizontal strip. -/
  strip_right : ∀ i : Fin D, IsHorizontalStrip (right i.succ) (right i.castSucc)
  /-- The difference `s_i/s_{i+1}` is a horizontal strip. -/
  strip_left : ∀ i : Fin E, IsHorizontalStrip (left i.succ) (left i.castSucc)

/-- Let `t_0 ⊇ t_1 ⊇ ⋯ ⊇ t_D` be Young diagrams whose differences are horizontal strips, and put `t_i = t_D` for
`i > D`. Then the difference `t_i/t_{i+1}` is a horizontal strip for all `i`. -/
private theorem isHorizontalStrip_clamp {t : Fin (D + 1) → YoungDiagram}
    (h : ∀ i : Fin D, IsHorizontalStrip (t i.succ) (t i.castSucc)) (i : ℕ) :
    IsHorizontalStrip (t (Fin.clamp (i + 1) D)) (t (Fin.clamp i D)) := by
  obtain h1 | h1 := lt_or_ge i D
  · convert h ⟨i, h1⟩ using 2 <;> refine Fin.ext ?_ <;> simp <;> omega
  · rw [Fin.clamp_eq_last _ _ h1, Fin.clamp_eq_last _ _ (by omega)]
    exact .refl _

namespace FiniteChain

variable (F : FiniteChain l m D E)

/-- **The weight of a finite chain**: `∑_{i < D} (i + 1) |r_i/r_{i+1}| + ∑_{i < E} i |s_i/s_{i+1}|`. -/
def weight : ℕ := ∑ i : Fin D, (i + 1) * ((F.right i.castSucc).card - (F.right i.succ).card) +
  ∑ i : Fin E, i * ((F.left i.castSucc).card - (F.left i.succ).card)

/-- The diagrams `S_c = r_c` for `0 ≤ c ≤ D` and `S_{-c} = s_c` for `0 ≤ c ≤ E`, extended by `S_c = l` for `c ≥ D` and
`S_c = m` for `c ≤ -E`. -/
def extend (c : ℤ) : YoungDiagram :=
  if 0 ≤ c then F.right (Fin.clamp c.toNat D) else F.left (Fin.clamp (-c).toNat E)

/-- The diagrams `S_c` for `c ≥ 0`. -/
private theorem extend_of_nonneg {c : ℤ} (hc : 0 ≤ c) : F.extend c = F.right (Fin.clamp c.toNat D) := ite_eq_left hc

/-- The diagrams `S_c` for `c ≤ 0`. -/
private theorem extend_of_nonpos {c : ℤ} (hc : c ≤ 0) : F.extend c = F.left (Fin.clamp (-c).toNat E) := by
  obtain rfl | hc := hc.eq_or_lt
  · refine (F.extend_of_nonneg le_rfl).trans ?_
    convert F.zero using 2 <;> exact Fin.ext (by simp)
  · exact ite_eq_right hc.not_ge

/-- **A finite chain as an infinite chain**: it is extended by `S_c = l` for `c ≥ D` and `S_c = m` for `c ≤ -E`. -/
def toStripChain : StripChain l m where
  diagram := F.extend
  strip_right c hc := by
    rw [F.extend_of_nonneg hc, F.extend_of_nonneg (by omega), Int.toNat_add hc zero_le_one]
    exact isHorizontalStrip_clamp F.strip_right _
  strip_left c hc := by
    rw [F.extend_of_nonpos hc, F.extend_of_nonpos (by omega), show (-(c - 1)).toNat = (-c).toNat + 1 by omega]
    exact isHorizontalStrip_clamp F.strip_left _
  exists_right := ⟨D, fun c hc => by
    rw [F.extend_of_nonneg (by omega), Fin.clamp_eq_last _ _ (by omega), F.right_last]⟩
  exists_left := ⟨E, fun c hc => by
    rw [F.extend_of_nonpos (by omega), Fin.clamp_eq_last _ _ (by omega), F.left_last]⟩

/-- `S_c = l` for `c ≥ D`. -/
private theorem toStripChain_of_le {c : ℤ} (hc : (D : ℤ) ≤ c) : F.toStripChain c = l := by
  change F.extend c = l
  rw [F.extend_of_nonneg (by omega), Fin.clamp_eq_last _ _ (by omega), F.right_last]

/-- `S_c = m` for `c ≤ -E`. -/
private theorem toStripChain_of_ge {c : ℤ} (hc : c ≤ -(E : ℤ)) : F.toStripChain c = m := by
  change F.extend c = m
  rw [F.extend_of_nonpos (by omega), Fin.clamp_eq_last _ _ (by omega), F.left_last]

/-- `S_i = r_i` for `0 ≤ i ≤ D`. -/
theorem toStripChain_natCast {i : ℕ} (hi : i < D + 1) : F.toStripChain i = F.right ⟨i, hi⟩ :=
  (F.extend_of_nonneg (Int.natCast_nonneg i)).trans (congrArg _ (Fin.ext (by simp; omega)))

/-- `S_{-i} = s_i` for `0 ≤ i ≤ E`. -/
theorem toStripChain_neg_natCast {i : ℕ} (hi : i < E + 1) : F.toStripChain (-(i : ℤ)) = F.left ⟨i, hi⟩ :=
  (F.extend_of_nonpos (by omega)).trans (congrArg _ (Fin.ext (by simp; omega)))

/-- A finite chain is determined by the infinite chain. -/
theorem toStripChain_injective : Function.Injective (toStripChain (l := l) (m := m) (D := D) (E := E)) :=
  fun F F' h => FiniteChain.ext
    (funext fun i => by rw [← F.toStripChain_natCast i.2, h, F'.toStripChain_natCast i.2])
    (funext fun i => by rw [← F.toStripChain_neg_natCast i.2, h, F'.toStripChain_neg_natCast i.2])

/-- The weight of a finite chain is the weight of the infinite chain. -/
theorem weight_toStripChain : F.toStripChain.weight = F.weight := by
  rw [F.toStripChain.weight_eq_sum_steps (fun _ => F.toStripChain_of_le) (fun _ => F.toStripChain_of_ge), sum_range,
    sum_range, weight]
  refine congrArg₂ _ (sum_congr rfl fun i _ => ?_) (sum_congr rfl fun i _ => ?_)
  · rw [F.toStripChain_natCast (Nat.lt_succ_of_lt i.2), F.toStripChain_natCast (Nat.succ_lt_succ i.2)]
    rfl
  · rw [F.toStripChain_neg_natCast (Nat.lt_succ_of_lt i.2), F.toStripChain_neg_natCast (Nat.succ_lt_succ i.2)]
    rfl

/-- Every chain with `S_c = l` for `c ≥ D` and `S_c = m` for `c ≤ -E` comes from a finite chain. -/
private theorem exists_toStripChain_eq {S : StripChain l m} (hD : ∀ c, (D : ℤ) ≤ c → S c = l)
    (hE : ∀ c, c ≤ -(E : ℤ) → S c = m) : ∃ F : FiniteChain l m D E, F.toStripChain = S := by
  let F : FiniteChain l m D E :=
    { right := fun i => S (i : ℕ)
      left := fun i => S (-(i : ℕ))
      zero := by simp
      right_last := hD _ (by simp)
      left_last := hE _ (by simp)
      strip_right := fun i => by simpa using S.strip_right (i : ℕ) (by omega)
      strip_left := fun i => by simpa [neg_add, sub_eq_add_neg, add_comm] using S.strip_left (-(i : ℕ)) (by omega) }
  refine ⟨F, StripChain.ext (funext fun c => ?_)⟩
  obtain hc | hc := le_total 0 c
  · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hc
    obtain hi | hi := lt_or_ge i (D + 1)
    · exact F.toStripChain_natCast hi
    · exact (F.toStripChain_of_le (by omega)).trans (hD _ (by omega)).symm
  · obtain ⟨i, rfl⟩ := Int.exists_eq_neg_ofNat hc
    obtain hi | hi := lt_or_ge i (E + 1)
    · exact F.toStripChain_neg_natCast hi
    · exact (F.toStripChain_of_ge (by omega)).trans (hE _ (by omega)).symm

/-! ### The plane partition of a finite chain -/

/-- **The plane partition `legs ∪ T` of a finite chain**: its slices are the diagrams `S_c = r_c` for `0 ≤ c ≤ D`,
`S_{-c} = s_c` for `0 ≤ c ≤ E`, `S_c = l` for `c ≥ D` and `S_c = m` for `c ≤ -E`. -/
def toSkewPartition : SkewPartition (legs ![⊥, l, m.transpose]) := chainEquiv.symm F.toStripChain

/-- The chain of the slices of the plane partition of a finite chain `F` is the infinite chain of `F`. -/
theorem chain_toSkewPartition : F.toSkewPartition.chain = F.toStripChain := chainEquiv.apply_symm_apply _

/-- Different finite chains have different plane partitions. -/
theorem toSkewPartition_injective : Function.Injective (toSkewPartition (l := l) (m := m) (D := D) (E := E)) :=
  chainEquiv.symm.injective.comp toStripChain_injective

/-- The number of the boxes outside of the legs in the plane partition of a finite chain is the weight of the chain
minus the weight `w_Λ` of the chain of the legs. -/
theorem size_toSkewPartition_add : F.toSkewPartition.size + (legsChain l m).weight = F.weight := by
  rw [SkewPartition.size_add_weight, chain_toSkewPartition, weight_toStripChain]

/-- The weight of a finite chain is at least the weight `w_Λ` of the chain of the legs. -/
theorem weight_legsChain_le : (legsChain l m).weight ≤ F.weight :=
  (Nat.le_add_left _ _).trans F.size_toSkewPartition_add.le

/-- The plane partition of a finite chain contains the box `(L, M, M + n)` if and only if the cell in the row `M` and
the column `L` belongs to `s_n`. -/
theorem mem_toSkewPartition_iff {L M n : ℕ} (hE : n ≤ E) :
    ![L, M, M + n] ∈ F.toSkewPartition.toBoxSet.boxes ↔ (M, L) ∈ F.left ⟨n, Nat.lt_succ_of_le hE⟩ := by
  rw [SkewPartition.mem_toBoxSet_iff_chain, chain_toSkewPartition, F.toStripChain_neg_natCast (Nat.lt_succ_of_le hE)]

/-- If the box `(L, M, M + n)` belongs to the legs, then the cell `(M, L)` belongs to `s_n` for all finite chains. -/
theorem mem_left_of_mem_legs {L M n : ℕ} (hN : ![L, M, M + n] ∈ (legs ![⊥, l, m.transpose]).boxes) (hE : n ≤ E) :
    (M, L) ∈ F.left ⟨n, Nat.lt_succ_of_le hE⟩ := (F.mem_toSkewPartition_iff hE).mp (.inl hN)

/-- If the numbers of steps satisfy `D ≥ d + w_Λ` and `E > d + w_Λ`, then every plane partition with `d` boxes outside
of the legs is the plane partition of a finite chain. -/
theorem exists_toSkewPartition_eq (T : SkewPartition (legs ![⊥, l, m.transpose]))
    (hD : T.size + (legsChain l m).weight ≤ D) (hE : T.size + (legsChain l m).weight < E) :
    ∃ F : FiniteChain l m D E, F.toSkewPartition = T := by
  -- the chain of `T` is constant for `c ≥ D` and for `c ≤ -E`, because its weight is `|T| + w_Λ`
  rw [T.size_add_weight] at hD hE
  obtain ⟨F, hF⟩ := exists_toStripChain_eq (D := D) (E := E) (fun _ => T.chain.apply_of_weight_le hD)
    fun _ => T.chain.apply_of_weight_lt hE
  exact ⟨F, chainEquiv.injective ((chainEquiv.apply_symm_apply _).trans hF)⟩

end FiniteChain

/-! ### Counting -/

variable {L M n d : ℕ}

/-- There are finitely many chains of horizontal strips from `l` to `m` of a given weight. -/
instance finite_stripChain (w : ℕ) : Finite {S : StripChain l m // S.weight = w} := by
  -- a chain of the weight `w` comes from a plane partition with `w - w_Λ` boxes outside of the legs
  refine Finite.of_injective
    (β := {T : SkewPartition (legs ![⊥, l, m.transpose]) // T.size = w - (legsChain l m).weight})
    (fun S => ⟨chainEquiv.symm S.1, Nat.eq_sub_of_add_eq ?_⟩) fun _ _ h =>
      Subtype.ext (chainEquiv.symm.injective (congrArg Subtype.val h))
  rw [SkewPartition.size_add_weight, ← chainEquiv_apply, Equiv.apply_symm_apply, S.2]

/-- **Plane partitions are counted by chains of horizontal strips.** Suppose that the box `(L, M, M + n)` does not
belong to the legs. The number of the plane partitions with the asymptotic Young diagrams `∅`, `l`, `mᵗ` that do not
contain the box `(L, M, M + n)` and have `d` boxes outside of the legs is the number of the chains `S_c`, `c ∈ ℤ`, of
horizontal strips from `l` to `m` of the weight `d + w_Λ` such that the cell `(M, L)` does not belong to `S_{-n}`. -/
theorem card_avoidStates_eq_card_stripChain (hN : ![L, M, M + n] ∉ (legs ![⊥, l, m.transpose]).boxes) :
    Nat.card {T : AvoidStates (legs ![⊥, l, m.transpose]) ![L, M, M + n] // T.1.size = d} =
      Nat.card {S : StripChain l m // S.weight = d + (legsChain l m).weight ∧ (M, L) ∉ S (-(n : ℤ))} := by
  refine Nat.card_congr (((avoidEquiv hN).subtypeEquiv fun T => ?_).trans
    ((Equiv.subtypeSubtypeEquivSubtypeInter _ fun S : StripChain l m => S.weight = d + (legsChain l m).weight).trans
      (Equiv.subtypeEquivRight fun _ => and_comm)))
  rw [← size_add_weight_avoidEquiv, Nat.add_right_cancel_iff]

/-- There are finitely many finite chains of a given weight. -/
instance finite_finiteChain (w : ℕ) : Finite {F : FiniteChain l m D E // F.weight = w} :=
  Finite.of_injective (β := {S : StripChain l m // S.weight = w})
    (fun F => ⟨F.1.toStripChain, F.1.weight_toStripChain.trans F.2⟩) fun _ _ h =>
      Subtype.ext (FiniteChain.toStripChain_injective (congrArg Subtype.val h))

/-- There are finitely many finite chains of a given weight with an additional property. -/
instance finite_finiteChain_and (w : ℕ) (P : FiniteChain l m D E → Prop) :
    Finite {F : FiniteChain l m D E // F.weight = w ∧ P F} :=
  Finite.of_injective (β := {F : FiniteChain l m D E // F.weight = w}) (fun F => ⟨F.1, F.2.1⟩) fun _ _ h =>
    Subtype.ext (congrArg (fun F : {F : FiniteChain l m D E // F.weight = w} => F.1) h)

/-- The plane partition of a finite chain of the weight `d + w_Λ` such that the cell `(M, L)` does not belong to `s_n`:
it has `d` boxes outside of the legs, and it does not contain the box `(L, M, M + n)`. -/
def FiniteChain.toAvoidStates (hE : n ≤ E) (F : {F : FiniteChain l m D E //
    F.weight = d + (legsChain l m).weight ∧ (M, L) ∉ F.left ⟨n, Nat.lt_succ_of_le hE⟩}) :
    {T : AvoidStates (legs ![⊥, l, m.transpose]) ![L, M, M + n] // T.1.size = d} :=
  ⟨⟨F.1.toSkewPartition, fun _ hb e => F.2.2 ((F.1.mem_toSkewPartition_iff hE).mp (.inr (e ▸ hb)))⟩,
    Nat.add_right_cancel (F.1.size_toSkewPartition_add.trans F.2.1)⟩

/-- Different finite chains have different plane partitions. -/
theorem FiniteChain.toAvoidStates_injective (hE : n ≤ E) : Function.Injective
    (toAvoidStates (l := l) (m := m) (D := D) (L := L) (M := M) (d := d) hE) := fun _ _ h =>
  Subtype.ext (toSkewPartition_injective (congrArg (fun T => T.1.1) h))

/-- **Upper bound for the number of finite chains.** For all numbers `D` and `E ≥ n` of steps, the number of the finite
chains of the weight `d + w_Λ` such that the cell `(M, L)` does not belong to `s_n` is at most the number of the plane
partitions with the asymptotic Young diagrams `∅`, `l`, `mᵗ` that do not contain the box `(L, M, M + n)` and have `d`
boxes outside of the legs. -/
theorem card_finiteChain_le (hE : n ≤ E) :
    Nat.card {F : FiniteChain l m D E //
        F.weight = d + (legsChain l m).weight ∧ (M, L) ∉ F.left ⟨n, Nat.lt_succ_of_le hE⟩} ≤
      Nat.card {T : AvoidStates (legs ![⊥, l, m.transpose]) ![L, M, M + n] // T.1.size = d} :=
  Nat.card_le_card_of_injective _ (FiniteChain.toAvoidStates_injective hE)

/-- **Plane partitions are counted by finite chains of horizontal strips.** Suppose that the box `(L, M, M + n)` does
not belong to the legs. Let `D ≥ d + w_Λ`, `E > d + w_Λ` and `E ≥ n`. The number of the plane partitions with the
asymptotic Young diagrams `∅`, `l`, `mᵗ` that do not contain the box `(L, M, M + n)` and have `d` boxes outside of the
legs is the number of the finite chains

    l = r_D ⊆ ⋯ ⊆ r_1 ⊆ r_0 = s_0 ⊇ s_1 ⊇ ⋯ ⊇ s_E = m

of horizontal strips with `∑_{i < D} (i + 1) |r_i/r_{i+1}| + ∑_{i < E} i |s_i/s_{i+1}| = d + w_Λ` such that the cell in
the row `M` and the column `L` does not belong to `s_n`. For `D = E` the conditions are `D > d + w_Λ` and `D ≥ n`. -/
theorem card_avoidStates_eq_card_finiteChain (hN : ![L, M, M + n] ∉ (legs ![⊥, l, m.transpose]).boxes) (hE : n ≤ E)
    (hD : d + (legsChain l m).weight ≤ D) (hE' : d + (legsChain l m).weight < E) :
    Nat.card {T : AvoidStates (legs ![⊥, l, m.transpose]) ![L, M, M + n] // T.1.size = d} =
      Nat.card {F : FiniteChain l m D E //
        F.weight = d + (legsChain l m).weight ∧ (M, L) ∉ F.left ⟨n, Nat.lt_succ_of_le hE⟩} := by
  refine (Nat.card_eq_of_bijective _ ⟨FiniteChain.toAvoidStates_injective hE, ?_⟩).symm
  rintro ⟨⟨T, hT⟩, rfl⟩
  obtain ⟨F, rfl⟩ := FiniteChain.exists_toSkewPartition_eq T hD hE'
  exact ⟨⟨F, F.size_toSkewPartition_add.symm, (F.mem_toSkewPartition_iff hE).not.mp
    ((avoid_iff hN _).mp hT)⟩, rfl⟩

/-- **If the box `(L, M, M + n)` belongs to the legs, then there are no finite chains** such that the cell `(M, L)` does
not belong to `s_n`. -/
theorem isEmpty_finiteChain (hN : ![L, M, M + n] ∈ (legs ![⊥, l, m.transpose]).boxes) (hE : n ≤ E) :
    IsEmpty {F : FiniteChain l m D E // (M, L) ∉ F.left ⟨n, Nat.lt_succ_of_le hE⟩} :=
  ⟨fun F => F.2 (F.1.mem_left_of_mem_legs hN hE)⟩

end W1Infinity
