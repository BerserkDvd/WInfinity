module

public import W1Infinity.Boxes.BoxExtension
public import W1Infinity.Boxes.FlowSlices
public import W1Infinity.Boxes.Legs
public import W1Infinity.Boxes.YoungDiagrams

import Mathlib.Tactic.FinCases

/-!
# Diagonal slices of plane partitions, and chains of horizontal strips

Let `l` and `m` be Young diagrams. A cell of a Young diagram is a pair `(row, column)`, and rows and columns are counted
from zero. This file describes the plane partitions with the asymptotic Young diagrams `∅`, `l`, `mᵗ` in the directions
1, 2, 3. They are the sets `legs ∪ T`, where `T` is a finite extension of the legs. In Lean they are the elements `T` of
`SkewPartition (legs ![⊥, l, m.transpose])`. A box `b` belongs to the legs if `(b₃, b₁)` is a cell of `l` or `(b₂, b₁)`
is a cell of `m` (`mem_legs_bot_iff`).

For an integer `c` the slice `S_c` consists of the boxes `b` of `legs ∪ T` with `b₂ - b₃ = c`. The box `b` is drawn as
the cell in the row `min(b₂, b₃)` and the column `b₁` (`sliceBox_eq_iff`). So `S_c` consists of the cells `(j, p)` such
that the box `(p, j + c, j)`, if `c ≥ 0`, or the box `(p, j, j + |c|)`, if `c ≤ 0`, belongs to `legs ∪ T`
(`SkewPartition.slice`).

* `StripChain l m`: the chains `S_c`, `c ∈ ℤ`, of Young diagrams with `S_c = l` for large `c` and `S_c = m` for large
  `-c`, such that `S_c/S_{c+1}` for `c ≥ 0` and `S_c/S_{c-1}` for `c ≤ 0` are horizontal strips (`IsHorizontalStrip`).
* `chainEquiv`: **the slices define a bijection from the plane partitions with the asymptotic Young diagrams `∅`, `l`,
  `mᵗ` to the chains of horizontal strips from `l` to `m`.** The inverse map is described by `mem_chainEquiv_symm`.
* `avoidEquiv`: suppose that the box `(L, M, M + n)` does not belong to the legs. Under this bijection the plane
  partitions without this box correspond to the chains such that the cell `(M, L)` does not belong to `S_{-n}`.

*Proof.* Every box lies in exactly one slice, so the slices determine `T`. Let `c ≥ 0`, and let `b` be the box of the
cell `(j, p)` in the slice `c`. The box `b - e₁` is the cell `(j, p - 1)` of the same slice. The box `b + e₂` is the
cell `(j, p)` of the slice `c + 1`, so `S_{c+1} ⊆ S_c`. The box `b + e₂ + e₃` is the cell `(j + 1, p)` of the slice `c`.
So if `(j + 1, p)` belongs to `S_c`, then `(j, p)` belongs to `S_{c+1}`, and this means that `S_c/S_{c+1}` is a
horizontal strip. For `c ≤ 0` the directions 2 and 3 change their roles. Conversely, the chains of horizontal strips
from `l` to `m` are the chains of slices for the legs `∅`, `l`, `mᵗ` in the sense of `W1Infinity.Boxes.FlowSlices`
(`StripChain.toSliceChain`), where the slices are numbered by `b₃ - b₂` in place of `b₂ - b₃`. By the theorems of that
file, which are valid for an arbitrary Young diagram in the direction 1, such a chain defines a set of boxes with the
asymptotic Young diagrams `∅`, `l`, `mᵗ` (`StripChain.boxSet`, `StripChain.hasAsymptotics_boxSet`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity

variable {l m : YoungDiagram}

/-! ### Chains -/

/-- **A chain of horizontal strips from `l` to `m`** consists of Young diagrams `S_c`, `c ∈ ℤ`, with

    l = ⋯ = S_D ⊆ ⋯ ⊆ S_1 ⊆ S_0 ⊇ S_{-1} ⊇ ⋯ ⊇ S_{-E} = ⋯ = m

for some `D` and `E`, such that the difference of any two neighbours is a horizontal strip. -/
@[ext] structure StripChain (l m : YoungDiagram) where
  /-- The Young diagram `S_c`. -/
  diagram : ℤ → YoungDiagram
  /-- The difference `S_c/S_{c+1}` is a horizontal strip for `c ≥ 0`. -/
  strip_right : ∀ c, 0 ≤ c → IsHorizontalStrip (diagram (c + 1)) (diagram c)
  /-- The difference `S_c/S_{c-1}` is a horizontal strip for `c ≤ 0`. -/
  strip_left : ∀ c, c ≤ 0 → IsHorizontalStrip (diagram (c - 1)) (diagram c)
  /-- `S_c = l` for all large `c`. -/
  exists_right : ∃ D : ℕ, ∀ c, (D : ℤ) ≤ c → diagram c = l
  /-- `S_c = m` for all large `-c`. -/
  exists_left : ∃ E : ℕ, ∀ c, c ≤ -(E : ℤ) → diagram c = m

namespace StripChain

/-- The Young diagram `S_c` of the chain `S` is denoted by `S c`. -/
instance : CoeFun (StripChain l m) fun _ => ℤ → YoungDiagram := ⟨diagram⟩

variable (S : StripChain l m)

/-- The diagrams `S_0 ⊇ S_1 ⊇ S_2 ⊇ ⋯` become smaller. -/
theorem le_of_nonneg {c c' : ℤ} (hc : 0 ≤ c) (h : c ≤ c') : S c' ≤ S c := by
  induction c', h using Int.leInduction with
  | base => rfl
  | succ k hk ih => exact (S.strip_right k (hc.trans hk)).1.trans ih

/-- The diagrams `S_0 ⊇ S_{-1} ⊇ S_{-2} ⊇ ⋯` become smaller. -/
theorem le_of_nonpos {c c' : ℤ} (hc : c ≤ 0) (h : c' ≤ c) : S c' ≤ S c := by
  induction c', h using Int.leInductionDown with
  | base => rfl
  | pred k hk ih => exact (S.strip_left k (hk.trans hc)).1.trans ih

/-- All diagrams of the chain are contained in `S_0`. -/
theorem le_zero (c : ℤ) : S c ≤ S 0 :=
  (le_total 0 c).elim (S.le_of_nonneg le_rfl) (S.le_of_nonpos le_rfl)

/-- The diagram `l` is contained in `S_c` for all `c ≥ 0`. -/
theorem right_le {c : ℤ} (hc : 0 ≤ c) : l ≤ S c := by
  obtain ⟨D, hD⟩ := S.exists_right
  exact (hD _ (le_max_right c D)).symm.le.trans (S.le_of_nonneg hc (le_max_left _ _))

/-- The diagram `m` is contained in `S_c` for all `c ≤ 0`. -/
theorem left_le {c : ℤ} (hc : c ≤ 0) : m ≤ S c := by
  obtain ⟨E, hE⟩ := S.exists_left
  exact (hE _ (min_le_right c (-E))).symm.le.trans (S.le_of_nonpos hc (min_le_left _ _))

/-! ### The set of boxes of a chain -/

/-- **A chain of horizontal strips as a chain of slices.** A chain of horizontal strips from `l` to `m` is a chain of
slices (`SliceChain ν l m`) for the empty Young diagram `ν`. There the slices are numbered by `b₃ - b₂` in place of
`b₂ - b₃`. -/
def toSliceChain : SliceChain ⊥ l m where
  diagram c := S (-c)
  strip_down c hc := by
    rw [exitRow_bot, exitRow_bot] at hc
    have h := S.strip_left (-c) (by omega)
    rwa [show -c - 1 = -(c + 1) by omega] at h
  strip_up c hc := by
    rw [exitRow_bot, exitRow_bot] at hc
    have h := S.strip_right (-(c + 1)) (by omega)
    rwa [show -(c + 1) + 1 = -c by omega] at h
  exists_left := S.exists_right.imp fun _ h _ hc => h _ (by omega)
  exists_right := S.exists_left.imp fun _ h _ hc => h _ (by omega)

/-- **The set of boxes of a chain**: the box `b` belongs to it if the cell in the row `min(b₂, b₃)` and the column `b₁`
belongs to the Young diagram `S_c` with `c = b₂ - b₃`. -/
def boxSet : BoxSet := S.toSliceChain.boxSet

/-- The boxes of the set of boxes of a chain. -/
theorem mem_boxSet {b : Box} : b ∈ S.boxSet.boxes ↔ (min (b 1) (b 2), b 0) ∈ S (b 1 - b 2) := by
  refine S.toSliceChain.mem_boxSet.trans ((or_iff_right (YoungDiagram.notMem_bot _)).trans ?_)
  change (_, _) ∈ S (-(b 2 - b 1)) ↔ _
  rw [exitRow_bot, neg_sub, show b 1 - ((b 1 : ℤ) - b 2).toNat = min (b 1) (b 2) by omega]

/-- The set of boxes of a chain from `l` to `m` has the asymptotic Young diagrams `∅`, `l`, `mᵗ`. -/
theorem hasAsymptotics_boxSet : S.boxSet.HasAsymptotics ![⊥, l, m.transpose] := S.toSliceChain.hasAsymptotics_boxSet

end StripChain

/-! ### Slices -/

/-- The boxes of the legs with the asymptotic Young diagrams `∅`, `l`, `mᵗ`. -/
theorem mem_legs_bot_iff {b : Box} : b ∈ (legs ![⊥, l, m.transpose]).boxes ↔ (b 2, b 0) ∈ l ∨ (b 1, b 0) ∈ m := by
  simp [mem_legs_iff]

/-- The box in the slice `b₂ - b₃ = c` that is drawn as the cell `x = (j, p)` in the row `j` and the column `p`: the box
`(p, j + c, j)`, if `c ≥ 0`, and the box `(p, j, j + |c|)`, if `c ≤ 0`. In Lean both cases are written as
`(p, j + c.toNat, j + (-c).toNat)`, where `c.toNat = max(c, 0)`. -/
def sliceBox (c : ℤ) (x : ℕ × ℕ) : Box := ![x.2, x.1 + c.toNat, x.1 + (-c).toNat]

/-- The box `b` lies in the slice `c = b₂ - b₃`, and there it is the cell in the row `min(b₂, b₃)` and the column
`b₁`. -/
theorem sliceBox_eq_iff {c : ℤ} {x : ℕ × ℕ} {b : Box} :
    sliceBox c x = b ↔ (b 1 : ℤ) - b 2 = c ∧ (min (b 1) (b 2), b 0) = x := by
  constructor
  · rintro rfl
    change ((x.1 + c.toNat : ℕ) : ℤ) - (x.1 + (-c).toNat : ℕ) = c ∧ (min (x.1 + c.toNat) (x.1 + (-c).toNat), x.2) = x
    exact ⟨by omega, Prod.ext (by change min _ _ = x.1; omega) rfl⟩
  · rintro ⟨rfl, rfl⟩
    funext i
    fin_cases i
    · rfl
    · change min (b 1) (b 2) + _ = b 1
      omega
    · change min (b 1) (b 2) + _ = b 2
      omega

/-- Different cells of a slice are different boxes. -/
theorem sliceBox_injective (c : ℤ) : Function.Injective (sliceBox c) := fun _ _ h =>
  (sliceBox_eq_iff.mp rfl).2.symm.trans (sliceBox_eq_iff.mp h.symm).2

namespace SkewPartition

variable (T : SkewPartition (legs ![⊥, l, m.transpose]))

/-- A slice contains finitely many boxes, because the legs in the directions 2 and 3 meet it in finitely many boxes. -/
theorem finite_slice (c : ℤ) : {x | sliceBox c x ∈ T.toBoxSet.boxes}.Finite := by
  classical
  refine (l.cells ∪ m.cells ∪ T.added.image fun b => (min (b 1) (b 2), b 0)).finite_toSet.subset fun x hx => ?_
  rw [Finset.mem_coe, Finset.mem_union, Finset.mem_union, Finset.mem_image]
  refine (mem_toBoxSet.mp hx).imp (fun h => (mem_legs_bot_iff.mp h).imp ?_ ?_) fun h => ⟨_, h, ?_⟩
  · exact l.up_left_mem (Nat.le_add_right _ _) le_rfl
  · exact m.up_left_mem (Nat.le_add_right _ _) le_rfl
  · exact (sliceBox_eq_iff.mp rfl).2

/-- **The slice `S_c`** of the plane partition `legs ∪ T`: the Young diagram of the cells `(j, p)` such that the box
`(p, j + c, j)`, if `c ≥ 0`, or the box `(p, j, j + |c|)`, if `c ≤ 0`, belongs to `legs ∪ T`. -/
def slice (c : ℤ) : YoungDiagram where
  cells := (T.finite_slice c).toFinset
  isLowerSet := by
    rw [Set.Finite.coe_toFinset]
    refine fun x y h hx => T.toBoxSet.isLowerSet (fun i => ?_) hx
    fin_cases i
    · exact h.2
    · exact Nat.add_le_add_right h.1 _
    · exact Nat.add_le_add_right h.1 _

variable {T}

/-- The cells of the slice `S_c`. -/
theorem mem_slice {c : ℤ} {x : ℕ × ℕ} : x ∈ T.slice c ↔ sliceBox c x ∈ T.toBoxSet.boxes :=
  (T.finite_slice c).mem_toFinset

/-- The box `b` belongs to `legs ∪ T` if and only if the cell in the row `min(b₂, b₃)` and the column `b₁` belongs to
the slice `S_c` with `c = b₂ - b₃`. -/
theorem mem_iff_slice {b : Box} : b ∈ T.toBoxSet.boxes ↔ (min (b 1) (b 2), b 0) ∈ T.slice (b 1 - b 2) := by
  rw [mem_slice, sliceBox_eq_iff.mpr ⟨rfl, rfl⟩]

/-- If the box of the cell `(j, p)` in the slice `S_c` belongs to `legs ∪ T`, then so does every smaller box with the
same first coordinate. -/
private theorem mem_slice_of_le {c c' : ℤ} {j j' p : ℕ} (h : (j, p) ∈ T.slice c) (h1 : j' + c'.toNat ≤ j + c.toNat)
    (h2 : j' + (-c').toNat ≤ j + (-c).toNat) : (j', p) ∈ T.slice c' :=
  mem_slice.mpr (T.toBoxSet.isLowerSet (fun i => by
    fin_cases i
    · exact le_rfl
    · exact h1
    · exact h2) (mem_slice.mp h))

variable (T)

/-- **The slices of a plane partition form a chain of horizontal strips.** -/
def chain : StripChain l m where
  diagram := T.slice
  strip_right c hc := by
    exact isHorizontalStrip_iff_mem.mpr
      ⟨fun _ hx => mem_slice_of_le hx (by omega) (by omega), fun _ _ h => mem_slice_of_le h (by omega) (by omega)⟩
  strip_left c hc := by
    exact isHorizontalStrip_iff_mem.mpr
      ⟨fun _ hx => mem_slice_of_le hx (by omega) (by omega), fun _ _ h => mem_slice_of_le h (by omega) (by omega)⟩
  exists_right := by
    obtain ⟨D, hD⟩ := hasAsymptotics_iff.mpr ⟨T, rfl⟩ 1
    refine ⟨D, fun c hc => SetLike.ext fun x => mem_slice.trans ((hD _ ?_).trans ?_)⟩
    · change D ≤ x.1 + c.toNat
      omega
    · change (x.1 + (-c).toNat, x.2) ∈ l ↔ _
      rw [Int.toNat_eq_zero.mpr (by omega), add_zero]
  exists_left := by
    obtain ⟨E, hE⟩ := hasAsymptotics_iff.mpr ⟨T, rfl⟩ 2
    refine ⟨E, fun c hc => SetLike.ext fun x => mem_slice.trans ((hE _ ?_).trans ?_)⟩
    · change E ≤ x.1 + (-c).toNat
      omega
    · change (x.2, x.1 + c.toNat) ∈ m.transpose ↔ _
      rw [Int.toNat_eq_zero.mpr (by omega), add_zero, YoungDiagram.mem_transpose, Prod.swap_prod_mk]

/-- The diagrams of the chain of `T` are the slices of `T`. -/
theorem chain_apply (c : ℤ) : T.chain c = T.slice c := rfl

/-- The box `(L, M, M + n)` belongs to `legs ∪ T` if and only if the cell in the row `M` and the column `L` belongs to
the slice `S_{-n}`. -/
theorem mem_toBoxSet_iff_chain {L M n : ℕ} :
    ![L, M, M + n] ∈ T.toBoxSet.boxes ↔ (M, L) ∈ T.chain (-(n : ℤ)) := by
  rw [chain_apply, mem_slice, show sliceBox (-(n : ℤ)) (M, L) = ![L, M, M + n] by simp [sliceBox]]

/-- Different plane partitions have different chains, and every chain is the chain of a plane partition. -/
theorem bijective_chain : Function.Bijective (chain (l := l) (m := m)) := by
  refine ⟨fun T T' h => ?_, fun S => ?_⟩
  · have key : T.toBoxSet = T'.toBoxSet := BoxSet.ext (Set.ext fun b => by
      rw [mem_iff_slice, mem_iff_slice, ← chain_apply, h, chain_apply])
    exact le_antisymm (le_iff_toBoxSet.mpr key.le) (le_iff_toBoxSet.mpr key.ge)
  · -- the set of boxes of the chain `S` has the right asymptotic Young diagrams
    obtain ⟨T, hT⟩ := hasAsymptotics_iff.mp S.hasAsymptotics_boxSet
    refine ⟨T, StripChain.ext (funext fun c => SetLike.ext fun x => mem_slice.trans ?_)⟩
    obtain ⟨h1, h2⟩ := sliceBox_eq_iff.mp (rfl : sliceBox c x = _)
    rw [hT, StripChain.mem_boxSet, h1, h2]

end SkewPartition

/-- **Plane partitions and chains of horizontal strips.** The plane partitions with the asymptotic Young diagrams `∅`,
`l`, `mᵗ` correspond to the chains of horizontal strips from `l` to `m`. The diagrams of the chain are the slices of the
plane partition. -/
def chainEquiv : SkewPartition (legs ![⊥, l, m.transpose]) ≃ StripChain l m :=
  .ofBijective _ SkewPartition.bijective_chain

/-- The bijection maps `T` to the chain of its slices. -/
theorem chainEquiv_apply (T : SkewPartition (legs ![⊥, l, m.transpose])) : chainEquiv T = T.chain := rfl

/-- The plane partition of a chain `S`: the box `b` belongs to it if and only if the cell in the row `min(b₂, b₃)` and
the column `b₁` belongs to `S_c` with `c = b₂ - b₃`. -/
theorem mem_chainEquiv_symm {S : StripChain l m} {b : Box} :
    b ∈ (chainEquiv.symm S).toBoxSet.boxes ↔ (min (b 1) (b 2), b 0) ∈ S (b 1 - b 2) := by
  rw [SkewPartition.mem_iff_slice, ← SkewPartition.chain_apply, ← chainEquiv_apply, Equiv.apply_symm_apply]

/-! ### Plane partitions without a given box -/

/-- **Plane partitions without the box `(L, M, M + n)`.** Suppose that this box does not belong to the legs. The plane
partitions with the asymptotic Young diagrams `∅`, `l`, `mᵗ` that do not contain the box correspond to the chains of
horizontal strips from `l` to `m` such that the cell in the row `M` and the column `L` does not belong to `S_{-n}`. -/
def avoidEquiv {L M n : ℕ} (hN : ![L, M, M + n] ∉ (legs ![⊥, l, m.transpose]).boxes) :
    AvoidStates (legs ![⊥, l, m.transpose]) ![L, M, M + n] ≃ {S : StripChain l m // (M, L) ∉ S (-(n : ℤ))} :=
  chainEquiv.subtypeEquiv fun T => (avoid_iff hN T).trans T.mem_toBoxSet_iff_chain.not

/-- The bijection maps `T` to the chain of its slices. -/
theorem coe_avoidEquiv_apply {L M n : ℕ} (hN : ![L, M, M + n] ∉ (legs ![⊥, l, m.transpose]).boxes)
    (T : AvoidStates (legs ![⊥, l, m.transpose]) ![L, M, M + n]) : (avoidEquiv hN T : StripChain l m) = T.1.chain := rfl

end W1Infinity
