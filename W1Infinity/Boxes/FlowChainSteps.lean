module

public import W1Infinity.Boxes.FlowChains

import Mathlib.Algebra.BigOperators.Fin

/-!
# Chains of horizontal strips with one more step

A finite chain `l = r_D, …, r_0 = s_0 ⊇ ⋯ ⊇ s_E = m` of horizontal strips with given directions (`FlowChain G l m D E`)
can be continued at both ends. This file contains the comparison of the sets of the chains of a given weight for `D` and
`D + 1`, and for `E` and `E + 1`. This is used in proofs by induction that a dimension is at most the number of the
chains (`RowCount`, `ColumnCount`).

* `FlowChain.snocRight`: one more step `r_{D+1} = l'` on the right. For `D ∈ G` it is assumed that `l'/r_D` is a
  horizontal strip, and for `D ∉ G` that `r_D/l'` is a horizontal strip. The weight changes by `D (|r_D| - |l'|)`.
* `FlowChain.snocLeft`: one more step `s_{E+1} = m'` on the left, where `s_E/m'` is a horizontal strip. The weight
  changes by `(E + 1)(|s_E| - |m'|)`.
* `FlowChains G l m D E w c`: the chains of the weight `w` such that the cell `c` does not belong to `r_0`.
* `exists_snocRight_injective`: let `ν_k` be different Young diagrams such that the chains that begin with `ν_k` can be
  continued by the diagram `l` as above. **Then there is an injective map from the disjoint union of the sets of the
  chains from `ν_k` to `m` with `D` steps on the right side, for all `k`, to the set of the chains from `l` to `m` with
  `D + 1` steps on the right side.** The weights are related as above. So the numbers of the chains satisfy the
  corresponding inequality.
* `exists_snocLeft_injective`: the analogous statement for the left side.

*Proof.* The longer chain determines the diagram `ν_k`, which is the last diagram but one, and the shorter chain.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open Finset

variable {G : Finset ℕ} {l m ν : YoungDiagram} {D E : ℕ}

/-! ### One more step -/

/-- A sum over the steps of the sequence `t_0, …, t_D = ν, l`. -/
private theorem sum_snoc {t : Fin (D + 1) → YoungDiagram} (ht : t (Fin.last D) = ν) (a : ℕ → ℤ) :
    ∑ i : Fin (D + 1), a i * (((Fin.snoc (α := fun _ => YoungDiagram) t l i.castSucc).card : ℤ) -
        (Fin.snoc (α := fun _ => YoungDiagram) t l i.succ).card) =
      ∑ i : Fin D, a i * (((t i.castSucc).card : ℤ) - (t i.succ).card) + a D * ((ν.card : ℤ) - l.card) := by
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, Fin.val_castSucc, Fin.val_last, ht]

namespace FlowChain

/-- **One more step on the right.** A chain `ν = r_D, …, r_0 = s_0 ⊇ ⋯` is continued by `r_{D+1} = l`. If `D ∈ G`, then
`l/ν` is a horizontal strip, and otherwise `ν/l` is a horizontal strip. -/
def snocRight (F : FlowChain G ν m D E) (h1 : D ∈ G → IsHorizontalStrip ν l) (h2 : D ∉ G → IsHorizontalStrip l ν) :
    FlowChain G l m (D + 1) E where
  right := Fin.snoc (α := fun _ => YoungDiagram) F.right l
  left := F.left
  zero := (Fin.snoc_castSucc (α := fun _ => YoungDiagram) l F.right 0).trans F.zero
  right_last := Fin.snoc_last _ _
  left_last := F.left_last
  strip_down i hi := by
    induction i using Fin.lastCases with
    | last => simpa [F.right_last] using h1 hi
    | cast j => simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using F.strip_down j hi
  strip_up i hi := by
    induction i using Fin.lastCases with
    | last => simpa [F.right_last] using h2 hi
    | cast j => simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using F.strip_up j hi
  strip_left := F.strip_left

/-- The additional step on the right contributes `D (|ν| - |l|)` to the weight. -/
theorem weight_snocRight (F : FlowChain G ν m D E) (h1 : D ∈ G → IsHorizontalStrip ν l)
    (h2 : D ∉ G → IsHorizontalStrip l ν) :
    (F.snocRight h1 h2).weight = F.weight + D * ((ν.card : ℤ) - l.card) := by
  rw [weight, weight, add_right_comm]
  exact congrArg (· + _) (sum_snoc F.right_last fun i => (i : ℤ))

/-- The diagram `r_0` does not change if a step on the right is added. -/
theorem right_snocRight (F : FlowChain G ν m D E) (h1 : D ∈ G → IsHorizontalStrip ν l)
    (h2 : D ∉ G → IsHorizontalStrip l ν) : (F.snocRight h1 h2).right 0 = F.right 0 :=
  Fin.snoc_castSucc (α := fun _ => YoungDiagram) l F.right 0

/-- **One more step on the left.** If `ν/m` is a horizontal strip, then a chain `⋯ = s_0 ⊇ ⋯ ⊇ s_E = ν` is continued by
`s_{E+1} = m`. -/
def snocLeft (F : FlowChain G l ν D E) (h : IsHorizontalStrip m ν) : FlowChain G l m D (E + 1) where
  right := F.right
  left := Fin.snoc (α := fun _ => YoungDiagram) F.left m
  zero := F.zero.trans (Fin.snoc_castSucc (α := fun _ => YoungDiagram) m F.left 0).symm
  right_last := F.right_last
  left_last := Fin.snoc_last _ _
  strip_down := F.strip_down
  strip_up := F.strip_up
  strip_left i := by
    induction i using Fin.lastCases with
    | last => simpa [F.left_last] using h
    | cast j => simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using F.strip_left j

/-- The additional step on the left contributes `(E + 1)(|ν| - |m|)` to the weight. -/
theorem weight_snocLeft (F : FlowChain G l ν D E) (h : IsHorizontalStrip m ν) :
    (F.snocLeft h).weight = F.weight + (E + 1) * ((ν.card : ℤ) - m.card) := by
  rw [weight, weight, add_assoc]
  exact congrArg (_ + ·) (sum_snoc F.left_last fun i => (i : ℤ) + 1)

/-- **The chain without steps**, `l = r_0 = s_0`. -/
def const (G : Finset ℕ) (l : YoungDiagram) : FlowChain G l l 0 0 where
  right _ := l
  left _ := l
  zero := rfl
  right_last := rfl
  left_last := rfl
  strip_down i := i.elim0
  strip_up i := i.elim0
  strip_left i := i.elim0

/-- The chain without steps has the weight zero. -/
theorem weight_const : (const G l).weight = 0 := by simp [weight]

end FlowChain

/-! ### The chains of a given weight -/

variable (G l m D E) in
/-- **The chains of the weight `w`** for which the cell `c` does not belong to the diagram `r_0`. -/
abbrev FlowChains (w : ℤ) (c : ℕ × ℕ) : Type := {F : FlowChain G l m D E // F.weight = w ∧ c ∉ F.right 0}

variable {κ : Type*} {t : κ → YoungDiagram} (ht : Function.Injective t) {w : κ → ℤ} {w' : ℤ} {c : ℕ × ℕ}
include ht

/-- **One more step on the right.** The chains for different diagrams `ν_k` in the place of `l` and with `D` steps give
different chains for `l` with `D + 1` steps. -/
theorem exists_snocRight_injective (h1 : D ∈ G → ∀ k, IsHorizontalStrip (t k) l)
    (h2 : D ∉ G → ∀ k, IsHorizontalStrip l (t k)) (hw : ∀ k, w' = w k + D * (((t k).card : ℤ) - l.card)) :
    ∃ e : (Σ k, FlowChains G (t k) m D E (w k) c) → FlowChains G l m (D + 1) E w' c, Function.Injective e := by
  refine ⟨fun x => ⟨x.2.1.snocRight (fun h => h1 h x.1) fun h => h2 h x.1, ?_, ?_⟩, ?_⟩
  · rw [FlowChain.weight_snocRight, x.2.2.1, hw x.1]
  · rw [FlowChain.right_snocRight]
    exact x.2.2.2
  · rintro ⟨k, F, hF⟩ ⟨k', F', hF'⟩ e
    have e' := congrArg Subtype.val e
    have e1 : F.right = F'.right := by
      simpa [FlowChain.snocRight] using congrArg (fun F => Fin.init (α := fun _ => YoungDiagram) F.right) e'
    obtain rfl : k = k' := ht (by rw [← F.right_last, ← F'.right_last, e1])
    obtain rfl : F = F' := FlowChain.ext e1 (congrArg (fun F => F.left) e')
    rfl

/-- **One more step on the left.** The chains for different diagrams `ν_k` in the place of `m` and with `E` steps on the
left give different chains for `m` with `E + 1` steps. -/
theorem exists_snocLeft_injective (h : ∀ k, IsHorizontalStrip m (t k))
    (hw : ∀ k, w' = w k + (E + 1) * (((t k).card : ℤ) - m.card)) :
    ∃ e : (Σ k, FlowChains G l (t k) D E (w k) c) → FlowChains G l m D (E + 1) w' c, Function.Injective e := by
  refine ⟨fun x => ⟨x.2.1.snocLeft (h x.1), ?_, x.2.2.2⟩, ?_⟩
  · rw [FlowChain.weight_snocLeft, x.2.2.1, hw x.1]
  · rintro ⟨k, F, hF⟩ ⟨k', F', hF'⟩ e
    have e' := congrArg Subtype.val e
    have e1 : F.left = F'.left := by
      simpa [FlowChain.snocLeft] using congrArg (fun F => Fin.init (α := fun _ => YoungDiagram) F.left) e'
    obtain rfl : k = k' := ht (by rw [← F.left_last, ← F'.left_last, e1])
    obtain rfl : F = F' := FlowChain.ext (congrArg (fun F => F.right) e') e1
    rfl

end W1Infinity
