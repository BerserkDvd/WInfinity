module

public import W1Infinity.Boxes.Flow.FlowChains

/-!
# Two-sided chains of horizontal strips

Let `l` and `m` be Young diagrams. A *two-sided chain* consists of Young diagrams

    l = r_D, r_{D-1}, …, r_1, r_0 = s_0, s_1, …, s_E = m,

in which two neighbours differ by a horizontal strip. Two finite sets of natural numbers fix the directions of the
steps. On the side of `l` the step from `r_{w+1}` to `r_w` makes the diagram smaller if `w ∈ G` and larger if `w ∉ G`.
On the side of `m` the step from `s_i` to `s_{i+1}` makes the diagram larger if `i ∈ G'` and smaller if `i ∉ G'`.
For `G' = ∅` these are the chains `FlowChain G l m D E` of `W1Infinity.Boxes.Flow.FlowChains`. As there, the diagrams
`r_0, …, r_D` on the side of `l` form the field `right`, and the diagrams `s_0, …, s_E` on the side of `m` the field
`left`. In the application to a Young diagram `ν` (`W1Infinity.Boxes.Flow.BiGaps`), `G` is the set of the gaps of the
left flow of `ν` (`leftFlow`) and governs the field `right`, and `G'` is the set of the gaps of its right flow
(`rightFlow`) and governs the field `left`.

For a Young diagram `ν` with `(M, N) ∉ ν` the plane partitions with the asymptotic Young diagrams `ν`, `l`, `mᵗ` that
do not contain the box `(L, M, N)` correspond to the two-sided chains for the two sets of gaps of `ν`
(`W1Infinity.Boxes.Flow.BiGaps`, `W1Infinity.Boxes.Flow.BiLegs`). This file contains the chains themselves and the steps
that are used in proofs by induction.

* `BiChain G G' l m D E`: the two-sided chains.
* `BiChain.weight`: the weight `∑_w w (|r_w| - |r_{w+1}|) + ∑_i (i + 1) (|s_i| - |s_{i+1}|)`, as for `FlowChain`.
* `FlowChain.toBiChain`, `flowChainEquiv`: **the chains of `FlowChain` are the two-sided chains with `G' = ∅`.** The
  equivalence preserves the weight and the diagram `r_0`.
* `BiChain.snocRight`, `BiChain.snocLeft`: one more step at one of the two ends. On the side of `m` the new step makes
  the diagram larger if `E ∈ G'`, and smaller otherwise.
* `BiChains G G' l m D E w c`: the chains of the weight `w` such that the cell `c` does not belong to `r_0`.
* `BiChain.exists_snocRight_injective`, `BiChain.exists_snocLeft_injective`: **the chains with one more step are at
  least as numerous as the disjoint union of the shorter chains.** These are the steps of the proofs by induction that a
  dimension is at most the number of the chains.

*Proof.* A longer chain determines its last diagram but one and the shorter chain (`BiChain.snocRight_injective`,
`BiChain.snocLeft_injective`). The new step `r_{D+1} = l` has the weight `D (|r_D| - |l|)`, and the new step
`s_{E+1} = m` has the weight `(E + 1)(|s_E| - |m|)`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools Finset

/-! ### Two-sided chains -/

/-- **A finite two-sided chain of horizontal strips**: Young diagrams

    l = r_D, r_{D-1}, …, r_1, r_0 = s_0, s_1, …, s_E = m.

Two neighbours differ by a horizontal strip. For `w ∈ G` the step from `r_{w+1}` to `r_w` makes the diagram smaller,
and for `w ∉ G` it makes it larger. For `i ∈ G'` the step from `s_i` to `s_{i+1}` makes the diagram larger, and for
`i ∉ G'` it makes it smaller. -/
@[ext] structure BiChain (G G' : Finset ℕ) (l m : YoungDiagram) (D E : ℕ) where
  /-- The Young diagrams `r_0, …, r_D` on the side of `l`. -/
  right : Fin (D + 1) → YoungDiagram
  /-- The Young diagrams `s_0, …, s_E` on the side of `m`. -/
  left : Fin (E + 1) → YoungDiagram
  /-- `r_0 = s_0`. -/
  zero : right 0 = left 0
  /-- `r_D = l`. -/
  right_last : right (Fin.last D) = l
  /-- `s_E = m`. -/
  left_last : left (Fin.last E) = m
  /-- The steps on the side of `l` that make the diagram smaller: `r_w ⊆ r_{w+1}`. -/
  strip_down : ∀ w : Fin D, (w : ℕ) ∈ G → IsHorizontalStrip (right w.castSucc) (right w.succ)
  /-- The steps on the side of `l` that make the diagram larger: `r_{w+1} ⊆ r_w`. -/
  strip_up : ∀ w : Fin D, (w : ℕ) ∉ G → IsHorizontalStrip (right w.succ) (right w.castSucc)
  /-- The steps on the side of `m` that make the diagram larger: `s_i ⊆ s_{i+1}`. -/
  strip_left_up : ∀ i : Fin E, (i : ℕ) ∈ G' → IsHorizontalStrip (left i.castSucc) (left i.succ)
  /-- The steps on the side of `m` that make the diagram smaller: `s_{i+1} ⊆ s_i`. -/
  strip_left : ∀ i : Fin E, (i : ℕ) ∉ G' → IsHorizontalStrip (left i.succ) (left i.castSucc)

/-- A sum over the steps of the sequence `t_0, …, t_D = ν, l`. -/
private theorem sum_steps_snoc {ν l : YoungDiagram} {D : ℕ} {t : Fin (D + 1) → YoungDiagram} (ht : t (Fin.last D) = ν)
    (a : ℕ → ℤ) :
    ∑ i : Fin (D + 1), a i * (((Fin.snoc (α := fun _ => YoungDiagram) t l i.castSucc).card : ℤ) -
        (Fin.snoc (α := fun _ => YoungDiagram) t l i.succ).card) =
      ∑ i : Fin D, a i * (((t i.castSucc).card : ℤ) - (t i.succ).card) + a D * ((ν.card : ℤ) - l.card) := by
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, Fin.val_castSucc, Fin.val_last, ht]

namespace BiChain

variable {G G' : Finset ℕ} {l m ν : YoungDiagram} {D E : ℕ}

/-- **The weight of a two-sided chain**: `∑_{w < D} w (|r_w| - |r_{w+1}|) + ∑_{i < E} (i + 1) (|s_i| - |s_{i+1}|)`. It
can be negative. -/
def weight (F : BiChain G G' l m D E) : ℤ :=
  ∑ w : Fin D, (w : ℤ) * ((F.right w.castSucc).card - (F.right w.succ).card) +
    ∑ i : Fin E, ((i : ℤ) + 1) * ((F.left i.castSucc).card - (F.left i.succ).card)

/-- **One more step on the side of `l`.** A chain `ν = r_D, …, r_0 = s_0, …` is continued by `r_{D+1} = l`. If `D ∈ G`,
then `l/ν` is a horizontal strip, and otherwise `ν/l` is a horizontal strip. -/
def snocRight (F : BiChain G G' ν m D E) (h1 : D ∈ G → IsHorizontalStrip ν l) (h2 : D ∉ G → IsHorizontalStrip l ν) :
    BiChain G G' l m (D + 1) E where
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
  strip_left_up := F.strip_left_up
  strip_left := F.strip_left

/-- The additional step on the side of `l` contributes `D (|ν| - |l|)` to the weight. -/
theorem weight_snocRight (F : BiChain G G' ν m D E) (h1 : D ∈ G → IsHorizontalStrip ν l)
    (h2 : D ∉ G → IsHorizontalStrip l ν) :
    (F.snocRight h1 h2).weight = F.weight + D * ((ν.card : ℤ) - l.card) := by
  rw [weight, weight, add_right_comm]
  exact congrArg (· + _) (sum_steps_snoc F.right_last fun i => (i : ℤ))

/-- The diagram `r_0` does not change if a step on the side of `l` is added. -/
theorem right_snocRight (F : BiChain G G' ν m D E) (h1 : D ∈ G → IsHorizontalStrip ν l)
    (h2 : D ∉ G → IsHorizontalStrip l ν) : (F.snocRight h1 h2).right 0 = F.right 0 :=
  Fin.snoc_castSucc (α := fun _ => YoungDiagram) l F.right 0

/-- A chain with one more step on the side of `l` determines `ν` and the original chain. -/
theorem snocRight_injective {ν' : YoungDiagram} {F : BiChain G G' ν m D E} {F' : BiChain G G' ν' m D E}
    {h1 : D ∈ G → IsHorizontalStrip ν l} {h2 : D ∉ G → IsHorizontalStrip l ν} {h1' : D ∈ G → IsHorizontalStrip ν' l}
    {h2' : D ∉ G → IsHorizontalStrip l ν'} (e : F.snocRight h1 h2 = F'.snocRight h1' h2') :
    (⟨ν, F⟩ : Σ ν, BiChain G G' ν m D E) = ⟨ν', F'⟩ := by
  have e1 : F.right = F'.right := by
    simpa [snocRight] using congrArg (fun F => Fin.init (α := fun _ => YoungDiagram) F.right) e
  obtain rfl : ν = ν' := by rw [← F.right_last, ← F'.right_last, e1]
  rw [BiChain.ext e1 (congrArg (fun F => F.left) e)]

/-- **One more step on the side of `m`.** A chain `⋯ = s_0, …, s_E = ν` is continued by `s_{E+1} = m`. If `E ∈ G'`,
then `m/ν` is a horizontal strip, and otherwise `ν/m` is a horizontal strip. -/
def snocLeft (F : BiChain G G' l ν D E) (h1 : E ∈ G' → IsHorizontalStrip ν m) (h2 : E ∉ G' → IsHorizontalStrip m ν) :
    BiChain G G' l m D (E + 1) where
  right := F.right
  left := Fin.snoc (α := fun _ => YoungDiagram) F.left m
  zero := F.zero.trans (Fin.snoc_castSucc (α := fun _ => YoungDiagram) m F.left 0).symm
  right_last := F.right_last
  left_last := Fin.snoc_last _ _
  strip_down := F.strip_down
  strip_up := F.strip_up
  strip_left_up i hi := by
    induction i using Fin.lastCases with
    | last => simpa [F.left_last] using h1 hi
    | cast j => simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using F.strip_left_up j hi
  strip_left i hi := by
    induction i using Fin.lastCases with
    | last => simpa [F.left_last] using h2 hi
    | cast j => simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using F.strip_left j hi

/-- The additional step on the side of `m` contributes `(E + 1)(|ν| - |m|)` to the weight. -/
theorem weight_snocLeft (F : BiChain G G' l ν D E) (h1 : E ∈ G' → IsHorizontalStrip ν m)
    (h2 : E ∉ G' → IsHorizontalStrip m ν) :
    (F.snocLeft h1 h2).weight = F.weight + (E + 1) * ((ν.card : ℤ) - m.card) := by
  rw [weight, weight, add_assoc]
  exact congrArg (_ + ·) (sum_steps_snoc F.left_last fun i => (i : ℤ) + 1)

/-- The diagram `r_0` does not change if a step on the side of `m` is added. -/
theorem right_snocLeft (F : BiChain G G' l ν D E) (h1 : E ∈ G' → IsHorizontalStrip ν m)
    (h2 : E ∉ G' → IsHorizontalStrip m ν) : (F.snocLeft h1 h2).right 0 = F.right 0 := rfl

/-- A chain with one more step on the side of `m` determines `ν` and the original chain. -/
theorem snocLeft_injective {ν' : YoungDiagram} {F : BiChain G G' l ν D E} {F' : BiChain G G' l ν' D E}
    {h1 : E ∈ G' → IsHorizontalStrip ν m} {h2 : E ∉ G' → IsHorizontalStrip m ν} {h1' : E ∈ G' → IsHorizontalStrip ν' m}
    {h2' : E ∉ G' → IsHorizontalStrip m ν'} (e : F.snocLeft h1 h2 = F'.snocLeft h1' h2') :
    (⟨ν, F⟩ : Σ ν, BiChain G G' l ν D E) = ⟨ν', F'⟩ := by
  have e1 : F.left = F'.left := by
    simpa [snocLeft] using congrArg (fun F => Fin.init (α := fun _ => YoungDiagram) F.left) e
  obtain rfl : ν = ν' := by rw [← F.left_last, ← F'.left_last, e1]
  rw [BiChain.ext (congrArg (fun F => F.right) e) e1]

/-- **The chain without steps**, `l = r_0 = s_0`. -/
def const (G G' : Finset ℕ) (l : YoungDiagram) : BiChain G G' l l 0 0 where
  right _ := l
  left _ := l
  zero := rfl
  right_last := rfl
  left_last := rfl
  strip_down i := i.elim0
  strip_up i := i.elim0
  strip_left_up i := i.elim0
  strip_left i := i.elim0

/-- The chain without steps has the weight zero. -/
theorem weight_const : (const G G' l).weight = 0 := by
  simp [weight]

end BiChain

/-! ### The chains of `FlowChain` -/

namespace FlowChain

variable {G : Finset ℕ} {l m : YoungDiagram} {D E : ℕ}

/-- **A chain of `FlowChain` as a two-sided chain** with `G' = ∅`: all steps on the side of `m` make the diagram
smaller. -/
def toBiChain (F : FlowChain G l m D E) : BiChain G ∅ l m D E where
  right := F.right
  left := F.left
  zero := F.zero
  right_last := F.right_last
  left_last := F.left_last
  strip_down := F.strip_down
  strip_up := F.strip_up
  strip_left_up _ h := absurd h (Finset.notMem_empty _)
  strip_left i _ := F.strip_left i

/-- The two-sided chain has the same weight. -/
theorem weight_toBiChain (F : FlowChain G l m D E) : F.toBiChain.weight = F.weight := rfl

/-- The two-sided chain has the same diagrams `r_0, …, r_D`. -/
theorem right_toBiChain (F : FlowChain G l m D E) : F.toBiChain.right = F.right := rfl

end FlowChain

/-- **The chains of `FlowChain` are the two-sided chains with `G' = ∅`.** -/
def flowChainEquiv (G : Finset ℕ) (l m : YoungDiagram) (D E : ℕ) : FlowChain G l m D E ≃ BiChain G ∅ l m D E where
  toFun := FlowChain.toBiChain
  invFun F := ⟨F.right, F.left, F.zero, F.right_last, F.left_last, F.strip_down, F.strip_up,
    fun i => F.strip_left i (Finset.notMem_empty _)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-! ### The chains of a given weight -/

variable {G G' : Finset ℕ} {l m : YoungDiagram} {D E : ℕ}

variable (G G' l m D E) in
/-- **The two-sided chains of the weight `w`** for which the cell `c` does not belong to the diagram `r_0`. -/
abbrev BiChains (w : ℤ) (c : ℕ × ℕ) : Type := {F : BiChain G G' l m D E // F.weight = w ∧ c ∉ F.right 0}

/-- The chains of `FlowChains` of the weight `w` are the two-sided chains of `BiChains` with `G' = ∅` of the same
weight and with the same condition on the cell `c`. -/
def flowChainsEquiv (w : ℤ) (c : ℕ × ℕ) : FlowChains G l m D E w c ≃ BiChains G ∅ l m D E w c :=
  (flowChainEquiv G l m D E).subtypeEquiv fun _ => Iff.rfl

namespace BiChain

variable {κ : Type*} {t : κ → YoungDiagram} (ht : Function.Injective t) {w : κ → ℤ} {w' : ℤ} {c : ℕ × ℕ}
include ht

/-- **One more step on the side of `l`.** The chains for different diagrams `ν_k` in the place of `l` and with `D`
steps give different chains for `l` with `D + 1` steps. -/
theorem exists_snocRight_injective (h1 : D ∈ G → ∀ k, IsHorizontalStrip (t k) l)
    (h2 : D ∉ G → ∀ k, IsHorizontalStrip l (t k)) (hw : ∀ k, w' = w k + D * (((t k).card : ℤ) - l.card)) :
    ∃ e : (Σ k, BiChains G G' (t k) m D E (w k) c) → BiChains G G' l m (D + 1) E w' c,
      Function.Injective e := by
  refine ⟨fun x => ⟨x.2.1.snocRight (fun h => h1 h x.1) fun h => h2 h x.1, ?_, ?_⟩, ?_⟩
  · rw [weight_snocRight, x.2.2.1, hw x.1]
  · rw [right_snocRight]
    exact x.2.2.2
  · rintro ⟨k, F, hF⟩ ⟨k', F', hF'⟩ e
    obtain ⟨hk, e⟩ := Sigma.mk.inj_iff.mp (snocRight_injective (Subtype.mk.inj e))
    obtain rfl := ht hk
    obtain rfl := eq_of_heq e
    rfl

/-- **One more step on the side of `m`.** The chains for different diagrams `ν_k` in the place of `m` and with `E`
steps on the side of `m` give different chains for `m` with `E + 1` steps. If `E ∈ G'`, then `m/ν_k` are horizontal
strips, and otherwise `ν_k/m`. -/
theorem exists_snocLeft_injective (h1 : E ∈ G' → ∀ k, IsHorizontalStrip (t k) m)
    (h2 : E ∉ G' → ∀ k, IsHorizontalStrip m (t k)) (hw : ∀ k, w' = w k + (E + 1) * (((t k).card : ℤ) - m.card)) :
    ∃ e : (Σ k, BiChains G G' l (t k) D E (w k) c) → BiChains G G' l m D (E + 1) w' c,
      Function.Injective e := by
  refine ⟨fun x => ⟨x.2.1.snocLeft (fun h => h1 h x.1) fun h => h2 h x.1, ?_, x.2.2.2⟩, ?_⟩
  · rw [weight_snocLeft, x.2.2.1, hw x.1]
  · rintro ⟨k, F, hF⟩ ⟨k', F', hF'⟩ e
    obtain ⟨hk, e⟩ := Sigma.mk.inj_iff.mp (snocLeft_injective (Subtype.mk.inj e))
    obtain rfl := ht hk
    obtain rfl := eq_of_heq e
    rfl

end BiChain

end W1Infinity
