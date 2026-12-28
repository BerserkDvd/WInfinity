module

public import W1Infinity.Boxes.SlicesCount

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Finite chains of horizontal strips with one more step

Let `N(l, m, D, E, n; w)` be the number of the finite chains

    l = r_D ⊆ ⋯ ⊆ r_1 ⊆ r_0 = s_0 ⊇ s_1 ⊇ ⋯ ⊇ s_E = m

of horizontal strips of the weight `w = ∑_{i < D} (i + 1) |r_i/r_{i+1}| + ∑_{i < E} i |s_i/s_{i+1}|` such that a given
cell `(M, L)` does not belong to `s_n` (`W1Infinity.Boxes.SlicesCount`). This file compares these numbers with those for
the chains with one step less. The inequalities are made for proofs by induction that a dimension is at most
`N(l, m, D, E, n; w)`. In all of them `A` is a finite set of Young diagrams.

* `FiniteChain.sum_card_snocRight_le`: `∑_{ν ∈ A} N(ν, m, D, E, n; w - (D + 1) |ν/l|) ≤ N(l, m, D + 1, E, n; w)`, if
  `ν/l` is a horizontal strip for all `ν ∈ A`.
* `FiniteChain.sum_card_snocLeft_le`: `∑_{ν ∈ A} N(l, ν, D, E, n; w - E |ν/m|) ≤ N(l, m, D, E + 1, n; w)`, if `ν/m` is
  a horizontal strip for all `ν ∈ A`.
* `FiniteChain.sum_card_consLeft_le`: `∑_{ν ∈ A} N(ν, m, 0, E, n; w - (|ν| - |m|)) ≤ N(l, m, 0, E + 1, n + 1; w)`, if
  `l/ν` is a horizontal strip for all `ν ∈ A`.
* `FiniteChain.card_const`: `N(l, l, 0, 0, 0; 0) = 1`, if the cell `(M, L)` does not belong to `l`.

*Proof.* One adds the step `r_{D+1} = l`, or the step `s_{E+1} = m`, or, for `D = 0`, a new first diagram `l`
(`FiniteChain.snocRight`, `FiniteChain.snocLeft`, `FiniteChain.consLeft`). The result determines `ν` and the original
chain. In the third case the coefficients of the old steps in the weight increase by one, and the sum of the numbers
`|s_i/s_{i+1}|` over the old steps is `|ν| - |m|`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open Finset

variable {l m ν : YoungDiagram} {D E : ℕ}

/-! ### One more step -/

/-- A sequence `t_0 ⊇ ⋯ ⊇ t_D = ν` of Young diagrams whose differences are horizontal strips can be continued by the
diagram `l`, if `ν/l` is a horizontal strip. -/
private theorem isHorizontalStrip_snoc {t : Fin (D + 1) → YoungDiagram}
    (h : ∀ i : Fin D, IsHorizontalStrip (t i.succ) (t i.castSucc)) (ht : t (Fin.last D) = ν)
    (hl : IsHorizontalStrip l ν) (i : Fin (D + 1)) :
    IsHorizontalStrip (Fin.snoc (α := fun _ => YoungDiagram) t l i.succ)
      (Fin.snoc (α := fun _ => YoungDiagram) t l i.castSucc) := by
  induction i using Fin.lastCases with
  | last => simpa [ht] using hl
  | cast j => simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using h j

/-- A sum over the steps of the sequence `t_0 ⊇ ⋯ ⊇ t_D = ν ⊇ l`. -/
private theorem sum_snoc {t : Fin (D + 1) → YoungDiagram} (ht : t (Fin.last D) = ν) (a : ℕ → ℕ) :
    ∑ i : Fin (D + 1), a i * ((Fin.snoc (α := fun _ => YoungDiagram) t l i.castSucc).card -
        (Fin.snoc (α := fun _ => YoungDiagram) t l i.succ).card) =
      ∑ i : Fin D, a i * ((t i.castSucc).card - (t i.succ).card) + a D * (ν.card - l.card) := by
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, Fin.val_castSucc, Fin.val_last, ht]

/-- The sum of the differences of a decreasing sequence `t_0 ≥ ⋯ ≥ t_E` of natural numbers is `t_0 - t_E`. -/
private theorem sum_fin_sub_succ {t : Fin (E + 1) → ℕ} (h : ∀ i : Fin E, t i.succ ≤ t i.castSucc) :
    ∑ i : Fin E, (t i.castSucc - t i.succ) = t 0 - t (Fin.last E) ∧ t (Fin.last E) ≤ t 0 := by
  induction E with
  | zero => simp
  | succ E ih =>
    obtain ⟨h1, h2⟩ := ih (t := t ∘ Fin.castSucc) fun i => h i.castSucc
    have h3 : t (Fin.last (E + 1)) ≤ t (Fin.last E).castSucc := h (Fin.last E)
    rw [Function.comp_apply, Function.comp_apply, Fin.castSucc_zero] at h1 h2
    refine ⟨?_, h3.trans h2⟩
    rw [Fin.sum_univ_castSucc]
    exact (congrArg (· + (t (Fin.last E).castSucc - t (Fin.last (E + 1)))) h1).trans (by omega)

namespace FiniteChain

/-- **One more step on the right.** If `ν/l` is a horizontal strip, then a finite chain `ν = r_D ⊆ ⋯ ⊆ r_0 = s_0 ⊇ ⋯`
is continued by `r_{D+1} = l`. -/
def snocRight (F : FiniteChain ν m D E) (h : IsHorizontalStrip l ν) : FiniteChain l m (D + 1) E where
  right := Fin.snoc (α := fun _ => YoungDiagram) F.right l
  left := F.left
  zero := (Fin.snoc_castSucc (α := fun _ => YoungDiagram) l F.right 0).trans F.zero
  right_last := Fin.snoc_last _ _
  left_last := F.left_last
  strip_right := by exact isHorizontalStrip_snoc F.strip_right F.right_last h
  strip_left := F.strip_left

/-- The additional step on the right contributes `(D + 1) |ν/l|` to the weight. -/
theorem weight_snocRight (F : FiniteChain ν m D E) (h : IsHorizontalStrip l ν) :
    (F.snocRight h).weight = F.weight + (D + 1) * (ν.card - l.card) := by
  rw [weight, weight, add_right_comm]
  exact congrArg (· + _) (sum_snoc F.right_last (· + 1))

/-- A finite chain with one more step on the right determines `ν` and the original chain. -/
theorem snocRight_injective {ν' : YoungDiagram} {F : FiniteChain ν m D E} {F' : FiniteChain ν' m D E}
    {h : IsHorizontalStrip l ν} {h' : IsHorizontalStrip l ν'} (e : F.snocRight h = F'.snocRight h') :
    (⟨ν, F⟩ : Σ ν, FiniteChain ν m D E) = ⟨ν', F'⟩ := by
  have h1 : F.right = F'.right := by
    simpa [snocRight] using congrArg (fun F => Fin.init (α := fun _ => YoungDiagram) F.right) e
  obtain rfl : ν = ν' := by rw [← F.right_last, ← F'.right_last, h1]
  rw [FiniteChain.ext h1 (congrArg (fun F => F.left) e)]

/-- **One more step on the left.** If `ν/m` is a horizontal strip, then a finite chain `⋯ ⊆ r_0 = s_0 ⊇ ⋯ ⊇ s_E = ν` is
continued by `s_{E+1} = m`. -/
def snocLeft (F : FiniteChain l ν D E) (h : IsHorizontalStrip m ν) : FiniteChain l m D (E + 1) where
  right := F.right
  left := Fin.snoc (α := fun _ => YoungDiagram) F.left m
  zero := F.zero.trans (Fin.snoc_castSucc (α := fun _ => YoungDiagram) m F.left 0).symm
  right_last := F.right_last
  left_last := Fin.snoc_last _ _
  strip_right := F.strip_right
  strip_left := by exact isHorizontalStrip_snoc F.strip_left F.left_last h

/-- The additional step on the left contributes `E |ν/m|` to the weight. -/
theorem weight_snocLeft (F : FiniteChain l ν D E) (h : IsHorizontalStrip m ν) :
    (F.snocLeft h).weight = F.weight + E * (ν.card - m.card) := by
  rw [weight, weight, add_assoc]
  exact congrArg (_ + ·) (sum_snoc F.left_last id)

/-- The diagrams `s_0, …, s_E` do not change if a step on the left is added. -/
theorem left_snocLeft (F : FiniteChain l ν D E) (h : IsHorizontalStrip m ν) {n : ℕ} (hn : n < E + 1) :
    (F.snocLeft h).left ⟨n, Nat.lt_succ_of_lt hn⟩ = F.left ⟨n, hn⟩ :=
  Fin.snoc_castSucc (α := fun _ => YoungDiagram) m F.left ⟨n, hn⟩

/-- A finite chain with one more step on the left determines `ν` and the original chain. -/
theorem snocLeft_injective {ν' : YoungDiagram} {F : FiniteChain l ν D E} {F' : FiniteChain l ν' D E}
    {h : IsHorizontalStrip m ν} {h' : IsHorizontalStrip m ν'} (e : F.snocLeft h = F'.snocLeft h') :
    (⟨ν, F⟩ : Σ ν, FiniteChain l ν D E) = ⟨ν', F'⟩ := by
  have h1 : F.left = F'.left := by
    simpa [snocLeft] using congrArg (fun F => Fin.init (α := fun _ => YoungDiagram) F.left) e
  obtain rfl : ν = ν' := by rw [← F.left_last, ← F'.left_last, h1]
  rw [FiniteChain.ext (congrArg (fun F => F.right) e) h1]

/-- **One more step at the beginning**, for chains without steps on the right. If `l/ν` is a horizontal strip, then a
finite chain `ν = s_0 ⊇ s_1 ⊇ ⋯ ⊇ s_E = m` gives the chain `l ⊇ s_0 ⊇ s_1 ⊇ ⋯ ⊇ s_E = m`. -/
def consLeft (F : FiniteChain ν m 0 E) (h : IsHorizontalStrip ν l) : FiniteChain l m 0 (E + 1) where
  right := fun _ => l
  left := Fin.cons (α := fun _ => YoungDiagram) l F.left
  zero := rfl
  right_last := rfl
  left_last := F.left_last
  strip_right := fun i => i.elim0
  strip_left := fun i => by
    induction i using Fin.cases with
    | zero => exact (congrArg (IsHorizontalStrip · l) (F.zero.symm.trans F.right_last)).mpr h
    | succ j => exact F.strip_left j

/-- The additional first step has the coefficient zero in the weight, and the coefficients of the other steps increase
by one. So the weight increases by `|ν| - |m|`. -/
theorem weight_consLeft (F : FiniteChain ν m 0 E) (h : IsHorizontalStrip ν l) :
    (F.consLeft h).weight = F.weight + (ν.card - m.card) := by
  have h1 := (sum_fin_sub_succ (t := fun i => (F.left i).card) fun i => (F.strip_left i).card_le).1
  rw [F.left_last, show F.left 0 = ν from F.zero.symm.trans F.right_last] at h1
  rw [weight, weight, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.sum_univ_zero, zero_add, zero_add, Fin.val_zero,
    zero_mul, zero_add, ← h1, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => (congrArg (· * _) (Fin.val_succ i)).trans (add_one_mul _ _)

/-- A finite chain with one more step at the beginning determines `ν` and the original chain. -/
theorem consLeft_injective {ν' : YoungDiagram} {F : FiniteChain ν m 0 E} {F' : FiniteChain ν' m 0 E}
    {h : IsHorizontalStrip ν l} {h' : IsHorizontalStrip ν' l} (e : F.consLeft h = F'.consLeft h') :
    (⟨ν, F⟩ : Σ ν, FiniteChain ν m 0 E) = ⟨ν', F'⟩ := by
  have h1 : F.left = F'.left := by
    simpa [consLeft] using congrArg (fun F => Fin.tail (α := fun _ => YoungDiagram) F.left) e
  have h2 : F.right = F'.right := funext fun i => by
    obtain rfl : i = 0 := Fin.ext (by omega)
    rw [F.zero, F'.zero, h1]
  obtain rfl : ν = ν' := by rw [← F.right_last, ← F'.right_last, h2]
  rw [FiniteChain.ext h2 h1]

/-- The finite chain without steps: `l = r_0 = s_0`. -/
def const (l : YoungDiagram) : FiniteChain l l 0 0 where
  right := fun _ => l
  left := fun _ => l
  zero := rfl
  right_last := rfl
  left_last := rfl
  strip_right := fun i => i.elim0
  strip_left := fun i => i.elim0

/-- If a finite chain from `l` to `m` has no steps, that is, `D = E = 0`, then `l = m`, and `r_0 = s_0 = l`. -/
theorem eq_const (F : FiniteChain l m 0 0) : l = m ∧ ∀ i, F.right i = l ∧ F.left i = l := by
  have h1 : F.left 0 = l := F.zero.symm.trans F.right_last
  refine ⟨h1.symm.trans F.left_last, fun i => ?_⟩
  obtain rfl : i = 0 := Fin.ext (by omega)
  exact ⟨F.right_last, h1⟩

end FiniteChain

/-! ### Inequalities for the numbers of chains -/

/-- Suppose that the pairs of a diagram `ν ∈ A` and an element of `X ν` are mapped injectively to elements of `Y`, and
that the elements of `X ν` with the property `P` are mapped to elements of `Y` with the property `Q`. Then the sum of
the numbers of the elements with the property `P` is at most the number of the elements with the property `Q`. -/
private theorem sum_card_le_card {A : Finset YoungDiagram} {X : YoungDiagram → Type*} {Y : Type*}
    (f : ∀ ν ∈ A, X ν → Y) (hf : ∀ ν hν x ν' hν' x', f ν hν x = f ν' hν' x' → (⟨ν, x⟩ : Σ ν, X ν) = ⟨ν', x'⟩)
    {P : ∀ ν, X ν → Prop} {Q : Y → Prop} [Finite {y // Q y}] (h : ∀ ν hν x, P ν x → Q (f ν hν x)) :
    ∑ ν ∈ A, Nat.card {x : X ν // P ν x} ≤ Nat.card {y // Q y} := by
  let g : (Σ ν : A, {x : X ν // P ν x}) → {y // Q y} := fun x => ⟨f x.1 x.1.2 x.2.1, h _ _ _ x.2.2⟩
  have hg : Function.Injective g := by
    rintro ⟨⟨ν, hν⟩, x, hx⟩ ⟨⟨ν', hν'⟩, x', hx'⟩ e
    obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.mp (hf ν hν x ν' hν' x' (congrArg Subtype.val e))
    obtain rfl := eq_of_heq e
    rfl
  have (ν : A) : Finite {x : X ν // P ν x} :=
    Finite.of_injective (fun x => g ⟨ν, x⟩) fun _ _ e => eq_of_heq (Sigma.mk.inj_iff.mp (hg e)).2
  rw [← sum_coe_sort, ← Nat.card_sigma]
  exact Nat.card_le_card_of_injective g hg

namespace FiniteChain

variable {L M n w : ℕ} {A : Finset YoungDiagram}

/-- **One more step on the right.** Let `A` be a finite set of Young diagrams `ν` such that `ν/l` is a horizontal strip.
The number of the finite chains from `l` to `m` with `D + 1` steps on the right of the weight `w` is at least the sum
over `ν ∈ A` of the numbers of the finite chains from `ν` to `m` with `D` steps on the right of the weight
`w - (D + 1) |ν/l|`. All chains are subject to the condition that the cell `(M, L)` does not belong to `s_n`. -/
theorem sum_card_snocRight_le (hA : ∀ ν ∈ A, IsHorizontalStrip l ν) (hE : n ≤ E) :
    ∑ ν ∈ A, Nat.card {F : FiniteChain ν m D E //
        F.weight + (D + 1) * (ν.card - l.card) = w ∧ (M, L) ∉ F.left ⟨n, Nat.lt_succ_of_le hE⟩} ≤
      Nat.card {F : FiniteChain l m (D + 1) E // F.weight = w ∧ (M, L) ∉ F.left ⟨n, Nat.lt_succ_of_le hE⟩} :=
  sum_card_le_card (X := fun ν => FiniteChain ν m D E) (fun ν hν F => F.snocRight (hA ν hν))
    (fun _ _ _ _ _ _ => snocRight_injective)
    fun ν hν F h => ⟨(F.weight_snocRight (hA ν hν)).trans h.1, h.2⟩

/-- **One more step on the left.** Let `A` be a finite set of Young diagrams `ν` such that `ν/m` is a horizontal strip.
The number of the finite chains from `l` to `m` with `E + 1` steps on the left of the weight `w` is at least the sum
over `ν ∈ A` of the numbers of the finite chains from `l` to `ν` with `E` steps on the left of the weight
`w - E |ν/m|`. All chains are subject to the condition that the cell `(M, L)` does not belong to `s_n`, `n ≤ E`. -/
theorem sum_card_snocLeft_le (hA : ∀ ν ∈ A, IsHorizontalStrip m ν) (hE : n ≤ E) :
    ∑ ν ∈ A, Nat.card {F : FiniteChain l ν D E //
        F.weight + E * (ν.card - m.card) = w ∧ (M, L) ∉ F.left ⟨n, Nat.lt_succ_of_le hE⟩} ≤
      Nat.card {F : FiniteChain l m D (E + 1) //
        F.weight = w ∧ (M, L) ∉ F.left ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_of_le hE)⟩} :=
  sum_card_le_card (X := fun ν => FiniteChain l ν D E) (fun ν hν F => F.snocLeft (hA ν hν))
    (fun _ _ _ _ _ _ => snocLeft_injective)
    fun ν hν F h => ⟨(F.weight_snocLeft (hA ν hν)).trans h.1, by rw [F.left_snocLeft]; exact h.2⟩

/-- **One more step at the beginning**, for chains without steps on the right. Let `A` be a finite set of Young diagrams
`ν` such that `l/ν` is a horizontal strip. The number of the finite chains `l = s_0 ⊇ s_1 ⊇ ⋯ ⊇ s_{E+1} = m` of the
weight `w` such that the cell `(M, L)` does not belong to `s_{n+1}` is at least the sum over `ν ∈ A` of the numbers of
the finite chains `ν = s_0 ⊇ s_1 ⊇ ⋯ ⊇ s_E = m` of the weight `w - (|ν| - |m|)` such that `(M, L)` does not belong to
`s_n`. -/
theorem sum_card_consLeft_le (hA : ∀ ν ∈ A, IsHorizontalStrip ν l) (hE : n ≤ E) :
    ∑ ν ∈ A, Nat.card {F : FiniteChain ν m 0 E //
        F.weight + (ν.card - m.card) = w ∧ (M, L) ∉ F.left ⟨n, Nat.lt_succ_of_le hE⟩} ≤
      Nat.card {F : FiniteChain l m 0 (E + 1) //
        F.weight = w ∧ (M, L) ∉ F.left ⟨n + 1, Nat.succ_lt_succ (Nat.lt_succ_of_le hE)⟩} :=
  sum_card_le_card (X := fun ν => FiniteChain ν m 0 E) (fun ν hν F => F.consLeft (hA ν hν))
    (fun _ _ _ _ _ _ => consLeft_injective)
    fun ν hν F h => ⟨(F.weight_consLeft (hA ν hν)).trans h.1, h.2⟩

/-- **The chain without steps.** If the cell `(M, L)` does not belong to `l`, then there is exactly one finite chain
from `l` to `l` with `D = E = 0`. Its weight is zero. -/
theorem card_const (h : (M, L) ∉ l) :
    Nat.card {F : FiniteChain l l 0 0 // F.weight = 0 ∧ (M, L) ∉ F.left ⟨0, Nat.one_pos⟩} = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun F F' => Subtype.ext (FiniteChain.ext (funext fun i => ?_) (funext fun i => ?_))⟩,
    ⟨const l, by simp [weight], h⟩⟩
  · rw [(F.1.eq_const.2 i).1, (F'.1.eq_const.2 i).1]
  · rw [(F.1.eq_const.2 i).2, (F'.1.eq_const.2 i).2]

end FiniteChain

end W1Infinity
