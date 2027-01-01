module

public import W1Infinity.Boxes.Flow.BiChains
public import W1Infinity.Boxes.Counting.SlicesCount

/-!
# Finite chains of horizontal strips with one more step

Let `N(l, m, D, E, n; w)` be the number of the finite chains

    l = r_D ⊆ ⋯ ⊆ r_1 ⊆ r_0 = s_0 ⊇ s_1 ⊇ ⋯ ⊇ s_E = m

of horizontal strips of the weight `w = ∑_{i < D} (i + 1) |r_i/r_{i+1}| + ∑_{i < E} i |s_i/s_{i+1}|` such that a given
cell `(M, L)` does not belong to `s_n` (`W1Infinity.Boxes.Counting.SlicesCount`). This file compares these numbers with
those for the chains with one step less. The inequalities are made for proofs by induction that a dimension is at most
`N(l, m, D, E, n; w)`. In all of them `A` is a finite set of Young diagrams.

* `FiniteChain.sum_card_snocRight_le`: `∑_{ν ∈ A} N(ν, m, D, E, n; w - (D + 1) |ν/l|) ≤ N(l, m, D + 1, E, n; w)`, if
  `ν/l` is a horizontal strip for all `ν ∈ A`.
* `FiniteChain.sum_card_snocLeft_le`: `∑_{ν ∈ A} N(l, ν, D, E, n; w - E |ν/m|) ≤ N(l, m, D, E + 1, n; w)`, if `ν/m` is
  a horizontal strip for all `ν ∈ A`.
* `FiniteChain.sum_card_consLeft_le`: `∑_{ν ∈ A} N(ν, m, 0, E, n; w - (|ν| - |m|)) ≤ N(l, m, 0, E + 1, n + 1; w)`, if
  `l/ν` is a horizontal strip for all `ν ∈ A`.
* `FiniteChain.card_const`: `N(l, l, 0, 0, 0; 0) = 1`, if the cell `(M, L)` does not belong to `l`.
* `finiteChainEquiv`: the finite chains are the two-sided chains (`BiChain`) with `G = G' = ∅`. The two sides are
  exchanged.

*Proof.* One adds the step `r_{D+1} = l` (`BiChain.snocLeft`), or the step `s_{E+1} = m` (`BiChain.snocRight`), or, for
`D = 0`, a new first diagram `l` (`FiniteChain.consLeft`). The result determines `ν` and the original chain. In the
third case the coefficients of the old steps in the weight increase by one, and the sum of the numbers `|s_i/s_{i+1}|`
over the old steps is `|ν| - |m|`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools Finset

variable {l m ν : YoungDiagram} {D E : ℕ}

/-! ### One more step -/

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

/-- **A finite chain as a two-sided chain** with `G = G' = ∅`. The two sides are exchanged: the diagrams `s_0, …, s_E`
form the field `right`, and the diagrams `r_0, …, r_D` the field `left`. -/
def finiteChainEquiv (l m : YoungDiagram) (D E : ℕ) : FiniteChain l m D E ≃ BiChain ∅ ∅ m l E D where
  toFun F := ⟨F.left, F.right, F.zero.symm, F.left_last, F.right_last, fun _ h => absurd h (notMem_empty _),
    fun i _ => F.strip_left i, fun _ h => absurd h (notMem_empty _), fun i _ => F.strip_right i⟩
  invFun F := ⟨F.left, F.right, F.zero.symm, F.left_last, F.right_last, fun i => F.strip_left i (notMem_empty _),
    fun i => F.strip_up i (notMem_empty _)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The two-sided chain of a finite chain has the same weight. -/
theorem weight_finiteChainEquiv (F : FiniteChain l m D E) : (finiteChainEquiv l m D E F).weight = F.weight := by
  rw [BiChain.weight, FiniteChain.weight, add_comm, Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
  refine congrArg₂ _ (sum_congr rfl fun i _ => ?_) (sum_congr rfl fun i _ => ?_)
  · push_cast [Nat.cast_sub (F.strip_right i).card_le]
    rfl
  · push_cast [Nat.cast_sub (F.strip_left i).card_le]
    rfl

namespace FiniteChain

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
def const (l : YoungDiagram) : FiniteChain l l 0 0 := (finiteChainEquiv l l 0 0).symm (.const ∅ ∅ l)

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
  sum_card_le_card (X := fun ν => FiniteChain ν m D E) (fun ν hν F => (finiteChainEquiv l m (D + 1) E).symm
      ((finiteChainEquiv ν m D E F).snocLeft (fun h => absurd h (notMem_empty D)) fun _ => hA ν hν))
    (fun ν hν F ν' hν' F' e => by
      obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.mp (BiChain.snocLeft_injective ((finiteChainEquiv _ _ _ _).symm.injective e))
      rw [(finiteChainEquiv _ _ _ _).injective (eq_of_heq h)])
    fun ν hν F h => ⟨by
      rw [← h.1]
      zify [(hA ν hν).card_le]
      rw [← weight_finiteChainEquiv, ← weight_finiteChainEquiv, Equiv.apply_symm_apply, BiChain.weight_snocLeft], h.2⟩

/-- **One more step on the left.** Let `A` be a finite set of Young diagrams `ν` such that `ν/m` is a horizontal strip.
The number of the finite chains from `l` to `m` with `E + 1` steps on the left of the weight `w` is at least the sum
over `ν ∈ A` of the numbers of the finite chains from `l` to `ν` with `E` steps on the left of the weight
`w - E |ν/m|`. All chains are subject to the condition that the cell `(M, L)` does not belong to `s_n`, `n ≤ E`. -/
theorem sum_card_snocLeft_le (hA : ∀ ν ∈ A, IsHorizontalStrip m ν) (hE : n ≤ E) :
    ∑ ν ∈ A, Nat.card {F : FiniteChain l ν D E //
        F.weight + E * (ν.card - m.card) = w ∧ (M, L) ∉ F.left ⟨n, Nat.lt_succ_of_le hE⟩} ≤
      Nat.card {F : FiniteChain l m D (E + 1) //
        F.weight = w ∧ (M, L) ∉ F.left ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_of_le hE)⟩} :=
  sum_card_le_card (X := fun ν => FiniteChain l ν D E) (fun ν hν F => (finiteChainEquiv l m D (E + 1)).symm
      ((finiteChainEquiv l ν D E F).snocRight (fun h => absurd h (notMem_empty E)) fun _ => hA ν hν))
    (fun ν hν F ν' hν' F' e => by
      obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.mp (BiChain.snocRight_injective ((finiteChainEquiv _ _ _ _).symm.injective e))
      rw [(finiteChainEquiv _ _ _ _).injective (eq_of_heq h)])
    fun ν hν F h => ⟨by
      rw [← h.1]
      zify [(hA ν hν).card_le]
      rw [← weight_finiteChainEquiv, ← weight_finiteChainEquiv, Equiv.apply_symm_apply, BiChain.weight_snocRight],
      (congrArg ((M, L) ∉ ·) (Fin.snoc_castSucc (α := fun _ => YoungDiagram) m F.left ⟨n, _⟩)).mpr h.2⟩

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
