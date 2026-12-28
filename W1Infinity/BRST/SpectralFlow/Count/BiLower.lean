module

public import W1Infinity.BRST.SpectralFlow.Count.BiCount
public import W1Infinity.BRST.SpectralFlow.Count.BiNonzero
public import W1Infinity.BRST.SpectralFlow.Count.LowerSteps
public import W1Infinity.Boxes.BiSlices
public import W1Infinity.BRST.Representations.GlPieriExists

import Mathlib.Algebra.CharP.Algebra

/-!
# The lower bound of the two-sided table at the weight of the legs

Let `ν` be a Young diagram with at most `n` columns, so that no cell of `ν` lies on the diagonal `n`, that is
`exitRow ν n = 0`, let `ρ` be a representation of `𝔤𝔩(N|L)` of contravariant type `λ`, and `σ` one of `𝔤𝔩(M|L)` of
contravariant type `μ`, `N = M + n`. The upper bound of `BiCount` (`finrank_biMaps_le`) says that the equivariant maps
of the two-sided table of the weight `w_Λ + d` are not more numerous than the plane partitions with the legs `ν`, `λ`,
`μᵗ` that avoid the box `(L, M, N)` and have `d` boxes outside of the legs, where `w_Λ = biLegsWeight ν n λ μ`. This
file proves the lower bound for every two-sided chain whose diagram `r_0` does not contain the cell `(M, L)`, and so the
equality at `d = 0`.

* `BiChain.extend`: a two-sided chain can be continued by steps that do not change the diagram, without changing its
  weight and its diagram `r_0`. So the number `D` of the steps on the side of `λ` can be as large as one wants.
* `exists_biChain_legs`: **the chain of the legs.** If the box `(L, M, N)` does not belong to the legs, there is a
  two-sided chain of the weight `w_Λ` whose diagram `r_0` does not contain the cell `(M, L)`, with `D` larger than all
  gaps. It is the chain of the slices of the legs: the plane partition without boxes outside of the legs
  (`BiChain.exists_toSkewPartition_eq` with `T = ∅`).
* `BiChain.initRight`, `BiChain.initLeft`: a chain without its last step on one side, and the weights
  (`BiChain.weight_initRight`, `BiChain.weight_initLeft`).
* `BiChain.notMem_right`, `BiChain.left_le`: **the hooks along a chain.** If the cell `(a, b)` does not belong to `r_0`,
  then `(a + #{s : γ_s < w}, b)` does not belong to `r_w`; and the diagrams on the side of `μ` are contained in `s_0`,
  if all steps on this side make the diagram smaller.
* `ne_bot_leftRows`, `ne_bot_cols`: **the lower bound with the aligned letters**, the converse of `dimLE_leftRows` and
  `dimLE_cols` for `k = 0`: every two-sided chain whose diagram `r_0` does not contain the cell `(M, L)` gives a nonzero
  equivariant map of its weight with the letters `lowModes` of the modes adapted to the flow.
* `BiChain.biMaps_ne_bot`: **every two-sided chain with `(M, L) ∉ r_0` gives a nonzero equivariant map of the
  two-sided table of its weight.**
* `biMaps_legs_ne_bot`, `finrank_biMaps_legs`: **the space of the equivariant maps of the weight of the legs has the
  dimension one**, if the box does not belong to the legs: the chain of the legs gives a nonzero map, and the upper
  bound gives at most one, because the only plane partition without boxes outside of the legs is the empty one.

*Proof of `BiChain.biMaps_ne_bot`.* First the chain is continued by steps that do not change the diagram until `D` is
larger than all gaps (`BiChain.extend`). Then the induction of `dimLE_biMaps` (`dimLE_cols` on the side of `μ`,
`dimLE_leftRows` on the side of `λ`) is run in the same order, with a nonzero map instead of a bound at every step
(`LowerSteps`):

* at the end, `r_0 = s_0`, Schur's lemma gives a nonzero equivariant map without letters (`ne_bot_base`);
* a step `r_{w+1} ⊆ r_w` at a mode `w` that is not a gap (letters `x_a`, `t_s` of one mode): by the existence half of
  the Pieri rule the representation of type `r_w` is a summand of `X ⊗ Sym^j(V_S^*)`, and the letters of the block are
  multiplied in (`ne_bot_rowStep`);
* a step `r_w ⊆ r_{w+1}` at a gap `w = γ_s`: by the existence half of the branching rule the representation of type
  `r_w` of `𝔤𝔩(S ∖ s)` is a summand of the restriction (`ne_bot_branchStep`);
* a step `s_{i+1} ⊆ s_i` on the side of `μ` (letters `y_a` of one mode): the representation of type `s_i` is a summand
  of `Sym^b(V)^* ⊗ Y`, and the inverse of the transposition and the multiplication by the letters give the map
  (`ne_bot_colStep`);
* the hooks: the diagrams of the chain belong to the hooks of the index sets of the steps (`BiChain.notMem_right`),
  which the existence halves of the Pieri and the branching rule require;
* at the beginning the letters `t_s₍₋w₋₁₎` of the aligned modes are renamed into the letters `t_s₍₋(w-γ_s)₎` of the
  table (`lineShift`), and the bases of `ρ` and `σ` are numbered (`IsContravariant.exists_fin_basis`).
-/

@[expose] public section

noncomputable section

universe u

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE GlRep
open scoped TensorProduct

/-! ### Chains with more steps -/

section Extend

variable {G G' : Finset ℕ} {l m : YoungDiagram} {D E : ℕ}

/-- **A two-sided chain with more steps on the side of `l`**: the new steps `r_{D+1} = ⋯ = r_{D'} = l` do not change
the diagram. The weight and the diagram `r_0` do not change. -/
theorem BiChain.extend (F : BiChain G G' l m D E) (D' : ℕ) (hD : D ≤ D') :
    ∃ F' : BiChain G G' l m D' E, F'.weight = F.weight ∧ F'.right 0 = F.right 0 := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hD
  induction c with
  | zero => exact ⟨F, rfl, rfl⟩
  | succ c ih =>
    obtain ⟨F', h1, h2⟩ := ih (Nat.le_add_right D c)
    refine ⟨F'.snocRight (fun _ => IsHorizontalStrip.refl l) fun _ => IsHorizontalStrip.refl l, ?_, ?_⟩
    · rw [BiChain.weight_snocRight, h1, sub_self, mul_zero, add_zero]
    · rw [BiChain.right_snocRight, h2]

end Extend

/-! ### The last steps of a chain, and the hooks along a chain -/

section Steps

variable {G G' : Finset ℕ} {l m : YoungDiagram} {D E : ℕ}

/-- **A chain without its last step on the side of `l`**: the chain `r_D, …, r_0 = s_0, …, s_E`, with `r_D` in the
place of `l`. -/
def _root_.W1Infinity.BiChain.initRight (F : BiChain G G' l m (D + 1) E) :
    BiChain G G' (F.right (Fin.last D).castSucc) m D E where
  right w := F.right w.castSucc
  left := F.left
  zero := F.zero
  right_last := rfl
  left_last := F.left_last
  strip_down w hw := by simpa only [Fin.succ_castSucc] using F.strip_down w.castSucc hw
  strip_up w hw := by simpa only [Fin.succ_castSucc] using F.strip_up w.castSucc hw
  strip_left_up := F.strip_left_up
  strip_left := F.strip_left

/-- The last step on the side of `l` contributes `D (|r_D| - |l|)` to the weight. -/
theorem _root_.W1Infinity.BiChain.weight_initRight (F : BiChain G G' l m (D + 1) E) :
    F.weight = F.initRight.weight + D * (((F.right (Fin.last D).castSucc).card : ℤ) - l.card) := by
  rw [BiChain.weight, BiChain.weight, Fin.sum_univ_castSucc, add_right_comm]
  simp only [BiChain.initRight, Fin.succ_castSucc, Fin.val_castSucc, Fin.val_last, Fin.succ_last, F.right_last]

/-- **A chain without its last step on the side of `m`**: the chain `r_D, …, r_0 = s_0, …, s_E`, with `s_E` in the
place of `m`. -/
def _root_.W1Infinity.BiChain.initLeft (F : BiChain G G' l m D (E + 1)) :
    BiChain G G' l (F.left (Fin.last E).castSucc) D E where
  right := F.right
  left i := F.left i.castSucc
  zero := F.zero
  right_last := F.right_last
  left_last := rfl
  strip_down := F.strip_down
  strip_up := F.strip_up
  strip_left_up i hi := by simpa only [Fin.succ_castSucc] using F.strip_left_up i.castSucc hi
  strip_left i hi := by simpa only [Fin.succ_castSucc] using F.strip_left i.castSucc hi

/-- The last step on the side of `m` contributes `(E + 1) (|s_E| - |m|)` to the weight. -/
theorem _root_.W1Infinity.BiChain.weight_initLeft (F : BiChain G G' l m D (E + 1)) :
    F.weight = F.initLeft.weight + (E + 1) * (((F.left (Fin.last E).castSucc).card : ℤ) - m.card) := by
  rw [BiChain.weight, BiChain.weight, Fin.sum_univ_castSucc (n := E), add_assoc]
  simp only [BiChain.initLeft, Fin.succ_castSucc, Fin.val_castSucc, Fin.val_last, Fin.succ_last, F.left_last]

/-- The diagram `r_0` does not change if the last step on the side of `m` is removed. -/
theorem _root_.W1Infinity.BiChain.right_initLeft (F : BiChain G G' l m D (E + 1)) :
    F.initLeft.right 0 = F.right 0 := rfl

/-- **The diagrams on the side of `m` are contained in `s_0`**, if all steps on this side make the diagram smaller. -/
theorem _root_.W1Infinity.BiChain.left_le (hG' : ∀ i, i ∉ G') (F : BiChain G G' l m D E) (i : Fin (E + 1)) :
    F.left i ≤ F.left 0 := by
  induction i using Fin.induction with
  | zero => exact le_rfl
  | succ i ih => exact (F.strip_left i (hG' i)).1.trans ih

variable {n : ℕ} {g : Fin n → ℕ}

/-- The number of the gaps smaller than `w + 1` is the number of the gaps smaller than `w`, plus one if `w` is a gap. -/
theorem card_gap_lt_succ (hg : Monotone g) (w : ℕ) :
    (Finset.univ.filter fun s => gap g s < w + 1).card =
      (Finset.univ.filter fun s => gap g s < w).card + if w ∈ gaps g then 1 else 0 := by
  have h1 : (Finset.univ.filter fun s => gap g s < w + 1) =
      (Finset.univ.filter fun s => gap g s < w) ∪ Finset.univ.filter fun s => gap g s = w := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    omega
  have h2 : Disjoint (Finset.univ.filter fun s => gap g s < w) (Finset.univ.filter fun s => gap g s = w) := by
    rw [Finset.disjoint_filter]
    intro s _ h
    omega
  rw [h1, Finset.card_union_of_disjoint h2]
  congr 1
  split_ifs with h
  · -- the gaps are different, so `w` is the gap of exactly one row
    obtain ⟨s, hs⟩ := mem_gaps.mp h
    refine Finset.card_eq_one.mpr ⟨s, Finset.ext fun s' => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h' => (gap_strictMono hg).injective (h'.trans hs.symm), fun h' => h' ▸ hs⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun s _ h' => h (mem_gaps.mpr ⟨s, h'⟩)

/-- **The hooks along a chain.** Let `g` be monotone, and let the cell `(a, b)` not belong to the diagram `r_0` of a
two-sided chain for the gaps of `g`. Then the cell `(a + #{s : γ_s < w}, b)` does not belong to `r_w`: at a gap the
diagram grows by a horizontal strip, which cannot contain the cell below a cell that is missing, and otherwise it
becomes smaller. -/
theorem _root_.W1Infinity.BiChain.notMem_right (hg : Monotone g) (F : BiChain (gaps g) G' l m D E) {a b : ℕ}
    (h : (a, b) ∉ F.right 0) (w : Fin (D + 1)) :
    (a + (Finset.univ.filter fun s => gap g s < (w : ℕ)).card, b) ∉ F.right w := by
  induction w using Fin.induction with
  | zero =>
    have h1 : (Finset.univ.filter fun s => gap g s < ((0 : Fin (D + 1)) : ℕ)).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun s _ => Nat.not_lt_zero _)
    rwa [h1, add_zero]
  | succ w ih =>
    rw [Fin.val_castSucc] at ih
    rw [Fin.val_succ, card_gap_lt_succ hg]
    by_cases hw : (w : ℕ) ∈ gaps g
    · rw [ite_eq_left hw, ← add_assoc]
      exact fun h1 => ih ((isHorizontalStrip_iff_mem.mp (F.strip_down w hw)).2 _ _ h1)
    · rw [ite_eq_right hw, add_zero]
      exact fun h1 => ih ((F.strip_up w hw).1 h1)

end Steps

/-! ### The chain of the legs -/

section Legs

variable {ν l m : YoungDiagram} {n : ℕ}

/-- **The chain of the legs.** Let `exitRow ν n = 0`, and let the box `(L, M, M + n)` not belong to the legs `ν`, `l`,
`mᵗ`. For every `D₀` there is a two-sided chain for the gaps of the two flows of `ν`, with at least `D₀` steps on the
side of `l`, whose weight is the weight of the legs and whose diagram `r_0` does not contain the cell `(M, L)`. It is
the chain of the slices of the legs, the plane partition without boxes outside of the legs. -/
theorem exists_biChain_legs (hk : exitRow ν n = 0) {L M : ℕ}
    (hN : ![L, M, M + n] ∉ (legs ![ν, l, m.transpose]).boxes) (D₀ : ℕ) :
    ∃ (D E : ℕ) (F : BiChain (gaps (leftFlow ν n 0)) (gaps (rightFlow ν n 0)) l m D E),
      D₀ ≤ D ∧ F.weight = biLegsWeight ν n l m ∧ (M, L) ∉ F.right 0 := by
  have hG := isBiGaps_flows hk
  obtain ⟨D, E, F, hF⟩ := BiChain.exists_toSkewPartition_eq hG (∅ : SkewPartition (legs ![ν, l, m.transpose]))
  obtain ⟨F', h1, h2⟩ := BiChain.extend F (max D D₀) (le_max_left D D₀)
  refine ⟨max D D₀, E, F', le_max_right D D₀, ?_, ?_⟩
  · -- the plane partition without boxes outside of the legs has the size zero
    have h3 := F.size_toSkewPartition_add hG
    rw [hF] at h3
    change ((∅ : Finset Box).card : ℤ) + _ = _ at h3
    rw [Finset.card_empty, Nat.cast_zero, zero_add] at h3
    rw [h1, h3]
  · -- the cell `(M, L)` of `r_0` would give the box `(L, M, M + n)`
    rw [h2]
    intro h
    have h3 := (F.mem_toSkewPartition_iff hG hk (L := L) (M' := M)).mpr h
    rw [hF, zero_add] at h3
    refine hN ?_
    rcases (SkewPartition.mem_toBoxSet).mp h3 with h4 | h4
    · exact h4
    · exact absurd h4 (Finset.notMem_empty _)

end Legs

/-! ### The lower bound with the aligned letters -/

section Aligned

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type u} [Fintype I] [DecidableEq I] {p : I → Parity} {n : ℕ}
  {g : Fin n → ℕ}

variable (I) in
/-- **The letters of the lower bound**, with the modes adapted to the flow: `t_s₍₋w₋₁₎` with `γ_s < w < D` and
`x_a₍₋w₋₁₎` with `w < D`, where `w` is not a gap, and `y_a₍₋ᵢ₎` with `1 ≤ i ≤ E`. For `E = 0` these are the letters
`leftModes I g D`. -/
def lowModes (g : Fin n → ℕ) (D E : ℕ) : Set ((Fin n ⊕ (I ⊕ I)) × ℤ) := {x | x.2 < 0 ∧
  Sum.elim (fun s => (gap g s : ℤ) < -x.2 - 1 ∧ -x.2 - 1 < D ∧ ∀ r, -x.2 - 1 ≠ gap g r)
    (Sum.elim (fun _ => -x.2 - 1 < D ∧ ∀ r, -x.2 - 1 ≠ gap g r) fun _ => -x.2 ≤ E) x.1}

omit [Fintype I] [DecidableEq I] in
/-- The letters of the left block are letters of the lower bound. -/
theorem leftModes_subset_lowModes (D E : ℕ) : leftModes I g D ⊆ lowModes I g D E := by
  rintro ⟨s | a | a, i⟩ ⟨h1, h2⟩
  · exact ⟨h1, h2⟩
  · exact ⟨h1, h2⟩
  · exact h2.elim

omit [Fintype I] [DecidableEq I] in
/-- With one more mode of the letters `y_a` there are more letters. -/
theorem lowModes_mono (D E : ℕ) : lowModes I g D E ⊆ lowModes I g D (E + 1) := by
  rintro ⟨s | a | a, i⟩ ⟨h1, h2⟩
  · exact ⟨h1, h2⟩
  · exact ⟨h1, h2⟩
  · refine ⟨h1, ?_⟩
    change -i ≤ ((E + 1 : ℕ) : ℤ)
    have h3 : -i ≤ (E : ℤ) := h2
    push_cast
    omega

/-- **The numbers of the even and of the odd rows of a set of rows** that contains the rows of `I`: the rows of the
block are even. -/
theorem count_setPar {S : Finset (Row n I)} (hS : ∀ a, (.inr a : Row n I) ∈ S) :
    evenCount (setPar p S) = evenCount p + (Finset.univ.filter fun s => (.inl s : Row n I) ∈ S).card ∧
      oddCount (setPar p S) = oddCount p := by
  -- the set of rows is the union of the rows of the block in `S` and of the rows of `I`
  let e : S ≃ {s : Fin n // (.inl s : Row n I) ∈ S} ⊕ I :=
    { toFun := fun i => match i with
        | ⟨.inl s, h⟩ => .inl ⟨s, h⟩
        | ⟨.inr a, _⟩ => .inr a
      invFun := fun x => match x with
        | .inl s => ⟨.inl s.1, s.2⟩
        | .inr a => ⟨.inr a, hS a⟩
      left_inv := fun i => by rcases i with ⟨s | a, h⟩ <;> rfl
      right_inv := fun x => by rcases x with s | a <;> rfl }
  have he : ∀ i, setPar p S i = Sum.elim (fun _ => Parity.even) p (e i) := fun i => by
    rcases i with ⟨s | a, h⟩ <;> rfl
  have h1 := evenCount_comp_equiv e he
  have h2 := oddCount_comp_equiv e he
  rw [evenCount_sum, count_even.1, Fintype.card_subtype] at h1
  rw [oddCount_sum, count_even.2, zero_add] at h2
  exact ⟨h1.trans (add_comm _ _), h2⟩

/-- A diagram belongs to the hook of the rows `S = I ⊔ {s : γ_s < D}` if the cell `(M + #{s : γ_s < D}, L)` does not
belong to it, where `M` and `L` are the numbers of the even and of the odd indices of `I`. -/
theorem inHook_setPar {S : Finset (Row n I)} (hS : ∀ a, (.inr a : Row n I) ∈ S) {D : ℕ}
    (hSD : ∀ s, (.inl s : Row n I) ∈ S ↔ gap g s < D) {ν : YoungDiagram}
    (h : (evenCount p + (Finset.univ.filter fun s => gap g s < D).card, oddCount p) ∉ ν) :
    InHook (setPar p S) ν := by
  have h1 : (Finset.univ.filter fun s => (.inl s : Row n I) ∈ S) = Finset.univ.filter fun s => gap g s < D :=
    Finset.filter_congr fun s _ => hSD s
  obtain ⟨h2, h3⟩ := count_setPar (p := p) hS
  rw [h1] at h2
  change (evenCount (setPar p S), oddCount (setPar p S)) ∉ ν
  rwa [h2, h3]

/-- **The lower bound for the letters of the left block**, the converse of `dimLE_leftRows`. Let `S` be the set of the
rows of `I` and of the rows `s` of the block with `γ_s < D`, let `X` be a representation of `𝔤𝔩(S)` of contravariant
type `l`, and `σ` a representation of `𝔤𝔩(I)` of contravariant type `m`. For every two-sided chain
`l = r_D, …, r_0 = s_0 = m` for the gaps of `g` such that the cell `(M + #{s : γ_s < w}, L)` does not belong to `r_w`
for all `w`, there is a nonzero equivariant map of the weight of the chain from `σ` to `X ⊗ F` with letters in
`leftModes I g D`. -/
theorem ne_bot_leftRows (hg : Monotone g) (G' : Finset ℕ) {m : YoungDiagram} {d' : ℕ} {σ : GlRep K p (Fin d')}
    (hσ : σ.IsContravariant m) (D : ℕ) : ∀ {S : Finset (Row n I)} (hS : ∀ a, (.inr a : Row n I) ∈ S),
      (∀ s, (.inl s : Row n I) ∈ S ↔ gap g s < D) → ∀ {d : ℕ} {X : GlRep K (setPar p S) (Fin d)} {l : YoungDiagram},
      X.IsContravariant l → ∀ F : BiChain (gaps g) G' l m D 0,
      (∀ w : Fin (D + 1),
        (evenCount p + (Finset.univ.filter fun s => gap g s < (w : ℕ)).card, oddCount p) ∉ F.right w) →
      weightMaps (lineOp n (setInner hS X)) (modeEnergy n p (flowAligned g 0) (gapWeight (fun i => rowGap I g i.1) X))
        (tensorIn _ (letterSpan (commOPE K (linePar n p)) (leftModes I g D))) σ F.weight ≠ ⊥ := by
  have : CharZero K := algebraRat.charZero K
  induction D with
  | zero =>
    intro S hS hSD d X l hX F _
    -- there are no rows of the block, the chain has no steps, and Schur's lemma gives the map
    have h1 : ∀ s, (.inl s : Row n I) ∉ S := fun s h => Nat.not_lt_zero _ ((hSD s).mp h)
    have hb : Function.Bijective (innerRow hS) := by
      refine ⟨innerRow_injective hS, ?_⟩
      rintro ⟨s | a, hi⟩
      · exact absurd hi (h1 s)
      · exact ⟨a, rfl⟩
    have hX' : (setInner hS X).IsContravariant l := hX.relabel (Equiv.ofBijective (innerRow hS) hb) fun _ => rfl
    have hlm : l = m := F.right_last.symm.trans (F.zero.trans F.left_last)
    have hw : F.weight = 0 := by simp [BiChain.weight]
    have hk : ∀ j, gapWeight (fun i : S => rowGap I g i.1) X j = 0 := fun j => Finset.sum_eq_zero fun i _ => by
      obtain ⟨s | a, hi⟩ := i
      · exact absurd hi (h1 s)
      · exact zero_mul _
    rw [hw]
    subst hlm
    exact Hook.ne_bot_base hX' hσ hk _
  | succ D ih =>
    intro S hS hSD d X l hX F hF
    -- the diagram `r_D` and the hook of its set of rows
    have hw := F.weight_initRight
    have hν : (evenCount p + (Finset.univ.filter fun s => gap g s < D).card, oddCount p) ∉
        F.right (Fin.last D).castSucc := hF (Fin.last D).castSucc
    by_cases hDG : D ∈ gaps g
    · -- the number `D` is a gap: the corresponding row is removed
      obtain ⟨s, hs⟩ := mem_gaps.mp hDG
      have hsS : (.inl s : Row n I) ∈ S := (hSD s).mpr (by omega)
      have hS' : ∀ a, (.inr a : Row n I) ∈ S.erase (.inl s) := fun a =>
        Finset.mem_erase.mpr ⟨Sum.inr_ne_inl, hS a⟩
      have hSD' : ∀ r, (.inl r : Row n I) ∈ S.erase (.inl s) ↔ gap g r < D := fun r => by
        rw [Finset.mem_erase, hSD, Nat.lt_succ_iff, lt_iff_le_and_ne, and_comm]
        refine and_congr_right fun _ => not_congr ⟨fun h => ?_, fun h => ?_⟩
        · rw [Sum.inl_injective h, hs]
        · rw [(gap_strictMono hg).injective (h.trans hs.symm)]
      have hνl : IsHorizontalStrip (F.right (Fin.last D).castSucc) l := by
        simpa only [Fin.succ_last, F.right_last] using F.strip_down (Fin.last D) hDG
      refine Hook.ne_bot_branchStep hS hS' hX (rowGap I g) hsS (fun i => Finset.mem_erase) hνl
        (inHook_setPar hS' hSD' hν) (fun d' X' hX' => ?_)
      have h2 := ih hS' hSD' hX' F.initRight (fun w => hF w.castSucc)
      have h3 : F.weight + rowGap I g (.inl s) * ((l.card : ℤ) - (F.right (Fin.last D).castSucc).card) =
          F.initRight.weight := by
        have h4 : rowGap I g (.inl s) = (D : ℤ) := by
          change (g s : ℤ) + (s : ℕ) = D
          rw [← hs]
          rfl
        rw [hw, h4]
        ring
      rw [h3]
      exact ne_bot_of_le_ne_bot h2 (weightMaps_mono fun x hx => ⟨hx.1, by
        obtain ⟨r | a | a, i⟩ := x
        · obtain ⟨h5, h6, h7⟩ := hx.2
          exact ⟨h5, by push_cast; omega, h7⟩
        · obtain ⟨h5, h6⟩ := hx.2
          exact ⟨by push_cast; omega, h6⟩
        · exact hx.2⟩)
    · -- the number `D` is not a gap: the letters `x_a`, `t_s` with the mode `-(D + 1)` are absorbed
      have hSD' : ∀ s, (.inl s : Row n I) ∈ S ↔ gap g s < D := fun s => by
        rw [hSD, Nat.lt_succ_iff, lt_iff_le_and_ne]
        exact ⟨fun h => ⟨h, fun h' => hDG (mem_gaps.mpr ⟨s, h'⟩)⟩, fun h => h.1⟩
      have hlν : IsHorizontalStrip l (F.right (Fin.last D).castSucc) := by
        simpa only [Fin.succ_last, F.right_last] using F.strip_up (Fin.last D) hDG
      refine Hook.ne_bot_rowStep hS hX (rowGap I g) (P := leftModes I g (D + 1)) (Q := leftModes I g D) (D := D)
        (m₀ := -((D : ℤ) + 1)) (by omega) (fun i _ => ?_)
        (fun x hx => ⟨hx.1, fun e i _ h => ?_⟩) (fun x hx => ⟨hx.1, ?_⟩) (fun i hi => ⟨by omega, ?_⟩) hlν
        (inHook_setPar hS hSD' hν) (fun d' X' hX' => ?_)
      · -- the weights of the letters of the block
        rcases i with s | a
        · change -(-((D : ℤ) + 1)) - 1 - ((g s + s : ℕ) : ℤ) = D - ((g s : ℤ) + (s : ℕ))
          push_cast
          ring
        · change -(-((D : ℤ) + 1)) - 1 = D - 0
          ring
      · -- the letters of `leftModes D` are not letters of the block
        obtain ⟨r | a | a, j⟩ := x
        · obtain ⟨-, h5, -⟩ := hx.2
          dsimp only at e h5
          omega
        · obtain ⟨h5, -⟩ := hx.2
          dsimp only at e h5
          omega
        · exact hx.2.elim
      · -- the letters of `leftModes D` are letters of `leftModes (D + 1)`
        obtain ⟨r | a | a, j⟩ := x
        · obtain ⟨h5, h6, h7⟩ := hx.2
          exact ⟨h5, by push_cast; omega, h7⟩
        · obtain ⟨h5, h6⟩ := hx.2
          exact ⟨by push_cast; omega, h6⟩
        · exact hx.2
      · -- the letters of the block are letters of `leftModes (D + 1)`
        rcases i with s | a
        · have h5 := (hSD s).mp hi
          refine ⟨?_, ?_, fun r h6 => hDG (mem_gaps.mpr ⟨r, ?_⟩)⟩
          · change ((gap g s : ℕ) : ℤ) < -(-((D : ℤ) + 1)) - 1
            have h6 : gap g s ≠ D := fun h7 => hDG (mem_gaps.mpr ⟨s, h7⟩)
            omega
          · change -(-((D : ℤ) + 1)) - 1 < ((D + 1 : ℕ) : ℤ)
            push_cast
            omega
          · change -(-((D : ℤ) + 1)) - 1 = ((gap g r : ℕ) : ℤ) at h6
            omega
        · refine ⟨?_, fun r h6 => hDG (mem_gaps.mpr ⟨r, ?_⟩)⟩
          · change -(-((D : ℤ) + 1)) - 1 < ((D + 1 : ℕ) : ℤ)
            push_cast
            omega
          · change -(-((D : ℤ) + 1)) - 1 = ((gap g r : ℕ) : ℤ) at h6
            omega
      · have h2 := ih hS hSD' hX' F.initRight (fun w => hF w.castSucc)
        have h3 : F.weight - D * (((F.right (Fin.last D).castSucc).card : ℤ) - l.card) = F.initRight.weight := by
          rw [hw]
          ring
        rwa [h3]

/-- **The lower bound with the aligned letters**, the converse of `dimLE_cols` for `k = 0`. Let `D` be larger than all
gaps of `g`, let `X` be a representation of `𝔤𝔩(N|L)` of contravariant type `l` with all rows, and let `Y` be a
representation of `𝔤𝔩(I)` of contravariant type `m`. For every two-sided chain `l = r_D, …, r_0 = s_0, …, s_E = m`
for the gaps of `g`, all of whose steps on the side of `m` make the diagram smaller, and whose diagram `r_0` does not
contain the cell `(M, L)`, there is a nonzero equivariant map of the weight of the chain from `Y` to `X ⊗ F` with
letters in `lowModes I g D E`. -/
theorem ne_bot_cols (hg : Monotone g) {G' : Finset ℕ} (hG' : ∀ i, i ∉ G') {D : ℕ} (hD : ∀ s, gap g s < D) {d : ℕ}
    {X : GlRep K (setPar p (Finset.univ : Finset (Row n I))) (Fin d)} {l : YoungDiagram} (hX : X.IsContravariant l)
    (E : ℕ) : ∀ {d' : ℕ} {Y : GlRep K p (Fin d')} {m : YoungDiagram}, Y.IsContravariant m →
      ∀ F : BiChain (gaps g) G' l m D E, (evenCount p, oddCount p) ∉ F.right 0 →
      weightMaps (lineOp n (setInner (fun a => Finset.mem_univ (Sum.inr a)) X))
        (modeEnergy n p (flowAligned g 0) (gapWeight (fun i => rowGap I g i.1) X))
        (tensorIn _ (letterSpan (commOPE K (linePar n p)) (lowModes I g D E))) Y F.weight ≠ ⊥ := by
  have : CharZero K := algebraRat.charZero K
  induction E with
  | zero =>
    intro d' Y m hY F hF
    exact ne_bot_of_le_ne_bot (ne_bot_leftRows hg G' hY D (fun a => Finset.mem_univ (Sum.inr a))
      (fun s => iff_of_true (Finset.mem_univ _) (hD s)) hX F (F.notMem_right hg hF))
        (weightMaps_mono (leftModes_subset_lowModes D 0))
  | succ E ih =>
    intro d' Y m hY F hF
    have hmν : IsHorizontalStrip m (F.left (Fin.last E).castSucc) := by
      simpa only [Fin.succ_last, F.left_last] using F.strip_left (Fin.last E) (hG' E)
    -- the diagram `s_E` is contained in `s_0 = r_0`, so it belongs to the hook
    have hν : InHook p (F.left (Fin.last E).castSucc) := fun h => hF (by rw [F.zero]; exact F.left_le hG' _ h)
    refine Hook.ne_bot_colStep (P := lowModes I g D (E + 1)) (Q := lowModes I g D E) (D := (E : ℤ) + 1)
      (m₀ := -((E : ℤ) + 1)) (by omega) (fun a => ?_)
      (fun x hx => ⟨hx.1, fun e a h => ?_⟩) (lowModes_mono D E) (fun a => ⟨by omega, ?_⟩) hY hmν hν
      (fun d'' Y' hY' => ?_)
    · change -(-((E : ℤ) + 1)) - ((0 : ℕ) : ℤ) = E + 1
      push_cast
      ring
    · -- the letters `y_a` of `lowModes D E` have modes `≥ -E`
      obtain ⟨r | b | b, j⟩ := x
      · exact Sum.inl_ne_inr h
      · exact Sum.inl_ne_inr (Sum.inr_injective h)
      · have h5 : -j ≤ (E : ℤ) := hx.2
        dsimp only at e
        omega
    · change -(-((E : ℤ) + 1)) ≤ ((E + 1 : ℕ) : ℤ)
      push_cast
      omega
    · have h2 := ih hY' F.initLeft hF
      have h3 : F.weight - ((E : ℤ) + 1) * (((F.left (Fin.last E).castSucc).card : ℤ) - m.card) =
          F.initLeft.weight := by
        rw [F.weight_initLeft]
        ring
      rwa [h3]

end Aligned

/-! ### The lower bound -/

section Lower

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type u} [Fintype I] [DecidableEq I] {p : I → Parity} {J J' : Type*}
  {ν : YoungDiagram} {n : ℕ} {ρ : GlRep K (rowParity (n := n + 0) p) J} {l : YoungDiagram}
  {σ : GlRep K (rowParity (n := 0) p) J'} {m : YoungDiagram}

/-- A two-sided chain with `D` larger than all gaps gives a nonzero equivariant map: `ne_bot_cols` (the induction of
`dimLE_biMaps` with a nonzero map at every step), followed by the renaming of the letters `t_s₍₋w₋₁₎` of the aligned
modes into the letters `t_s₍₋(w-γ_s)₎` of the table, and by the numbering of the bases of `ρ` and `σ`. -/
private theorem biMaps_ne_bot_of_lt (hρ : ρ.IsContravariant l) (hσ : σ.IsContravariant m) {D E : ℕ}
    (F : BiChain (gaps (leftFlow ν n 0)) (gaps (rightFlow ν n 0)) l m D E)
    (hD : ∀ s, gap (leftFlow ν n 0) s < D) (hF : (evenCount p, oddCount p) ∉ F.right 0) :
    biMaps (leftFlow ν n 0) (rightFlow ν n 0) ρ σ F.weight ≠ ⊥ := by
  have : CharZero K := algebraRat.charZero K
  have hg := monotone_leftFlow ν n 0
  -- there are no gaps on the side of `m`, so all steps on this side make the diagram smaller
  have hG' : ∀ i, i ∉ gaps (rightFlow ν n 0) := fun i h => by
    obtain ⟨r, -⟩ := mem_gaps.mp h
    exact r.elim0
  -- the bases of `ρ` and of the restriction of `σ` numbered by `0, …, d - 1`
  obtain ⟨d, ρ', e, he, hρ'⟩ := hρ.exists_fin_basis
  obtain ⟨d', Y, e', he', hY⟩ := (isContravariant_innerRep_zero.mpr hσ).exists_fin_basis
  let X : GlRep K (setPar p (Finset.univ : Finset (Row (n + 0) I))) (Fin d) := ρ'.restrict Subtype.val_injective
  have hX : X.IsContravariant l := hρ'.relabel (Equiv.subtypeUnivEquiv Finset.mem_univ) fun _ => rfl
  -- the nonzero map with the aligned letters
  obtain ⟨f, hf, hf0⟩ := (Submodule.ne_bot_iff _).mp (ne_bot_cols hg hG' hD hX E hY F hF)
  -- the renaming of the letters `t_s₍ᵢ₎` into `t_s₍ᵢ₊γ_s₊₁₎`
  have hδ : ∀ (a : Fin (n + 0) ⊕ (I ⊕ I)) (i : ℤ), i < 0 →
      lineMode (fun s i => i + gap (leftFlow ν n 0) s + 1) id id a i < 0 →
      biFreeDeg I (lineLetter (Fin.castAdd 0) a) (lineMode (fun s i => i + gap (leftFlow ν n 0) s + 1) id id a i) =
        flowAligned (leftFlow ν n 0) 0 a i := by
    rintro (s | a | a) i - -
    · change -(i + gap (leftFlow ν n 0) s + 1) = -i - 1 - gap (leftFlow ν n 0) s
      ring
    · rfl
    · change -i = -i - ((0 : ℕ) : ℤ)
      rw [Nat.cast_zero, sub_zero]
  have hPQ : ∀ x ∈ lowModes I (leftFlow ν n 0) D E,
      lineMode (fun s i => i + gap (leftFlow ν n 0) s + 1) id id x.1 x.2 < 0 →
      (lineLetter (Fin.castAdd 0) x.1, lineMode (fun s i => i + gap (leftFlow ν n 0) s + 1) id id x.1 x.2) ∈
        biModes I (leftFlow ν n 0) (rightFlow ν n 0) := by
    rintro ⟨s | a | a, i⟩ ⟨h5, h6⟩ h7
    · -- the letter `t_s₍ᵢ₎` with `γ_s < -i - 1` and `-i - 1` not a gap
      obtain ⟨-, -, h8⟩ := h6
      refine mem_biModes_castAdd.mpr ⟨h7, fun r h9 => h8 r ?_⟩
      change (gap (leftFlow ν n 0) s : ℤ) - (i + gap (leftFlow ν n 0) s + 1) = gap (leftFlow ν n 0) r at h9
      change -i - 1 = gap (leftFlow ν n 0) r
      omega
    · exact ⟨h5, h6.2⟩
    · exact ⟨h5, fun r => r.elim0⟩
  have hφ : ∀ x ∈ lowModes I (leftFlow ν n 0) D E,
      lineMode (fun s i => i + gap (leftFlow ν n 0) s + 1) id id x.1 x.2 < 0 := by
    rintro ⟨s | a | a, i⟩ ⟨h5, h6⟩
    · change i + gap (leftFlow ν n 0) s + 1 < 0
      have h7 := h6.1
      omega
    · exact h5
    · exact h5
  have hi : Set.InjOn (fun x : (Fin (n + 0) ⊕ (I ⊕ I)) × ℤ => (lineLetter (Fin.castAdd 0) x.1,
      lineMode (fun s i => i + gap (leftFlow ν n 0) s + 1) id id x.1 x.2)) (lowModes I (leftFlow ν n 0) D E) := by
    rintro ⟨s | a | a, i⟩ - ⟨s' | a' | a', i'⟩ - h
    all_goals obtain ⟨h2, h3⟩ := Prod.ext_iff.mp h
    · obtain rfl : s = s' := Fin.ext (congrArg Fin.val (Sum.inl_injective h2))
      have h4 : i + gap (leftFlow ν n 0) s + 1 = i' + gap (leftFlow ν n 0) s + 1 := h3
      rw [show i = i' by omega]
    · exact absurd h2 Sum.inl_ne_inr
    · exact absurd h2 Sum.inl_ne_inr
    · exact absurd h2 Sum.inr_ne_inl
    · exact Prod.ext h2 h3
    · exact absurd (Sum.inr_injective h2) Sum.inl_ne_inr
    · exact absurd h2 Sum.inr_ne_inl
    · exact absurd (Sum.inr_injective h2) Sum.inr_ne_inl
    · exact Prod.ext h2 h3
  have h1 := lineShift_mem_weightMaps (ψ := Fin.castAdd 0) (φt := fun s i => i + gap (leftFlow ν n 0) s + 1)
    (φx := id) (φy := id) (δ' := biFreeDeg I) (P := lowModes I (leftFlow ν n 0) D E)
    (Q := biModes I (leftFlow ν n 0) (rightFlow ν n 0)) (fun x hx => hx.1) hδ hPQ hf
  -- the isomorphism of the first factor
  have hXρ : (setInner (fun a => Finset.mem_univ (Sum.inr a)) X).IsHom (innerRep ρ) e :=
    ⟨fun x v => he.map_op (.inr x.1, .inr x.2) v, he.map_sign⟩
  have hwt' : ∀ u, e (wtOp K (gapWeight (fun i => rowGap I (leftFlow ν n 0) i.1) X) u) =
      wtOp K (flowBlockWeight (leftFlow ν n 0) ρ) (e u) := fun u => by
    have h3 : gapWeight (fun i => rowGap I (leftFlow ν n 0) i.1) X = gapWeight (rowGap I (leftFlow ν n 0)) ρ' :=
      funext fun j => Finset.sum_coe_sort Finset.univ fun i => rowGap I (leftFlow ν n 0) i * ρ'.wt j i
    have h4 : flowBlockWeight (leftFlow ν n 0) ρ = gapWeight (rowGap I (leftFlow ν n 0)) ρ :=
      funext (flowBlockWeight_eq_sum _ ρ)
    rw [h3, h4]
    exact map_wtOp_gapWeight _ he.map_op u
  have hwt : ∀ u, e (wtOp K (gapWeight (fun i => rowGap I (leftFlow ν n 0) i.1) X) u) =
      wtOp K (flowBlockWeight (leftFlow ν n 0) ρ) (e u) + ((0 : ℤ) : K) • e u := fun u => by
    rw [hwt' u, Int.cast_zero, zero_smul]
    exact (add_zero _).symm
  have h2 := comp_mem_weightMaps (g := TensorProduct.map e.toLinearMap LinearMap.id) (c := 0)
    (O' := lineOp (n + 0 + 0) (innerRep ρ))
    (E' := modeEnergy (n + 0 + 0) p (biFreeDeg I) (flowBlockWeight (leftFlow ν n 0) ρ))
    (P' := tensorIn _ (letterSpan _ (biModes I (leftFlow ν n 0) (rightFlow ν n 0))))
    (fun x t _ => map_lineOp hXρ x t) (fun t _ => map_modeEnergy hwt t)
    (fun t ht => map_mem_tensorIn _ (fun f hf => hf) ht) h1
  rw [sub_zero] at h2
  -- the isomorphism of the source
  have h3 := comp_mem_weightMaps' (h := e'.symm.toLinearMap) (fun x u => he'.symm.map_op x u) h2
  rw [biMaps_zero]
  refine (Submodule.ne_bot_iff _).mpr ⟨_, h3, fun h4 => hf0 (eq_zero_of_lineShift
    (P := lowModes I (leftFlow ν n 0) D E) (fun x hx => hx.1) hφ hi hf.2.2 (LinearMap.ext fun v => ?_))⟩
  have h5 := LinearMap.congr_fun h4 (e' v)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, LinearMap.zero_apply] at h5
  exact (TensorProduct.congr e (LinearEquiv.refl K _)).map_eq_zero_iff.mp h5

/-- **A two-sided chain gives a nonzero equivariant map.** Let `ρ` and `σ` have the contravariant types `l` and `m`, and
let `F` be a two-sided chain `l = r_D, …, r_0 = s_0, …, s_E = m` for the gaps of the two flows `leftFlow ν n 0` and
`rightFlow ν n 0` such that the cell `(M, L)` does not belong to `r_0`, where `M` and `L` are the numbers of the even
and of the odd indices. Then the space of the equivariant maps of the two-sided table of the weight of the chain is not
zero. Here `ν` can be any Young diagram; for `exitRow ν n = 0` these are the flows of `ν`.

The chain can be continued by steps that do not change the diagram until `D` is larger than all gaps
(`BiChain.extend`). Then the proof is `ne_bot_cols` (the induction of `dimLE_biMaps` with a nonzero map at every step),
followed by the renaming of the letters `t_s₍₋w₋₁₎` of the aligned modes into the letters `t_s₍₋(w-γ_s)₎` of the table,
and by the numbering of the bases of `ρ` and `σ`. -/
theorem BiChain.biMaps_ne_bot (hρ : ρ.IsContravariant l) (hσ : σ.IsContravariant m) {D E : ℕ}
    (F : BiChain (gaps (leftFlow ν n 0)) (gaps (rightFlow ν n 0)) l m D E)
    (hF : (evenCount p, oddCount p) ∉ F.right 0) :
    biMaps (leftFlow ν n 0) (rightFlow ν n 0) ρ σ F.weight ≠ ⊥ := by
  -- continue the chain until `D` is larger than all gaps
  obtain ⟨F', h1, h2⟩ := BiChain.extend F (max D (∑ s, gap (leftFlow ν n 0) s + 1)) (le_max_left _ _)
  rw [← h1]
  refine biMaps_ne_bot_of_lt hρ hσ F' (fun s => ?_) (h2 ▸ hF)
  have := Finset.single_le_sum (fun r _ => Nat.zero_le (gap (leftFlow ν n 0) r)) (Finset.mem_univ s)
  have := le_max_right D (∑ s, gap (leftFlow ν n 0) s + 1)
  omega

/-- **The lowest equivariant map exists**: if the box `(L, M, M + n)` does not belong to the legs, then the space of the
equivariant maps of the two-sided table of the weight of the legs is not zero. Here `M` and `L` are the numbers of the
even and of the odd indices. -/
theorem biMaps_legs_ne_bot (hk : exitRow ν n = 0) (hρ : ρ.IsContravariant l) (hσ : σ.IsContravariant m)
    (hN : ![oddCount p, evenCount p, evenCount p + n] ∉ (legs ![ν, l, m.transpose]).boxes) :
    biMaps (leftFlow ν n 0) (rightFlow ν n 0) ρ σ (biLegsWeight ν n l m) ≠ ⊥ := by
  obtain ⟨D, E, F, -, hw, hF⟩ := exists_biChain_legs hk hN 0
  rw [← hw]
  exact BiChain.biMaps_ne_bot hρ hσ F hF

/-- **The space of the equivariant maps of the weight of the legs has the dimension one**, if the box `(L, M, M + n)`
does not belong to the legs. The upper bound is `finrank_biMaps_le` for `d = 0`: the only plane partition without boxes
outside of the legs is the empty one. -/
theorem finrank_biMaps_legs (hk : exitRow ν n = 0) (hρ : ρ.IsContravariant l) (hσ : σ.IsContravariant m)
    (hN : ![oddCount p, evenCount p, evenCount p + n] ∉ (legs ![ν, l, m.transpose]).boxes) :
    Module.finrank K (biMaps (leftFlow ν n 0) (rightFlow ν n 0) ρ σ (biLegsWeight ν n l m)) = 1 := by
  have h1 : Module.finrank K (biMaps (leftFlow ν n 0) (rightFlow ν n 0) ρ σ (biLegsWeight ν n l m)) ≤
      Nat.card {T : AvoidStates (legs ![ν, l, m.transpose])
        ![oddCount p, 0 + evenCount p, 0 + evenCount p + n] // T.1.size = 0} := by
    have e : biLegsWeight ν n l m + ((0 : ℕ) : ℤ) = biLegsWeight ν n l m := by rw [Nat.cast_zero, add_zero]
    have h4 := finrank_biMaps_le hk hρ hσ 0
    rwa [e] at h4
  -- the only plane partition without boxes outside of the legs is the empty one
  have h2 : Nat.card {T : AvoidStates (legs ![ν, l, m.transpose])
      ![oddCount p, 0 + evenCount p, 0 + evenCount p + n] // T.1.size = 0} ≤ 1 := by
    have hsub : ∀ T T' : {T : AvoidStates (legs ![ν, l, m.transpose])
        ![oddCount p, 0 + evenCount p, 0 + evenCount p + n] // T.1.size = 0}, T = T' := fun T T' =>
      Subtype.ext (Subtype.ext (SkewPartition.ext (by
        rw [Finset.card_eq_zero.mp T.2, Finset.card_eq_zero.mp T'.2])))
    exact (Nat.card_le_card_of_injective (fun _ => ()) fun a b _ => hsub a b).trans_eq (Nat.card_unique (α := Unit))
  have h3 : 1 ≤ Module.finrank K (biMaps (leftFlow ν n 0) (rightFlow ν n 0) ρ σ (biLegsWeight ν n l m)) := by
    have := finite_biMaps hk hρ hσ (biLegsWeight ν n l m)
    let := Module.addCommMonoidToAddCommGroup K (M := (J' →₀ K) →ₗ[K] (J →₀ K) ⊗[K] LineFree K (n + 0 + 0) p)
    exact Nat.one_le_iff_ne_zero.mpr fun h => biMaps_legs_ne_bot hk hρ hσ hN (Submodule.finrank_eq_zero.mp h)
  exact le_antisymm (h1.trans h2) h3

end Lower

end W1Infinity.BRST.Hook
