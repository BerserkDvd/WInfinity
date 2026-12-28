module

public import W1Infinity.BRST.Representations.GlRelabel
public import W1Infinity.BRST.SpectralFlow.Count.ColumnCount
public import W1Infinity.BRST.SpectralFlow.LeadingTerms.FlowLetters
public import W1Infinity.BRST.SpectralFlow.Count.RowSteps

import Mathlib.Tactic.Ring

/-!
# Counting equivariant maps for the flows of the Drinfeld–Sokolov reduction

Let `g_0 ≤ g_1 ≤ ⋯ ≤ g_{n-1}` be a flow (`IsFlow p q g`), and let `γ_s = g_s + s`. These numbers are the *gaps*. In this
file the letters have the modes that are adapted to the flow (`flowAligned`): for every `w ≥ 0` the letters with the
mode `-(w + 1)` are

* `x_a`, `a ∈ I`, of the weight `w`, if `w > γ_q` and `w` is not a gap,
* `t_s` for the rows `s` of the block with `γ_s < w`, of the weight `w - γ_s`, if `w` is not a gap.

The other letters are `y_a₍₋ₖ₎`, `k ≥ 1`, of the weight `k - g_q`. For a number `D` let `R_D` be the set of the rows of
`I` and of the rows `s` of the block with `γ_s < D`.

* `rowModes g q E D`: the letters with `w < D` and `k ≤ g_q + E`.
* `dimLE_rows`: **the bound for all letters.** Let `X` be a representation of `𝔤𝔩(R_D)` of contravariant type `l`, where
  the basis vector `j` has the weight `∑_s γ_s wt_j(s)`, and let `σ` be a representation of `𝔤𝔩(M|L)` of contravariant
  type `m`. Let `D ≥ g_q`. The equivariant maps of the weight `w` from `σ ⊗ (-g_q · str)` to `X ⊗ F` with letters in
  `rowModes g q E D` are bounded by the chains of horizontal strips

      l = r_D, r_{D-1}, …, r_1, r_0 = s_0 ⊇ s_1 ⊇ ⋯ ⊇ s_E = m

  of the weight `w + |I| (0 + 1 + ⋯ + (g_q - 1))` such that the cell `(M, L)` does not belong to `r_0`. Here
  `r_w ⊆ r_{w+1}` if `w` is a gap, and `r_{w+1} ⊆ r_w` otherwise. If `g_q > 0`, then all indices of `I` are odd, so
  `|I| = L`.

*Proof.* Induction on `D`. If `D` is not a gap, then the letters `x_a` and `t_s`, `s ∈ R_D`, with the mode `-(D + 1)`
transform like the dual of the defining representation of `𝔤𝔩(R_D)`, and they are absorbed by `X` (`dimLE_rowStep`). If
`D = γ_s`, then there are no letters with this mode, and the row `s` is removed from `R_{D+1}` (`dimLE_branchStep`). For
`D = g_q` there are only the rows of `I` and the letters `y_a`, and the statement is `dimLE_holes`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE GlRep
open scoped TensorProduct

universe u

/-! ### The gaps -/

section Gaps

variable {I : Type*} {n : ℕ} {p : I → Parity} {q : Fin n} {g : Fin n → ℕ}

/-- The value of a flow for the columns `0, …, q` is at most every gap `γ_s = g_s + s`. -/
theorem IsFlow.le_gap (hg : IsFlow p q g) (s : Fin n) : g q ≤ gap g s := by
  refine le_trans ?_ (Nat.le_add_right _ _)
  obtain h | h := le_total s q
  · exact (hg.const s h).ge
  · exact hg.mono h

/-- If the value of a flow for the columns `0, …, q` is not zero, then all indices of `I` are odd. -/
theorem IsFlow.odd (hg : IsFlow p q g) (h : 0 < g q) : ∀ a, p a = Parity.odd := hg.inner.resolve_left h.ne'

end Gaps

/-! ### The bound -/

section Bound

variable {I : Type u} {n : ℕ} (g : Fin n → ℕ) (q : Fin n) (E : ℕ)

/-- The letters `t_s₍₋w₋₁₎` with `γ_s < w < D` and `x_a₍₋w₋₁₎` with `γ_q < w < D`, where `w` is not a gap, and the
letters `y_a₍₋ₖ₎` with `1 ≤ k ≤ g_q + E`. -/
def rowModes (D : ℕ) : Set ((Fin n ⊕ (I ⊕ I)) × ℤ) := {x | x.2 < 0 ∧
  Sum.elim (fun s => (gap g s : ℤ) < -x.2 - 1 ∧ -x.2 - 1 < D ∧ ∀ r, -x.2 - 1 ≠ gap g r)
    (Sum.elim (fun _ => (gap g q : ℤ) < -x.2 - 1 ∧ -x.2 - 1 < D ∧ ∀ r, -x.2 - 1 ≠ gap g r) fun _ => -x.2 ≤ g q + E) x.1}

variable {g q} {K : Type*} [Field K] [Algebra ℚ K] [DecidableEq I] [Fintype I] {p : I → Parity} (hg : IsFlow p q g)
  {m : YoungDiagram} {d' : ℕ} {σ : GlRep K p (Fin d')} (hσ : σ.IsContravariant m)
include hg hσ

/-- The bound for `D = g_q`, where only the rows of `I` and the letters `y_a` are left. -/
private theorem dimLE_rows_base {S : Finset (Row n I)} (hS : ∀ a, (.inr a : Row n I) ∈ S)
    (hSD : ∀ s, (.inl s : Row n I) ∈ S ↔ gap g s < g q) {d : ℕ} {X : GlRep K (setPar p S) (Fin d)} {l : YoungDiagram}
    (hX : X.IsContravariant l) (w : ℤ) :
    DimLE (weightMaps (lineOp n (setInner hS X))
      (modeEnergy n p (flowAligned g (g q)) (gapWeight (fun i => rowGap I g i.1) X))
      (tensorIn _ (letterSpan _ (rowModes g q E (g q)))) (σ.addStr (-(g q : ℤ))) w)
        (FlowChains (gaps g) l m (g q) E (w + Fintype.card I * ∑ i ∈ Finset.range (g q), (i : ℤ))
          (evenCount p, oddCount p)) := by
  -- there are no rows of the block
  have h1 : ∀ s, (.inl s : Row n I) ∉ S := fun s h => absurd ((hSD s).mp h) (not_lt.mpr (hg.le_gap s))
  have hb : Function.Bijective (innerRow hS) := by
    refine ⟨innerRow_injective hS, ?_⟩
    rintro ⟨s | a, hi⟩
    · exact absurd hi (h1 s)
    · exact ⟨a, rfl⟩
  have hX' : (setInner hS X).IsContravariant l := hX.relabel (Equiv.ofBijective (innerRow hS) hb) fun _ => rfl
  have h2 : gapWeight (fun i : S => rowGap I g i.1) X = fun _ => 0 := funext fun j =>
    Finset.sum_eq_zero fun i _ => by
      obtain ⟨s | a, hi⟩ := i
      · exact absurd hi (h1 s)
      · exact zero_mul _
  rw [h2]
  refine .mono (dimLE_holes hg.odd (fun i hi => ?_) g E hσ le_rfl hX' w) (weightMaps_mono ?_)
  · obtain ⟨s, rfl⟩ := mem_gaps.mp hi
    exact hg.le_gap s
  · rintro ⟨s | a | a, i⟩ ⟨h3, h4⟩
    · obtain ⟨h5, h6, -⟩ := h4
      have := hg.le_gap s
      dsimp only at h5 h6
      omega
    · obtain ⟨h5, h6, -⟩ := h4
      have := hg.le_gap q
      dsimp only at h5 h6
      omega
    · refine ⟨⟨a, rfl⟩, ?_, h4⟩
      dsimp only at h3 ⊢
      omega

/-- **The bound for the letters with modes adapted to the flow.** Let `D ≥ g_q`, and let `S` be the set of the rows of
`I` and of the rows `s` of the block with `γ_s < D`. Let `X` be a representation of `𝔤𝔩(S)` of contravariant type `l`,
where the basis vector `j` has the weight `∑_s γ_s wt_j(s)`, and let `σ` be a representation of `𝔤𝔩(M|L)` of
contravariant type `m`. The equivariant maps of the weight `w` from `σ ⊗ (-g_q · str)` to `X ⊗ F` with letters in
`rowModes g q E D` are bounded by the chains `l = r_D, …, r_0 = s_0 ⊇ ⋯ ⊇ s_E = m` of horizontal strips of the weight
`w + |I| (0 + 1 + ⋯ + (g_q - 1))` such that the cell `(M, L)` does not belong to `r_0`. -/
theorem dimLE_rows {D : ℕ} (hD : g q ≤ D) {S : Finset (Row n I)} (hS : ∀ a, (.inr a : Row n I) ∈ S)
    (hSD : ∀ s, (.inl s : Row n I) ∈ S ↔ gap g s < D) {d : ℕ} {X : GlRep K (setPar p S) (Fin d)} {l : YoungDiagram}
    (hX : X.IsContravariant l) (w : ℤ) :
    DimLE (weightMaps (lineOp n (setInner hS X))
      (modeEnergy n p (flowAligned g (g q)) (gapWeight (fun i => rowGap I g i.1) X))
      (tensorIn _ (letterSpan _ (rowModes g q E D))) (σ.addStr (-(g q : ℤ))) w)
        (FlowChains (gaps g) l m D E (w + Fintype.card I * ∑ i ∈ Finset.range (g q), (i : ℤ))
          (evenCount p, oddCount p)) := by
  induction D, hD using Nat.le_induction generalizing S d l w with
  | base => exact dimLE_rows_base E hg hσ hS hSD hX w
  | succ D hD ih =>
    by_cases hDG : D ∈ gaps g
    · -- the number `D` is a gap: the corresponding row is removed
      obtain ⟨s, rfl⟩ := mem_gaps.mp hDG
      have hS' : ∀ a, (.inr a : Row n I) ∈ S.erase (.inl s) := fun a =>
        Finset.mem_erase.mpr ⟨Sum.inr_ne_inl, hS a⟩
      refine dimLE_branchStep hS hS' hX (rowGap I g) (P := rowModes g q E (gap g s + 1))
        (A' := fun ν => FlowChains (gaps g) ν m (gap g s) E (w + rowGap I g (.inl s) * ((l.card : ℤ) - ν.card) +
          Fintype.card I * ∑ i ∈ Finset.range (g q), (i : ℤ)) (evenCount p, oddCount p))
        ((hSD s).mpr (Nat.lt_succ_self _)) (fun i => Finset.mem_erase) (fun ν hν d' X' hX' => ?_) ?_
      · refine .mono (ih hS' (fun r => ?_) hX' _) (weightMaps_mono ?_)
        · rw [Finset.mem_erase, hSD, Nat.lt_succ_iff, lt_iff_le_and_ne, and_comm]
          refine and_congr_right fun _ => not_congr ⟨fun h => ?_, fun h => ?_⟩
          · rw [Sum.inl_injective h]
          · rw [(gap_strictMono hg.mono).injective h]
        · rintro ⟨r | a | a, i⟩ ⟨h1, h2⟩
          · obtain ⟨h3, h4, h5⟩ := h2
            have h6 := h5 s
            refine ⟨h1, h3, ?_, h5⟩
            dsimp only at h4 h6 ⊢
            push_cast at h4
            omega
          · obtain ⟨h3, h4, h5⟩ := h2
            have h6 := h5 s
            refine ⟨h1, h3, ?_, h5⟩
            dsimp only at h4 h6 ⊢
            push_cast at h4
            omega
          · exact ⟨h1, h2⟩
      · refine exists_snocRight_injective Subtype.val_injective (fun _ ν => ν.2) (fun h => absurd hDG h) fun ν => ?_
        have h1 : rowGap I g (.inl s) = (gap g s : ℤ) := by
          change (g s : ℤ) + (s : ℕ) = ((g s + s : ℕ) : ℤ)
          push_cast
          ring
        rw [h1]
        ring
    · -- the number `D` is not a gap: the letters `x_a`, `t_s` with the mode `-(D + 1)` are absorbed
      have hSD' : ∀ s, (.inl s : Row n I) ∈ S ↔ gap g s < D := fun s => by
        rw [hSD, Nat.lt_succ_iff, lt_iff_le_and_ne]
        exact ⟨fun h => ⟨h, fun h' => hDG (mem_gaps.mpr ⟨s, h'⟩)⟩, fun h => h.1⟩
      refine dimLE_rowStep hS hX (rowGap I g) (D := D) (m₀ := -((D : ℤ) + 1)) (P := rowModes g q E (D + 1))
        (Q := rowModes g q E D) (A' := fun ν => FlowChains (gaps g) ν m D E (w - D * ((ν.card : ℤ) - l.card) +
          Fintype.card I * ∑ i ∈ Finset.range (g q), (i : ℤ)) (evenCount p, oddCount p)) (fun i _ => ?_)
            (fun x hx => hx.1) ?_ (fun ν hν d' X' hX' => ih hS hSD' hX' _) ?_
      · rcases i with s | a
        · change -(-((D : ℤ) + 1)) - 1 - ((g s + s : ℕ) : ℤ) = D - ((g s : ℤ) + (s : ℕ))
          push_cast
          ring
        · change -(-((D : ℤ) + 1)) - 1 = D - 0
          ring
      · rintro ⟨r | a | a, i⟩ ⟨h1, h2⟩ h3
        · obtain ⟨h4, h5, h6⟩ := h2
          refine ⟨h1, h4, ?_, h6⟩
          have h7 : i ≠ -((D : ℤ) + 1) := fun h => h3 (.inl r) ((hSD r).mpr (by
            dsimp only at h4
            omega)) (by rw [h]; rfl)
          dsimp only at h5 ⊢
          push_cast at h5
          omega
        · obtain ⟨h4, h5, h6⟩ := h2
          refine ⟨h1, h4, ?_, h6⟩
          have h7 : i ≠ -((D : ℤ) + 1) := fun h => h3 (.inr a) (hS a) (by rw [h]; rfl)
          dsimp only at h5 ⊢
          push_cast at h5
          omega
        · exact ⟨h1, h2⟩
      · exact exists_snocRight_injective Subtype.val_injective (fun h => absurd h hDG) (fun _ ν => ν.2) fun ν => by ring

end Bound

end W1Infinity.BRST.Hook
