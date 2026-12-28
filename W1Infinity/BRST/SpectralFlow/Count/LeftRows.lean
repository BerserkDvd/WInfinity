module

public import W1Infinity.Boxes.BiChains
public import W1Infinity.BRST.SpectralFlow.Count.RowCount

import W1Infinity.BRST.SpectralFlow.Count.SourceMaps

/-!
# Counting equivariant maps for the letters of the left block, without holes

Let `g_0 ≤ g_1 ≤ ⋯ ≤ g_{n-1}` be natural numbers, and let `γ_s = g_s + s` be the *gaps*. In this file the block has
`n` rows. In the application to a Young diagram `ν` and the corner algebra `Y_{L,M,N}`, the left block consists of the
`N - M` rows of the Jordan block and the broken rows, `g` is the left flow of `ν` (`leftFlow`), and `I` consists of the
unbroken indices. The letters have the modes that are adapted to the flow (`flowAligned g 0`): for every `w ≥ 0` the
letters with the mode `-(w + 1)` are

* `x_a`, `a ∈ I`, of the weight `w`, if `w` is not a gap,
* `t_s` for the rows `s` of the block with `γ_s < w`, of the weight `w - γ_s`, if `w` is not a gap.

In contrast to `W1Infinity.BRST.SpectralFlow.Count.RowCount` there are letters `x_a` for all `w ≥ 0` that are not gaps,
also for `w < g_0`, and there are neither holes nor letters `y_a`. If `ν` has `N - M` columns, then the letters `x_a` of
the weights `w < g_0` replace letters `y_a` by duality: the holes (`W1Infinity.BRST.SpectralFlow.Count.HoleSteps`) for
odd `a`, and for even `a` the letters that are inverted in the modules with the twist (`twistFlowModule`,
`W1Infinity.BRST.SpectralFlow.Count.InverseHoles`).

* `leftModes g D`: the letters with `w < D`.
* `dimLE_leftRows`: **the bound for the letters of the left block.** Let `X` be a representation of `𝔤𝔩(S)` of
  contravariant type `l`, where `S` consists of the rows of `I` and of the rows `s` of the block with `γ_s < D`, and
  where the basis vector `j` has the weight `∑_s γ_s wt_j(s)`. Let `σ` be a representation of `𝔤𝔩(I)` of contravariant
  type `m`. The equivariant maps of the weight `w` from `σ` to `X ⊗ F` with letters in `leftModes g D` are bounded by
  the two-sided chains `l = r_D, …, r_0 = s_0 = m` with `D` steps on the side of `l` and none on the side of `m`, of the
  weight `w`, such that the cell `(M', L)` does not belong to `r_0`, where `M'` and `L` are the numbers of the even and
  of the odd indices of `I`. Here `r_w ⊆ r_{w+1}` if `w` is a gap, and `r_{w+1} ⊆ r_w` otherwise.

*Proof.* Induction on `D`, as for `dimLE_rows`. If `D` is not a gap, then the letters `x_a` and `t_s`, `s ∈ S`, with the
mode `-(D + 1)` transform like the dual of the defining representation of `𝔤𝔩(S)`, and they are absorbed by `X`
(`dimLE_rowStep`); the chains grow by `BiChain.exists_snocRight_injective`. If `D = γ_s`, then there are no letters with
this mode, and the row `s` is removed (`dimLE_branchStep`). For `D = 0` there are no letters and no rows of the block,
and Schur's lemma gives the chain without steps (`dimLE_holes` without holes and without letters `y_a`, that is,
`dimLE_lineMaps` with `E = 0`). A chain of `FlowChains` without steps on the side of `m` is a two-sided chain for every
set `G'`.
-/

@[expose] public section

noncomputable section

universe u

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE GlRep
open scoped TensorProduct

section Modes

variable (I : Type u) {n : ℕ} (g : Fin n → ℕ) (D : ℕ)

/-- **The letters of the left block** with the modes adapted to the flow: the letters `t_s₍₋w₋₁₎` with `γ_s < w < D` and
`x_a₍₋w₋₁₎` with `w < D`, where `w` is not a gap. There are no letters `y_a`. -/
def leftModes : Set ((Fin n ⊕ (I ⊕ I)) × ℤ) := {x | x.2 < 0 ∧
  Sum.elim (fun s => (gap g s : ℤ) < -x.2 - 1 ∧ -x.2 - 1 < D ∧ ∀ r, -x.2 - 1 ≠ gap g r)
    (Sum.elim (fun _ => -x.2 - 1 < D ∧ ∀ r, -x.2 - 1 ≠ gap g r) fun _ => False) x.1}

/-- There are no letters for `D = 0`. -/
theorem leftModes_zero : leftModes I g 0 = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro ⟨s | a | a, i⟩ ⟨h1, h2⟩
  · obtain ⟨-, h3, -⟩ := h2
    dsimp only at h1 h3
    push_cast at h3
    omega
  · obtain ⟨h3, -⟩ := h2
    dsimp only at h1 h3
    push_cast at h3
    omega
  · exact h2

end Modes

/-! ### Chains without steps on the side of `m` -/

/-- The chains of `FlowChains` without steps on the side of `m` are two-sided chains for every set `G'`. -/
private def flowChainsEmbedding (G G' : Finset ℕ) (l m : YoungDiagram) (D : ℕ) (w : ℤ) (c : ℕ × ℕ) :
    FlowChains G l m D 0 w c ↪ BiChains G G' l m D 0 w c where
  toFun F := ⟨⟨F.1.right, F.1.left, F.1.zero, F.1.right_last, F.1.left_last, F.1.strip_down, F.1.strip_up,
    fun i => i.elim0, fun i => i.elim0⟩, F.2⟩
  inj' F F' h := by
    have h' := congrArg Subtype.val h
    exact Subtype.ext (FlowChain.ext (congrArg BiChain.right h') (congrArg BiChain.left h'))

/-! ### The bound -/

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type u} [DecidableEq I] [Fintype I] {n : ℕ} {p : I → Parity}
  {g : Fin n → ℕ} (hg : Monotone g) {m : YoungDiagram} {d' : ℕ} {σ : GlRep K p (Fin d')} (hσ : σ.IsContravariant m)
include hg hσ

/-- **The bound for the letters of the left block.** Let `S` be the set of the rows of `I` and of the rows `s` of the
block with `γ_s < D`. Let `X` be a representation of `𝔤𝔩(S)` of contravariant type `l`, where the basis vector `j` has
the weight `∑_s γ_s wt_j(s)`, and let `σ` be a representation of `𝔤𝔩(I)` of contravariant type `m`. The equivariant
maps of the weight `w` from `σ` to `X ⊗ F` with letters in `leftModes g D` are bounded by the two-sided chains
`l = r_D, …, r_0 = s_0 = m` of the weight `w` with `D` steps on the side of `l` and no step on the side of `m`, such
that the cell `(M', L)` does not belong to `r_0`. Here `M'` and `L` are the numbers of the even and of the odd indices
of `I`. The set `G'` of the steps on the side of `m` plays no role. -/
theorem dimLE_leftRows (G' : Finset ℕ) {D : ℕ} {S : Finset (Row n I)} (hS : ∀ a, (.inr a : Row n I) ∈ S)
    (hSD : ∀ s, (.inl s : Row n I) ∈ S ↔ gap g s < D) {d : ℕ} {X : GlRep K (setPar p S) (Fin d)} {l : YoungDiagram}
    (hX : X.IsContravariant l) (w : ℤ) :
    DimLE (weightMaps (lineOp n (setInner hS X))
      (modeEnergy n p (flowAligned g 0) (gapWeight (fun i => rowGap I g i.1) X))
      (tensorIn _ (letterSpan _ (leftModes I g D))) σ w)
        (BiChains (gaps g) G' l m D 0 w (evenCount p, oddCount p)) := by
  induction D generalizing S d l w with
  | zero =>
    -- there are no rows of the block and no letters: Schur's lemma
    have h1 : ∀ s, (.inl s : Row n I) ∉ S := fun s h => Nat.not_lt_zero _ ((hSD s).mp h)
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
    have h3 := dimLE_holes (I := I) (α := 0) (G := gaps g) (fun h => absurd h (lt_irrefl 0))
      (fun i _ => Nat.zero_le i) g 0 hσ le_rfl hX' w
    rw [Nat.cast_zero, _root_.neg_zero, addStr_zero, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero] at h3
    rw [h2, leftModes_zero]
    exact (h3.mono (weightMaps_mono (Set.empty_subset _))).of_embedding
      (flowChainsEmbedding (gaps g) G' l m 0 w _)
  | succ D ih =>
    by_cases hDG : D ∈ gaps g
    · -- the number `D` is a gap: the corresponding row is removed
      obtain ⟨s, rfl⟩ := mem_gaps.mp hDG
      have hS' : ∀ a, (.inr a : Row n I) ∈ S.erase (.inl s) := fun a =>
        Finset.mem_erase.mpr ⟨Sum.inr_ne_inl, hS a⟩
      refine dimLE_branchStep hS hS' hX (rowGap I g) (P := leftModes I g (gap g s + 1))
        (A' := fun ν => BiChains (gaps g) G' ν m (gap g s) 0 (w + rowGap I g (.inl s) * ((l.card : ℤ) - ν.card))
          (evenCount p, oddCount p))
        ((hSD s).mpr (Nat.lt_succ_self _)) (fun i => Finset.mem_erase) (fun ν hν d' X' hX' => ?_) ?_
      · refine .mono (ih hS' (fun r => ?_) hX' _) (weightMaps_mono ?_)
        · rw [Finset.mem_erase, hSD, Nat.lt_succ_iff, lt_iff_le_and_ne, and_comm]
          refine and_congr_right fun _ => not_congr ⟨fun h => ?_, fun h => ?_⟩
          · rw [Sum.inl_injective h]
          · rw [(gap_strictMono hg).injective h]
        · rintro ⟨r | a | a, i⟩ ⟨h1, h2⟩
          · obtain ⟨h3, h4, h5⟩ := h2
            have h6 := h5 s
            refine ⟨h1, h3, ?_, h5⟩
            dsimp only at h4 h6 ⊢
            push_cast at h4
            omega
          · obtain ⟨h4, h5⟩ := h2
            have h6 := h5 s
            refine ⟨h1, ?_, h5⟩
            dsimp only at h4 h6 ⊢
            push_cast at h4
            omega
          · exact ⟨h1, h2⟩
      · refine BiChain.exists_snocRight_injective Subtype.val_injective (fun _ ν => ν.2) (fun h => absurd hDG h)
          fun ν => ?_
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
      refine dimLE_rowStep hS hX (rowGap I g) (D := D) (m₀ := -((D : ℤ) + 1)) (P := leftModes I g (D + 1))
        (Q := leftModes I g D) (A' := fun ν => BiChains (gaps g) G' ν m D 0 (w - D * ((ν.card : ℤ) - l.card))
          (evenCount p, oddCount p)) (fun i _ => ?_) (fun x hx => hx.1) ?_ (fun ν hν d' X' hX' => ih hS hSD' hX' _) ?_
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
        · obtain ⟨h5, h6⟩ := h2
          refine ⟨h1, ?_, h6⟩
          have h7 : i ≠ -((D : ℤ) + 1) := fun h => h3 (.inr a) (hS a) (by rw [h]; rfl)
          dsimp only at h5 ⊢
          push_cast at h5
          omega
        · exact ⟨h1, h2⟩
      · exact BiChain.exists_snocRight_injective Subtype.val_injective (fun h => absurd h hDG) (fun _ ν => ν.2)
          fun ν => by ring

end W1Infinity.BRST.Hook
