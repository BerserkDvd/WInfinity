module

public import W1Infinity.BRST.LineOperators.Count.LineBranching
public import W1Infinity.Boxes.FlowChainSteps
public import W1Infinity.BRST.SpectralFlow.Count.HoleSteps

import W1Infinity.BRST.Representations.GlExistence
import Mathlib.Algebra.CharP.Algebra
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring

/-!
# Counting equivariant maps with the letters `y_a` by chains of horizontal strips

Let `X` and `σ` be representations of `𝔤𝔩(M|L)` of contravariant types `l` and `m`. This file contains the bounds for
the equivariant maps to `X ⊗ F`, where `F` consists of polynomials in letters `y_a₍₋ₖ₎`. The bounds are given by chains
of horizontal strips (`FlowChains`).

* `dimLE_lineMaps`: let `F` consist of the polynomials in the letters `y_a₍₋ᵢ₎` with `1 ≤ i ≤ E`, of the weight `i`. The
  equivariant maps from `σ` to `X ⊗ F` of the weight `w` are bounded by the chains

      l = r_0 = s_0 ⊇ s_1 ⊇ ⋯ ⊇ s_E = m

  of the weight `w = ∑_i (i + 1)(|s_i| - |s_{i+1}|)` such that the cell `(M, L)` does not belong to `r_0`.
* `flowAligned g α`: the weights `-m - 1 - γ_s` of `t_s₍ₘ₎`, `-m - 1` of `x_a₍ₘ₎`, and `-m - α` of `y_a₍ₘ₎`. So the
  letter `y_a₍₋ₖ₎` has the weight `k - α`, and for `k ≤ α` this is not positive. These letters are called *holes*.
* `dimLE_holes`: **the bound with holes.** Let `D ≤ α`, and if `α > 0`, let all indices of `𝔤𝔩(M|L)` be odd. Consider
  the letters `y_a₍₋ₖ₎` with `α - D < k ≤ α + E`. The equivariant maps from `σ ⊗ (-D · str)` to `X ⊗ F` of the weight
  `w` are bounded by the chains `l = r_D, …, r_1, r_0 = s_0 ⊇ ⋯ ⊇ s_E = m` with `r_{i+1} ⊆ r_i` of the weight
  `w + L (0 + 1 + ⋯ + (D - 1))` such that the cell `(M, L)` does not belong to `r_0`.

*Proof.* The first statement is proved by induction on `E`. The letters `y_a₍₋E₋₁₎` are absorbed by `σ`, and `m` is
replaced by the diagrams `s_E` for which `s_E/m` is a horizontal strip (`exists_colStep`). At the end there are no
letters, and by Schur's lemma there is a map different from zero only if `X` and `σ` have the same diagram. The second
statement is proved by induction on `D`. The step from `D` to `D + 1` concerns the letters `y_a₍₋ₖ₎` with `k = α - D`,
which have the weight `-D` (`dimLE_holeStep`). For `D = 0` one replaces `k` by `k - α` and obtains the first statement.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE GlRep
open scoped TensorProduct

universe u

/-! ### Letters `y_a` of positive weight -/

section Columns

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type u} [DecidableEq I] [Fintype I] {p : I → Parity} {G : Finset ℕ}
  {l m : YoungDiagram} {d : ℕ} {X : GlRep K p (Fin d)} (hX : X.IsContravariant l)
include hX

/-- **No letters.** The equivariant maps from `σ` to `X` are bounded by the chain without steps. -/
private theorem dimLE_lineMaps_zero {d' : ℕ} {σ : GlRep K p (Fin d')} (hσ : σ.IsContravariant m) (w : ℤ) :
    DimLE (lineMaps 1 X (fun _ => 0) σ w 0 0) (FlowChains G l m 0 0 w (evenCount p, oddCount p)) := by
  have : CharZero K := algebraRat.charZero K
  have h0 : Function.Bijective (Sum.elim (Fin.elim0 : Fin 0 → I) id) :=
    ⟨by rintro (i | a) (i' | a') h; exacts [i.elim0, i.elim0, i'.elim0, congrArg _ h], fun a => ⟨.inr a, rfl⟩⟩
  obtain ⟨g, hg⟩ := exists_lineMaps_zero_injective (n := 1) X (fun _ => 0) σ w
  refine .of_map (W₁ := branchMaps (Fin.elim0 : Fin 0 → I) id X σ w) g (fun f hf => ?_) (fun f hf => (hg f hf).2)
    fun U hU _ => ?_
  · have h1 : rowWeight (Fin.elim0 : Fin 0 → I) X = fun _ => 0 := funext fun _ => Fin.sum_univ_zero _
    change g f ∈ weightMaps X.op (wtOp K (rowWeight (Fin.elim0 : Fin 0 → I) X)) ⊤ σ w
    rw [h1]
    exact (hg f hf).1
  · -- Schur's lemma
    obtain ⟨h2, h3⟩ := finrank_branchMaps_zero h0 hX hσ w
    have h4 := Submodule.finrank_mono hU
    by_cases h5 : Module.finrank K U = 0
    · rw [h5]
      exact ⟨⟨Fin.elim0, fun i => i.elim0⟩⟩
    · obtain ⟨rfl, rfl⟩ := h3 (by omega)
      have h6 : Module.finrank K U = 1 := by omega
      rw [h6]
      exact ⟨⟨fun _ => ⟨.const G l, FlowChain.weight_const, hσ.inHook⟩, fun i j _ => Subsingleton.elim i j⟩⟩

/-- **The bound for letters `y_a` of positive weight.** Let `X` and `σ` be representations of `𝔤𝔩(M|L)` of contravariant
types `l` and `m`. Consider the equivariant maps of the weight `w` from `σ` to `X ⊗ F` that contain only the letters
`y_a₍₋ᵢ₎`, `1 ≤ i ≤ E`, of the weight `i`. They are bounded by the chains `l = r_0 = s_0 ⊇ s_1 ⊇ ⋯ ⊇ s_E = m` of
horizontal strips of the weight `w` such that the cell `(M, L)` does not belong to `r_0`. -/
theorem dimLE_lineMaps {d' : ℕ} {σ : GlRep K p (Fin d')} (hσ : σ.IsContravariant m) (w : ℤ) (E : ℕ) :
    DimLE (lineMaps 1 X (fun _ => 0) σ w 0 E) (FlowChains G l m 0 E w (evenCount p, oddCount p)) := by
  induction E generalizing d' m w with
  | zero => exact dimLE_lineMaps_zero hX hσ w
  | succ E ih =>
    obtain ⟨κ, _, t, d'', Y, ht, hs, hY, hle⟩ := exists_colStep (n := 1) X (fun _ => 0) hσ w 0 E
    refine .of_finrank_le_sum hle (fun k => ih (hY k) _) (exists_snocLeft_injective ht hs fun k => ?_)
    have h1 := (hs k).card_le
    push_cast [Nat.cast_sub h1]
    ring

end Columns

/-! ### Holes -/

section Holes

variable {I : Type u} {n : ℕ}

/-- **The weights of the letters after the change of the modes** that is adapted to the flow `g`: the letter `t_s₍ₘ₎`
has the weight `-m - 1 - γ_s`, the letter `x_a₍ₘ₎` the weight `-m - 1`, and `y_a₍ₘ₎` the weight `-m - α`. -/
def flowAligned (g : Fin n → ℕ) (α : ℕ) : Fin n ⊕ (I ⊕ I) → ℤ → ℤ
  | .inl s, m => -m - 1 - gap g s
  | .inr (.inl _), m => -m - 1
  | .inr (.inr _), m => -m - α

variable (n I) in
/-- The letters `y_a₍₋ₖ₎` with `α - D < k ≤ α + E`. For `D ≤ α` these are the letters of the weights `1 - D, …, E`. -/
def holeModes (α E D : ℕ) : Set ((Fin n ⊕ (I ⊕ I)) × ℤ) :=
  {x | (∃ a, x.1 = .inr (.inr a)) ∧ (α : ℤ) - D < -x.2 ∧ -x.2 ≤ α + E}

variable {K : Type*} [Field K] [Algebra ℚ K] [DecidableEq I] [Fintype I] {p : I → Parity} {G : Finset ℕ}
  {l m : YoungDiagram} {α : ℕ} (hodd : 0 < α → ∀ a, p a = Parity.odd) (hG : ∀ i ∈ G, α ≤ i) (g : Fin n → ℕ) (E : ℕ)
  {d' : ℕ} {σ : GlRep K p (Fin d')} (hσ : σ.IsContravariant m)
include hodd hG hσ

/-- **The bound with holes.** Let `D ≤ α`, and if `α > 0`, let all indices of `𝔤𝔩(M|L)` be odd. Let `X` and `σ` be
representations of `𝔤𝔩(M|L)` of contravariant types `l` and `m`. Consider the equivariant maps of the weight `w` from
`σ ⊗ (-D · str)` to `X ⊗ F` that contain only the letters `y_a₍₋ₖ₎` with `α - D < k ≤ α + E`, of the weight `k - α`.
They are bounded by the chains `l = r_D, …, r_1, r_0 = s_0 ⊇ ⋯ ⊇ s_E = m` of horizontal strips of the weight
`w + L (0 + 1 + ⋯ + (D - 1))` such that the cell `(M, L)` does not belong to `r_0`. All numbers in the set `G`, which
determines the directions of the steps, are at least `α`. -/
theorem dimLE_holes {D : ℕ} (hD : D ≤ α) {d : ℕ} {X : GlRep K p (Fin d)} (hX : X.IsContravariant l) (w : ℤ) :
    DimLE (weightMaps (lineOp n X) (modeEnergy n p (flowAligned g α) fun _ => 0)
      (tensorIn _ (letterSpan _ (holeModes I n α E D))) (σ.addStr (-(D : ℤ))) w)
        (FlowChains G l m D E (w + Fintype.card I * ∑ i ∈ Finset.range D, (i : ℤ)) (evenCount p, oddCount p)) := by
  induction D generalizing d l w with
  | zero =>
    -- the letters `y_a₍₋ₖ₎` are replaced by `y_a₍₋ₖ₊α₎`
    rw [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
    refine .mono (.of_lineShift (n' := 1) (ψ := fun _ => 0) (φt := fun _ _ => 0) (φx := fun _ => 0)
      (φy := fun m => m + α) (δ' := (lineWeight K 1 p).deg) (Q := lineModes I 1 0 E) ?_ ?_ ?_ ?_ ?_
        (dimLE_lineMaps hX hσ w E))
        (W := weightMaps (lineOp n X) (modeEnergy n p (flowAligned g α) fun _ => 0)
          (tensorIn _ (letterSpan _ (holeModes I n α E 0))) σ w) ?_
    · rintro ⟨x, i⟩ ⟨⟨a, rfl⟩, h1, h2⟩
      dsimp only at h1 h2 ⊢
      push_cast at h1
      omega
    · rintro ⟨x, i⟩ ⟨⟨a, rfl⟩, h1, h2⟩
      change i + α < 0
      dsimp only at h1 h2
      push_cast at h1
      omega
    · rintro ⟨x, i⟩ ⟨⟨a, rfl⟩, h1, h2⟩ ⟨x', i'⟩ ⟨⟨a', rfl⟩, h1', h2'⟩ h
      obtain ⟨h3, h4⟩ := Prod.ext_iff.mp h
      have h5 : (Sum.inr a : I ⊕ I) = Sum.inr a' := Sum.inr_injective h3
      have h6 : i + α = i' + α := h4
      rw [Sum.inr_injective h5, add_right_cancel h6]
    · rintro (s | a | a) i h1 h2
      · exact absurd h2 (lt_irrefl _)
      · exact absurd h2 (lt_irrefl _)
      · change ((1 : ℕ) : ℤ) - (1 : ℕ) * (i + α + 1) = -i - α
        push_cast
        ring
    · rintro ⟨x, i⟩ ⟨⟨a, rfl⟩, h1, h2⟩
      change i + α < 0 ∧ -((E : ℕ) : ℤ) ≤ i + α
      dsimp only at h1 h2
      push_cast at h1
      omega
    · rintro f ⟨h1, h2, h3⟩
      refine ⟨fun x u => ?_, h2, h3⟩
      rw [← h1, addStr_op, Nat.cast_zero, neg_zero, Int.cast_zero, zero_mul, zero_smul, add_zero]
  | succ D ih =>
    -- the letters `y_a₍₋ₖ₎` with `k = α - D` have the weight `-D`
    have hp := hodd (by omega)
    refine dimLE_holeStep hp hX (D := D) (m₀ := -((α : ℤ) - D)) (Q := holeModes I n α E D)
      (A' := fun ν => FlowChains G ν m D E (w - D * ((ν.card : ℤ) - l.card) + D * Fintype.card I +
        Fintype.card I * ∑ i ∈ Finset.range D, (i : ℤ)) (evenCount p, oddCount p)) (fun a => ?_) ?_ ?_
          (fun ν hν d X' hX' => ?_) ?_
    · change -(-((α : ℤ) - D)) - α = -D
      ring
    · rintro ⟨x, i⟩ ⟨⟨a, rfl⟩, h1, h2⟩
      dsimp only at h1 h2 ⊢
      push_cast at h1
      omega
    · rintro ⟨x, i⟩ ⟨⟨a, rfl⟩, h1, h2⟩ h3
      refine ⟨⟨a, rfl⟩, ?_, h2⟩
      have h4 : i ≠ -((α : ℤ) - D) := fun h => h3 a (by rw [h])
      dsimp only at h1 ⊢
      push_cast at h1
      omega
    · have h1 := ih (by omega) hX' (w - D * ((ν.card : ℤ) - l.card) + D * Fintype.card I)
      have h2 : -((D + 1 : ℕ) : ℤ) + 1 = -(D : ℤ) := by push_cast; ring
      rwa [h2]
    · refine exists_snocRight_injective Subtype.val_injective (fun h => absurd (hG D h) (by omega)) (fun _ ν => ν.2)
        fun ν => ?_
      rw [Finset.sum_range_succ]
      ring

end Holes

end W1Infinity.BRST
