module

public import VertexAlgebraTools.Representations.CasimirValues
public import W1Infinity.Boxes.Annihilators.Bounded
public import W1Infinity.Boxes.Counting.SlicesCount

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import W1Infinity.Boxes.Legs.LegChains

/-!
# Conformal weights and numbers of states for the legs of a line module

Let `l` and `m` be Young diagrams, let `Λ = (∅, l, mᵗ)`, and let `N = (L, M, M + n)` be a box. The parameters are
`(ε₁, ε₂, ε₃) = (1, -Ψ, Ψ - 1)`, and the level `ψ` belongs to `N`, that is `σ₃ψ = -h_N`. For a Young diagram let `cont`
be the sum of the contents `s - r` of its cells `(r, s)` (row, column). The field has characteristic zero.

* `two_mul_legsWeight`: **the conformal weight of the legs** `Λ` is `h_Λ` with

      2h_Λ = 2w_Λ + (1 - n)(|l| - |m|) + ((M + n - L)|l| + 2 cont(l))/Ψ - ((M - L)|m| + 2 cont(m))/(Ψ - 1),

  where `w_Λ` is the weight of the chain of the legs (`legsChain`). The numerators in the last two terms are the values
  of the Casimir operators of the representations of `𝔤𝔩(M + n|L)` of type `l` and of `𝔤𝔩(M|L)` of type `m`
  (`GlRep.IsCovariant.casimir_apply`, `GlRep.IsContravariant.casimir_apply`).
* `isBounded_of_weights`: **a criterion for bounded modules**, for arbitrary legs and an arbitrary box `N`. The module
  `U` is the sum of subspaces on which `L₀` is the conformal weight of the legs plus an integer `c`, with different `c`
  for different subspaces. The subspaces with `c < 0` are zero, and the dimensions of the other ones are bounded by the
  numbers of the plane partitions that do not contain the box `N` and have `c` boxes outside of the legs.
* `isBounded_of_chains`: let `U` be a module of the level `ψ` that is the sum of subspaces `U_w`, `w = 0, 1, 2, …`, on
  which `L₀` is the number `h_Λ + w - w_Λ`. Consider the finite chains `l = r_D ⊆ ⋯ ⊆ r_0 = s_0 ⊇ ⋯ ⊇ s_E = m` of
  horizontal strips such that the cell `(M, L)` does not belong to `s_n` (`FiniteChain`). If the dimension of `U_w` is
  at most the number of these chains of weight `w`, for some `D` and `E`, then `U` is bounded by `(Λ, N)` (`IsBounded`).

*Proof.* The first statement is the formula `legsWeight_eq_legsSize_add` for these parameters. In the second one the
subspaces are the eigenspaces of `L₀`. For the third one note that there are no chains of a weight smaller than `w_Λ`,
and that the number of the finite chains of weight `w_Λ + d` is at most the number of the plane partitions with the legs
`Λ` without the box `N` that have `d` boxes outside of the legs (`card_finiteChain_le`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools GeneratingFunctions W1Infinity.W1Inf BoxSet

/-! ### The conformal weight of the legs -/

section Weight

variable {K : Type*} [Field K]

/-- **A sum over the cells of a Young diagram that is linear in the contents of the cells**: the sum of the numbers
`a + (s - r)b` over the cells `(r, s)` of `l` is `|l| a + cont(l) b`, where `cont(l)` is the sum of the contents
`s - r`. -/
theorem sum_cells_content (l : YoungDiagram) (a b : K) :
    ∑ x ∈ l.cells, (a + ((x.2 : K) - x.1) * b) = l.card * a + contentSum l * b := by
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, contentSum]
  push_cast
  rfl

/-- **The conformal weight of the legs** `Λ = (∅, l, mᵗ)` at the level of the box `(L, M, M + n)`, for the parameters
`(1, -Ψ, Ψ - 1)` with `Ψ ≠ 0, 1`: twice the weight is
`2w_Λ + (1 - n)(|l| - |m|) + ((M + n - L)|l| + 2 cont(l))/Ψ - ((M - L)|m| + 2 cont(m))/(Ψ - 1)`, where `w_Λ` is the
weight of the chain of the legs and `cont` is the sum of the contents `s - r` of the cells `(r, s)`. -/
theorem two_mul_legsWeight [CharZero K] {Ψ ψ : K} (h0 : Ψ ≠ 0) (h1 : Ψ ≠ 1) {L M n : ℕ}
    (hψ : sigma₃ 1 (-Ψ) * ψ + boxWeight 1 (-Ψ) ![L, M, M + n] = 0) (l m : YoungDiagram) :
    2 * legsWeight 1 (-Ψ) ψ ![⊥, l, m.transpose] = 2 * (legsChain l m).weight + (1 - n) * ((l.card : K) - m.card) +
      (((M : K) + n - L) * l.card + 2 * contentSum l) * Ψ⁻¹ -
        (((M : K) - L) * m.card + 2 * contentSum m) * (Ψ - 1)⁻¹ := by
  have h2 : Ψ - 1 ≠ 0 := sub_ne_zero.mpr h1
  have h3 : eps₃ (1 : K) (-Ψ) = Ψ - 1 := by unfold eps₃; ring
  have hσ : sigma₃ (1 : K) (-Ψ) ≠ 0 := by
    unfold sigma₃; rw [h3]
    exact mul_ne_zero (mul_ne_zero one_ne_zero (neg_ne_zero.mpr h0)) h2
  have hs : ψ * sigma₃ 1 (-Ψ) = (M : K) - L + n - n * Ψ := by
    have h4 : boxWeight 1 (-Ψ) ![L, M, M + n] = (L : K) - M * Ψ + (M + n) * (Ψ - 1) := by
      simp only [boxWeight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h3]
      push_cast
      ring
    linear_combination hψ - h4
  have h5 := legsWeight_eq_legsSize_add (Λ := ![⊥, l, m.transpose]) rfl (two_ne_zero (α := K)) hσ ψ
  have h6 : ((legsSize ![⊥, l, m.transpose] : ℤ) : K) = (legsChain l m).weight := by
    rw [legsSize_eq_weight, Int.cast_natCast]
  have h7 : ∑ x ∈ l.cells, ((1 - ψ * sigma₃ 1 (-Ψ) / -Ψ) / 2 + ((x.1 : K) - x.2) * 1 / -Ψ) =
      l.card * ((1 + (M - L + n - n * Ψ) / Ψ) / 2) + contentSum l * Ψ⁻¹ := by
    rw [← sum_cells_content, hs]
    exact Finset.sum_congr rfl fun x _ => by field_simp; ring
  have h8 : ∑ x ∈ m.transpose.cells, ((1 + ψ * sigma₃ 1 (-Ψ) / eps₃ 1 (-Ψ)) / 2 +
      ((x.1 : K) - x.2) * 1 / eps₃ 1 (-Ψ)) =
      m.card * ((1 + (M - L + n - n * Ψ) / (Ψ - 1)) / 2) + contentSum m * (Ψ - 1)⁻¹ := by
    rw [sum_cells_transpose, ← sum_cells_content, hs, h3]
    exact Finset.sum_congr rfl fun x _ => by simp only [Prod.fst_swap, Prod.snd_swap]; field_simp
  rw [h5, h6]
  refine (congrArg (2 * ·) (congrArg₂ (fun x y => ((legsChain l m).weight : K) + x - y) h7 h8)).trans ?_
  field_simp
  ring

end Weight

/-! ### Bounded modules -/

/-- **A criterion for bounded modules.** Let the module `U` be the sum of subspaces `S_i`, and let `L₀` be the number
`h_Λ + c_i` on `S_i`, where `h_Λ` is the conformal weight of the legs `Λ` and the `c_i` are different integers. Suppose
that `S_i = 0` if `c_i < 0`. For `c_i = d ≥ 0` suppose that the dimension of `S_i` is finite and at most the number of
the plane partitions with the legs `Λ` that do not contain the box `N` and have `d` boxes outside of the legs. Then `U`
is bounded by `(Λ, N)` (`IsBounded`). -/
theorem isBounded_of_weights {K : Type*} [Field K] [Algebra ℚ K] {ε₁ ε₂ ψ : K} {Λ : Fin 3 → YoungDiagram} {N : Box}
    {U : Type*} [AddCommGroup U] [Module K U] [VertexModule K (W1Inf K ε₁ ε₂ ψ) U] {ι : Type*} (S : ι → Submodule K U)
    {c : ι → ℤ} (hc : Function.Injective c) (htop : ⨆ i, S i = ⊤)
    (hL : ∀ i, ∀ x ∈ S i, modeL ε₁ ε₂ ψ U 0 x = (legsWeight ε₁ ε₂ ψ Λ + (c i : K)) • x) (hneg : ∀ i, c i < 0 → S i = ⊥)
    (hdim : ∀ i (d : ℕ), c i = d → FiniteDimensional K (S i) ∧
      Module.finrank K (S i) ≤ Nat.card {T : AvoidStates (legs Λ) N // T.1.size = d}) : IsBounded ε₁ ε₂ ψ Λ N U := by
  have : CharZero K := algebraRat.charZero K
  set f := modeL ε₁ ε₂ ψ U 0
  set h := legsWeight ε₁ ε₂ ψ Λ
  have h1 : ∀ i, S i ≤ f.eigenspace (h + (c i : K)) := fun i x hx => Module.End.mem_eigenspace_iff.mpr (hL i x hx)
  -- the subspaces `S_i` are the eigenspaces, and there are no other eigenvalues
  have h2 : ∀ i, f.eigenspace (h + (c i : K)) = S i :=
    eigenspace_eq_of_iSup (fun _ _ e => hc (Int.cast_injective (add_left_cancel e))) h1 htop
  have h3 : ∀ d : ℕ, (∃ i, c i = d ∧ f.eigenspace (h + d) = S i) ∨ f.eigenspace (h + d) = ⊥ := fun d => by
    by_cases hd : ∃ i, c i = d
    · obtain ⟨i, hi⟩ := hd
      exact .inl ⟨i, hi, by rw [← h2, hi, Int.cast_natCast]⟩
    · refine .inr (eigenspace_eq_bot_of_iSup h1 htop fun i e => hd ⟨i, Int.cast_injective (α := K) ?_⟩)
      rw [add_left_cancel e, Int.cast_natCast]
  refine ⟨top_le_iff.mp (htop.ge.trans (iSup_le fun i => ?_)), fun d => ?_⟩
  · obtain hi | hi := lt_or_ge (c i) 0
    · rw [hneg i hi]
      exact bot_le
    · obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le hi
      refine le_iSup_of_le d ?_
      have h4 := h1 i
      rwa [hd, Int.cast_natCast] at h4
  · obtain ⟨i, hi, h4⟩ | h4 := h3 d
    · rw [h4]
      exact hdim i d hi
    · rw [h4]
      exact ⟨inferInstance, by rw [finrank_bot]; exact Nat.zero_le _⟩

/-- **Modules with a bound by chains of horizontal strips are bounded by plane partitions.** Let `Λ = (∅, l, mᵗ)` and
`N = (L, M, M + n)`. Let the module `U` be the sum of the subspaces `U_w`, `w = 0, 1, 2, …`, and let `L₀` be the number
`h_Λ + w - w_Λ` on `U_w`, where `h_Λ` is the conformal weight of the legs and `w_Λ` the weight of their chain. Suppose
that `dim U_w` is finite and at most the number of the finite chains `l = r_D ⊆ ⋯ ⊆ r_0 = s_0 ⊇ ⋯ ⊇ s_E = m` of
horizontal strips of the weight `w` such that the cell `(M, L)` does not belong to `s_n`. Here `D` and `E ≥ n` may
depend on `w`. Then `U` is bounded by `(Λ, N)`: it is the sum of the eigenspaces of `L₀` for `h_Λ + d`,
`d = 0, 1, 2, …`, and the dimension of such an eigenspace is at most the number of the plane partitions with the legs
`Λ` that do not contain `N` and have `d` boxes outside of the legs. -/
theorem isBounded_of_chains {K : Type*} [Field K] [Algebra ℚ K] {ε₁ ε₂ ψ : K} {l m : YoungDiagram} {L M n : ℕ}
    {U : Type*} [AddCommGroup U] [Module K U] [VertexModule K (W1Inf K ε₁ ε₂ ψ) U] (S : ℕ → Submodule K U)
    (htop : ⨆ w, S w = ⊤) (hL : ∀ w, ∀ x ∈ S w, modeL ε₁ ε₂ ψ U 0 x =
      (legsWeight ε₁ ε₂ ψ ![⊥, l, m.transpose] + w - (legsChain l m).weight) • x)
    (hdim : ∀ w, FiniteDimensional K (S w) ∧ ∃ (D E : ℕ) (hE : n ≤ E), Module.finrank K (S w) ≤
      Nat.card {F : FiniteChain l m D E // F.weight = w ∧ (M, L) ∉ F.left ⟨n, Nat.lt_succ_of_le hE⟩}) :
    IsBounded ε₁ ε₂ ψ ![⊥, l, m.transpose] ![L, M, M + n] U := by
  set w₀ := (legsChain l m).weight
  refine isBounded_of_weights S (c := fun w : ℕ => (w : ℤ) - w₀)
    (fun _ _ e => Nat.cast_injective (sub_left_injective e)) htop (fun w x hx => ?_) (fun w hw => ?_) fun w d hd => ?_
  · rw [hL w x hx, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, add_sub_assoc]
  · -- there are no vectors of a weight smaller than the weight of the legs
    obtain ⟨hfin, D, E, hE, h2⟩ := hdim w
    have h3 : IsEmpty {F : FiniteChain l m D E // F.weight = w ∧ (M, L) ∉ F.left ⟨n, Nat.lt_succ_of_le hE⟩} :=
      ⟨fun F => by have := F.1.weight_legsChain_le; have := F.2.1; omega⟩
    rw [Nat.card_of_isEmpty] at h2
    exact Submodule.finrank_eq_zero.mp (Nat.le_zero.mp h2)
  · obtain rfl : w = d + w₀ := by omega
    obtain ⟨hfin, D, E, hE, h2⟩ := hdim (d + w₀)
    exact ⟨hfin, h2.trans (card_finiteChain_le hE)⟩

end W1Infinity
