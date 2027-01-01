module

public import W1Infinity.Yangian.Basis.Charts
public import VertexAlgebraTools.LinearAlgebra.WordFiltration
public import W1Infinity.Yangian.Cuts.ChartWords
import W1Infinity.Yangian.Chart.LoopShiftLead
import W1Infinity.Yangian.ScalarExtension.Descent
import W1Infinity.Yangian.BaseChange
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-!
# Straightening the nonnegative modes inside the M2 image

The change of generators is triangular for the vertical filtration. Consequently
the modified modes have the same filtration and their brackets lower the cost by
one. Ordered products span the image for any order, including after descent.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.YangianCharts

open VertexAlgebraTools W1Infinity.DoubleCurrent W1Infinity.DoubleCurrent.LoopShift W1Infinity.DoubleCurrent.Weights
open W1Infinity.Yangian W1Infinity.Yangian.AffineYangian W1Infinity.Yangian.Shifted
open TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type*} [CommRing R] [Algebra ℚ R]

section Roots

variable (a b : R)

local notation "s" => sigma₂ a b
local notation "p" => sigma₃ a b
local notation "Y" => AffineYangian (s) (p)
local notation "t" => m2Mode (s) (p)
local notation "g" => RankOne.expand b (t)
local notation "H" => RankOne.full_of_laws (laws a b)
local notation "V" => vert.fil (1 : R) (g) True
local notation "F" => vert.family (1 : R) (g) True

/-- The nonnegative chart, filtered by the first index. -/
def positiveModes : VertexAlgebraTools.Weighted (ℕ × ℕ) (Y) :=
  ⟨fun i => chartMode (s) (p) i.1 i.2, fun i => i.1⟩

local notation "U" => positiveModes a b

private theorem chart_eq (n m : ℕ) :
    chartMode (s) (p) n m = modified (g) none n m := by
  induction d : m-2*n using Nat.strong_induction_on generalizing n with
  | _ d ih =>
    rw [chartMode]
    split
    next h =>
      rw [modified_inner _ _ h]
      clear ih d
      induction m with
      | zero => rfl
      | succ m ind =>
        rw [inner, Ring.lie_def, stripMode, ind (by omega)]
        rfl
    next h =>
      rw [modified_outer _ _ (by omega), Ring.lie_def, ih (m-2*(n+1)) (by omega) (n+1) rfl]
      rfl

private theorem letter_cost (i : Index R 1 True) : (F).deg i = (i.val.2.1 : ℤ) := by
  simp [family, Weights.vert, wt]

private theorem cost_nonneg (l : List (Index R 1 True)) : 0 ≤ (F).cost l := by
  induction l with
  | nil => exact le_rfl
  | cons i l ih =>
    rw [VertexAlgebraTools.Weighted.cost_cons, letter_cost]
    exact add_nonneg (Int.natCast_nonneg _) ih

/-- The original mode has the same cost in the modified chart. -/
theorem original_mem (n m : ℕ) : t n m ∈ (U).piece R n := by
  induction n using Nat.strong_induction_on generalizing m with
  | _ n ih =>
    have le : V ((n : ℤ)-1) ≤ (U).piece R ((n : ℤ)-1) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨l, hl, rfl⟩
      apply (U).mono R hl
      induction l with
      | nil => exact (U).word_mem R []
      | cons i l ind =>
        rw [VertexAlgebraTools.Weighted.cost_cons, letter_cost] at hl
        rw [VertexAlgebraTools.Weighted.cost_cons, VertexAlgebraTools.Weighted.word_cons, letter_cost]
        have h := cost_nonneg a b l
        refine (U).mul R ?_ (ind (by omega))
        have hx := ih i.val.2.1 (by omega) i.val.2.2
        rcases i with ⟨⟨slot, j, k⟩, _⟩
        change (1 : R) • g (slot, j, k) ∈ (U).piece R j
        rw [one_smul]
        cases slot with
        | none => exact hx
        | some X => exact Submodule.smul_mem _ (X 0 0 * b) hx
    have e := (U).mono R (show (n : ℤ)-1 ≤ n by omega) (le (broad_error (H) none n m))
    rw [← chart_eq] at e
    exact (Submodule.sub_mem_iff_right _ ((U).mem R (n, m))).mp e

private theorem filter_le (d : ℤ) : V d ≤ (U).piece R d := by
  apply VertexAlgebraTools.Weighted.le_of_mem
  rintro ⟨⟨slot, j, k⟩, h⟩
  rw [letter_cost]
  change (1 : R) • g (slot, j, k) ∈ (U).piece R j
  rw [one_smul]
  cases slot with
  | none => exact original_mem a b j k
  | some X => exact Submodule.smul_mem _ (X 0 0 * b) (original_mem a b j k)

/-- Commutators of chart modes lower the filtration by one. -/
theorem positive_bracket (i j : ℕ × ℕ) :
    ⁅(U).val i, (U).val j⁆ ∈ (U).piece R ((U).deg i + (U).deg j - 1) := by
  obtain ⟨n, m⟩ := i
  obtain ⟨k, l⟩ := j
  apply filter_le
  change ⁅chartMode (s) (p) n m, chartMode (s) (p) k l⁆ ∈ V ((n : ℤ)+k-1)
  rw [chart_eq, chart_eq, ← sub_add_cancel (modified (g) none n m) (g (none, n, m)), add_lie]
  have hx := modified_cost (H) none k l
  apply add_mem
  · exact vert.widen _ _ _ (by omega) (vert_bracket (broad_error (H) none n m) hx)
  · refine vert.widen _ _ _ ?_ (vert.scalar_acts True (H) (one_mul a).symm n m hx)
    simp only [Weights.vert, one_mul, zero_mul, add_zero]
    omega

private theorem split_chart_span (r : ℕ × ℕ → ℕ × ℕ → Prop) [Std.Total r] [IsTrans _ r] :
    (m2ToYangian (s) (p)).range.toSubmodule ≤ Submodule.span R (Set.range (chartWord (s) (p) (r := r))) := by
  have h : (m2ToYangian (s) (p)).range ≤ Algebra.adjoin R (Set.range (U).val) := by
    have ht (n m : ℕ) : t n m ∈ Algebra.adjoin R (Set.range (U).val) :=
      (U).piece_le R n (original_mem a b n m)
    rw [range_le_iff]
    exact ⟨fun m => ht 0 m, by rw [← m2Mode_two_zero]; exact ht 2 0⟩
  refine le_trans (show _ ≤ (Algebra.adjoin R (Set.range (U).val)).toSubmodule from h) ?_
  rw [← VertexAlgebraTools.Weighted.ordered_span _ _ r (fun i => Int.natCast_nonneg i.1) (positive_bracket a b)]
  apply Submodule.span_mono
  rintro _ ⟨l, hl, rfl⟩
  exact ⟨⟨l, hl⟩, rfl⟩

end Roots

/-- The nonnegative ordered monomials, without central powers, span precisely the M2 image. -/
theorem chart_span (s p : R) (r : ℕ × ℕ → ℕ × ℕ → Prop) [Std.Total r] [IsTrans _ r] :
    Submodule.span R (Set.range (chartWord s p (r := r))) = (m2ToYangian s p).range.toSubmodule := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨i, rfl⟩
    exact chartWord_mem s p i
  cases subsingleton_or_nontrivial R with
  | inl hs =>
    have := Module.subsingleton R (AffineYangian s p)
    intro x _
    rw [Subsingleton.elim x 0]
    exact zero_mem _
  | inr hn =>
    obtain ⟨T, _, _, _, _, a, b, h₂, h₃⟩ := exists_free_parameter_roots s p
    let : Algebra ℚ T := Algebra.compHom T (algebraMap ℚ R)
    let e := baseChange h₂ h₃
    let N := Submodule.span R (Set.range (chartWord s p (r := r)))
    have h : Submodule.span T (Set.range (chartWord (sigma₂ a b) (sigma₃ a b) (r := r))) ≤
        (N.baseChange T).comap e.symm.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change e.symm (chartWord _ _ i) ∈ N.baseChange T
      have hi : e (1 ⊗ₜ[R] chartWord s p i) = chartWord (sigma₂ a b) (sigma₃ a b) i := by
        rw [show e = baseChange h₂ h₃ from rfl, baseChange_tmul, one_smul, specialize_chartWord]
      rw [← hi, e.symm_apply_apply]
      exact Submodule.tmul_mem_baseChange_of_mem _ (Submodule.subset_span ⟨i, rfl⟩)
    rw [← Submodule.baseChange_le_iff (A := T), Submodule.baseChange_le_iff_le_comap]
    intro x hx
    change _ ∈ (m2ToYangian s p).range at hx
    have hx' := h (split_chart_span a b r (specialize_mem_range (algebraMap R T) h₂ h₃ hx))
    change e.symm (specialize _ h₂ h₃ x) ∈ N.baseChange T at hx'
    have he : e (1 ⊗ₜ[R] x) = specialize _ h₂ h₃ x := by simp [e]
    rw [← he, e.symm_apply_apply] at hx'
    exact hx'

end W1Infinity.YangianCharts
