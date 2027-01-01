module

public import W1Infinity.Yangian.Basis.Filtration
public import W1Infinity.Yangian.Cuts.Overlap

/-!
# Replacing the strip in the chart filtration

Adjoin the central letter at cost zero. Commutation still lowers total cost
by one. In the strip the replacement of the raising operator by the first
lowering mode changes each letter by a term of strictly smaller cost.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.YangianCharts

open VertexAlgebraTools W1Infinity.DoubleCurrent W1Infinity.Yangian W1Infinity.Yangian.AffineYangian
open W1Infinity.Yangian.Shifted W1Infinity.Yangian.SphereGluing

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type*} [CommRing R] [Algebra ℚ R] (a b : R)

local notation "s" => sigma₂ a b
local notation "p" => sigma₃ a b
local notation "Y" => AffineYangian (s) (p)
local notation "t" => m2Mode (s) (p)
local notation "U" => positiveModes a b

/-- The chart filtration with the level as one additional letter. -/
def chartFamily : VertexAlgebraTools.Weighted (Option (ℕ × ℕ)) (Y) :=
  ⟨fun i => i.elim (psi (s) (p) 0) (U).val, fun i => i.elim 0 (U).deg⟩

local notation "G" => chartFamily a b

private theorem old_le (d : ℤ) : (U).piece R d ≤ (G).piece R d :=
  (U).le_of_mem R (G) (fun i => (G).mem R (some i)) d

/-- The chart filtration is almost commutative, including the central letter. -/
theorem family_bracket (i j : Option (ℕ × ℕ)) :
    ⁅(G).val i, (G).val j⁆ ∈ (G).piece R ((G).deg i + (G).deg j - 1) := by
  cases i with
  | none =>
    change ⁅psi (s) (p) 0, _⁆ ∈ _
    rw [psi_central (by decide)]
    exact zero_mem _
  | some i =>
    cases j with
    | none =>
      change ⁅_, psi (s) (p) 0⁆ ∈ _
      rw [← lie_skew, psi_central (by decide), neg_zero]
      exact zero_mem _
    | some j => exact old_le a b _ (positive_bracket a b i j)

private theorem bracket_cost {x y : Y} {d e : ℤ} (hx : x ∈ (G).piece R d) (hy : y ∈ (G).piece R e) :
    ⁅x, y⁆ ∈ (G).piece R (d + e - 1) := by
  have hl (i) : (G).Acts R ((G).val i) ((G).deg i - 1) := by
    apply VertexAlgebraTools.Weighted.acts_of_gen
    intro j
    rw [sub_add_eq_add_sub]
    exact family_bracket a b i j
  have hr : (G).Acts R x (d-1) := by
    apply VertexAlgebraTools.Weighted.acts_of_gen
    intro j
    rw [← lie_skew, add_comm (d-1), ← add_sub_assoc, add_comm ((G).deg j) d]
    have h := hl j hx
    rw [sub_add_eq_add_sub, add_comm ((G).deg j) d] at h
    exact neg_mem h
  rw [← sub_add_eq_add_sub]
  exact hr hy

private theorem t_mem (n m : ℕ) : t n m ∈ (G).piece R n :=
  old_le a b n (original_mem a b n m)

private theorem strip_mem (n j : ℕ) : stripMode (s) (p) n j ∈ (G).piece R n := by
  induction j with
  | zero => exact t_mem a b n 0
  | succ j ih =>
    rw [stripMode, ← Ring.lie_def]
    refine Submodule.smul_mem _ _ ?_
    exact (G).mono R (by omega) (bracket_cost a b (t_mem a b 1 2) ih)

/-- Replacing the operator in the recurrence changes the result by a lower degree term. -/
theorem inner_error (n j : ℕ) :
    stripMode (s) (p) n j - innerMode (s) (p) n j ∈ (G).piece R ((n : ℤ)-1) := by
  induction j with
  | zero => rw [stripMode, innerMode, sub_self]; exact zero_mem _
  | succ j ih =>
    have hf : f (s) (p) 0 ∈ (G).piece R 0 := by
      have h := t_mem a b 0 1
      rw [m2Mode, raise_zero, vertical_one, neg_mem_iff, Nat.cast_zero] at h
      exact h
    have hz : psi (s) (p) 0 ∈ (G).piece R 0 := (G).mem R none
    have h₁ : ⁅t 1 2, stripMode (s) (p) n j - innerMode (s) (p) n j⁆ ∈ (G).piece R ((n : ℤ)-1) :=
      (G).mono R (by omega) (bracket_cost a b (t_mem a b 1 2) ih)
    have h₂ : ⁅t 1 2 - f (s) (p) 1, innerMode (s) (p) n j⁆ ∈ (G).piece R ((n : ℤ)-1) := by
      have hm : innerMode (s) (p) n j ∈ (G).piece R n :=
        (Submodule.sub_mem_iff_right _ (strip_mem a b n j)).mp ((G).mono R (by omega) ih)
      rw [m2Mode_one_two, add_sub_cancel_left, smul_lie, psi_zero_mul_lie]
      refine Submodule.smul_mem _ _ ?_
      exact (G).mono R (by omega) ((G).mul R hz (bracket_cost a b hf hm))
    rw [stripMode, innerMode, ← Ring.lie_def, ← Ring.lie_def, ← smul_sub]
    refine Submodule.smul_mem _ _ ?_
    rw [lie_sub] at h₁
    rw [sub_lie] at h₂
    simpa only [sub_add_sub_cancel] using add_mem h₁ h₂

end W1Infinity.YangianCharts
