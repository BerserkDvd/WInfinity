module

public import VertexAlgebraTools.PlanePartitions.HookCounts
public import VertexAlgebraTools.PlanePartitions.HookSeries
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Truncating the hook formula

After multiplication by any series, factors of degree above d
can be dropped when extracting coefficient d. Group the remaining
factors by hook length and use the excess formula.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.ReversePlane

open Finset PowerSeries

/-- The inverse of the generating series of reverse plane partitions. -/
def denominator (D : YoungDiagram) := ∏ p ∈ D.cells, (1 - (X : PowerSeries ℤ) ^ hook D p)

/-- Product of the first d MacMahon denominator factors. -/
def macDen (d : ℕ) := ∏ k ∈ range d, (1 - (X : PowerSeries ℤ) ^ (k+1)) ^ (k+1)

private def cut (D : YoungDiagram) (d : ℕ) :=
  ∏ k ∈ range d, (1 - (X : PowerSeries ℤ) ^ (k+1)) ^ multiplicity D (k+1)

private theorem high (D : YoungDiagram) (d : ℕ) (F : Finset (ℕ × ℕ))
    (h : ∀ p ∈ F, d < hook D p) (P : PowerSeries ℤ) :
    coeff d (P * ∏ p ∈ F, (1 - X ^ hook D p)) = coeff d P := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a F ha ih =>
    have hn := not_le.mpr (h a (mem_insert_self _ _))
    rw [prod_insert ha, mul_comm (1 - X ^ hook D a), ← mul_assoc, mul_sub, mul_one, map_sub,
      coeff_mul_X_pow', ite_eq_right hn, sub_zero]
    exact ih fun p hp => h p (mem_insert_of_mem hp)

private theorem drop_high (D : YoungDiagram) (d : ℕ) (P : PowerSeries ℤ) :
    coeff d (P * denominator D) = coeff d (P * cut D d) := by
  let A := fun k : ℕ => D.cells.filter fun p => hook D p = k+1
  let F := (range d).biUnion A
  have hF (p : ℕ × ℕ) : p ∈ F ↔ p ∈ D.cells ∧ hook D p ≤ d := by
    simp only [F, A, mem_biUnion, mem_filter, mem_range]
    refine ⟨fun ⟨k, hk, hp, h⟩ => ⟨hp, by omega⟩, fun ⟨hp, h⟩ => ?_⟩
    have := hook_pos (D := D) (p := p) hp
    exact ⟨hook D p-1, by omega, hp, by omega⟩
  have hs : F ⊆ D.cells := fun p hp => ((hF p).mp hp).1
  rw [denominator, ← prod_inter_mul_prod_sdiff D.cells F, inter_eq_right.mpr hs, ← mul_assoc, high]
  · unfold cut
    congr 2
    rw [show F = _ from rfl, prod_biUnion]
    · exact prod_congr rfl fun k _ => prod_eq_pow_card fun p hp => by
        rw [(mem_filter.mp hp).2]
    · intro k _ l _ e
      exact disjoint_left.mpr fun p hp hq => e (Nat.succ_injective
        ((mem_filter.mp hp).2.symm.trans (mem_filter.mp hq).2))
  · intro p hp
    exact lt_of_not_ge fun e => (mem_sdiff.mp hp).2 ((hF p).mpr ⟨(mem_sdiff.mp hp).1, e⟩)

/-- The complementary denominator acquires precisely the MacMahon factors through degree d. -/
theorem Fits.coeff_rotate {D : YoungDiagram} {d n : ℕ} (h : Fits D (n-d)) (hd : d ≤ n) (P : PowerSeries ℤ) :
    coeff d (P * denominator (rotate D n)) = coeff d (P * denominator D * macDen d) := by
  have e : cut (rotate D n) d = cut D d * macDen d := by
    unfold cut macDen
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    rw [(h.mono (show n-d ≤ n-(k+1) by omega)).multiplicity_rotate (by omega) (by omega), pow_add]
  rw [drop_high, e, mul_comm (cut D d), ← mul_assoc, ← drop_high, mul_right_comm]

end VertexAlgebraTools.ReversePlane
