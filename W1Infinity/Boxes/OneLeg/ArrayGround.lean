module

public import W1Infinity.Boxes.OneLeg.ArrayDivisor
public import W1Infinity.Boxes.Induction.LegPrefix
import Mathlib.Tactic.FinCases

/-!
# The ground character of one conjugated leg

All rows start in the transverse plane. Reflect the two roots and
the two poles from each row and cancel the common origin supplied
by the vacuum numerator and the pole list.
-/

@[expose] public section

namespace W1Infinity.LegSpectrum

open VertexAlgebraTools VertexAlgebraTools.ReversePlane LegColumns BoxSet GeneratingFunctions
  W1Infinity.W1Inf.RationalModules

variable {K : Type*} [Field K] (a b : K) (i : Fin 3) (D : YoungDiagram)

private theorem rows_one :
    legsRows (oneLeg i D) = D.cells.val.map (fun p => (i, pos i p 0)) := by
  have hr (x : ℕ) : (⊥ : YoungDiagram).rowLen x = 0 := by
    by_contra h
    exact YoungDiagram.notMem_bot (x, 0) (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero h))
  have hc (y : ℕ) : (⊥ : YoungDiagram).colLen y = 0 := by
    by_contra h
    exact YoungDiagram.notMem_bot (0, y) (YoungDiagram.mem_iff_lt_colLen.mpr (Nat.pos_of_ne_zero h))
  fin_cases i <;> simp [legsRows, oneLeg, hr, hc] <;>
    refine Multiset.map_congr rfl (fun p _ => ?_) <;> congr 1 <;>
    funext r <;> fin_cases r <;> rfl

local notation "Z" => Multiset.map (boxWeight a b) (rowZeros (legsRows (oneLeg i D)))
local notation "P" => Multiset.map (boxWeight a b) (rowPoles (legsRows (oneLeg i D)))

private theorem row_zeros : (Z).map (fun y => -y) = poles a b i D.cells.val := by
  simp only [rows_one, rowZeros, Multiset.insert_eq_cons,
    Multiset.bind_cons, Multiset.bind_singleton,
    Multiset.map_add, Multiset.map_map, Function.comp_def, boxWeight_add_compl, poles]
  congr 1
  refine Multiset.map_congr rfl fun p _ => ?_
  rw [arrival_eq, position, neg_sub, sub_eq_add_neg, add_comm]

private theorem row_poles : (P).map (fun y => -y) = 0 ::ₘ zeros a b i D.cells.val := by
  simp only [rows_one, rowPoles, Multiset.insert_eq_cons,
    Multiset.bind_cons, Multiset.bind_singleton,
    Multiset.map_add, Multiset.map_map, Multiset.map_cons, Function.comp_def, boxWeight_add_single, boxWeight_zero,
    neg_zero, neg_add, zeros, position, sub_eq_add_neg]

/-- At level zero each cell contributes the two numerator and two denominator factors. -/
theorem ground_divisor {χ : ℕ → K} (h : ReflectedDivisor (sigma₃ a b) 0 (Z) (P) χ) :
    HasDivisor (sigma₃ a b) χ (zeros a b i D.cells.val) (poles a b i D.cells.val) := by
  unfold ReflectedDivisor at h
  simp only [mul_zero, neg_zero, zero_sub, Multiset.map_cons, row_zeros, row_poles] at h
  exact hasDivisor_cons.mp h

end W1Infinity.LegSpectrum
