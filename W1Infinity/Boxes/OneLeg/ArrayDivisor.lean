module

public import W1Infinity.Boxes.OneLeg.ArrayPositions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The two linear factors per cell

With position x in the conjugate spectral variable, the two zeros
are x minus each transverse parameter and the poles are x and x
plus the axial parameter. At a move the three new zeros and three
new poles cancel exactly the factors that change at the old site.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.LegSpectrum

open VertexAlgebraTools VertexAlgebraTools.ReversePlane GeneratingFunctions W1Infinity.Yangian W1Inf.RationalModules

variable {K : Type*} [Field K] (a b : K) (i : Fin 3) {D : YoungDiagram}

/-- Numerator roots of the product indexed by occupied sites. -/
def zeros (S : Multiset (ℕ × ℕ)) :=
  S.map (fun p => position a b i p - root a b (i+1)) +
    S.map (fun p => position a b i p - root a b (i+2))

/-- Denominator roots of the product indexed by occupied sites. -/
def poles (S : Multiset (ℕ × ℕ)) := S.map (position a b i) + S.map (arrival a b i)

/-- The candidate joint character obtained by successive raising transitions. -/
def eigen (χ : ℕ → K) (v : RPP D) := boxPsi a b χ (moves a b i v)

private theorem zeros_move (p : ℕ × ℕ) :
    boxZeros a b {arrival a b i p} = zeros a b i {nextSite p} + {position a b i p} := by
  simp only [boxZeros, zeros, Multiset.map_singleton, ← show arrival a b i p =
    position a b i (nextSite p) from rfl]
  have he : position a b i p = arrival a b i p - root a b i := by rw [arrival_eq, add_sub_cancel_right]
  rw [he]
  fin_cases i <;> simp [root, -Multiset.singleton_add, -Multiset.cons_add] <;> ac_rfl

private theorem poles_move (p : ℕ × ℕ) :
    boxPoles a b {arrival a b i p} = zeros a b i {p} + {arrival a b i (nextSite p)} := by
  have h1 : arrival a b i p + root a b (i+1) = position a b i p - root a b (i+2) := by
    rw [arrival_eq]
    fin_cases i <;> simp [root, eps₃] <;> ring
  have h2 : arrival a b i p + root a b (i+2) = position a b i p - root a b (i+1) := by
    rw [arrival_eq]
    fin_cases i <;> simp [root, eps₃] <;> ring
  rw [arrival_eq a b i (nextSite p)]
  simp only [boxPoles, zeros, Multiset.map_singleton, ← h1, ← h2,
    ← show arrival a b i p = position a b i (nextSite p) from rfl]
  fin_cases i <;> simp [root, -Multiset.singleton_add, -Multiset.cons_add] <;> ac_rfl

variable {a b i} {p : ℕ × ℕ} {u v : RPP D}

private theorem step_product {η : ℕ → K} (hσ : sigma₃ a b ≠ 0) (h : Step u v p)
    (he : HasDivisor (sigma₃ a b) η (zeros a b i (sites u)) (poles a b i (sites u))) :
    HasDivisor (sigma₃ a b) (boxPsi a b η {arrival a b i (site u p)})
      (zeros a b i (sites v)) (poles a b i (sites v)) := by
  apply (he.boxPsi hσ _).iff_add_eq_add.mpr
  rw [zeros_move, poles_move]
  obtain ⟨S, hS⟩ := Multiset.exists_cons_of_mem
    (show site u p ∈ sites u from Multiset.mem_map.mpr ⟨p, h.cell, rfl⟩)
  have e := h.sites_eq
  rw [hS, Multiset.cons_swap (nextSite _) (site u p)] at e
  have hv := (Multiset.cons_inj_right _).mp e
  rw [hS, hv]
  simp only [zeros, poles, Multiset.map_add, Multiset.map_singleton, ← Multiset.singleton_add,
    ← show arrival a b i (site u p) = position a b i (nextSite (site u p)) from rfl]
  ac_rfl

/-- The candidate joint character is the product of the indicated two-factor functions. -/
theorem eigen_divisor {χ : ℕ → K} (hσ : sigma₃ a b ≠ 0)
    (hχ : HasDivisor (sigma₃ a b) χ (zeros a b i D.cells.val) (poles a b i D.cells.val)) (v : RPP D) :
    HasDivisor (sigma₃ a b) (eigen a b i χ v) (zeros a b i (sites v)) (poles a b i (sites v)) := by
  induction v using WellFounded.induction (measure volume).wf with
  | h v ih =>
    by_cases hv : volume v = 0
    · have he := conservation v
      rw [departures_zero hv, add_zero, Multiset.map_zero, add_zero] at he
      rw [he, eigen, moves, departures_zero hv, Multiset.map_zero, boxPsi_zero hσ]
      exact hχ
    obtain ⟨u, p, h⟩ := predecessor v hv
    have hi := ih u (show volume u < volume v by rw [h.volume_eq]; omega)
    rw [eigen, moves, h.departures_eq, Multiset.map_cons, boxPsi_cons hσ]
    exact step_product hσ h hi

end W1Infinity.LegSpectrum
