module

public import W1Infinity.Boxes.OneLeg.ArrayDivisor
public import W1Infinity.Boxes.OneLeg.StepStates
import Mathlib.Algebra.CharP.Algebra

/-!
# A pole for each legal increment

The next position is a denominator root. Neither possible canceling
numerator root occurs, since it would require an occupied position
in the unit square of the move. The departure count also excludes
the return transition at that parameter.
-/

@[expose] public section

namespace W1Infinity.LegSpectrum

open VertexAlgebraTools VertexAlgebraTools.ReversePlane GeneratingFunctions W1Infinity.W1Inf.RationalModules Yangian
  Polynomial

variable {K : Type*} [Field K] {a b : K} (i : Fin 3) {D : YoungDiagram}
  {u v : RPP D} {p : ℕ × ℕ}

private theorem pole_criterion {σ s : K} {Z Q : Multiset K} {χ : ℕ → K} (hσ : σ ≠ 0)
    (h : HasDivisor σ χ Z Q) (hz : s ∉ Z) (hq : s ∈ Q) :
    ∀ q ∈ hankelIdeal χ, q.eval s = 0 := by
  intro q hq'
  have hd := (h.mem_hankelIdeal_iff_dvd hσ).mp hq'
  have h1 : X-C s ∣ (Q.map fun a => X-C a).prod := by
    rwa [dvd_iff_isRoot, ← mem_roots (monic_multisetProd_X_sub_C _).ne_zero, roots_multiset_prod_X_sub_C]
  have h2 : ¬IsRoot (Z.map fun a => X-C a).prod s := by
    rwa [← mem_roots (monic_multisetProd_X_sub_C _).ne_zero, roots_multiset_prod_X_sub_C]
  have he := dvd_iff_isRoot.mp (h1.trans hd)
  rw [IsRoot, eval_mul] at he
  exact (mul_eq_zero.mp he).resolve_right h2

variable [Algebra ℚ K] (hab : LinearIndependent ℚ ![a, b])

include hab

private theorem no_zero (h : Step u v p) :
    arrival a b i (site u p) ∉ zeros a b i (sites u) := by
  intro he
  rcases Multiset.mem_add.mp he with he | he
  · obtain ⟨⟨x, y⟩, hq, he⟩ := Multiset.mem_map.mp he
    rw [← first] at he
    have e := position_injective i hab he
    unfold nextSite at e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    exact h.vacant (w := (x, y)) ⟨by omega, by omega⟩
      ⟨by simp only [nextSite]; omega, by simp only [nextSite]; omega⟩
      (fun he => by have := congrArg Prod.snd he; dsimp at this; omega) hq
  · obtain ⟨⟨x, y⟩, hq, he⟩ := Multiset.mem_map.mp he
    rw [← second] at he
    have e := position_injective i hab he
    unfold nextSite at e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    exact h.vacant (w := (x, y)) ⟨by omega, by omega⟩
      ⟨by simp only [nextSite]; omega, by simp only [nextSite]; omega⟩
      (fun he => by have := congrArg Prod.fst he; dsimp at this; omega) hq

/-- Reverse plane partitions with their two-factor functions satisfy the transition criterion. -/
theorem spectrum {χ : ℕ → K}
    (hχ : HasDivisor (sigma₃ a b) χ (zeros a b i D.cells.val) (poles a b i D.cells.val)) :
    StepSpectrum a b (volume (D := D)) (eigen a b i χ) := by
  have _ : CharZero K := algebraRat.charZero K
  have hσ := sigma₃_ne_zero_of_independent hab
  refine ⟨(boxPsi_injective hσ χ).comp (moves_injective i hab D), ?_⟩
  intro v n hv
  obtain ⟨u, p, h⟩ := predecessor v (by omega)
  refine ⟨u, arrival a b i (site u p), Nat.succ.inj (h.volume_eq.symm.trans hv),
    arrival_ne i hab _, pole_criterion hσ (eigen_divisor hσ hχ u) (no_zero i hab h) ?_, ?_, ?_⟩
  · exact Multiset.mem_add.mpr (.inr (Multiset.mem_map.mpr ⟨_, Multiset.mem_map.mpr ⟨p, h.cell, rfl⟩, rfl⟩))
  · rw [eigen, eigen, moves, moves, h.departures_eq, Multiset.map_cons, boxPsi_cons hσ]
  · intro t he
    rw [eigen, eigen, ← boxPsi_cons hσ] at he
    have eq := boxPsi_injective hσ χ he
    rw [moves, moves, ← Multiset.map_cons] at eq
    exact h.no_return t (Multiset.map_injective (arrival_injective i hab) eq)

end W1Infinity.LegSpectrum
