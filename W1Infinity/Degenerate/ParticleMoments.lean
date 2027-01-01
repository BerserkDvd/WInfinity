module

public import W1Infinity.Degenerate.ParticleKernel
public import VertexAlgebraTools.LinearAlgebra.MomentMinor

/-!
# The moment relation in the particle representation

A new position acts by multiplication by the Laurent variable.
All old positions act coefficientwise. Therefore the positions
commute and the current is the weighted sum of their powers.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Degenerate

open VertexAlgebraTools Yangian.Particles Yangian.Shifted FormalCalculus

variable {K : Type*} [Field K] [Algebra ℚ K] {s p : K} {n : ℕ}

/-- The determinant of size `n + 1` with the entries `t₀,ₙ₊₁₊ᵢ₋ⱼ`, an element of the algebra of M2 branes. -/
def currentMinor (s p : K) (n : ℕ) := momentMinor (M2.t s p 0) n

namespace PointSpace

/-- Each nonnegative current is a weighted sum of powers of commuting coordinates. -/
def HasPositions (P : PointSpace s p) (n : ℕ) : Prop :=
  ∃ (x : Fin n → Module.End K P.carrier) (w : Fin n → K),
    (∀ i j, Commute (x i) (x j)) ∧ ∀ m : ℕ, P.current m = ∑ i, w i • x i ^ m

/-- One further point contributes one more term to each moment. -/
theorem HasPositions.add {P : PointSpace s p} (h : P.HasPositions n) (ℓ : LineKind s p) :
    (P.add ℓ 0).HasPositions (n+1) := by
  obtain ⟨x, w, hc, hx⟩ := h
  let f := mapCoeffHom K P.carrier
  let y : Fin (n+1) → Module.End K (HahnSeries ℤ P.carrier) := Fin.cons (mulX 1) (fun i => f (x i))
  refine ⟨y, Fin.cons ℓ.ε' w, ?_, ?_⟩
  · intro i j
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
    · exact Commute.refl _
    · exact (LinearMap.ext (mapCoeff_mulX (x b) 1)).symm
    · exact LinearMap.ext (mapCoeff_mulX (x a) 1)
    · exact (hc a b).map f
  · intro m
    change f (P.current m) + ℓ.ε' • mulX m = _
    rw [Fin.sum_univ_succ, hx, map_sum, add_comm]
    simp only [y, Fin.cons_zero, Fin.cons_succ, map_smul, map_pow]
    exact congrArg (fun z => (∑ i, w i • f (x i) ^ m) + ℓ.ε' • z) (mulX_pow m).symm

/-- The position representation has the stated list of points. -/
theorem HasPositions.positions {P : PointSpace s p} (h : P.HasPositions n) (L : List (LineKind s p)) :
    (P.positions L).HasPositions (n + L.length) := by
  induction L generalizing n P with
  | nil => exact h
  | cons ℓ L ih =>
    rw [List.length_cons, show n + (L.length + 1) = n+1+L.length by omega]
    exact ih (h.add ℓ)

/-- The representation with no points has an empty moment sum. -/
theorem hasPositions_empty (s p : K) : (empty s p).HasPositions 0 := by
  refine ⟨Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, fun m => ?_⟩
  exact (Finset.sum_empty).symm

end PointSpace

/-- A specific relation in the scalar operator image for every finite list. -/
theorem particleHom_minor (L : List (LineKind s p)) :
    particleHom L (currentMinor s p L.length) = 0 := by
  let P := (PointSpace.empty s p).positions L
  have h : P.HasPositions L.length := by
    simpa only [zero_add] using (PointSpace.hasPositions_empty s p).positions L
  obtain ⟨x, w, hc, hx⟩ := h
  change P.hom.toRingHom (momentMinor (M2.t s p 0) L.length) = 0
  rw [map_momentMinor]
  exact momentMinor_eq_zero _ x w hc fun m => (P.action.m2.hom_vertical m).trans (hx m)

end W1Infinity.Degenerate
