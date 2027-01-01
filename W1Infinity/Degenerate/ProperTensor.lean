module

public import W1Infinity.Degenerate.TensorQuotient
public import W1Infinity.Degenerate.CurrentString
public import W1Infinity.Degenerate.ParticleMoments
import VertexAlgebraTools.LinearAlgebra.MomentDetection

/-!
# Properness of the cyclic subspace at the diagram momenta

The moment relation vanishes on the cyclic module by factorization.
It acts nontrivially on the entire tensor by the current calculation
on just the first factor. This works for every admissible assignment.
-/

@[expose] public section

namespace W1Infinity.Degenerate

open VertexAlgebraTools GeneratingFunctions W1Infinity.W1Inf

variable {K : Type*} [Field K] [Algebra ℚ K] {a b z : K}

/-- On a module with a string for the index `n` the moment determinant of size `n + 1` does not act by zero. -/
theorem GroundTensor.HasString.detect {X : GroundTensor a b z} {n : ℕ} (h : X.HasString n) :
    m2Action a b z X.carrier (currentMinor (sigma₂ a b) (sigma₃ a b) n) ≠ 0 := by
  obtain ⟨x, c, hx, hc, he⟩ := h
  change (m2Action a b z X.carrier).toRingHom (momentMinor _ n) ≠ 0
  rw [map_momentMinor]
  apply momentMinor_ne_zero hc _ hx
  intro m hm d
  exact (LinearMap.congr_fun (m2Action_vertical a b z X.carrier m) _).trans (he m hm d)

namespace BosonParameters

variable (E : BosonParameters K)

/-- A nonempty stack admits a current string from its first boson. -/
theorem string_stack {X : GroundTensor (E.e 0) (E.e 1) z} {n : ℕ} (h : X.HasString n)
    (L : List Assignment) : (E.stack X L).HasString n := by
  induction L generalizing z with
  | nil => exact h
  | cons A L ih => exact ih (h.tensor_boson (E.nonzero A.kind) (E.charge_one A.kind) (E.momentum A.particles))

/-- At each admissible assignment the M2 orbit of the ground vector is a proper subspace. -/
theorem proper {A : Assignment} {L : List Assignment} (h : E.admissible (A :: L)) :
    let X := E.stack (E.factor A.kind A.particles) L
    cyclicSubspace (m2Action (E.e 0) (E.e 1) (E.total (E.level A.kind) L) X.carrier) X.vector ≠ ⊤ := by
  let X := E.stack (E.factor A.kind A.particles) L
  let π := m2Action (E.e 0) (E.e 1) (E.total (E.level A.kind) L) X.carrier
  let l := ((A :: L).flatMap Assignment.particles).map E.line
  let d := currentMinor (sigma₂ (E.e 0) (E.e 1)) (sigma₃ (E.e 0) (E.e 1)) l.length
  have hs : X.HasString l.length :=
    E.string_stack (X := E.factor A.kind A.particles) (GroundTensor.string_boson
      (E.nonzero A.kind) (E.charge_one A.kind) (E.momentum A.particles) l.length) L
  obtain ⟨ρ, e⟩ := E.quotient h
  change cyclicSubspace π X.vector ≠ ⊤
  intro ht
  apply hs.detect
  apply LinearMap.ext
  intro x
  have hx : x ∈ cyclicSubspace π X.vector := by rw [ht]; trivial
  have hd : (particleHom l).rangeRestrict d = 0 := Subtype.ext (particleHom_minor l)
  have eq := e d ⟨x, hx⟩
  rw [hd, map_zero, LinearMap.zero_apply] at eq
  exact eq.symm

end BosonParameters

end W1Infinity.Degenerate
