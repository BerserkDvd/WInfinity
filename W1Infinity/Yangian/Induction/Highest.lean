module

public import W1Infinity.Yangian.Induction.Right
public import W1Infinity.Yangian.Restriction.M2Highest

/-!
# Highest weight classification for the M2 algebra

The choice of a level fixes coordinates on the M2 Cartan modes. One can
always use level zero. At each fixed level the sequence of remaining weights
classifies the pointed simple cyclic spans by their annihilator left ideals.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.YangianCharts

open VertexAlgebraTools W1Infinity.Yangian.Shifted

universe u

variable {K : Type u} [Field K] [Algebra ℚ K] {s p : K}
  {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

/-- A simple cyclic highest weight vector for M2 with the coordinates at level z. -/
def Highest (z : K) (π : M2 s p →ₐ[K] Module.End K M) (w : ℕ → K) (v : M) : Prop :=
  M2Highest (centralEvaluation_bijective s p) z π w v

/-- Existence of a simple cyclic highest weight module for every sequence, including nonsplit parameters. -/
theorem exists_highest (s p z : K) (w : ℕ → K) :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module K V)
      (π : M2 s p →ₐ[K] Module.End K V) (v : V), Highest z π w v ∧
      ∀ x, π x v ≠ 0 → ∃ y, π y (π x v) = v :=
  exists_m2Highest (centralEvaluation_bijective s p) z w

/-- The pointed cyclic modules have equal annihilator left ideals precisely for equal weights. -/
theorem highest_classification {z : K} {π : M2 s p →ₐ[K] Module.End K M}
    {τ : M2 s p →ₐ[K] Module.End K N} {w w' : ℕ → K} {v : M} {v' : N}
    (h : Highest z π w v) (k : Highest z τ w' v') :
    (∀ x, π x v = 0 ↔ τ x v' = 0) ↔ w = w' :=
  M2Highest.annihilator_iff h k

end W1Infinity.YangianCharts
