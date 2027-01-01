module

public import W1Infinity.Boxes.Fock.PrefixWeights
public import W1Infinity.Yangian.ScalarExtension.LevelDescent

/-!
# Changing the level without splitting the parameters

The vacuum product uses only finite sums in every coefficient, so it
commutes with extension of fields. Descend both highest relations on
one vector to get the same formula in the original field.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.Shifted

open VertexAlgebraTools GeneratingFunctions

universe u

variable {K : Type u} [Field K]

/-- Field embeddings commute with all coefficients of the vacuum product. -/
theorem map_prefixWeights {L : Type*} [Field L] (g : K →+* L) (p z c : K) (w : ℕ → K) :
    g ∘ prefixWeights p z c w = prefixWeights (g p) (g z) (g c) (g ∘ w) := by
  have h (n : ℕ) : g (levelSequence z w n) = levelSequence (g z) (g ∘ w) n := by cases n <;> rfl
  have k (n : ℕ) : g (vacSeq c n) = vacSeq (g c) n := by simp [vacSeq, apply_ite g]
  funext j
  simp only [Function.comp_apply, prefixWeights, mulSeq, shiftSeq, smul_eq_mul, map_add, map_mul, map_sum,
    map_neg, map_pow, map_natCast, h, k]

variable [Algebra ℚ K]

/-- Descent of the two simultaneous Cartan sequences from a field with roots. -/
theorem exists_prefix_all (s p z c : K) (w : ℕ → K)
    (hi : Function.Bijective (centralEvaluation s p))
    (split : ∀ (L : Type u) [Field L] [Algebra ℚ L] (a b : L),
      Function.Bijective (centralEvaluation (sigma₂ a b) (sigma₃ a b))) :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module K V)
      (π : M2 s p →ₐ[K] Module.End K V) (v : V),
      M2Highest hi z π w v ∧ M2Highest hi (c+z) π (prefixWeights p z c w) v := by
  obtain ⟨L, _, g, a, b, hs, hp⟩ := field_roots s p
  let : Algebra ℚ L := (g.comp (algebraMap ℚ K)).toAlgebra
  obtain ⟨V, _, _, π, v, h, k⟩ := W1Inf.exists_prefix a b (g z) (g c) (g ∘ w) (split L a b)
  refine descend_weights g hs hp hi (split L a b) z (c+z) w (prefixWeights p z c w) h ?_
  rw [map_prefixWeights, hp, map_add]
  exact k

end W1Infinity.Yangian.Shifted
