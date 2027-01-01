module

public import W1Infinity.Yangian.Induction.Highest
public import W1Infinity.Yangian.Restriction.WeightChange

/-!
# Highest weight coordinates independent of the choice of level

The original diagonal and lowering modes recognize the same vectors as the
chart modes at any level. Diagonal eigenvalues classify these pointed simple
modules. Changing the level gives a bijection of all Cartan sequences.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.YangianCharts

open VertexAlgebraTools W1Infinity.Yangian.Shifted

universe u

variable {K : Type u} [Field K] [Algebra ℚ K] {s p : K}
  {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {π : M2 s p →ₐ[K] Module.End K M} {τ : M2 s p →ₐ[K] Module.End K N}
  {v : M} {v' : N} {z z' : K} {w w' c c' : ℕ → K}

/-- The words in the generators `t_{n,m}`, ordered by decreasing charge, span the algebra of M2 branes. This follows
from `m2_basis`. -/
theorem charge_span (s p : K) : ChargeSpan s p := by
  obtain ⟨u, hu⟩ := m2_basis s p chargeOrder
  unfold ChargeSpan
  rw [← show ⇑u = m2Word (r := chargeOrder) s p from funext hu]
  exact u.span_eq

/-- Intrinsic and chart highest-vector tests are equivalent, at any chosen level. -/
theorem highest_iff_diagonal (z : K) :
    (∃ w, Highest z π w v) ↔ ∃ c, DiagonalHighest π c v := by
  constructor
  · rintro ⟨w, h⟩
    exact M2Highest.diagonal h
  · rintro ⟨c, h⟩
    exact h.highest (centralEvaluation_bijective s p) z (charge_span s p)

private theorem same_weights (h : DiagonalHighest π c v) (k : DiagonalHighest τ c v')
    (hv : Highest z π w v) (hw : Highest z τ w' v') : w = w' := by
  funext j
  obtain ⟨a, ha, ha'⟩ := h.common_cartan (centralEvaluation_bijective s p) z k (charge_span s p) (j+1)
  unfold Highest M2Highest at hv hw
  have H : w j = a := smul_left_injective K h.ne ((hv.weight (j+1)).symm.trans ha)
  have H' : w' j = a := smul_left_injective K k.ne ((hw.weight (j+1)).symm.trans ha')
  exact H.trans H'.symm

/-- The original diagonal weights determine the annihilator of the pointed simple cyclic module. -/
theorem diagonal_classification (h : DiagonalHighest π c v) (k : DiagonalHighest τ c' v') :
    (∀ x, π x v = 0 ↔ τ x v' = 0) ↔ c = c' := by
  constructor
  · intro he
    funext j
    have hx := he (M2.t s p j j - algebraMap K _ (c j))
    simp only [map_sub, map_smul, map_one, Algebra.algebraMap_eq_smul_one, LinearMap.sub_apply,
      LinearMap.smul_apply, one_apply_eq_self, h.weight, k.weight, sub_eq_zero] at hx
    exact smul_left_injective K k.ne (hx.mp trivial).symm
  · rintro rfl
    obtain ⟨w, hv⟩ := (highest_iff_diagonal 0).mpr ⟨_, h⟩
    obtain ⟨w', hw⟩ := (highest_iff_diagonal 0).mpr ⟨_, k⟩
    exact (highest_classification hv hw).mpr (same_weights h k hv hw)

private theorem relevel (z' : K) (h : Highest z π w v) : ∃ b, Highest z' π b v :=
  (highest_iff_diagonal z').mpr ((highest_iff_diagonal z).mp ⟨_, h⟩)

/-- Changing the level while keeping the same representation and vector. -/
theorem exists_levelChange (s p z z' : K) (w : ℕ → K) :
    ∃ b, ∀ (V : Type u) [AddCommGroup V] [Module K V] (ρ : M2 s p →ₐ[K] Module.End K V) (u : V),
      Highest z ρ w u → Highest z' ρ b u := by
  obtain ⟨V, _, _, ρ, u, h, _⟩ := exists_highest s p z w
  obtain ⟨b, hb⟩ := relevel z' h
  refine ⟨b, ?_⟩
  intro V' _ _ ρ' u' h'
  obtain ⟨b', hb'⟩ := relevel z' h'
  have e := (highest_classification hb hb').mp ((highest_classification h h').mpr rfl)
  exact e.symm ▸ hb'

/-- Cartan coordinates at a second level. -/
def newWeights (s p z z' : K) (w : ℕ → K) := (exists_levelChange s p z z' w).choose

/-- Changing the level preserves the highest vector in modules of any universe. -/
theorem highest_newWeights (z' : K) (h : Highest z π w v) : Highest z' π (newWeights s p z z' w) v := by
  obtain ⟨V, _, _, ρ, u, h₀, _⟩ := exists_highest s p z w
  have hb : Highest z' ρ (newWeights s p z z' w) u := (exists_levelChange s p z z' w).choose_spec V ρ u h₀
  obtain ⟨b, h'⟩ := relevel z' h
  have e := (highest_classification hb h').mp ((highest_classification h₀ h).mpr rfl)
  exact e.symm ▸ h'

/-- Two successive changes of level compose. -/
theorem newWeights_trans (s p z z' z'' : K) (w : ℕ → K) :
    newWeights s p z' z'' (newWeights s p z z' w) = newWeights s p z z'' w := by
  obtain ⟨V, _, _, ρ, u, h, _⟩ := exists_highest s p z w
  exact (highest_classification (highest_newWeights z'' (highest_newWeights z' h))
    (highest_newWeights z'' h)).mp (fun _ => Iff.rfl)

/-- Changing to the same level preserves every weight. -/
theorem newWeights_self (s p z : K) (w : ℕ → K) : newWeights s p z z w = w := by
  obtain ⟨V, _, _, ρ, u, h, _⟩ := exists_highest s p z w
  exact (highest_classification (highest_newWeights z h) h).mp (fun _ => Iff.rfl)

/-- The level change is a bijection on all sequences of highest weights. -/
def levelChange (s p z z' : K) : (ℕ → K) ≃ (ℕ → K) where
  toFun := newWeights s p z z'
  invFun := newWeights s p z' z
  left_inv w := by rw [newWeights_trans, newWeights_self]
  right_inv w := by rw [newWeights_trans, newWeights_self]

end W1Infinity.YangianCharts
