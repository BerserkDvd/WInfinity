module

public import W1Infinity.Yangian.Cuts.Cut
public import VertexAlgebraTools.LinearAlgebra.ProductBasis

/-!
# From a loop basis to a free right module

Given the signed basis and straightening in the origin chart, the empty negative
word selects a basis of the shifted algebra. Grouping by the negative word
then gives a basis of the Yangian as a right module over that algebra.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.Shifted

open VertexAlgebraTools AffineYangian

variable {R : Type*} [CommRing R] [Algebra ℚ R] {s p : R}

local notation "Y" => AffineYangian s p
local notation "A" => AlgHom.range (m2ToYangian s p)
local notation "B" => shifted s p
local notation "I" => ((ℕ × ℕ) →₀ ℕ)
local notation "J" => ℕ × OrderedWord chartOrder

variable (v : Module.Basis (ℕ × OrderedWord loopOrder) R (AffineYangian s p))
  (hv : ∀ i, v i = loopWord s p i)
  (hs : Submodule.span R (Set.range (chartWord s p (r := chartOrder))) = (m2ToYangian s p).range.toSubmodule)

include hs in
/-- Central powers times the chart words span the shifted algebra. -/
theorem shiftedWord_span :
    Submodule.span R (Set.range (shiftedWord s p)) = (B).toSubmodule := by
  have h : Algebra.adjoin R {-psi s p 0} = Algebra.adjoin R {psi s p 0} := by
    apply le_antisymm <;> rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    · exact neg_mem (Algebra.self_mem_adjoin_singleton R _)
    · simpa using neg_mem (Algebra.self_mem_adjoin_singleton R (-psi s p 0))
  rw [shifted_eq_range_sup, ← h]
  exact span_central_powers (A) _ hs _ fun y => (show Commute y (psi s p 0) from psi_zero_comm y).neg_right

include hv

/-- The two blocks of each ordered word give a product basis. -/
theorem cut_basis :
    ∃ b : Module.Basis ((I) × J) R (Y), ∀ m i, b (m, i) = lowerWord s p m * shiftedWord s p i := by
  refine ⟨v.reindex cutIndex.symm, fun m i => ?_⟩
  rw [Module.Basis.reindex_apply, Equiv.symm_symm, hv, loopWord_cut]

/-- Independence of all the central powers over the family of nonnegative words. -/
theorem shiftedWord_independent : LinearIndependent R (shiftedWord s p) := by
  obtain ⟨b, hb⟩ := cut_basis v hv
  have h := b.linearIndependent.comp (fun i : J => ((0 : I), i)) (fun _ _ h => congrArg Prod.snd h)
  simpa only [Function.comp_def, hb, lowerWord_zero, one_mul] using h

include hs

/-- Taking central exponent zero gives the ordered basis of the M2 image. -/
theorem chart_basis_of_loop :
    ∃ b : Module.Basis (OrderedWord chartOrder) R (A), ∀ i, (b i : Y) = chartWord s p i := by
  apply subalgebra_basis _ _ _ hs
  have h := (shiftedWord_independent v hv).comp (fun i => (0, i)) (fun _ _ h => congrArg Prod.snd h)
  simpa only [Function.comp_def, shiftedWord, pow_zero, one_mul] using h

/-- The shifted algebra has a basis with an independent index for the central power. -/
theorem shifted_basis_of_loop :
    ∃ b : Module.Basis (J) R (B), ∀ i, (b i : Y) = shiftedWord s p i :=
  subalgebra_basis _ _ (shiftedWord_independent v hv) (shiftedWord_span hs)

/-- A right basis, indexed by finite multiplicities of negative letters. -/
theorem right_basis_of_loop :
    ∃ w : Module.Basis (I) (B).op (Y), ∀ m, w m = lowerWord s p m := by
  obtain ⟨b, hb⟩ := cut_basis v hv
  obtain ⟨c, hc⟩ := shifted_basis_of_loop v hv hs
  exact right_basis_of_products (B) (lowerWord s p) c b (by intro i j; rw [hb, hc])

end W1Infinity.Yangian.Shifted
