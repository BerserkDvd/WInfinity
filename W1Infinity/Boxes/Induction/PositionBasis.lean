module

public import W1Infinity.Boxes.Induction.PositionOrbit
public import W1Infinity.Boxes.Model.SkewStates
public import W1Infinity.Boxes.Model.PlanePartitionModel

/-!
# The position cut on the basis of skew partitions

The same ambient basis works at every spectral parameter. Intersect the
usual set of states with the requirement that no added box has translated
weight zero. The resulting subset is a basis of the cyclic M2 subspace.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Inf

open VertexAlgebraTools GeneratingFunctions W1Infinity.Yangian
open VertexModule (IsIrreducible)

variable {K M : Type*} [Field K] [Algebra ℚ K] [AddCommGroup M] [Module K M]
  {a b z : K} [VertexModule K (W1Inf K a b z) M] {ω : ℕ → K} {v : M} {S : BoxSet}

omit [Algebra ℚ K] in
private theorem avoid_iff (a b t : K) (T : SkewPartition S) :
    -t ∉ T.weights a b ↔ ∀ c ∈ T.added, t + boxWeight a b c ≠ 0 := by
  rw [SkewPartition.weights, Multiset.mem_map]
  constructor
  · intro h c hc he
    exact h ⟨c, hc, eq_neg_of_add_eq_zero_right he⟩
  · rintro h ⟨c, hc, he⟩
    exact h c hc (by rw [he, add_neg_cancel])

/-- One basis describes all the translated M2 orbits in a simple skew module. -/
theorem translatedOrbit_basis (hab : LinearIndependent ℚ ![a, b])
    {Z P : Multiset K} (hS : S.HasDivisor a b Z P)
    (hrem : ∀ c, S.IsRemovable c → sigma₃ a b * z + boxWeight a b c = 0)
    (hM : IsIrreducible K (W1Inf K a b z) M) (hv : IsHighestWeight a b z M ω v) (hv0 : v ≠ 0)
    (hω : highestPsi a b z ω = divisorSeq a b z Z P) :
    ∃ w : Module.Basis (SkewStates S a b z) K M, (∀ h, w ⟨∅, h⟩ = v) ∧
      ∀ t, translatedOrbit a b z t v =
        Submodule.span K (w '' {T | ∀ c ∈ T.1.added, t + boxWeight a b c ≠ 0}) := by
  obtain ⟨x, A, C, hx, h, hli, hsp⟩ := exists_isStates_skewStates hab hS hrem hM hv hv0 hω
  let w := Module.Basis.mk hli hsp
  have hw (T : SkewStates S a b z) : w T = x (T.1.weights a b) := Module.Basis.mk_apply _ _ T
  refine ⟨w, fun hT => by rw [hw]; exact hx, fun t => ?_⟩
  rw [← hx, translatedOrbit_eq h, BoxModel.allowedSpan]
  congr 1
  ext y
  constructor
  · rintro ⟨_, ⟨⟨T, hT, rfl⟩, h₀⟩, rfl⟩
    exact ⟨⟨T, hT⟩, (avoid_iff a b t T).mp h₀, hw _⟩
  · rintro ⟨T, hT, rfl⟩
    exact ⟨_, ⟨⟨T.1, T.2, rfl⟩, (avoid_iff a b t T.1).mpr hT⟩, (hw T).symm⟩

/-- The translated vacuum at any level, including a single boson. -/
theorem vacuum_position_basis (hab : LinearIndependent ℚ ![a, b])
    (hM : IsIrreducible K (W1Inf K a b z) M) (hv : IsHighestWeight a b z M ω v) (hv0 : v ≠ 0)
    (hω : highestPsi a b z ω = vacSeq z) :
    ∃ w : Module.Basis (SkewStates ∅ a b z) K M, (∀ h, w ⟨∅, h⟩ = v) ∧
      ∀ t, translatedOrbit a b z t v =
        Submodule.span K (w '' {T | ∀ c ∈ T.1.added, t + boxWeight a b c ≠ 0}) := by
  exact translatedOrbit_basis hab (hasDivisor_empty hab) (fun _ h => h.1.elim) hM hv hv0
    (hω.trans (divisorSeq_empty (sigma₃_ne_zero_of_independent hab) z).symm)

end W1Infinity.W1Inf
