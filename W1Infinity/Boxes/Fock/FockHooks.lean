module

public import W1Infinity.Boxes.Fock.FockDiagrams

/-!
# The hook of a single boson

If the pole, the momentum divided by the level, is minus the weight of a cell, then precisely the Young diagrams without
this cell remain. A positive number of steps in the boson's own direction never gives a cell in its layer.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Inf

open VertexAlgebraTools GeneratingFunctions W1Infinity.Yangian
open VertexModule (IsIrreducible)

variable {K : Type*} [Field K] [Algebra ℚ K] {a b z : K} {i : Fin 3}

/-- Exactly the diagrams with no cell at translated position zero. -/
def allowedDiagrams (a b : K) (i : Fin 3) (t : K) : Set YoungDiagram :=
  {D | ∀ x ∈ D, t + boxWeight a b (layerCell i x) ≠ 0}

omit [Algebra ℚ K] in
private theorem plane_condition (a b t : K) (i : Fin 3) (D : YoungDiagram) :
    (∀ c ∈ (prism i 1 D).boxes, t + boxWeight a b c ≠ 0) ↔ D ∈ allowedDiagrams a b i t := by
  constructor
  · exact fun h x hx => h _ ((layerCell_mem i x D).mpr hx)
  · intro h c hc
    obtain ⟨h₀, hc⟩ := mem_prism.mp hc
    have he : layerCell i (c (i+1), c (i+2)) = c := by
      apply (boxEquiv i).injective
      rw [layerCell_proj]
      exact Prod.ext (show 0 = c i by omega) rfl
    exact he ▸ h _ hc

variable (hab : LinearIndependent ℚ ![a, b])
  (hz : sigma₃ a b * z + boxWeight a b (Pi.single i 1) = 0)

include hab

/-- At the pole opposite a given cell, only the diagrams omitting that cell occur. -/
theorem allowedDiagrams_cell (i : Fin 3) (x : ℕ × ℕ) :
    allowedDiagrams a b i (-boxWeight a b (layerCell i x)) = {D | x ∉ D} := by
  ext D
  constructor
  · exact fun h hx => h x hx (neg_add_cancel _)
  · intro h y hy e
    obtain ⟨k, hk⟩ := (boxWeight_eq_iff hab).mp (neg_add_eq_zero.mp e)
    have h₀ := hk i
    rw [layerCell_zero, layerCell_zero] at h₀
    have he : layerCell i x = layerCell i y := by
      funext j
      have := hk j
      omega
    exact h ((layerCell_injective i he).symm ▸ hy)

/-- No positive step in the boson's own direction occurs in its layer. -/
theorem allowedDiagrams_own (i : Fin 3) (n : ℕ) (hn : 0 < n) :
    allowedDiagrams a b i (-boxWeight a b (Pi.single i n)) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro D x _ he
  obtain ⟨k, hk⟩ := (boxWeight_eq_iff hab).mp (neg_add_eq_zero.mp he)
  have hi := hk i
  have hj := hk (i+1)
  rw [layerCell_zero, Pi.single_eq_same] at hi
  rw [Pi.single_eq_of_ne (by simp [BoxSet.fin_three_add i])] at hj
  omega

variable {M : Type*} [AddCommGroup M] [Module K M] [VertexModule K (W1Inf K a b z) M]
  {ω : ℕ → K} {v : M}

include hz in
/-- A common Young diagram basis for all momenta of one boson. -/
theorem one_boson_orbits (hM : IsIrreducible K (W1Inf K a b z) M)
    (hv : IsHighestWeight a b z M ω v) (hv0 : v ≠ 0) (hω : highestPsi a b z ω = vacSeq z) :
    ∃ w : Module.Basis YoungDiagram K M, ∀ t, translatedOrbit a b z t v =
      Submodule.span K (w '' allowedDiagrams a b i t) := by
  obtain ⟨u, -, hu⟩ := vacuum_position_basis hab hM hv hv0 hω
  let e := layerEquiv hab hz
  refine ⟨u.reindex e.symm, fun t => ?_⟩
  rw [hu]
  congr 1
  ext y
  constructor
  · rintro ⟨T, hT, rfl⟩
    obtain ⟨D, rfl⟩ := e.surjective T
    exact ⟨D, (plane_condition a b t i D).mp hT, by rw [Module.Basis.reindex_apply, Equiv.symm_symm]⟩
  · rintro ⟨D, hD, rfl⟩
    exact ⟨e D, (plane_condition a b t i D).mpr hD, by rw [Module.Basis.reindex_apply, Equiv.symm_symm]⟩

end W1Infinity.W1Inf
