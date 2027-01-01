module

public import W1Infinity.Yangian.Induction.Right
public import W1Infinity.Boxes.Induction.EmptyInduction
public import W1Infinity.Boxes.Counting.PTSeries
public import W1Infinity.Boxes.OneLeg.OneLegSpectrum

/-!
# The exact criterion for induction of modules with legs

Let `v` be the highest weight vector of the conjugate of a simple module with three legs, at the level `ψ`. Let `B` be
the subalgebra of the affine Yangian `Y` that the algebra of M2 branes and the central element `ψ₀` generate (`shifted`:
all standard generators except `e₀`), and let `U = Bv`. Since `ψ₀` acts by the number `ψ`, this is also the cyclic space
of `v` for the algebra of M2 branes. It is called the shifted orbit below.

* The module `Y ⊗_B U` maps onto the conjugate (`legEvaluation`). The map is an isomorphism exactly if no box `N`
  satisfies `σ₃ψ + h_N = 0` (`leg_induction`), that is, away from the levels of the corner algebras. At such a level the
  bound of `W1Infinity.Boxes.Induction.CornerDeficit` on the number of plane partitions without a box gives a kernel.
* At every level the character of `U` is the series that counts the box configurations of R. Pandharipande and
  R. P. Thomas, arXiv:0709.3823 (`leg_pt_character`).
* For one leg the reverse plane partitions label a basis of `U` (`one_leg_basis`, `one_leg_spectrum`).
-/

@[expose] public section

namespace W1Infinity.YangianCharts

open VertexAlgebraTools VertexSuperAlgebra GeneratingFunctions W1Infinity.W1Inf
open W1Infinity.Yangian.Shifted

variable {K M : Type*} [Field K] [Algebra ℚ K] [AddCommGroup M] [Module K M]
  {a b z : K} [VertexModule K (W1Inf K a b z) M]

/-- The conjugate of any module with three legs is a proper quotient of
the module induced from its shifted highest span at a corner level. -/
theorem leg_induction_corner (hab : LinearIndependent ℚ ![a, b]) {N : Box}
    (hz : sigma₃ a b * z + boxWeight a b N = 0) {Λ : Fin 3 → YoungDiagram}
    (hM : VertexModule.IsIrreducible K (W1Inf K a b z) M) {ω : ℕ → K} {v : M}
    (hv : W1Inf.IsHighestWeight a b z M ω v) (hv0 : v ≠ 0)
    (hω : highestPsi a b z ω = legsSeq a b z Λ) :
    Function.Surjective (legEvaluation a b z v) ∧ ¬ Function.Injective (legEvaluation a b z v) := by
  obtain ⟨w, hw⟩ := right_basis (sigma₂ a b) (sigma₃ a b)
  exact ⟨legEvaluation_surjective hM hv0, legEvaluation_not_injective hab hz hM hv hv0 hω w hw⟩

/-- For the empty triple this also gives the converse at all noncorner levels. -/
theorem leg_induction_empty (hab : LinearIndependent ℚ ![a, b])
    (hM : VertexModule.IsIrreducible K (W1Inf K a b z) M) {ω : ℕ → K} {v : M}
    (hv : W1Inf.IsHighestWeight a b z M ω v) (hv0 : v ≠ 0)
    (hω : highestPsi a b z ω = legsSeq a b z (fun _ => ⊥)) :
    Function.Bijective (legEvaluation a b z v) ↔ ∀ N : Box, sigma₃ a b * z + boxWeight a b N ≠ 0 := by
  obtain ⟨w, hw⟩ := right_basis (sigma₂ a b) (sigma₃ a b)
  exact empty_induction_iff hab hM hv hv0 hω w hw

/-- For all three diagrams the induction map is an isomorphism exactly off the corner grid. -/
theorem leg_induction (hab : LinearIndependent ℚ ![a, b]) {Λ : Fin 3 → YoungDiagram}
    (hM : VertexModule.IsIrreducible K (W1Inf K a b z) M) {ω : ℕ → K} {v : M}
    (hv : W1Inf.IsHighestWeight a b z M ω v) (hv0 : v ≠ 0)
    (hω : highestPsi a b z ω = legsSeq a b z Λ) :
    Function.Bijective (legEvaluation a b z v) ↔ ∀ N : Box, sigma₃ a b * z + boxWeight a b N ≠ 0 := by
  obtain ⟨w, hw⟩ := right_basis (sigma₂ a b) (sigma₃ a b)
  exact leg_induction_iff hab hM hv hv0 hω w hw

/-- Away from the levels of the corner algebras the series of the plane partitions with the legs `Λ` is the series of
MacMahon times the character of the shifted orbit. -/
theorem leg_character (hab : LinearIndependent ℚ ![a, b])
    (hz : ∀ x : Box, sigma₃ a b * z + boxWeight a b x ≠ 0) {Λ : Fin 3 → YoungDiagram}
    (hM : VertexModule.IsIrreducible K (W1Inf K a b z) M) {ω : ℕ → K} {v : M}
    (hv : W1Inf.IsHighestWeight a b z M ω v) (hv0 : v ≠ 0)
    (hω : highestPsi a b z ω = legsSeq a b z Λ) {h : K} (hh : modeL a b z M 0 v = h • v) :
    VertexAlgebraTools.weightSeries (fun T : SkewPartition (legs Λ) => T.size) =
      macMahon * legOrbitCharacter a b z v h := by
  obtain ⟨w, hw⟩ := right_basis (sigma₂ a b) (sigma₃ a b)
  exact leg_character_of_basis hab hz hM hv hv0 hω hh w hw

/-- The small character is independent of level, so the counting identity persists at corners. -/
theorem leg_character_all (hab : LinearIndependent ℚ ![a, b]) {Λ : Fin 3 → YoungDiagram}
    (hM : VertexModule.IsIrreducible K (W1Inf K a b z) M) {ω : ℕ → K} {v : M}
    (hv : W1Inf.IsHighestWeight a b z M ω v) (hv0 : v ≠ 0)
    (hω : highestPsi a b z ω = legsSeq a b z Λ) {h : K} (hh : modeL a b z M 0 v = h • v) :
    VertexAlgebraTools.weightSeries (fun T : SkewPartition (legs Λ) => T.size) =
      macMahon * legOrbitCharacter a b z v h := by
  obtain ⟨w, hw⟩ := right_basis (sigma₂ a b) (sigma₃ a b)
  exact all_leg_character_of_basis hab hM hv hv0 hω hh w hw

/-- **The character of the shifted orbit** is the series of Pandharipande and Thomas, for every triple of diagrams and
at every level. -/
theorem leg_pt_character (hab : LinearIndependent ℚ ![a, b]) {Λ : Fin 3 → YoungDiagram}
    (hM : VertexModule.IsIrreducible K (W1Inf K a b z) M) {ω : ℕ → K} {v : M}
    (hv : W1Inf.IsHighestWeight a b z M ω v) (hv0 : v ≠ 0)
    (hω : highestPsi a b z ω = legsSeq a b z Λ) {h : K} (hh : modeL a b z M 0 v = h • v) :
    legOrbitCharacter a b z v h = PT.series Λ :=
  PT.normalized (leg_character_all hab hM hv hv0 hω hh)

open VertexAlgebraTools.ReversePlane

/-- The homogeneous reverse plane partition basis at every level. -/
theorem one_leg_basis (hab : LinearIndependent ℚ ![a, b]) {i : Fin 3} {D : YoungDiagram}
    (hM : VertexModule.IsIrreducible K (W1Inf K a b z) M) {ω : ℕ → K} {v : M}
    (hv : W1Inf.IsHighestWeight a b z M ω v) (hv0 : v ≠ 0)
    (hp : highestPsi a b z ω = legsSeq a b z (oneLeg i D)) {h : K} (hh : modeL a b z M 0 v = h • v) :
    ∃ t : Module.Basis (RPP D) K (legOrbit a b z v),
      ∀ j, legDegree a b z v h (t j) = (volume j : K) • t j := by
  obtain ⟨w, hw⟩ := right_basis (sigma₂ a b) (sigma₃ a b)
  exact one_leg_basis_of_right_basis hab hM hv hv0 hp hh w hw

/-- The generating function of the shifted cyclic space is the hook product. -/
theorem one_leg_hook (hab : LinearIndependent ℚ ![a, b]) {i : Fin 3} {D : YoungDiagram}
    (hM : VertexModule.IsIrreducible K (W1Inf K a b z) M) {ω : ℕ → K} {v : M}
    (hv : W1Inf.IsHighestWeight a b z M ω v) (hv0 : v ≠ 0)
    (hp : highestPsi a b z ω = legsSeq a b z (oneLeg i D)) {h : K} (hh : modeL a b z M 0 v = h • v) :
    legOrbitCharacter a b z v h * ∏ p ∈ D.cells, (1 - (PowerSeries.X : PowerSeries ℤ) ^ hook D p) = 1 := by
  obtain ⟨t, ht⟩ := one_leg_basis hab hM hv hv0 hp hh
  have he : legOrbitCharacter a b z v h = VertexAlgebraTools.weightSeries (volume (D := D)) :=
    VertexAlgebraTools.eigenCharacter_eq volume t _ ht
  rw [he, hook_product]

open W1Infinity.LegSpectrum

/-- **The eigenvalues for one leg.** The shifted orbit has a basis `t_j` labelled by the reverse plane partitions `j`
of the shape `D`. The degree of `t_j` is the sum of the entries of `j`. The commuting elements `zeroCartan n` of the
algebra of M2 branes act on `t_j` by numbers whose generating function has two zeros `s - εᵢ₊₁`, `s - εᵢ₊₂` and two
poles `s`, `s + εᵢ` for every cell. Here `i` is the direction of the leg, and `s` is the position of the cell, moved
along the diagonal by its entry (`position`, `sites`). -/
theorem one_leg_spectrum (hab : LinearIndependent ℚ ![a, b]) {i : Fin 3} {D : YoungDiagram}
    (hM : VertexModule.IsIrreducible K (W1Inf K a b z) M) {ω : ℕ → K} {v : M}
    (hv : W1Inf.IsHighestWeight a b z M ω v) (hv0 : v ≠ 0)
    (hp : highestPsi a b z ω = legsSeq a b z (oneLeg i D)) {h : K} (hh : modeL a b z M 0 v = h • v) :
    ∃ t : Module.Basis (RPP D) K (legOrbit a b z v), ∀ j,
      legDegree a b z v h (t j) = (volume j : K) • t j ∧
      ∃ χ, GeneratingFunctions.HasDivisor (sigma₃ a b) χ (zeros a b i (sites j)) (poles a b i (sites j)) ∧
        ∀ n, conjugateAction a b z M
          (m2ToYangian _ _ (zeroCartan (centralEvaluation_bijective (sigma₂ a b) (sigma₃ a b)) n)) (t j).val =
          χ n • (t j).val := by
  obtain ⟨w, hw⟩ := right_basis (sigma₂ a b) (sigma₃ a b)
  exact one_leg_spectrum_of_basis hab hM hv hv0 hp hh w hw (centralEvaluation_bijective _ _)

end W1Infinity.YangianCharts
