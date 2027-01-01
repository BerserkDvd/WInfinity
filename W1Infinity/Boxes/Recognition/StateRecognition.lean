module

public import W1Infinity.Boxes.Model.DegenerateAmplitudes
public import W1Infinity.Boxes.Modules.BoxModules

import Mathlib.Algebra.CharP.Algebra
import W1Infinity.Yangian.VertexModules.Intertwine

/-!
# Recognition of the degenerate modules from a system of states

Let `ε₁`, `ε₂` be linearly independent over `ℚ`. Let `V` be a vector space with operators `e_j`, `f_j`, `ψ_j` that
satisfy the relations of the affine Yangian, and with vectors `y_Λ ≠ 0` that span `V`, labelled by the configurations of
the box model of a module `M` of `W_{1+∞}`. If `y₀` has the eigenvalues of the highest weight vector `v` of `M` and is
annihilated by the `f_j`, and the `e_j` add boxes with amplitudes `≠ 0`, then there is a linear isomorphism `g : M ≃ V`,
`g v = y₀`, that intertwines the actions of the affine Yangian (`yangianAction` on `M`, `AffineYangian.lift` on `V`).

## Main statements

* `exists_linearEquiv_intertwine`: the irreducible module of a set `S₀` whose removable boxes have the weight `-σ₃ψ`;
* `exists_linearEquiv_intertwine_legs`: the degenerate modules `M_Λ`, every level;
* `exists_linearEquiv_intertwine_vacuum`: the vacuum module `W_{1+∞}`, every level;
* `exists_linearEquiv_intertwine_legsModule`: the module `legsModule` of all plane partitions with the legs `Λ`,
  every level.

## Proofs

The vectors `y_Λ` form a system of states of the box model (`BoxModel.exists_isStates_of_e`): the action of the `e_j`
determines the action of the `f_j` and of the `ψ_j`. The module `M` has a system of states of the same box model whose
states span `M` (`exists_isStates_skewStates`, `VacuumBasis.isStates`, `exists_isStates_legsState`). Two systems of
states that span differ by a diagonal change of basis `x_Λ ↦ μ_Λ y_Λ` with `μ₀ = 1`, which intertwines the `e_j`, `f_j`,
`ψ_j` (`BoxModel.IsStates.exists_linearEquiv`). A linear isomorphism that intertwines the generators intertwines the
whole affine Yangian (`AffineYangian.intertwine`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools VertexSuperAlgebra GeneratingFunctions W1Infinity.W1Inf
open VertexModule (IsIrreducible)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type*} [Field K] [Algebra ℚ K] {ε₁ ε₂ : K} (hε : LinearIndependent ℚ ![ε₁, ε₂]) {S₀ : BoxSet}
  {Z P : Multiset K} (hS : S₀.HasDivisor ε₁ ε₂ Z P) (ψ : K)
  (hrem : ∀ b, S₀.IsRemovable b → sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b = 0)

/-- The box model of the irreducible module that belongs to `S₀`: the boxes of the weight `-σ₃ψ` are not allowed. -/
abbrev statesModel : Yangian.BoxModel ε₁ ε₂ (divisorSeq ε₁ ε₂ ψ Z P) :=
  skewModel hε hS ψ (A := fun b => sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b ≠ 0) (fun _ => not_not.mp) hrem

/-- A linear isomorphism that intertwines the `e_j`, `f_j`, `ψ_j` of `yangianAction` on `M` with the operators
`E j`, `F j`, `Ψ j` intertwines `yangianAction` with the action `AffineYangian.lift hY` of the whole affine Yangian. -/
private theorem intertwine_lift {M : Type*} [AddCommGroup M] [Module K M] [VertexModule K (W1Inf K ε₁ ε₂ ψ) M]
    {V : Type*} [AddCommGroup V] [Module K V] {E F Ψ : ℕ → Module.End K V}
    (hY : Yangian.Relations (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) E F Ψ) (g : M ≃ₗ[K] V)
    (hE : ∀ j, g.toLinearMap ∘ₗ yangianE ε₁ ε₂ ψ M j = E j ∘ₗ g.toLinearMap)
    (hF : ∀ j, g.toLinearMap ∘ₗ yangianF ε₁ ε₂ ψ M j = F j ∘ₗ g.toLinearMap)
    (hΨ : ∀ j, g.toLinearMap ∘ₗ yangianPsi ε₁ ε₂ ψ M j = Ψ j ∘ₗ g.toLinearMap)
    (u : Yangian.AffineYangian (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂)) :
    g.toLinearMap ∘ₗ yangianAction ε₁ ε₂ ψ M u = Yangian.AffineYangian.lift hY u ∘ₗ g.toLinearMap := by
  refine Yangian.AffineYangian.intertwine g (fun j => ?_) (fun j => ?_) (fun j => ?_) u
  · rw [yangianAction_e, Yangian.AffineYangian.lift_e]
    exact hE j
  · rw [yangianAction_f, Yangian.AffineYangian.lift_f]
    exact hF j
  · rw [yangianAction_psi, Yangian.AffineYangian.lift_psi]
    exact hΨ j

variable {ψ}

include hrem in
/-- **The irreducible module of a set `S₀` as in `exists_basis_skewStates` is determined by a system of states.** -/
theorem exists_linearEquiv_intertwine {M : Type*} [AddCommGroup M] [Module K M]
    [VertexModule K (W1Inf K ε₁ ε₂ ψ) M] (hM : IsIrreducible K (W1Inf K ε₁ ε₂ ψ) M) {ω : ℕ → K} {v : M}
    (hv : IsHighestWeight ε₁ ε₂ ψ M ω v) (hv0 : v ≠ 0) (hω : highestPsi ε₁ ε₂ ψ ω = divisorSeq ε₁ ε₂ ψ Z P)
    {V : Type*} [AddCommGroup V] [Module K V] {E F Ψ : ℕ → Module.End K V}
    (hY : Yangian.Relations (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) E F Ψ) {y : Multiset K → V} {a : Multiset K → K → K}
    (hψ0 : ∀ n, Ψ n (y 0) = divisorSeq ε₁ ε₂ ψ Z P n • y 0) (hf0 : ∀ j, F j (y 0) = 0)
    (hy0 : ∀ Λ ∈ (statesModel hε hS ψ hrem).mem, y Λ ≠ 0)
    (he : ∀ Λ ∈ (statesModel hε hS ψ hrem).mem, ∀ j,
      E j (y Λ) = ∑ s ∈ (statesModel hε hS ψ hrem).add Λ, (s ^ j * a Λ s) • y (s ::ₘ Λ))
    (ha : ∀ Λ ∈ (statesModel hε hS ψ hrem).mem, ∀ s ∈ (statesModel hε hS ψ hrem).add Λ, a Λ s ≠ 0)
    (hsp : ⊤ ≤ Submodule.span K (Set.range fun Λ : (statesModel hε hS ψ hrem).mem => y Λ)) :
    ∃ g : M ≃ₗ[K] V, g v = y 0 ∧ ∀ u : Yangian.AffineYangian (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂),
      g.toLinearMap ∘ₗ yangianAction ε₁ ε₂ ψ M u = Yangian.AffineYangian.lift hY u ∘ₗ g.toLinearMap := by
  have _ : CharZero K := algebraRat.charZero K
  have hσ := sigma₃_ne_zero_of_independent hε
  -- the system of states of `M`, and the system of states of `V` determined by the action of the `e_j`
  obtain ⟨x, a₁, c₁, hx0, hx, -, hspan⟩ := exists_isStates_skewStates hε hS hrem hM hv hv0 hω
  obtain ⟨b, hy⟩ := (statesModel hε hS ψ hrem).exists_isStates_of_e hY hσ hψ0 hf0 hy0 he ha
  have hspanM : ⊤ ≤ Submodule.span K (Set.range fun Λ : (statesModel hε hS ψ hrem).mem => x Λ) := by
    refine hspan.trans (Submodule.span_mono ?_)
    rintro _ ⟨T, rfl⟩
    exact ⟨⟨T.1.weights ε₁ ε₂, ⟨T.1, T.2, rfl⟩⟩, rfl⟩
  -- the two systems differ by a diagonal change of basis
  obtain ⟨μ, g, hμ0, -, hg, hE, hF, hΨ⟩ := hx.exists_linearEquiv hy (yangian_relations ε₁ ε₂ ψ M) hY hσ hspanM hsp
  refine ⟨g, ?_, intertwine_lift ψ hY g hE hF hΨ⟩
  rw [← hx0, hg 0 (statesModel hε hS ψ hrem).zero_mem, hμ0, one_smul]

/-- **The degenerate module `M_Λ` is determined by a system of states**, at every level. -/
theorem exists_linearEquiv_intertwine_legs {Λ : Fin 3 → YoungDiagram} {M : Type*} [AddCommGroup M] [Module K M]
    [VertexModule K (W1Inf K ε₁ ε₂ ψ) M] (hM : IsIrreducible K (W1Inf K ε₁ ε₂ ψ) M) {ω : ℕ → K} {v : M}
    (hv : IsHighestWeight ε₁ ε₂ ψ M ω v) (hv0 : v ≠ 0) (hω : highestPsi ε₁ ε₂ ψ ω = legsSeq ε₁ ε₂ ψ Λ)
    {V : Type*} [AddCommGroup V] [Module K V] {E F Ψ : ℕ → Module.End K V}
    (hY : Yangian.Relations (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) E F Ψ) {y : Multiset K → V} {a : Multiset K → K → K}
    (hψ0 : ∀ n, Ψ n (y 0) = legsSeq ε₁ ε₂ ψ Λ n • y 0) (hf0 : ∀ j, F j (y 0) = 0)
    (hy0 : ∀ W ∈ (legsStatesModel hε ψ Λ).mem, y W ≠ 0)
    (he : ∀ W ∈ (legsStatesModel hε ψ Λ).mem, ∀ j,
      E j (y W) = ∑ s ∈ (legsStatesModel hε ψ Λ).add W, (s ^ j * a W s) • y (s ::ₘ W))
    (ha : ∀ W ∈ (legsStatesModel hε ψ Λ).mem, ∀ s ∈ (legsStatesModel hε ψ Λ).add W, a W s ≠ 0)
    (hsp : ⊤ ≤ Submodule.span K (Set.range fun W : (legsStatesModel hε ψ Λ).mem => y W)) :
    ∃ g : M ≃ₗ[K] V, g v = y 0 ∧ ∀ u : Yangian.AffineYangian (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂),
      g.toLinearMap ∘ₗ yangianAction ε₁ ε₂ ψ M u = Yangian.AffineYangian.lift hY u ∘ₗ g.toLinearMap :=
  exists_linearEquiv_intertwine hε ((isUnionOfRows_legs Λ).hasDivisor hε)
    (fun b hb => (not_isRemovable_legs Λ b hb).elim) hM hv hv0 hω hY hψ0 hf0 hy0 he ha hsp

section Vacuum

attribute [local instance] VertexModule.adjoint

variable (ψ) in
include hε in
/-- **The vacuum module, every level.** -/
theorem exists_linearEquiv_intertwine_vacuum {V : Type*} [AddCommGroup V] [Module K V]
    {E F Ψ : ℕ → Module.End K V}
    (hY : Yangian.Relations (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) E F Ψ) {y : Multiset K → V} {a : Multiset K → K → K}
    (hψ0 : ∀ n, Ψ n (y 0) = Yangian.vacSeq ψ n • y 0) (hf0 : ∀ j, F j (y 0) = 0)
    (hy0 : ∀ W ∈ (planePartitionModel hε ψ).mem, y W ≠ 0)
    (he : ∀ W ∈ (planePartitionModel hε ψ).mem, ∀ j,
      E j (y W) = ∑ s ∈ (planePartitionModel hε ψ).add W, (s ^ j * a W s) • y (s ::ₘ W))
    (ha : ∀ W ∈ (planePartitionModel hε ψ).mem, ∀ s ∈ (planePartitionModel hε ψ).add W, a W s ≠ 0)
    (hsp : ⊤ ≤ Submodule.span K (Set.range fun W : (planePartitionModel hε ψ).mem => y W)) :
    ∃ g : W1Inf K ε₁ ε₂ ψ ≃ₗ[K] V, g (vac (𝕜 := K)) = y 0 ∧
      ∀ u : Yangian.AffineYangian (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂),
        g.toLinearMap ∘ₗ yangianAction ε₁ ε₂ ψ (W1Inf K ε₁ ε₂ ψ) u = Yangian.AffineYangian.lift hY u ∘ₗ
          g.toLinearMap := by
  have _ : CharZero K := algebraRat.charZero K
  have hσ := sigma₃_ne_zero_of_independent hε
  -- the system of states of the vacuum module, and the one of `V`
  obtain ⟨a₁, b₁, hx⟩ := VacuumBasis.isStates hε ψ
  obtain ⟨b, hy⟩ := (planePartitionModel hε ψ).exists_isStates_of_e hY hσ hψ0 hf0 hy0 he ha
  have hspanM : ⊤ ≤ Submodule.span K
      (Set.range fun W : (planePartitionModel hε ψ).mem => (VacuumBasis.exists_boxStates hε).choose ψ W) := by
    refine (span_boxState hε ψ).trans (Submodule.span_mono ?_)
    rintro _ ⟨π, rfl⟩
    exact ⟨⟨π.weights ε₁ ε₂, VacuumBasis.weights_mem hε ψ π⟩, rfl⟩
  obtain ⟨μ, g, hμ0, -, hg, hE, hF, hΨ⟩ :=
    hx.exists_linearEquiv hy (yangian_relations ε₁ ε₂ ψ _) hY hσ hspanM hsp
  refine ⟨g, ?_, intertwine_lift ψ hY g hE hF hΨ⟩
  rw [← boxState_empty hε ψ, boxState, PlanePartition.weights_empty, hg 0 (planePartitionModel hε ψ).zero_mem, hμ0,
    one_smul]

end Vacuum

variable (ψ) in
include hε in
/-- **The module of all plane partitions with the legs `Λ`, every level.** At the levels with `σ₃ψ ∉ ℤε₁ + ℤε₂` this
is `M_Λ`; otherwise `M_Λ` is its quotient by `legsSpan hε ψ Λ N'`, `N'` the first box outside of the legs on the line
of the boxes of weight `-σ₃ψ`. -/
theorem exists_linearEquiv_intertwine_legsModule (Λ : Fin 3 → YoungDiagram) {V : Type*} [AddCommGroup V]
    [Module K V] {E F Ψ : ℕ → Module.End K V}
    (hY : Yangian.Relations (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) E F Ψ) {y : Multiset K → V} {a : Multiset K → K → K}
    (hψ0 : ∀ n, Ψ n (y 0) = legsSeq ε₁ ε₂ ψ Λ n • y 0) (hf0 : ∀ j, F j (y 0) = 0)
    (hy0 : ∀ W ∈ (legsModel hε Λ ψ (A := fun _ => True) fun _ h => absurd trivial h).mem, y W ≠ 0)
    (he : ∀ W ∈ (legsModel hε Λ ψ (A := fun _ => True) fun _ h => absurd trivial h).mem, ∀ j,
      E j (y W) = ∑ s ∈ (legsModel hε Λ ψ (A := fun _ => True) fun _ h => absurd trivial h).add W,
        (s ^ j * a W s) • y (s ::ₘ W))
    (ha : ∀ W ∈ (legsModel hε Λ ψ (A := fun _ => True) fun _ h => absurd trivial h).mem,
      ∀ s ∈ (legsModel hε Λ ψ (A := fun _ => True) fun _ h => absurd trivial h).add W, a W s ≠ 0)
    (hsp : ⊤ ≤ Submodule.span K
      (Set.range fun W : (legsModel hε Λ ψ (A := fun _ => True) fun _ h => absurd trivial h).mem => y W)) :
    ∃ g : (legsModule hε ψ Λ).carrier ≃ₗ[K] V, g (legsModule hε ψ Λ).vector = y 0 ∧
      ∀ u : Yangian.AffineYangian (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂),
        g.toLinearMap ∘ₗ yangianAction ε₁ ε₂ ψ (legsModule hε ψ Λ).carrier u =
          Yangian.AffineYangian.lift hY u ∘ₗ g.toLinearMap := by
  have _ : CharZero K := algebraRat.charZero K
  have hσ := sigma₃_ne_zero_of_independent hε
  -- the system of states of `legsModule`, and the one of `V`
  obtain ⟨c, hx⟩ := exists_isStates_legsState hε ψ Λ
  obtain ⟨b, hy⟩ := (legsModel hε Λ ψ (A := fun _ => True) fun _ h => absurd trivial h).exists_isStates_of_e hY hσ
    hψ0 hf0 hy0 he ha
  have hspanM : ⊤ ≤ Submodule.span K (Set.range fun W :
      (legsModel hε Λ ψ (A := fun _ => True) fun _ h => absurd trivial h).mem => legsState hε ψ Λ W) := by
    rw [← (legsBasis hε ψ Λ).span_eq]
    refine Submodule.span_mono ?_
    rintro _ ⟨T, rfl⟩
    exact ⟨⟨T.weights ε₁ ε₂, ⟨T, fun _ _ => trivial, rfl⟩⟩, (legsBasis_apply hε ψ Λ T).symm⟩
  obtain ⟨μ, g, hμ0, -, hg, hE, hF, hΨ⟩ :=
    hx.exists_linearEquiv hy (yangian_relations ε₁ ε₂ ψ _) hY hσ hspanM hsp
  refine ⟨g, ?_, intertwine_lift ψ hY g hE hF hΨ⟩
  rw [← legsState_zero hε ψ Λ, hg 0 (Yangian.BoxModel.zero_mem _), hμ0, one_smul]

end W1Infinity
