module

public import W1Infinity.Boxes.BosonModules
public import W1Infinity.Boxes.PlanePartitionModules

import W1Infinity.Boxes.PlanePartitionModel
import W1Infinity.Yangian.Homomorphisms

/-!
# Quotients of `W_{1+∞}` as modules over themselves

Let `K` be a field that contains `ℚ`, and let `ε₁, ε₂` be linearly independent over `ℚ`. Let `C` be a vertex algebra
with a surjective homomorphism `φ : W_{1+∞} → C` whose kernel is the ideal of a box `N`. For `N = (N₁, N₂, N₃)` this
means that `C` is isomorphic to the corner algebra `Y_{N₁N₂N₃}`. The algebra `C` is a module of itself, and through `φ`
it is a module of `W_{1+∞}` (`homModule`).

* `isPlanePartitionModule_homModule`: **the algebra `C` is the module of plane partitions for the empty legs and the box
  `N`.** So it has a basis that is labelled by the plane partitions that do not contain the box `N`. The lowest vector
  is the vacuum, up to a factor.

*Proof.* The images of the states of the vacuum module of `W_{1+∞}` whose plane partitions do not contain `N` are a
basis of the quotient (`linearIndependent_map_boxState`, `range_eq_span_boxState`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.VOA VertexSuperAlgebra W1Inf BoxSet

universe u

/-- The legs of three empty Young diagrams are empty. -/
theorem legs_bot : legs (fun _ => ⊥) = ∅ := BoxSet.ext (Set.eq_empty_of_forall_notMem fun b hb => by
  obtain ⟨i, hi⟩ := mem_legs.mp hb
  exact YoungDiagram.notMem_bot _ hi)

/-- The plane partitions that do not contain the box `N` are the finite extensions of an empty set of boxes that do not
contain `N`, and the weights of the boxes are the same. -/
private theorem exists_equiv_avoidStates {S : BoxSet} (hS : S = ∅) (N : Box) :
    ∃ e : AvoidStates S N ≃ {π : PlanePartition // N ∉ π.boxes},
      ∀ {K : Type u} [Field K] (ε₁ ε₂ : K) (T : AvoidStates S N), (e T).1.weights ε₁ ε₂ = T.1.weights ε₁ ε₂ := by
  subst hS
  exact ⟨PlanePartition.toSkew.symm.subtypeEquiv fun T => forall_ne_iff_notMem T, fun _ _ _ => rfl⟩

variable {K : Type u} [Field K] [Algebra ℚ K] {ε₁ ε₂ ψ : K} (hε : LinearIndependent ℚ ![ε₁, ε₂]) {N : Box}
  {C : Type*} [AddCommGroup C] [Module K C] [VertexAlgebra K C] {φ : VertexAlgHom K (W1Inf K ε₁ ε₂ ψ) C}

include hε in
/-- **A quotient of `W_{1+∞}` by the ideal of a box `N` is the module of plane partitions for the empty legs and the box
`N`.** The quotient `C` acts on itself, and `W_{1+∞}` acts through the homomorphism `φ`. The proof shows that the vacuum
is a lowest vector. -/
theorem isPlanePartitionModule_homModule (hφ : Function.Surjective φ)
    (hk : LinearMap.ker φ.toLinearMap = boxIdeal hε ψ N) :
    letI := homModule φ
    IsPlanePartitionModule ε₁ ε₂ ψ (fun _ => ⊥) N C := by
  let _ := VertexModule.adjoint K (W1Inf K ε₁ ε₂ ψ)
  let _ := homModule φ
  have hσ := sigma₃_ne_zero_of_independent hε
  have hhom : VertexModule.IsHom K (W1Inf K ε₁ ε₂ ψ) φ.toLinearMap := isHom_homModule φ
  have h0 : φ (vac (𝕜 := K)) ≠ 0 := fun h => vac_notMem_boxIdeal hε N (hk.le (LinearMap.mem_ker.mpr h))
  obtain ⟨e, he⟩ := exists_equiv_avoidStates legs_bot N
  refine ⟨(isIdeal_boxIdeal_iff hε).mp (hk ▸ isIdeal_ker φ), by rw [legs_bot]; exact id, φ (vac (𝕜 := K)),
    ⟨h0, 0, (isHighestWeight_vac ε₁ ε₂ ψ).map hhom, ?_⟩, ?_,
    (Module.Basis.mk (linearIndependent_map_boxState hε hk) ?_).reindex e.symm, fun T n => ?_⟩
  · rw [legsSeq_bot hσ]
    exact funext (highestPsi_vac ε₁ ε₂ ψ)
  · -- the vacuum generates the quotient, because it generates `W_{1+∞}`
    refine (hhom.map_generated _).symm.trans ?_
    rw [VertexModule.generated_vac, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr hφ
  · rw [← range_eq_span_boxState hε hk]
    exact (LinearMap.range_eq_top.mpr hφ).ge
  · rw [Module.Basis.reindex_apply, Equiv.symm_symm, Module.Basis.mk_apply, legsSeq_bot hσ, ← he ε₁ ε₂ T]
    refine (hom_yangianPsi φ n _).symm.trans ?_
    rw [yangianPsi_boxState]
    exact map_smul φ _ _

end W1Infinity
