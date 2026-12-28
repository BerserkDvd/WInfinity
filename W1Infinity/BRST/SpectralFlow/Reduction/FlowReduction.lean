module

public import W1Infinity.BRST.SpectralFlow.Reduction.FlowCohomology
public import W1Infinity.BRST.LineOperators.Spaces.ModuleHoms

/-!
# The line space with a flow as a space of homomorphisms to the reduction

The line space `flowLine q g Ψ ρ σ` is defined with the closed vectors of the Weyl module of `𝔭`, that is with the
hatted currents. This file describes it without this choice of representatives. Let `flowCohomology q g Ψ ρ 0` be the
Drinfeld–Sokolov reduction of the Weyl module `V^Ψ_ρ` with the flow `g`. It is a module over the reduction
`HookReduction p q Ψ` of the affine algebra, and this vertex superalgebra contains currents of `𝔤𝔩(M|L)` of the level
`Ψ - 1` (`reductionCurr`).

* `flowLineReduction`: **the homomorphisms from `σ` to the reduction of `V^Ψ_ρ` with the flow** (`moduleHoms`) **are the
  line space `flowLine q g Ψ ρ (σ ⊗ (-g(q) · str))`**, for every level `Ψ`, every flow with `IsFlow` and every `ρ` with
  a finite basis. The isomorphism maps a family `Φ` of closed vectors to the family of the classes `[Φ_j]`
  (`flowLineReduction_apply`).
* `isHom_flowLineReduction`: **this is an isomorphism of modules** over every even vertex algebra that maps to the coset
  `hookCoset p q Ψ`. For irrational `Ψ` one can take `W_{1+∞}`.

If `g(q) = 0`, then the multiple of the supertrace is zero. The other case occurs only for `M = 0`, see `IsFlow`.

*Proof.* By `closedFlowClass_bijective` and `closedFlowClass_act` the reduction in the ghost number zero is isomorphic
to the module of the closed vectors, on which the currents act by the modes of the module with the flow. These modes are
the modes without a flow, except for the constants `g(q) str(E_x)` in the zero modes (`flowAct_innerCurr`). So a family
is a homomorphism from `σ` for the action with the flow if and only if it is a homomorphism from `σ ⊗ (-g(q) · str)` for
the action without a flow (`mem_flowLine_addStr`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA VertexSuperAlgebra LinearOPE
open W1Infinity.Algebra hiding invFact
open Cohomology (VertexSuperModule)

namespace Hook

variable {K : Type*} [Field K] [Algebra ℚ K] {I J J' : Type*} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  (q : Fin n) (g : Fin n → ℕ) (Ψ : K) (ρ : GlRep K (rowParity (n := n) p) J) (σ : GlRep K p J')

/-- The elements of the line space for the representation `σ ⊗ (-g(q) · str)` are the homomorphisms from `σ` to the
space `closedFlow q g Ψ ρ`, where the currents of `𝔤𝔩(M|L)` act by the modes of the module with the flow. -/
def flowLineClosed : flowLine q g Ψ ρ (σ.addStr (-(g q : ℤ))) ≃ₗ[K] moduleHoms (closedFlowModule q g Ψ ρ)
    (fun x => ⟨innerCurr p q Ψ x, innerCurr_mem p q Ψ x⟩) σ where
  toFun Φ := ⟨fun j => ⟨Φ.1 j, Φ.2.1 j⟩, fun x k j => Subtype.ext <| by
    refine (((mem_flowLine_addStr q g ρ σ).mp Φ.2).2 x k j).trans ?_
    split_ifs
    · exact (map_linComb (closedFlow q g Ψ ρ).subtype (fun j => (⟨Φ.1 j, Φ.2.1 j⟩ : closedFlow q g Ψ ρ)) _).symm
    · rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun Φ := ⟨fun j => (Φ.1 j).1, (mem_flowLine_addStr q g ρ σ).mpr ⟨fun j => (Φ.1 j).2, fun x k j => by
    refine (congrArg Subtype.val (Φ.2 x k j)).trans ?_
    split_ifs
    · exact map_linComb (closedFlow q g Ψ ρ).subtype _ _
    · rfl⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {g} (hg : IsFlow p q g) [Finite J]

/-- **The line space with a flow is the space of the homomorphisms from `σ` to the reduction of the Weyl module with
this flow**, for every level `Ψ`. In the line space `σ` is replaced by `σ ⊗ (-g(q) · str)`, because there the currents
of `𝔤𝔩(M|L)` act by their modes without a flow. -/
def flowLineReduction : flowLine q g Ψ ρ (σ.addStr (-(g q : ℤ))) ≃ₗ[K]
    moduleHoms (flowModule q g Ψ ρ 0) (reductionCurr p q Ψ) σ :=
  (flowLineClosed q g Ψ ρ σ).trans <| moduleHomsCongr σ
    (LinearEquiv.ofBijective (closedFlowClass q g Ψ ρ) (closedFlowClass_bijective q Ψ ρ hg)) fun _ k v =>
      closedFlowClass_act q g Ψ ρ k _ v

/-- The components of the image of a homomorphism are the classes of its components. -/
theorem flowLineReduction_apply (Φ : flowLine q g Ψ ρ (σ.addStr (-(g q : ℤ)))) (j : J') :
    (flowLineReduction q Ψ ρ σ hg Φ).1 j = closedFlowClass q g Ψ ρ ⟨Φ.1 j, Φ.2.1 j⟩ := rfl

variable {q Ψ} {C : Type*} [AddCommGroup C] [Module K C] [VertexAlgebra K C]
  (f : VertexAlgHom K C (hookCoset p q Ψ).carrier)

/-- **The isomorphism is an isomorphism of modules** over every even vertex algebra `C` with a homomorphism to the
coset. An element `c` acts on the homomorphisms to the reduction of the Weyl module by the modes of its image in the
reduction `HookReduction p q Ψ`. -/
theorem isHom_flowLineReduction [Finite J'] :
    letI := flowLineAct q g ρ f (σ.addStr (-(g q : ℤ)))
    letI := moduleHomsAct (flowModule q g Ψ ρ 0) (reductionCurr p q Ψ) σ (reductionCurr_hasOPE p q Ψ).homog
      ((reductionCoset p q Ψ).valHom.comp ((cosetClass p q Ψ).comp f)) fun c x n =>
        mem_commutant.mp (cosetClass p q Ψ (f c)).2 x n
    VertexModule.IsHom K C (flowLineReduction q Ψ ρ σ hg).toLinearMap := by
  intro m c Φ
  exact Subtype.ext (funext fun j => closedFlowClass_act q g Ψ ρ m ⟨(f c).1, (f c).2.1⟩ ⟨Φ.1 j, Φ.2.1 j⟩)

end Hook

end W1Infinity.BRST
