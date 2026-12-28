module

public import W1Infinity.BRST.SpectralFlow.Reduction.ConstantFlowCohomology

/-!
# The reduction with a flow whose value in the first columns is not zero

The theorems on the Drinfeld–Sokolov reduction with a flow `g` (`FlowExactness`, `FlowCohomology`,
`FlowLineCohomology`) assume `IsFlow p q g`: the numbers `g 0 ≤ g 1 ≤ ⋯` are weakly increasing, they are equal for the
columns `0, …, q`, and the common value `g q` is zero unless all indices of `I` are odd. This file shows that the
statements on the reduction hold without the last condition. As there, the representation `ρ` has a finite basis.

* `IsFlowShape q g` (defined in `FlowOperators`, next to `IsFlow`): the first two conditions.
* `extFlowQ_add`: the differential on the hatted currents, the ghosts and the letters does not change if a constant is
  added to the flow. (The same statement for the BRST operator is `flowQ_add`.)
* `IsFlowShape.exists_weyl_eq_add_flow`, `IsFlowShape.exists_weyl_apply_eq_flow`,
  `IsFlowShape.eq_zero_of_toComplexExt_eq_flow`, `IsFlowShape.flowCohomology_subsingleton`,
  `IsFlowShape.closedFlowClass_bijective`, `IsFlowShape.isRealization_flowRepresentative`: the statements of the
  theorems without the prefix, for every flow with `IsFlowShape q g`.

*Proof.* The flow `g' = g - g q` satisfies `IsFlow p q g'`, because `g' q = 0`, and `g = g' + g q`. The BRST operator,
the differential and the closed vectors depend only on the differences `g(i+1) - g(i)` (`flowQ_add`, `extFlowQ_add`,
`closedFlow_add`), and the cohomologies for `g` and `g'` are the same space (`flowCohomologyAddEquiv`). The realization
by closed vectors uses only the bijectivity of `v ↦ [v]`; its proof is the one of `isRealization_flowRepresentative`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE
open Cohomology (signTwist)

variable {K : Type*} [Field K] [Algebra ℚ K] {I J : Type*} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  (q : Fin n) (g : Fin n → ℕ) (Ψ : K) (ρ : GlRep K (rowParity (n := n) p) J)

/-! ### The differential -/

/-- **The differential with a flow does not change if a constant is added to the flow.** -/
theorem extFlowQ_add [Finite J] (k : ℕ) : extFlowQ q (fun i => g i + k) Ψ ρ = extFlowQ q g Ψ ρ := by
  rw [extFlowQ, extFlowQ]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  obtain ⟨⟨r | r, s | s⟩, ha⟩ := a
  · -- the shift `g(s) - g(r)` is a difference
    have h : ghostShift (fun i => g i + k) (⟨(.inl r, .inl s), ha⟩ : Pos I q) =
        ghostShift g ⟨(.inl r, .inl s), ha⟩ := by
      change (((g s + k : ℕ) : ℤ) - ((g r + k : ℕ) : ℤ)) = ((g s : ℕ) : ℤ) - ((g r : ℕ) : ℤ)
      push_cast
      ring
    rw [h]
  all_goals
    change (0 : K) • _ = (0 : K) • _
    rw [zero_smul, zero_smul]

/-! ### The theorems on the reduction -/

variable {q g} [Finite J]

variable (q) in
/-- **Elimination of the ghosts `b_a` and of the currents `E_a`, `a ∈ 𝔪`**, for every flow with `IsFlowShape`: the
statement of `exists_weyl_eq_add_flow`. -/
theorem IsFlowShape.exists_weyl_eq_add_flow (hg : IsFlowShape q g) {x : ComplexExt q Ψ ρ}
    (hx : x ∈ weyl (complexRep q Ψ ρ)) (h : ∃ w, flowQ q g Ψ ρ x = extToComplexExt q Ψ ρ w) :
    ∃ u ∈ weyl (extRep q Ψ ρ), ∃ y ∈ weyl (complexRep q Ψ ρ), x = extToComplexExt q Ψ ρ u + flowQ q g Ψ ρ y := by
  obtain ⟨g', k, hg', rfl⟩ := hg.exists_add (p := p)
  rw [flowQ_add] at h ⊢
  exact exists_weyl_eq_add_flow q Ψ ρ hg' hx h

variable (q) in
/-- **Closed vectors with a number `e ≠ 0` of ghosts are exact, with ranks**, for every flow with `IsFlowShape`: the
statement of `exists_weyl_apply_eq_flow`. -/
theorem IsFlowShape.exists_weyl_apply_eq_flow (hg : IsFlowShape q g) {e : ℤ} (he : e ≠ 0) (k : ℕ)
    {v : ExtExt q Ψ ρ} (hv : v ∈ weyl (extRep q Ψ ρ))
    (hk : v ∈ rankLT ((extOPE p q Ψ).extend (extRep q Ψ ρ)) (extFlowRank q ρ) k)
    (hd : v ∈ degSpan ((extOPE p q Ψ).extend (extRep q Ψ ρ)) (Sum.elim (ghostDeg I q) fun _ => 0) e)
    (h0 : extFlowQ q g Ψ ρ v = 0) : ∃ u ∈ weyl (extRep q Ψ ρ),
      u ∈ rankLT ((extOPE p q Ψ).extend (extRep q Ψ ρ)) (extFlowRank q ρ) k ∧
      u ∈ degSpan ((extOPE p q Ψ).extend (extRep q Ψ ρ)) (Sum.elim (ghostDeg I q) fun _ => 0) (e - 1) ∧
      extFlowQ q g Ψ ρ u = v := by
  obtain ⟨g', c, hg', rfl⟩ := hg.exists_add (p := p)
  rw [extFlowQ_add] at h0 ⊢
  exact exists_weyl_apply_eq_flow q Ψ ρ hg' he k hv hk hd h0

variable (q) in
/-- **Exact vectors without ghosts vanish**, for every flow with `IsFlowShape`: the statement of
`eq_zero_of_toComplexExt_eq_flow`. -/
theorem IsFlowShape.eq_zero_of_toComplexExt_eq_flow (hg : IsFlowShape q g) {v : NegExt q Ψ ρ}
    {y : ComplexExt q Ψ ρ} (hy : y ∈ weyl (complexRep q Ψ ρ)) (h : toComplexExt q Ψ ρ v = flowQ q g Ψ ρ y) :
    v = 0 := by
  obtain ⟨g', c, hg', rfl⟩ := hg.exists_add (p := p)
  rw [flowQ_add] at h
  exact eq_zero_of_toComplexExt_eq_flow q Ψ ρ hg' hy h

variable (q) in
/-- **The Drinfeld–Sokolov reduction with a flow vanishes in all ghost numbers `m ≠ 0`**, for every flow with
`IsFlowShape`: the statement of `flowCohomology_subsingleton`. -/
theorem IsFlowShape.flowCohomology_subsingleton (hg : IsFlowShape q g) {m : ℤ} (hm : m ≠ 0) :
    Subsingleton (flowCohomology q g Ψ ρ m) := by
  obtain ⟨g', c, hg', rfl⟩ := hg.exists_add (p := p)
  have := flowCohomology_subsingleton q Ψ ρ hg' hm
  exact (flowCohomologyAddEquiv q g' Ψ ρ c m).toEquiv.subsingleton

variable (q) in
/-- **Every class in the ghost number zero has a unique closed representative**, for every flow with `IsFlowShape`:
the statement of `closedFlowClass_bijective`. -/
theorem IsFlowShape.closedFlowClass_bijective (hg : IsFlowShape q g) :
    Function.Bijective (closedFlowClass q g Ψ ρ) := by
  obtain ⟨g', c, hg', rfl⟩ := hg.exists_add (p := p)
  -- the classes of a closed vector for the flows `g' + c` and `g'` correspond to each other
  have h : (closedFlowClass q (fun i => g' i + c) Ψ ρ : _ → _) = (flowCohomologyAddEquiv q g' Ψ ρ c 0).symm ∘
      closedFlowClass q g' Ψ ρ ∘ LinearEquiv.ofEq _ _ (closedFlow_add q g' Ψ ρ c) := by
    funext v
    refine (flowCohomologyAddEquiv q g' Ψ ρ c 0).injective ?_
    rw [Function.comp_apply, Function.comp_apply, LinearEquiv.apply_symm_apply]
    exact flowCohomologyAddEquiv_cls q g' Ψ ρ c 0 _
  rw [h]
  exact (flowCohomologyAddEquiv q g' Ψ ρ c 0).symm.bijective.comp
    ((closedFlowClass_bijective q Ψ ρ hg').comp (LinearEquiv.ofEq _ _ _).bijective)

/-! ### The realization by closed vectors -/

variable (q) in
/-- **The representative of a class**, for every flow with `IsFlowShape`: the inverse of the isomorphism `v ↦ [v]`
from the closed vectors to the reduction in the ghost number zero. For `IsFlow` it is `flowRepresentative`
(`IsFlow.flowRepresentative_isFlowShape`). -/
def IsFlowShape.flowRepresentative (hg : IsFlowShape q g) : flowCohomology q g Ψ ρ 0 →ₗ[K] NegExt q Ψ ρ :=
  (closedFlow q g Ψ ρ).subtype ∘ₗ
    (LinearEquiv.ofBijective (closedFlowClass q g Ψ ρ) (hg.closedFlowClass_bijective q Ψ ρ)).symm.toLinearMap

/-- For a flow with `IsFlow` the representative is `flowRepresentative`. -/
theorem IsFlow.flowRepresentative_isFlowShape (hg : IsFlow p q g) :
    hg.isFlowShape.flowRepresentative q Ψ ρ = flowRepresentative q Ψ ρ hg := rfl

/-- The representative of the class `[v]` is `v`. -/
theorem IsFlowShape.flowRepresentative_closedFlowClass (hg : IsFlowShape q g) (v : closedFlow q g Ψ ρ) :
    hg.flowRepresentative q Ψ ρ (closedFlowClass q g Ψ ρ v) = v.1 :=
  congrArg Subtype.val ((LinearEquiv.ofBijective (closedFlowClass q g Ψ ρ)
    (hg.closedFlowClass_bijective q Ψ ρ)).symm_apply_apply v)

/-- **The reduction with a flow as a subspace of a vertex superalgebra with currents**, for every flow with
`IsFlowShape`: the statement of `isRealization_flowRepresentative`. -/
theorem IsFlowShape.isRealization_flowRepresentative (hg : IsFlowShape q g) :
    IsRealization (reductionCurrents p q Ψ) (flowSign q g Ψ ρ 0) (hookExtCurrents q Ψ ρ) (closedFlow q g Ψ ρ) (g q)
      (hg.flowRepresentative q Ψ ρ) where
  current x n c := by
    obtain ⟨v, rfl⟩ := (hg.closedFlowClass_bijective q Ψ ρ).2 c
    refine (congrArg (hg.flowRepresentative q Ψ ρ) (closedFlowClass_act q g Ψ ρ n
      ⟨innerCurr p q Ψ x, innerCurr_mem p q Ψ x⟩ v).symm).trans ?_
    rw [hg.flowRepresentative_closedFlowClass, hg.flowRepresentative_closedFlowClass, coe_closedFlowModule_act,
      flowAct_innerCurr, Int.cast_natCast]
  sign c := by
    obtain ⟨v, rfl⟩ := (hg.closedFlowClass_bijective q Ψ ρ).2 c
    rw [flowSign_closedFlowClass, hg.flowRepresentative_closedFlowClass, hg.flowRepresentative_closedFlowClass]
  inj c hc := by
    obtain ⟨v, rfl⟩ := (hg.closedFlowClass_bijective q Ψ ρ).2 c
    rw [hg.flowRepresentative_closedFlowClass] at hc
    rw [show v = 0 from Subtype.ext hc, map_zero]
  range := by
    rw [IsFlowShape.flowRepresentative, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top,
      Submodule.range_subtype]

end W1Infinity.BRST.Hook
