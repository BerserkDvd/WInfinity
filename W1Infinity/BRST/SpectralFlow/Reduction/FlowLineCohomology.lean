module

public import W1Infinity.BRST.Hook.HookCohomology
public import W1Infinity.BRST.LineOperators.Weights.HookWeylWeight
public import W1Infinity.BRST.SpectralFlow.Reduction.FlowReduction
public import W1Infinity.BRST.SpectralFlow.Modules.GaugeModuleTheorem

/-!
# The modules with three labels, defined by BRST reduction

Let `p` be the parities of the indices of `𝔤𝔩(M|L)`, and let `n ≥ 1`. Gaiotto and Rapčák, arXiv:1703.00982, §5, define
the corner algebra `Y_{L,M,M+n}` as the BRST reduction of `W ⊗ V^{1-Ψ}(𝔤𝔩(M|L))` by the diagonal `𝔤𝔩(M|L)`, where `W` is
the Drinfeld–Sokolov reduction of `V^Ψ(𝔤𝔩(M+n|L))`. This is the algebra `hookBRSTH0 p q Ψ` of `HookCohomology`. This
file defines modules of this algebra with three labels, for every `Ψ`. For irrational `Ψ` it identifies them with spaces
of homomorphisms.

**The three labels.** The definition of the algebra has three ingredients: an affine algebra in the numerator, an affine
algebra in the denominator, and the Drinfeld–Sokolov reduction. Each of the labels modifies one of them.

1. *A representation* `ρ` *of* `𝔤𝔩(M+n|L)`. The affine algebra `V^Ψ(𝔤𝔩(M+n|L))` in the numerator is replaced by the Weyl
   module `V^Ψ_ρ`.
2. *A representation* `μ` *of* `𝔤𝔩(M|L)`. The affine algebra `V^{1-Ψ}(𝔤𝔩(M|L))` in the denominator is replaced by the
   Weyl module `V^{1-Ψ}_μ`.
3. *A flow* `g`, that is, a natural number `g(i)` for every row `i = 0, …, n-1` of the Jordan block. The constraint
   `E_{i,i+1}(z) = -1` of the Drinfeld–Sokolov reduction is replaced by `E_{i,i+1}(z) = -z^{g(i+1)-g(i)}`. This is the
   same as the usual reduction of the image of the complex under the spectral flow by the diagonal matrix
   `∑_i g(i) E_ii`, see `FlowComplex`. If the numbers `g(i)` are weakly increasing, then they are the lengths of the
   columns of a Young diagram, from the last column to the first one. For `n = 1` there are no constraints and no
   ghosts, and the reduction is the module `V^Ψ_ρ` itself, with the spectral flow by `g(0) E_00`.

If the flow is zero, then these are the modules with the two labels `ρ` and `μ` of `HookLineCohomology`. This is proved
in `FlowLineZero`, if the basis of `ρ` is finite.

*Definition, for every `Ψ` and every `g`.*

1. The Drinfeld–Sokolov reduction of `V^Ψ_ρ` with the flow `g` is the cohomology `flowCohomology q g Ψ ρ 0` of the
   complex `V^Ψ_ρ ⊗ ghosts(𝔪)` in the ghost number zero, with the BRST operator `Q^g` for the constraints with the flow.
   It is a module over `W`, on which the class of a cocycle `u` acts by the modes of `u` for the spectral flow
   (`flowModule`). For the flows and the representations `ρ` of the theorem below the cohomology vanishes in all other
   ghost numbers (`flowCohomology_subsingleton`). `flowSign` is the sign operator `[x] ↦ [(-1)^{|x|}x]`. It enters in
   the signs of the tensor product in the next step.
2. `flowLineCohomology q g Ψ ρ μ i` is **the line cohomology with three labels** in the ghost number `i ∈ ℤ`: the
   cohomology of the complex

       flowCohomology q g Ψ ρ 0 ⊗ V^{1-Ψ}_μ ⊗ ghosts(𝔤𝔩(M|L))

   relative to `𝔤𝔩(M|L)`, see `GaugeModules`. This means that the vectors of the complex are annihilated by the zero
   modes of the ghosts `b` and of the total currents of `𝔤𝔩(M|L)`. The currents act on the first factor by the modes for
   the spectral flow. In every ghost number the cohomology is a module over the corner algebra `hookBRSTH0 p q Ψ`
   (`flowLineCohomologyModule`, `flowLineCohomologyAct`).

*Theorem.* Let `Ψ` be irrational, and let `g` be a flow with the conditions `IsFlow p q g`: the numbers `g(i)` are
weakly increasing, they are equal for the columns `0, …, q`, and `g(q) = 0` or `M = 0`. Let `ρ` and `μ` be finite
dimensional, and let the Casimir operator of the representation `μ ⊗ (g(q) · str)` be an integer. For irreducible `μ`
this is always true (`GlRep.IsIrreducible.exists_casimir_addStr`). Then:

* `subsingleton_flowLineCohomology`: **the line cohomology vanishes in all ghost numbers except zero.**
* `flowLineCohomologyEquiv`: **in the ghost number zero it is the line space with a flow**
  `flowLine q g Ψ ρ (μ* ⊗ (-g(q) · str))`, the space of the homomorphisms from this representation of `𝔤𝔩(M|L)` to the
  closed vectors of the Weyl module of `𝔭` for the operator `Q^g`. The isomorphism maps `Φ` to the class of
  `∑_j (-1)^{|j||Φ_j|} [Φ_j] ⊗ m_j ⊗ 1`, where `m_j` is the basis of `μ` and `[v]` is the class of `v` in the
  Drinfeld–Sokolov reduction (`flowLineCohomologyEquiv_apply`).
* `isHom_flowLineCohomologyEquiv`: **this is an isomorphism of modules** over every even vertex algebra with a
  homomorphism to the coset `hookCoset p q Ψ`, for example over `W_{1+∞}`. For irrational `Ψ` the coset is isomorphic to
  the corner algebra, and `isHom_flowLineCohomologyEquiv_corner` is the statement for the corner algebra itself.

*The number `g(q)`.* The flow is the spectral flow by the current `∑_i g(i) Ê_ii`. In the affine algebra of `𝔭` the
operator products of the currents of `𝔤𝔩(M|L)` with this current have the double poles `g(q) str(E_x)`, because only the
row in the column `q` contributes. So the flow changes the zero modes of these currents by the constants `g(q) str(E_x)`
(`flowAct_innerCurr`), and a homomorphism from `μ*` for the action of the currents with the flow is a homomorphism from
`μ* ⊗ (-g(q) · str)` for their action without the flow. By `IsFlow` the number `g(q)` is zero for `M > 0`, and then the
factor with the supertrace is absent. The proofs do not use this condition. It is contained in `IsFlow`, because for
`M > 0` and `g(q) > 0` one does in general not get modules of plane partitions. This is proved in `ConstantFlowLabels`
for `ρ` of contravariant type and `μ` of covariant type, for `L > 0` under a condition on the label of `μ`. If one adds
a number `k` to all `g(i)`, then one gets the cohomology for the flow `g` and the representation `μ ⊗ (k · str)`, with
another action of the algebra, see `ConstantFlowCohomology` and `ConstantFlowLines`.

*Proof.* By `closedFlowClass_bijective` every class in the reduction with the flow has a unique representative in the
space `closedFlow q g Ψ ρ` of closed vectors (`flowRepresentative`). This is a subspace of the affine algebra of `𝔭`
with the letters of `ρ`. With these representatives the reduction is realized as a subspace of a vertex superalgebra
with currents of `𝔤𝔩(M|L)`, where the zero modes are shifted by the constants `g(q) str(E_x)`
(`isRealization_flowRepresentative`). The affine algebra of `𝔭` with letters is graded by conformal weights with finite
dimensional weight spaces. So for irrational `Ψ` the theorem on the BRST reduction with coefficients in a module applies
(`GaugeModuleTheorem`). In the ghost number zero it gives the homomorphisms from `μ*` to the reduction with the flow,
and these are the elements of the line space (`flowLineReduction`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA VertexSuperAlgebra LinearOPE
open W1Infinity.Algebra hiding invFact
open Cohomology (ModuleSign VertexSuperModule inverseHom map_signTwist signTwist signTwist_prod)

variable {K : Type*} [Field K] [Algebra ℚ K] {I J J' : Type*} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  (q : Fin n) (g : Fin n → ℕ) (Ψ : K) (ρ : GlRep K (rowParity (n := n) p) J)

/-! ### The parity of the reduction with a flow -/

/-- **The sign operator of the Drinfeld–Sokolov complex with a flow**: the operator `x ↦ (-1)^{|x|}x` for the parity of
the vertex superalgebra that contains the complex. -/
def flowComplexSign : ModuleSign (flowComplex q g Ψ ρ).mod :=
  ((ModuleSign.ofHom (extendHom (complexRep q Ψ ρ))).flow (complexFlow p q g Ψ)).comap
    (inverseHom (complexHom p q Ψ) (complexHom_bijective p q Ψ))

/-- The value of the sign operator. -/
theorem flowComplexSign_sign (x : ComplexExt q Ψ ρ) :
    (flowComplexSign q g Ψ ρ).sign x = signTwist (𝕜 := K) Parity.odd x := rfl

/-- The sign operator preserves the complex. -/
theorem flowComplexSign_mem {x : ComplexExt q Ψ ρ} (hx : x ∈ (flowComplex q g Ψ ρ).carrier) :
    (flowComplexSign q g Ψ ρ).sign x ∈ (flowComplex q g Ψ ρ).carrier :=
  add_mem (proj_mem_weyl _ _ hx) (Submodule.smul_mem _ _ (proj_mem_weyl _ _ hx))

/-- The sign operator commutes with the operator of the ghost number, because the zero mode of an even element preserves
the parity. -/
theorem num_flowComplexSign (x : ComplexExt q Ψ ρ) : (flowComplex q g Ψ ρ).num
    ((flowComplexSign q g Ψ ρ).sign x) = (flowComplexSign q g Ψ ρ).sign ((flowComplex q g Ψ ρ).num x) := by
  change -prod (𝕜 := K) 0 (complexExtGhosts q Ψ ρ).numState (signTwist (𝕜 := K) Parity.odd x) =
    signTwist (𝕜 := K) Parity.odd (-prod (𝕜 := K) 0 (complexExtGhosts q Ψ ρ).numState x)
  rw [map_neg, signTwist_prod _ (complexExtGhosts q Ψ ρ).numState_even, Parity.koszulSign_even_right, one_smul]

/-- **The sign operator of the Drinfeld–Sokolov reduction with a flow**: the operator `[x] ↦ [(-1)^{|x|}x]`. -/
def flowSign (m : ℤ) : ModuleSign (flowModule q g Ψ ρ m) :=
  (flowComplex q g Ψ ρ).signH (flowComplexSign q g Ψ ρ) (fun _ => flowComplexSign_mem q g Ψ ρ)
    (num_flowComplexSign q g Ψ ρ) ∅ m

/-- The operator `v ↦ (-1)^{|v|}v` preserves the closed vectors for the BRST operator with a flow. -/
theorem signTwist_mem_closedFlow {v : NegExt q Ψ ρ} (hv : v ∈ closedFlow q g Ψ ρ) :
    signTwist (𝕜 := K) Parity.odd v ∈ closedFlow q g Ψ ρ := by
  have h := (flowComplex q g Ψ ρ).sign_mem_cocycles (flowComplexSign q g Ψ ρ) (fun _ => flowComplexSign_mem q g Ψ ρ)
    (num_flowComplexSign q g Ψ ρ) (toComplexExt_mem_flowCocycles q g Ψ ρ hv)
  rw [flowComplexSign_sign, ← map_signTwist] at h
  exact ⟨add_mem (proj_mem_weyl _ _ hv.1) (Submodule.smul_mem _ _ (proj_mem_weyl _ _ hv.1)),
    ((mem_flowCocycles q g Ψ ρ).mp h).2.2⟩

/-- The sign operator on the class of a closed vector `v ∈ closedFlow q g Ψ ρ`. -/
theorem flowSign_closedFlowClass (v : closedFlow q g Ψ ρ) : (flowSign q g Ψ ρ 0).sign (closedFlowClass q g Ψ ρ v) =
    closedFlowClass q g Ψ ρ ⟨signTwist (𝕜 := K) Parity.odd v.1, signTwist_mem_closedFlow q g Ψ ρ v.2⟩ :=
  congrArg ((flowComplex q g Ψ ρ).cls ∅ 0) (Subtype.ext (map_signTwist (toComplexExt q Ψ ρ) Parity.odd v.1).symm)

/-! ### The definition -/

section Definition

variable (μ : GlRep K p J')

/-- **The line cohomology with three labels** `ρ`, `μ` and `g`, in the ghost number `i`: the BRST cohomology of
`A ⊗ V^{1-Ψ}_μ ⊗ ghosts` relative to `𝔤𝔩(M|L)`. Here `A` is the Drinfeld–Sokolov reduction of the Weyl module `V^Ψ_ρ` of
`V^Ψ(𝔤𝔩(M+n|L))` with the flow `g`, in the ghost number zero, and `V^{1-Ψ}_μ` is the Weyl module of `V^{1-Ψ}(𝔤𝔩(M|L))`.
The definition makes sense for every `Ψ` and for arbitrary natural numbers `g(i)`. -/
abbrev flowLineCohomology (i : ℤ) : Type _ := gaugeModuleH (reductionCurrents p q Ψ) (flowSign q g Ψ ρ 0) μ i

variable {q Ψ} {C : Type*} [AddCommGroup C] [Module K C] [VertexAlgebra K C]

/-- **The line cohomology is a module over every even vertex algebra `C` with a homomorphism to `hookBRSTH0 p q Ψ`.**
This is the corner algebra, the BRST cohomology of the complex `W ⊗ V^{1-Ψ}(𝔤𝔩(M|L)) ⊗ ghosts` in the ghost number zero,
where `W` is the Drinfeld–Sokolov reduction of the affine algebra. The statement holds for every `Ψ`, every flow and
every ghost number. The module structure is a definition and not an instance. -/
@[reducible] def flowLineCohomologyAct (f : VertexAlgHom K C (hookBRSTH0 p q Ψ)) (i : ℤ) :
    VertexModule K C (flowLineCohomology q g Ψ ρ μ i) :=
  gaugeModuleAct (reductionCurrents p q Ψ) (flowSign q g Ψ ρ 0) μ f i

variable (q Ψ) in
/-- **The line cohomology is a module over the corner algebra `hookBRSTH0 p q Ψ`** in every ghost number. -/
@[reducible] def flowLineCohomologyModule (i : ℤ) :
    VertexModule K (hookBRSTH0 p q Ψ) (flowLineCohomology q g Ψ ρ μ i) :=
  flowLineCohomologyAct g ρ μ (VertexAlgHom.id _) i

end Definition

/-! ### The realization by closed vectors -/

section Realization

variable {g} (hg : IsFlow p q g) [Finite J]

/-- **The representative of a class**: the inverse of the isomorphism `v ↦ [v]` from the space of the closed vectors of
the Weyl module of `𝔭` to the Drinfeld–Sokolov reduction with a flow in the ghost number zero. -/
def flowRepresentative : flowCohomology q g Ψ ρ 0 →ₗ[K] NegExt q Ψ ρ :=
  (closedFlow q g Ψ ρ).subtype ∘ₗ
    (LinearEquiv.ofBijective (closedFlowClass q g Ψ ρ) (closedFlowClass_bijective q Ψ ρ hg)).symm.toLinearMap

/-- The representative of the class `[v]` is `v`. -/
theorem flowRepresentative_closedFlowClass (v : closedFlow q g Ψ ρ) :
    flowRepresentative q Ψ ρ hg (closedFlowClass q g Ψ ρ v) = v.1 :=
  congrArg Subtype.val ((LinearEquiv.ofBijective (closedFlowClass q g Ψ ρ)
    (closedFlowClass_bijective q Ψ ρ hg)).symm_apply_apply v)

/-- **The reduction with a flow as a subspace of a vertex superalgebra with currents**: the representatives of the
classes form the subspace `closedFlow q g Ψ ρ` of the affine algebra of `𝔭` with the letters of `ρ`. On the reduction
the currents of `𝔤𝔩(M|L)` act by the modes for the spectral flow. They differ from the modes in the affine algebra of
`𝔭` by the constants `g(q) str(E_x)` in the zero modes. -/
theorem isRealization_flowRepresentative : IsRealization (reductionCurrents p q Ψ) (flowSign q g Ψ ρ 0)
    (hookExtCurrents q Ψ ρ) (closedFlow q g Ψ ρ) (g q) (flowRepresentative q Ψ ρ hg) where
  current x n c := by
    obtain ⟨v, rfl⟩ := (closedFlowClass_bijective q Ψ ρ hg).2 c
    refine (congrArg (flowRepresentative q Ψ ρ hg) (closedFlowClass_act q g Ψ ρ n
      ⟨innerCurr p q Ψ x, innerCurr_mem p q Ψ x⟩ v).symm).trans ?_
    rw [flowRepresentative_closedFlowClass, flowRepresentative_closedFlowClass, coe_closedFlowModule_act,
      flowAct_innerCurr, Int.cast_natCast]
  sign c := by
    obtain ⟨v, rfl⟩ := (closedFlowClass_bijective q Ψ ρ hg).2 c
    rw [flowSign_closedFlowClass, flowRepresentative_closedFlowClass, flowRepresentative_closedFlowClass]
  inj c hc := by
    obtain ⟨v, rfl⟩ := (closedFlowClass_bijective q Ψ ρ hg).2 c
    rw [flowRepresentative_closedFlowClass] at hc
    rw [show v = 0 from Subtype.ext hc, map_zero]
  range := by
    rw [flowRepresentative, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]

end Realization

/-! ### Irrational level -/

section Irrational

variable {g} (hg : IsFlow p q g) {Ψ} (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) [Finite J] {μ : GlRep K p J'} {c : ℤ}
  (hc : ∀ v, (μ.addStr (g q)).casimir v = (c : K) • v)

include hg hΨ hc in
/-- **For irrational `Ψ` the line cohomology with three labels vanishes in all ghost numbers except zero.** The Casimir
operator of `μ ⊗ (g(q) · str)` is assumed to be an integer. This is true for every irreducible finite dimensional `μ`.
-/
theorem subsingleton_flowLineCohomology {i : ℤ} (hi : i ≠ 0) : Subsingleton (flowLineCohomology q g Ψ ρ μ i) :=
  subsingleton_gaugeModuleH (isRealization_flowRepresentative q Ψ ρ hg) hΨ (nonempty_hookExtGraded q Ψ ρ).some hc hi

variable [Fintype J']

/-- **For irrational `Ψ` the line cohomology in the ghost number zero is the line space with a flow**
`flowLine q g Ψ ρ (μ* ⊗ (-g(q) · str))`, the space of the homomorphisms from this representation to the closed vectors
of the Weyl module of `𝔭` for the BRST operator with the flow. The Casimir operator of `μ ⊗ (g(q) · str)` is assumed to
be an integer. -/
def flowLineCohomologyEquiv :
    flowLine q g Ψ ρ (μ.dual.addStr (-(g q : ℤ))) ≃ₗ[K] flowLineCohomology q g Ψ ρ μ 0 :=
  (flowLineReduction q Ψ ρ μ.dual hg).trans
    (gaugeModuleEquiv (isRealization_flowRepresentative q Ψ ρ hg) hΨ (nonempty_hookExtGraded q Ψ ρ).some hc)

/-- **The formula for the isomorphism**: an element `Φ` of the line space is mapped to the class of the vector
`∑_j (-1)^{|j||Φ_j|} [Φ_j] ⊗ m_j ⊗ 1`, which is a cocycle. Here `[Φ_j]` is the class of the closed vector `Φ_j` in the
Drinfeld–Sokolov reduction with the flow, and `m_j` is the basis of `μ`. -/
theorem flowLineCohomologyEquiv_apply (Φ : flowLine q g Ψ ρ (μ.dual.addStr (-(g q : ℤ)))) :
    ∃ h, flowLineCohomologyEquiv q ρ hg hΨ hc Φ =
      (gaugeComplex (reductionCurrents p q Ψ) (flowSign q g Ψ ρ 0) μ).cls Set.univ 0
        ⟨moduleLineVec Ψ (flowSign q g Ψ ρ 0) μ fun j => closedFlowClass q g Ψ ρ ⟨Φ.1 j, Φ.2.1 j⟩, h⟩ :=
  ⟨_, gaugeModuleEquiv_apply (isRealization_flowRepresentative q Ψ ρ hg) hΨ (nonempty_hookExtGraded q Ψ ρ).some hc
    (flowLineReduction q Ψ ρ μ.dual hg Φ)⟩

/-- **The isomorphism is an isomorphism of modules.** Let `C` be an even vertex algebra with a homomorphism to the coset
`hookCoset p q Ψ`, for example `W_{1+∞}`. Then `C` acts on the line space by the modes for the spectral flow of the
images of its elements (`flowLineAct`), and on the line cohomology through the homomorphism `v ↦ [[v] ⊗ 1 ⊗ 1]` from the
coset to the corner algebra `hookBRSTH0 p q Ψ`. The isomorphism commutes with these actions. -/
theorem isHom_flowLineCohomologyEquiv {C : Type*} [AddCommGroup C] [Module K C] [VertexAlgebra K C]
    (f : VertexAlgHom K C (hookCoset p q Ψ).carrier) :
    letI := flowLineAct q g ρ f (μ.dual.addStr (-(g q : ℤ)))
    letI := flowLineCohomologyAct g ρ μ ((hookCosetHom p q Ψ Set.univ).comp f) 0
    VertexModule.IsHom K C (flowLineCohomologyEquiv q ρ hg hΨ hc).toLinearMap := by
  intro m a Φ
  refine (congrArg (gaugeModuleEquiv (isRealization_flowRepresentative q Ψ ρ hg) hΨ
    (nonempty_hookExtGraded q Ψ ρ).some hc) (isHom_flowLineReduction ρ μ.dual hg f m a Φ)).trans ?_
  exact isHom_gaugeModuleEquiv (isRealization_flowRepresentative q Ψ ρ hg) hΨ (nonempty_hookExtGraded q Ψ ρ).some hc
    ((cosetClass p q Ψ).comp f) m a (flowLineReduction q Ψ ρ μ.dual hg Φ)

/-- **The line cohomology as a module over the corner algebra** `hookBRSTH0 p q Ψ`: in the ghost number zero it is
isomorphic to the line space with a flow, on which the corner algebra acts through the isomorphism with the coset
(`hookCosetEquiv`). -/
theorem isHom_flowLineCohomologyEquiv_corner :
    letI := flowLineAct q g ρ (hookCosetEquiv p q hΨ).symm.hom (μ.dual.addStr (-(g q : ℤ)))
    letI := flowLineCohomologyModule q g Ψ ρ μ 0
    VertexModule.IsHom K (hookBRSTH0 p q Ψ) (flowLineCohomologyEquiv q ρ hg hΨ hc).toLinearMap := by
  intro m a Φ
  refine (isHom_flowLineCohomologyEquiv q ρ hg hΨ hc (hookCosetEquiv p q hΨ).symm.hom m a Φ).trans ?_
  have h : hookCosetHom p q Ψ Set.univ ((hookCosetEquiv p q hΨ).symm.hom a) = a :=
    (hookCosetEquiv p q hΨ).toLinearEquiv.apply_symm_apply a
  exact congrArg (fun u => (flowLineCohomologyModule q g Ψ ρ μ 0).act m u (flowLineCohomologyEquiv q ρ hg hΨ hc Φ)) h

end Irrational

end W1Infinity.BRST.Hook
