module

public import W1Infinity.BRST.Hook.HookCohomology
public import VertexAlgebraTools.MultiplicitySpaces.WeylCoefficientsMap
public import W1Infinity.BRST.LineOperators.Spaces.HookReductionSpaces
public import W1Infinity.BRST.LineOperators.Weights.HookWeylWeight

/-!
# The modules of line operators for `N = M + n`, defined by BRST reduction

Let `p` be the parities of the indices of `𝔤𝔩(M|L)` and let `n ≥ 1`. Gaiotto and Rapčák (arXiv:1703.00982, §5) define
the corner algebra `Y_{L,M,M+n}` as the BRST reduction of `W ⊗ V^{1-Ψ}(𝔤𝔩(M|L))` by the diagonal `𝔤𝔩(M|L)`, where `W` is
the Drinfeld–Sokolov reduction of `V^Ψ(𝔤𝔩(M+n|L))`. This is the algebra `hookBRSTH0 p q Ψ` of `HookCohomology`. Let `ρ`
be a representation of `𝔤𝔩(M+n|L)` and `μ` a representation of `𝔤𝔩(M|L)`. The line operators with the labels `ρ` and `μ`
define a module of the corner algebra: in the definition of the algebra one replaces the two affine algebras by the Weyl
modules `V^Ψ_ρ` and `V^{1-Ψ}_μ`. This file contains this definition and calculates the module for irrational `Ψ`. (If
one of the representations is trivial, this is the definition in §6.1 of the paper. For two labels the paper takes the
fusion product of two such modules. It is not proved that this is the same module.)

*Definition, for every `Ψ`.*

1. The Drinfeld–Sokolov reduction of `V^Ψ_ρ` is the cohomology of `V^Ψ_ρ ⊗ ghosts(𝔪)` in the ghost number zero. For
   finite dimensional `ρ` it is the subspace `reductionWeyl q Ψ ρ` of a vertex superalgebra with currents of `𝔤𝔩(M|L)`
   (`HookReductionSpaces`), and the cohomology vanishes in all other ghost numbers (`hookWeylCohomology_subsingleton`).
2. `hookLineCohomology q Ψ ρ μ i` is **the line cohomology** in the ghost number `i ∈ ℤ`: the cohomology of the complex

       reductionWeyl q Ψ ρ ⊗ V^{1-Ψ}_μ ⊗ ghosts(𝔤𝔩(M|L))

   relative to `𝔤𝔩(M|L)`. In every ghost number it is a module over the corner algebra `hookBRSTH0 p q Ψ`
   (`hookLineCohomologyModule`, `hookLineCohomologyAct`).

*Theorem.* Let `Ψ` be irrational, let `ρ` and `μ` be finite dimensional, and let the Casimir operator of `μ` be an
integer. For irreducible `μ` this is always true (`IsIrreducible.exists_casimir`). Then:

* `subsingleton_hookLineCohomology`: **the line cohomology vanishes in all ghost numbers except zero.**
* `hookLineCohomologyEquiv`: **in the ghost number zero it is the line space `hookLine q Ψ ρ μ*`**, that is, the space
  of the homomorphisms from the dual representation `μ*` to the closed vectors of the Weyl module of `𝔭`. The
  isomorphism maps `Φ` to the class of `∑_j (-1)^{|j||Φ_j|} [Φ_j] ⊗ m_j ⊗ 1`, where `m_j` is the basis of `μ` and `[v]`
  is the class of `v` in the Drinfeld–Sokolov reduction (`hookLineCohomologyEquiv_apply`).
* `isHom_hookLineCohomologyEquiv`: **this is an isomorphism of modules.** For irrational `Ψ` the corner algebra is
  isomorphic to the coset `hookCoset p q Ψ` (`hookCosetEquiv`), and the coset acts on the line space by its modes on
  every vector `Φ_j`. The statement holds for every even vertex algebra with a homomorphism to the coset, for example
  for `W_{1+∞}`. `isHom_hookLineCohomologyEquiv_corner` is the statement for the corner algebra itself.

*Proof.* The vertex superalgebra `closedExt q Ψ ρ` of the closed vectors is mapped to the Drinfeld–Sokolov reduction by
`v ↦ [v]`, and it is contained in the affine algebra of `𝔭` with letters. By the structure theorem for the reduction of
Weyl modules, the first map identifies the closed vectors of the Weyl module with `reductionWeyl q Ψ ρ`. The cohomology
with coefficients depends only on the module of the coefficients. So the line cohomology is the cohomology with
coefficients in `closedWeyl q Ψ ρ`, for every level and every ghost number (`closedWeylCohomologyEquiv`). The affine
algebra of `𝔭` with letters is graded by conformal weights with finite dimensional weight spaces, so for irrational `Ψ`
the theorem on the BRST reduction with coefficients applies (`VertexAlgebraTools.MultiplicitySpaces.WeylCoefficients`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open VertexAlgebraTools VertexSuperAlgebra LinearOPE

variable {K : Type*} [Field K] [Algebra ℚ K] {I J J' : Type*} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}

/-! ### The definition -/

section Definition

variable (q : Fin n) (Ψ : K) (ρ : GlRep K (rowParity (n := n) p) J) (μ : GlRep K p J')

/-- **The line cohomology for `N = M + n`** with the labels `ρ` and `μ`, in the ghost number `i`: the BRST cohomology of
`reductionWeyl q Ψ ρ ⊗ V^{1-Ψ}_μ ⊗ ghosts` relative to `𝔤𝔩(M|L)`. Here `reductionWeyl q Ψ ρ` is the Drinfeld–Sokolov
reduction of the Weyl module `V^Ψ_ρ` of `V^Ψ(𝔤𝔩(M+n|L))`, and `V^{1-Ψ}_μ` is the Weyl module of `V^{1-Ψ}(𝔤𝔩(M|L))`. -/
abbrev hookLineCohomology (i : ℤ) : Type _ := gaugeCoeffH (reductionExtCurrents q Ψ ρ) (reductionWeyl q Ψ ρ) μ i

variable {q Ψ} {C : Type*} [AddCommGroup C] [Module K C] [VertexAlgebra K C]

/-- **The line cohomology is a module over every even vertex algebra `C` with a homomorphism to `hookBRSTH0 p q Ψ`**,
the corner algebra, which is the BRST cohomology of the Drinfeld–Sokolov reduction in the ghost number zero. This holds
for every `Ψ` and every ghost number. The module structure is a definition and not an instance. -/
@[reducible] def hookLineCohomologyAct (f : VertexAlgHom K C (hookBRSTH0 p q Ψ)) (i : ℤ) :
    VertexModule K C (hookLineCohomology q Ψ ρ μ i) :=
  gaugeCoeffAct μ (reductionCurrents p q Ψ) (f₁ := reductionIncl q Ψ ρ) (fun _ => rfl) (reductionWeyl_graded q Ψ ρ)
    (reductionIncl_mem_stab q Ψ ρ) f i

variable (q Ψ) in
/-- **The line cohomology is a module over the corner algebra `hookBRSTH0 p q Ψ`** in every ghost number. -/
@[reducible] def hookLineCohomologyModule (i : ℤ) :
    VertexModule K (hookBRSTH0 p q Ψ) (hookLineCohomology q Ψ ρ μ i) :=
  hookLineCohomologyAct ρ μ (VertexAlgHom.id _) i

end Definition

/-! ### The cohomology in terms of closed vectors -/

section Closed

/-- The inclusion of the coset in the algebra of the closed vectors of the affine algebra of `𝔭`. -/
private def cosetIncl (p : I → Parity) (q : Fin n) (Ψ : K) :
    VertexAlgHom K (hookCoset p q Ψ).carrier (hookClosed p q Ψ).carrier :=
  VertexAlgebraTools.subalgebraHom (VertexAlgHom.id _) fun _ hv => hv.1

variable (q : Fin n) (Ψ : K) (ρ : GlRep K (rowParity (n := n) p) J)

/-- Every closed vector of the Weyl module of `𝔭` belongs to the algebra of the closed vectors. -/
theorem exists_closedExt_val_eq : ∀ v ∈ closedWeyl q Ψ ρ, ∃ u ∈ closedExtWeyl q Ψ ρ, (closedExt q Ψ ρ).valHom u = v :=
  fun v hv => ⟨⟨v, (mem_closedExt q Ψ ρ).mpr hv.2⟩, hv.1, rfl⟩

variable (μ : GlRep K p J') (i : ℤ) [Finite J]

/-- **The line cohomology in terms of closed vectors**: if the basis of `ρ` is finite, then for all `Ψ` and all ghost
numbers it is the cohomology with coefficients in the closed vectors `closedWeyl q Ψ ρ` of the Weyl module of `𝔭`. -/
def closedWeylCohomologyEquiv :
    gaugeCoeffH (hookExtCurrents q Ψ ρ) (closedWeyl q Ψ ρ) μ i ≃ₗ[K] hookLineCohomology q Ψ ρ μ i :=
  (gaugeCoeffMapEquiv (X := closedExtCurrents q Ψ ρ) μ (valHom_closedExtCurrents q Ψ ρ)
    (fun _ => (mem_closedExtWeyl q Ψ ρ).mp) i (closedExtWeyl_graded q Ψ ρ) (fun _ => closedIncl_mem_stab q Ψ ρ _)
    (fun _ _ h => Subtype.ext h) (exists_closedExt_val_eq q Ψ ρ)).symm.trans
  (gaugeCoeffMapEquiv (X := closedExtCurrents q Ψ ρ) μ (closedExtClass_currents q Ψ ρ)
    (fun _ => closedExtClass_mem q Ψ ρ) i (closedExtWeyl_graded q Ψ ρ) (fun _ => closedIncl_mem_stab q Ψ ρ _)
    (fun _ hv h => eq_zero_of_closedExtClass q Ψ ρ hv h) fun _ hc => exists_closedExtClass_eq q Ψ ρ hc)

end Closed

/-! ### Irrational level -/

section Irrational

variable (q : Fin n) {Ψ : K} (ρ : GlRep K (rowParity (n := n) p) J) {μ : GlRep K p J'} [Finite J]
  (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) {c : ℤ} (hc : ∀ v, μ.casimir v = (c : K) • v)

include hΨ hc in
/-- **For irrational `Ψ` the line cohomology vanishes in all ghost numbers except zero.** The Casimir operator of `μ` is
assumed to be an integer. This is true for every irreducible finite dimensional `μ`. The basis of `ρ` is finite. -/
theorem subsingleton_hookLineCohomology {i : ℤ} (hi : i ≠ 0) : Subsingleton (hookLineCohomology q Ψ ρ μ i) := by
  obtain ⟨G⟩ := nonempty_hookExtGraded q Ψ ρ
  exact subsingleton_gaugeCoeffH_of_maps (X₁ := closedExtCurrents q Ψ ρ) (valHom_closedExtCurrents q Ψ ρ)
    (fun _ => (mem_closedExtWeyl q Ψ ρ).mp) (fun _ _ h => Subtype.ext h) (exists_closedExt_val_eq q Ψ ρ)
    (closedExtClass_currents q Ψ ρ) (fun _ => closedExtClass_mem q Ψ ρ)
    (fun _ hv h => eq_zero_of_closedExtClass q Ψ ρ hv h) (fun _ hc => exists_closedExtClass_eq q Ψ ρ hc)
    (closedExtWeyl_graded q Ψ ρ) (fun _ => closedIncl_mem_stab q Ψ ρ _) hΨ G hc hi

variable [Fintype J']

/-- **For irrational `Ψ` the line cohomology in the ghost number zero is the line space** `hookLine q Ψ ρ μ*`, the space
of the homomorphisms from the dual representation of `μ` to the closed vectors of the Weyl module of `𝔭`. The Casimir
operator of `μ` is assumed to be an integer, and the bases of `ρ` and `μ` are finite. -/
def hookLineCohomologyEquiv : hookLine q Ψ ρ μ.dual ≃ₗ[K] hookLineCohomology q Ψ ρ μ 0 :=
  gaugeCoeffEquivOfMaps (X₁ := closedExtCurrents q Ψ ρ) (valHom_closedExtCurrents q Ψ ρ)
    (fun _ => (mem_closedExtWeyl q Ψ ρ).mp) (fun _ _ h => Subtype.ext h) (exists_closedExt_val_eq q Ψ ρ)
    (closedExtClass_currents q Ψ ρ) (fun _ => closedExtClass_mem q Ψ ρ)
    (fun _ hv h => eq_zero_of_closedExtClass q Ψ ρ hv h) (fun _ hc => exists_closedExtClass_eq q Ψ ρ hc)
    (closedExtWeyl_graded q Ψ ρ) (fun _ => closedIncl_mem_stab q Ψ ρ _) hΨ (nonempty_hookExtGraded q Ψ ρ).some hc

/-- **The formula for the isomorphism**: an element `Φ` of the line space is mapped to the class of the vector
`∑_j (-1)^{|j||Φ_j|} [Φ_j] ⊗ m_j ⊗ 1`, which is a cocycle. Here `[Φ_j]` is the class of the closed vector `Φ_j` in the
Drinfeld–Sokolov reduction, and `m_j` is the basis of `μ`. -/
theorem hookLineCohomologyEquiv_apply (Φ : hookLine q Ψ ρ μ.dual) :
    ∃ h, hookLineCohomologyEquiv q ρ hΨ hc Φ = (gaugeCoeffData (reductionExtCurrents q Ψ ρ) μ).matter.coeffClass
      (gaugeCoeffSpace Ψ (reductionWeyl q Ψ ρ) μ) Set.univ 0
        ⟨invariantCocycle Ψ μ (hookLineReduction q Ψ ρ μ.dual Φ).1, h⟩ := by
  obtain ⟨Φ, rfl⟩ := (closedExtLine q Ψ ρ μ.dual).surjective Φ
  obtain ⟨h, e⟩ := gaugeCoeffEquivOfMaps_apply (X₁ := closedExtCurrents q Ψ ρ) (valHom_closedExtCurrents q Ψ ρ)
    (fun _ => (mem_closedExtWeyl q Ψ ρ).mp) (fun _ _ h => Subtype.ext h) (exists_closedExt_val_eq q Ψ ρ)
    (closedExtClass_currents q Ψ ρ) (fun _ => closedExtClass_mem q Ψ ρ)
    (fun _ hv h => eq_zero_of_closedExtClass q Ψ ρ hv h) (fun _ hc => exists_closedExtClass_eq q Ψ ρ hc)
    (closedExtWeyl_graded q Ψ ρ) (fun _ => closedIncl_mem_stab q Ψ ρ _) hΨ (nonempty_hookExtGraded q Ψ ρ).some hc Φ.2
  have h1 : (hookLineReduction q Ψ ρ μ.dual (closedExtLine q Ψ ρ μ.dual Φ)).1 =
      fun j => closedExtClass q Ψ ρ (Φ.1 j) := funext fun j => hookLineReduction_apply q Ψ ρ _ _ j
  rw [h1]
  exact ⟨h, e⟩

/-- **The isomorphism is an isomorphism of modules.** Let `C` be an even vertex algebra with a homomorphism to the coset
`hookCoset p q Ψ`, for example `W_{1+∞}`. Then `C` acts on the line space by the modes of the images of its elements
(`hookLineAct`), and on the line cohomology through the homomorphism `v ↦ [[v] ⊗ 1 ⊗ 1]` from the coset to the corner
algebra `hookBRSTH0 p q Ψ`. The isomorphism commutes with these actions. -/
theorem isHom_hookLineCohomologyEquiv {C : Type*} [AddCommGroup C] [Module K C] [VertexAlgebra K C]
    (f : VertexAlgHom K C (hookCoset p q Ψ).carrier) :
    letI := hookLineAct ρ f μ.dual
    letI := hookLineCohomologyAct ρ μ ((hookCosetHom p q Ψ Set.univ).comp f) 0
    VertexModule.IsHom K C (hookLineCohomologyEquiv q ρ hΨ hc).toLinearMap := by
  intro m a Φ
  -- the homomorphism from `C` to the algebra of the closed vectors
  let F₁ : VertexAlgHom K C (closedExt q Ψ ρ).carrier := (closedIncl q Ψ ρ).comp ((cosetIncl p q Ψ).comp f)
  have h := isHom_gaugeCoeffEquivOfMaps (X₁ := closedExtCurrents q Ψ ρ) (valHom_closedExtCurrents q Ψ ρ)
    (fun _ => (mem_closedExtWeyl q Ψ ρ).mp) (fun _ _ h => Subtype.ext h) (exists_closedExt_val_eq q Ψ ρ)
    (closedExtClass_currents q Ψ ρ) (fun _ => closedExtClass_mem q Ψ ρ)
    (fun _ hv h => eq_zero_of_closedExtClass q Ψ ρ hv h) (fun _ hc => exists_closedExtClass_eq q Ψ ρ hc)
    (closedExtWeyl_graded q Ψ ρ) (fun _ => closedIncl_mem_stab q Ψ ρ _) hΨ (nonempty_hookExtGraded q Ψ ρ).some hc
    F₁ (fun c x m => Subtype.ext (negIncl_commute ρ f c x m)) (fun c => closedIncl_mem_stab q Ψ ρ _)
    ((negIncl q Ψ ρ).comp ((hookCoset p q Ψ).valHom.comp f)) (negIncl_commute ρ f)
    (fun c => negIncl_mem_stab q Ψ ρ (f c).2.1) _ (reductionIncl_commute ρ f)
    (fun c => reductionIncl_mem_stab q Ψ ρ (cosetClass p q Ψ (f c)).1) (fun _ => rfl)
    (fun c => closedExtClass_closedIncl q Ψ ρ _) m a Φ
  -- the action of the corner algebra on the classes of the elements of the coset
  exact h.trans (LinearMap.congr_fun (gaugeCoeffAct_gaugeHom μ (X₀ := reductionCurrents p q Ψ)
    (f₁ := reductionIncl q Ψ ρ) (fun _ => rfl) (reductionWeyl_graded q Ψ ρ) (reductionIncl_mem_stab q Ψ ρ)
    ((cosetClass p q Ψ).comp f) 0 m a) _).symm

/-- **The line cohomology as a module over the corner algebra** `hookBRSTH0 p q Ψ`: in the ghost number zero it is
isomorphic to the line space, on which the corner algebra acts through the isomorphism with the coset
(`hookCosetEquiv`). -/
theorem isHom_hookLineCohomologyEquiv_corner :
    letI := hookLineAct ρ (hookCosetEquiv p q hΨ).symm.hom μ.dual
    letI := hookLineCohomologyModule q Ψ ρ μ 0
    VertexModule.IsHom K (hookBRSTH0 p q Ψ) (hookLineCohomologyEquiv q ρ hΨ hc).toLinearMap := by
  intro m a Φ
  refine (isHom_hookLineCohomologyEquiv q ρ hΨ hc (hookCosetEquiv p q hΨ).symm.hom m a Φ).trans ?_
  have h : hookCosetHom p q Ψ Set.univ ((hookCosetEquiv p q hΨ).symm.hom a) = a :=
    (hookCosetEquiv p q hΨ).toLinearEquiv.apply_symm_apply a
  exact congrArg (fun u => (hookLineCohomologyModule q Ψ ρ μ 0).act m u (hookLineCohomologyEquiv q ρ hΨ hc Φ)) h

end Irrational

end W1Infinity.BRST.Hook
