module

public import W1Infinity.BRST.Hook.Structure
public import W1Infinity.BRST.Hook.ExtWeight
public import W1Infinity.BRST.Hook.InnerCurrents
public import W1Infinity.BRST.SubalgebraGrading

/-!
# The currents of `𝔤𝔩(M|L)` in the Drinfeld–Sokolov reduction

The Drinfeld–Sokolov reduction `HookReduction p q Ψ` of `V^Ψ(𝔤𝔩(M+n|L))` is the cohomology of the BRST complex of the
nilpotent subalgebra `𝔪` in the ghost number zero. This file describes it as a vertex superalgebra with currents of
`𝔤𝔩(M|L)`. This is the input for the second BRST reduction, by `𝔤𝔩(M|L)`, in `HookCohomology`. All statements hold for
every `Ψ`.

* `representative`: the homomorphism that maps a class to its unique representative `v` in the affine algebra of `𝔭`,
  the inverse of the isomorphism `hookClass`. So the reduction is a vertex subalgebra of the affine algebra of `𝔭`
  (`representative_injective`, `range_representative`).
* `reductionCurrents`: the classes of the hatted currents `Ê_ab`, `a, b ∈ I`, are currents of `𝔤𝔩(M|L)` of the level
  `Ψ - 1`.
* `reductionGraded`: the reduction is graded by the conformal weights. The weight spaces are finite dimensional, the
  currents have the weight one, and the zero modes of the currents `E_aa` are diagonalizable with integral eigenvalues.
* `reduction_charged`: the parity of a vector of the reduction is the parity of its eigenvalue for the zero mode of
  `∑_{p(a) odd} E_aa`.
* `reductionCoset`: the commutant of the currents of `𝔤𝔩(M|L)` in the reduction. The map `v ↦ [v]` is an isomorphism
  from `hookCoset p q Ψ` to this commutant (`cosetClass_bijective`, `cosetClassEquiv`). Both algebras are even.

*Proof.* The currents, the conformal weights and the eigenvalues of the zero modes in the affine algebra of `𝔭` are
known from `InnerCurrents`. The closed vectors form a vertex subalgebra that contains the currents and is stable under
the energy operator (`hookClosed_le_iSup`), so the reduction inherits these properties (`SubalgebraGrading`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE
open Cohomology.GlSuper (glForm glCurrents Graded)
open Cohomology (inverseHom inverseHom_apply)

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} (p : I → Parity)
  (q : Fin n) (Ψ : K)

/-! ### The currents -/

/-- **The current of `E_ab`, `a, b ∈ I`, in the reduction**: the class of the hatted current `Ê_ab`. -/
def reductionCurr (x : I × I) : HookReduction p q Ψ := hookClass p q Ψ ⟨innerCurr p q Ψ x, innerCurr_mem p q Ψ x⟩

/-- The currents of `𝔤𝔩(M|L)` in the reduction have the level `Ψ - 1`. -/
theorem reductionCurr_hasOPE : HasOPE (glOPE p (Ψ - 1 - sdim K p) 1) (reductionCurr p q Ψ) := by
  have h : HasOPE (glOPE p (Ψ - 1 - sdim K p) 1) fun x : I × I =>
      (⟨innerCurr p q Ψ x, innerCurr_mem p q Ψ x⟩ : (hookClosed p q Ψ).carrier) :=
    HasOPE.of_injective (f := (hookClosed p q Ψ).valHom) Subtype.val_injective (innerCurr_hasOPE p q Ψ)
  exact h.map (hookClass p q Ψ)

/-- **The currents of `𝔤𝔩(M|L)` in the reduction**, for the BRST complex. Their level is `Ψ - 1`. -/
def reductionCurrents : Cohomology.Currents (glForm K p (Ψ - 1 - sdim K p) 1) (HookReduction p q Ψ) :=
  glCurrents (reductionCurr_hasOPE p q Ψ)

/-! ### The representative of a class -/

/-- **The representative of a class** of the reduction in the affine algebra of `𝔭`. -/
def representative : VertexAlgHom K (HookReduction p q Ψ) (NegAlgebra p q Ψ) :=
  (hookClosed p q Ψ).valHom.comp (inverseHom (hookClass p q Ψ) (hookClass_bijective p q Ψ))

/-- The representative of the class `[v]` is `v`. -/
@[simp] theorem representative_hookClass (v : (hookClosed p q Ψ).carrier) :
    representative p q Ψ (hookClass p q Ψ v) = v.1 :=
  congrArg Subtype.val (inverseHom_apply (hookClass p q Ψ) (hookClass_bijective p q Ψ) v)

/-- A class is determined by its representative. -/
theorem representative_injective : Function.Injective (representative p q Ψ) := fun x y h => by
  obtain ⟨v, rfl⟩ := (hookClass_bijective p q Ψ).2 x
  obtain ⟨w, rfl⟩ := (hookClass_bijective p q Ψ).2 y
  rw [representative_hookClass, representative_hookClass] at h
  rw [Subtype.ext h]

/-- The representatives are the closed vectors of the affine algebra of `𝔭`. -/
theorem range_representative :
    LinearMap.range (representative p q Ψ).toLinearMap = (hookClosed p q Ψ).carrier := by
  ext v
  constructor
  · rintro ⟨x, rfl⟩
    exact (inverseHom (hookClass p q Ψ) (hookClass_bijective p q Ψ) x).2
  · exact fun hv => ⟨hookClass p q Ψ ⟨v, hv⟩, representative_hookClass p q Ψ ⟨v, hv⟩⟩

/-- The representative of the current of `E_ab` is `Ê_ab`. -/
@[simp] theorem representative_reductionCurr (x : I × I) :
    representative p q Ψ (reductionCurr p q Ψ x) = innerCurr p q Ψ x := representative_hookClass p q Ψ _

/-! ### The grading and the parity -/

/-- **The reduction is graded by the conformal weights**, with respect to the currents of `𝔤𝔩(M|L)`. A class has the
weight `w/2` if its representative has this weight. -/
def reductionGraded : Graded (reductionCurrents p q Ψ) :=
  gradedOfInjective (X := innerCurrents p q Ψ) (representative_injective p q Ψ) (representative_reductionCurr p q Ψ)
    (innerGraded p q Ψ) (by rw [range_representative]; exact hookClosed_le_iSup)

/-- **The parity of a vector of the reduction is the parity of its charge**, that is of its eigenvalue for the zero
mode of `∑_{p(a) odd} E_aa`. -/
theorem reduction_charged (x : HookReduction p q Ψ) :
    x ∈ Submodule.span K (chargedSet K (oddCharge (reductionCurrents p q Ψ))) := by
  have h : representative p q Ψ (oddCharge (reductionCurrents p q Ψ)) = oddCharge (innerCurrents p q Ψ) := by
    simp only [oddCharge, map_sum, map_smul]
    exact Finset.sum_congr rfl fun a _ => congrArg _ (representative_reductionCurr p q Ψ (a, a))
  exact charged_of_injective (representative_injective p q Ψ) (h ▸ inner_charged p q Ψ) x

/-! ### The coset as a commutant in the reduction -/

/-- **The commutant of the currents of `𝔤𝔩(M|L)` in the reduction.** -/
def reductionCoset : VertexSubalgebra K (HookReduction p q Ψ) := commutant K (reductionCurrents p q Ψ).par

/-- A class commutes with the currents of `𝔤𝔩(M|L)` if and only if its representative belongs to `hookCoset`. -/
theorem mem_reductionCoset {x : HookReduction p q Ψ} :
    x ∈ (reductionCoset p q Ψ).carrier ↔ representative p q Ψ x ∈ (hookCoset p q Ψ).carrier :=
  (mem_commutant_of_injective (representative_injective p q Ψ) (innerCurr_hasOPE p q Ψ).homog _
    (representative_reductionCurr p q Ψ)).trans
    ⟨fun h => ⟨range_representative p q Ψ ▸ ⟨x, rfl⟩, h⟩, fun h => h.2⟩

/-- The homomorphism that maps a vector `v` of `hookCoset` to its class `[v]` in the reduction. -/
def cosetClass : VertexAlgHom K (hookCoset p q Ψ).carrier (reductionCoset p q Ψ).carrier where
  toLinearMap := LinearMap.codRestrict _ ((hookClass p q Ψ).toLinearMap ∘ₗ Submodule.inclusion inf_le_left) fun v =>
    (mem_reductionCoset p q Ψ).mpr ((representative_hookClass p q Ψ ⟨v.1, v.2.1⟩).symm ▸ v.2)
  map_proj' r v := Subtype.ext ((hookClass p q Ψ).map_proj r ⟨v.1, v.2.1⟩)
  map_vac' := Subtype.ext (hookClass p q Ψ).map_vac
  map_T' v := Subtype.ext ((hookClass p q Ψ).map_T ⟨v.1, v.2.1⟩)
  map_prod' m v w := Subtype.ext ((hookClass p q Ψ).map_prod m ⟨v.1, v.2.1⟩ ⟨w.1, w.2.1⟩)

/-- **The algebra `hookCoset p q Ψ` is the commutant of `𝔤𝔩(M|L)` in the reduction**, for every `Ψ`: the homomorphism
`v ↦ [v]` is an isomorphism. -/
theorem cosetClass_bijective : Function.Bijective (cosetClass p q Ψ) := by
  constructor
  · intro v w h
    have h1 := congrArg Subtype.val ((hookClass_bijective p q Ψ).1 (congrArg Subtype.val h))
    exact Subtype.ext h1
  · intro x
    have h := (mem_reductionCoset p q Ψ).mp x.2
    exact ⟨⟨_, h⟩, Subtype.ext (representative_injective p q Ψ (representative_hookClass p q Ψ ⟨_, h.1⟩))⟩

/-- **The commutant of `𝔤𝔩(M|L)` in the reduction is a vertex algebra**: it is even. -/
instance : VertexAlgebra K (reductionCoset p q Ψ).carrier where
  odd_eq_zero x := Subtype.ext (commutant_even (reduction_charged p q Ψ x.1) x.2)

/-- **The isomorphism of vertex algebras** `v ↦ [v]` from `hookCoset p q Ψ` to the commutant of `𝔤𝔩(M|L)` in the
reduction. -/
def cosetClassEquiv : VertexAlgEquiv K (hookCoset p q Ψ).carrier (reductionCoset p q Ψ).carrier :=
  Cohomology.equivOfBijective (cosetClass p q Ψ) (cosetClass_bijective p q Ψ)

end W1Infinity.BRST.Hook
