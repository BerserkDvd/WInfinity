module

public import W1Infinity.BRST.Cohomology.GlCoefficients
public import W1Infinity.BRST.CosetCohomology
public import W1Infinity.BRST.LineOperators.Spaces.DualFamilies
public import W1Infinity.BRST.Weyl.WeylModules

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.Ring

/-!
# The BRST reduction by `𝔤𝔩(M|L)` with coefficients in a matter module and a Weyl module

Let `A` be a vertex superalgebra with currents `X` of `𝔤 = 𝔤𝔩(M|L)` of the level `Ψ - 1`, and let `NA ⊆ A` be a subspace
that is stable under the modes of the currents and contains the even and the odd parts of its elements, a matter module.
Let `μ` be a representation of `𝔤` with a weight basis, and let `V^{1-Ψ}_μ` be the Weyl module of `V^{1-Ψ}(𝔤)` that is
induced from `μ`. This file defines the BRST cohomology of

    NA ⊗ V^{1-Ψ}_μ ⊗ ghosts,

relative to `𝔤`, and calculates it for irrational `Ψ`. In the application `NA` is the matter module with a label `λ`,
and the result is the module of the line operators with the labels `λ` and `μ`.

*Definitions, for every `Ψ`.*

* `AuxExt Ψ μ`, `auxExtCurrents Ψ μ`: the affine algebra `V^{1-Ψ}(𝔤)` with the basis vectors of `μ` as additional
  letters, and its currents. It contains the Weyl module `μ.weylModule (1 - Ψ)`.
* `gaugeCoeffH X NA μ i`: **the BRST cohomology with coefficients** in the ghost number `i ∈ ℤ`. The complex is the
  subspace `gaugeCoeffSpace Ψ NA μ` of the BRST complex `gaugeCoeffData X μ`. As in `gaugeCohomology` the vectors are
  annihilated by the zero modes of all ghosts `b_ij` and of all total currents.
* `gaugeCoeffHomAct`: let `F : C → A` be a homomorphism from an even vertex algebra such that the vectors `F(c)` commute
  with the currents and their modes preserve `NA`. Then the cohomology is a module over `C` in every ghost number, with
  `c₍ₙ₎[x] = [(F(c) ⊗ 1 ⊗ 1)₍ₙ₎x]`. The assumptions on `F` are those of `homModule`.
* `gaugeCoeffModule`, `gaugeCoeffAct`: let `NA` be a module over a matter algebra `A₀` with currents `X₀`. Then the
  cohomology with coefficients is a module over the cohomology algebra `gaugeCohomology X₀ 0`, the BRST reduction of
  `A₀`. For the elements `[a ⊗ 1 ⊗ 1]`, where `a` belongs to the commutant of the currents in `A₀`, this is the action
  of the preceding point (`gaugeCoeffAct_gaugeHom`). If `Ψ` is irrational and the action of the currents on `A₀` is
  graded (`Graded X₀`), then these are all elements of the cohomology algebra (`gaugeHom_bijective`).

*Theorem.* Let `Ψ` be irrational, let the action of the currents on `A` be graded (`Graded X`), and let the
Casimir operator of `μ` be an integer. If the basis of `μ` is finite, then it is enough that the Casimir
operator is a number (`GlRep.exists_casimir_of_scalar`), for example because `μ` is irreducible
(`IsIrreducible.exists_casimir`). Then:

* `subsingleton_gaugeCoeffH`: **the cohomology vanishes in all ghost numbers except zero.**
* `gaugeCoeffEquiv`: **the cohomology in the ghost number zero is `Hom_{𝔤[t]}(μ*, NA)`**, if the basis of `μ` is
  finite. This is `homSpace X NA μ.dual` for the dual representation `μ.dual`. The isomorphism maps `Φ` to the class of
  `lineVec Ψ μ Φ = ∑_j (-1)^{|j||Φ_j|} Φ_j ⊗ m_j ⊗ 1` (`gaugeCoeffEquiv_apply`), where `m_j` are the letters of `μ`.
* `isHom_gaugeCoeffEquiv`, `isHom_gaugeCoeffEquiv_gaugeHom`: this is an isomorphism of modules, for the two descriptions
  of the action.

*Proof.* The Weyl module is generated from `μ` by the creation modes of the currents, the positive modes annihilate `μ`,
and the Sugawara operator is a number on `μ` (`auxTop`). So `Cohomology.GlSuper.brst_coefficients` applies, and the
cohomology is the space of the invariants of `𝔤[t]` in `NA ⊗ μ`. These are the homomorphisms from the dual
representation by `dualFamiliesEquiv`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA VertexSuperAlgebra LinearOPE
open W1Infinity.Algebra hiding invFact
open Cohomology (BRSTData Coefficients Currents IsGradedSubspace MatterCurrents TopSpace VertexSuperModule complexMap
  complexMap_isComplexHom complexMap_mem_stab inl_mem_stab invFamilies invFamiliesEquiv signTwist signTwist_prod stab
  tensorCoefficients tmulSpan tmul_vac_mem_cocycles)
open Cohomology.GlSuper (Graded brst_coefficients gl glData glForm level subInverse)
open scoped TensorProduct

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {p : I → Parity}

/-! ### The Weyl module of the auxiliary affine algebra -/

section Auxiliary

variable (Ψ : K) {J : Type*} (μ : GlRep K p J)

/-- **The auxiliary affine algebra `V^{1-Ψ}(𝔤𝔩(M|L))` with the letters of `μ`.** -/
abbrev AuxExt : Type _ := μ.Ext (1 - Ψ - sdim K p) 1

/-- The homomorphism from the auxiliary affine algebra to the algebra with letters. -/
abbrev auxIncl : VertexAlgHom K (VGl p (1 - Ψ)) (AuxExt Ψ μ) := extendHom (μ.letters (1 - Ψ - sdim K p) 1)

/-- The currents of the auxiliary affine algebra with letters, for the BRST complex. Their level is `-(Ψ - 1)`. -/
def auxExtCurrents : Currents (glForm K p (-(Ψ - 1) - sdim K p) 1) (AuxExt Ψ μ) :=
  (auxCurrents p Ψ).map (auxIncl Ψ μ)

/-- The auxiliary currents are generators of the algebra with letters. -/
theorem auxExtCurrents_X (a : I × I) : (auxExtCurrents Ψ μ).X a =
    Voa.gen ((glOPE p (1 - Ψ - sdim K p) 1).extend (μ.letters (1 - Ψ - sdim K p) 1)) (.inl a) :=
  extendHom_gen (μ.letters (1 - Ψ - sdim K p) 1) a

/-- The modes of the auxiliary currents are the operators of the corresponding generators. -/
theorem auxExtCurrents_prod (a : I × I) (n : ℤ) (v : AuxExt Ψ μ) : prod (𝕜 := K) n ((auxExtCurrents Ψ μ).X a) v =
    Voa.op ((glOPE p (1 - Ψ - sdim K p) 1).extend (μ.letters (1 - Ψ - sdim K p) 1)) (.inl a) n v := by
  rw [auxExtCurrents_X, Voa.prod_gen]

/-- The Weyl module contains the even and the odd parts of its elements. -/
theorem isGradedSubspace_weylModule : IsGradedSubspace (μ.weylModule Ψ) := fun q _ hv => μ.proj_mem_weylModule Ψ q hv

/-- The modes of the elements of the auxiliary affine algebra preserve the Weyl module. -/
theorem auxIncl_mem_stab (u : VGl p (1 - Ψ)) : auxIncl Ψ μ u ∈ stab (μ.weylModule (1 - Ψ)) :=
  fun n _ hv => prod_mem_weyl _ u n hv

variable {Ψ μ} (hΨ : ∀ q : ℚ, algebraMap ℚ K q ≠ Ψ) {c : K} (hc : ∀ v, μ.casimir v = c • v)

/-- **The Weyl module `V^{1-Ψ}_μ` as second factor of the coefficients.** It is generated by the creation modes of the
currents from the space of the letters. The positive modes annihilate the letters, and the Sugawara operator is a number
on them, if the Casimir operator of `μ` is a number. -/
def auxTop : TopSpace (auxExtCurrents Ψ μ) (subInverse (p := p) (sub_one_irrational hΨ)).neg where
  NU := μ.weylModule (1 - Ψ)
  MU := LinearMap.range (μ.top (1 - Ψ))
  h := -((2 * (Ψ - 1))⁻¹ * c)
  le := by rintro _ ⟨v, rfl⟩; exact μ.top_mem_weylModule _ v
  gradedN := isGradedSubspace_weylModule _ μ
  gradedM q v hv := μ.proj_mem_range_top _ q hv
  mem a := auxIncl_mem_stab Ψ μ _
  pos a n hn := by
    rintro _ ⟨v, rfl⟩
    rw [auxExtCurrents_prod]
    exact op_letterMap_pos _ a (by omega) v
  L_eq := by
    rintro _ ⟨v, rfl⟩
    have h := μ.sugawara_top (1 - Ψ) (subInverse (p := p) (sub_one_irrational hΨ)).neg
      (c' := -(2 * (Ψ - 1))⁻¹) (fun a b => (neg_mul _ _).symm) hc v
    rw [neg_mul] at h
    refine Eq.trans ?_ h
    simp only [Currents.L, Currents.Ω, auxExtCurrents_X, GlRep.currents_X]
  gen S hS hX := weyl_le _ (fun j => hS ⟨Finsupp.single j 1, letterMap_single _ j⟩) fun a m v hm hv => by
    have h := hX a (-m - 1).toNat v hv
    rwa [auxExtCurrents_prod, show -(((-m - 1).toNat : ℕ) : ℤ) - 1 = m by omega] at h

end Auxiliary

variable {Ψ : K} {A : Type*} [AddCommGroup A] [Module K A] [VertexSuperAlgebra K A]
  (X : Currents (glForm K p (Ψ - 1 - sdim K p) 1) A) (NA : Submodule K A) {J : Type*} (μ : GlRep K p J)

/-! ### The cohomology with coefficients -/

/-- The ghosts and the currents in the BRST complex `A ⊗ V^{1-Ψ}(𝔤𝔩(M|L)) ⊗ ghosts` with the letters of `μ`. -/
abbrev gaugeCoeffData : BRSTData (glForm K p (Ψ - 1 - sdim K p) 1) (glForm K p (-(Ψ - 1) - sdim K p) 1)
    (A ⊗[K] (AuxExt Ψ μ ⊗[K] Ghosts K p)) := glData X (auxExtCurrents Ψ μ)

variable (Ψ) in
/-- The complex with coefficients `NA ⊗ V^{1-Ψ}_μ ⊗ ghosts`, as a subspace of the BRST complex with letters. -/
abbrev gaugeCoeffSpace : Submodule K (A ⊗[K] (AuxExt Ψ μ ⊗[K] Ghosts K p)) :=
  tmulSpan NA (tmulSpan (μ.weylModule (1 - Ψ)) ⊤)

/-- **The BRST cohomology of `NA ⊗ V^{1-Ψ}_μ ⊗ ghosts`** in the ghost number `i`, relative to `𝔤𝔩(M|L)`. Here `NA` is a
subspace of a vertex superalgebra `A` with currents `X` of `𝔤𝔩(M|L)` of the level `Ψ - 1`, and `V^{1-Ψ}_μ` is the Weyl
module that is induced from the representation `μ`. -/
abbrev gaugeCoeffH (i : ℤ) : Type _ :=
  (gaugeCoeffData X μ).matter.coeffH (gaugeCoeffSpace Ψ NA μ) Set.univ i

variable {X NA} {C : Type*} [AddCommGroup C] [Module K C] [VertexAlgebra K C]

/-! ### The action of the commutant of the currents -/

section HomAction

variable (F : VertexAlgHom K C A) (hF : ∀ (c : C) (x : I × I) (n : ℕ), prod (𝕜 := K) (n : ℤ) (X.X x) (F c) = 0)
  (hs : ∀ c, F c ∈ stab NA)

/-- **The cohomology with coefficients is a module over every even vertex algebra `C` that acts on `NA`** and commutes
with the currents. More precisely, let `F : C → A` be a homomorphism such that the vectors `F(c)` commute with the
currents and their modes preserve `NA`. Then `c₍ₙ₎[x] = [(F(c) ⊗ 1 ⊗ 1)₍ₙ₎x]`. The module structure is a definition and
not an instance. -/
@[reducible] def gaugeCoeffHomAct (i : ℤ) : VertexModule K C (gaugeCoeffH X NA μ i) :=
  ((gaugeCoeffData X μ).matter.coeffModuleOfHom Set.univ i (N := gaugeCoeffSpace Ψ NA μ)
    ((CosetInvariants.tensorInlHom (𝕜 := K) (W := AuxExt Ψ μ ⊗[K] Ghosts K p)).comp F)
    (fun c => tmul_vac_mem_cocycles X (auxExtCurrents Ψ μ) (level K p (Ψ - 1)) Set.univ (mem_commutant.mpr (hF c)))
    fun c => inl_mem_stab (hs c)).toVertexModule

/-- The formula `c₍ₙ₎[x] = [(F(c) ⊗ 1 ⊗ 1)₍ₙ₎x]`. -/
theorem gaugeCoeffHomAct_act (i n : ℤ) (c : C)
    (x : (gaugeCoeffData X μ).matter.coeffCocycles (gaugeCoeffSpace Ψ NA μ) Set.univ i) :
    ∃ h, (gaugeCoeffHomAct μ F hF hs i).act n c ((gaugeCoeffData X μ).matter.coeffClass _ Set.univ i x) =
      (gaugeCoeffData X μ).matter.coeffClass _ Set.univ i
        ⟨prod (𝕜 := K) n (F c ⊗ₜ[K] (vac (𝕜 := K) ⊗ₜ[K] vac (𝕜 := K))) x.1, h⟩ := ⟨_, rfl⟩

end HomAction

/-! ### The action of the cohomology algebra -/

section Action

variable {A₀ : Type*} [AddCommGroup A₀] [Module K A₀] [VertexSuperAlgebra K A₀]
  (X₀ : Currents (glForm K p (Ψ - 1 - sdim K p) 1) A₀) {f₁ : VertexAlgHom K A₀ A}
  (h₁ : ∀ x, f₁ (X₀.X x) = X.X x) (hNA : IsGradedSubspace NA) (hf₁ : ∀ a, f₁ a ∈ stab NA)

include hNA hf₁ in
/-- The modes of the image of the BRST complex of `A₀` preserve the complex with coefficients. -/
theorem complexMap_mem_stab_gauge (z : A₀ ⊗[K] (VGl p (1 - Ψ) ⊗[K] Ghosts K p)) :
    complexMap (gl K p) f₁ (auxIncl Ψ μ) z ∈ stab (gaugeCoeffSpace Ψ NA μ) :=
  complexMap_mem_stab (g := gl K p) (f₁ := f₁) (f₂ := auxIncl Ψ μ) (NA := NA) (NU := μ.weylModule (1 - Ψ)) hNA
    (isGradedSubspace_weylModule _ μ) hf₁ (auxIncl_mem_stab Ψ μ) z

variable {X₀} in
include h₁ in
/-- The homomorphism from the BRST complex of `A₀` to the BRST complex of `A` with letters is a homomorphism of BRST
complexes. -/
theorem complexMap_isComplexHom_gauge : MatterCurrents.IsComplexHom (complexMap (gl K p) f₁ (auxIncl Ψ μ))
    (gaugeData X₀).matter (gaugeCoeffData X μ).matter :=
  complexMap_isComplexHom (X₀ := X₀) (X := X) (X₀' := auxCurrents p Ψ) (X' := auxExtCurrents Ψ μ)
    (level K p (Ψ - 1)) h₁ fun _ => rfl

/-- **The cohomology with coefficients is a module over the cohomology algebra.** Let `A₀` be a vertex superalgebra with
currents `X₀`, and let `f₁ : A₀ → A` be a homomorphism that maps the currents to the currents, such that the modes of
the vectors `f₁(a)` preserve `NA`. Let `NA` contain the even and the odd parts of its elements. Then the cohomology
algebra `gaugeCohomology X₀ 0` of `A₀` acts on the cohomology with coefficients in every ghost number `i`. -/
def gaugeCoeffModule (i : ℤ) : VertexSuperModule K (gaugeCohomology X₀ 0) (gaugeCoeffH X NA μ i) :=
  (gaugeCoeffData X μ).matter.coeffModule Set.univ i (complexMap_isComplexHom_gauge μ h₁)
    (complexMap_mem_stab_gauge μ hNA hf₁)

/-- The cohomology with coefficients as a module over an even vertex algebra `C` with a homomorphism to the cohomology
algebra `gaugeCohomology X₀ 0`. If the cohomology algebra is even, then one can take the identity. This is a definition
and not an instance. -/
@[reducible] def gaugeCoeffAct (f : VertexAlgHom K C (gaugeCohomology X₀ 0)) (i : ℤ) :
    VertexModule K C (gaugeCoeffH X NA μ i) := ((gaugeCoeffModule μ X₀ h₁ hNA hf₁ i).comap f).toVertexModule

variable {X₀} (f : VertexAlgHom K C (commutant K X₀.par).carrier)

include h₁ in
/-- The image in `A` of the commutant of the currents of `A₀` commutes with the currents. -/
theorem commute_of_commutant (c : C) (x : I × I) (n : ℕ) :
    prod (𝕜 := K) (n : ℤ) (X.X x) (f₁.comp ((commutant K X₀.par).valHom.comp f) c) = 0 := by
  change prod (𝕜 := K) (n : ℤ) (X.X x) (f₁ (f c).1) = 0
  rw [← h₁, ← f₁.map_prod, mem_commutant.mp (f c).2 x n, map_zero]

/-- **The two descriptions of the action agree**: let `f` be a homomorphism from an even vertex algebra `C` to the
commutant of the currents in `A₀`. The class `[f(c) ⊗ 1 ⊗ 1]` in the cohomology algebra acts on the cohomology with
coefficients by the modes of `f₁(f(c)) ⊗ 1 ⊗ 1`. -/
theorem gaugeCoeffAct_gaugeHom (i n : ℤ) (c : C) :
    (gaugeCoeffAct μ X₀ h₁ hNA hf₁ ((gaugeHom X₀ Set.univ).comp f) i).act n c =
      (gaugeCoeffHomAct μ (f₁.comp ((commutant K X₀.par).valHom.comp f)) (commute_of_commutant h₁ f)
        (fun c => hf₁ (f c).1) i).act n c := by
  refine LinearMap.ext fun y => ?_
  obtain ⟨x, rfl⟩ := (gaugeCoeffData X μ).matter.coeffClass_surjective (gaugeCoeffSpace Ψ NA μ) Set.univ i y
  refine congrArg ((gaugeCoeffData X μ).matter.coeffClass (gaugeCoeffSpace Ψ NA μ) Set.univ i) (Subtype.ext ?_)
  change prod (𝕜 := K) n (f₁ (f c).1 ⊗ₜ[K] (auxIncl Ψ μ (vac (𝕜 := K)) ⊗ₜ[K] vac (𝕜 := K))) x.1 =
    prod (𝕜 := K) n (f₁ (f c).1 ⊗ₜ[K] (vac (𝕜 := K) ⊗ₜ[K] vac (𝕜 := K))) x.1
  rw [VertexAlgHom.map_vac]

end Action

/-! ### The theorem -/

section Main

variable (hΨ : ∀ q : ℚ, algebraMap ℚ K q ≠ Ψ) (G : Graded X) (hNA : IsGradedSubspace NA)
  (hX : ∀ x, X.X x ∈ stab NA) {μ} {c : ℤ} (hc : ∀ v, μ.casimir v = (c : K) • v)

variable (X NA μ) in
/-- The subspace `NA ⊗ V^{1-Ψ}_μ ⊗ ghosts` as coefficients in the sense of `Cohomology.Coefficients`. -/
def gaugeCoefficients : Coefficients (gaugeCoeffData X μ) (subInverse (p := p) (sub_one_irrational hΨ)) :=
  tensorCoefficients (level K p (Ψ - 1)) (subInverse (sub_one_irrational hΨ)) hNA hX (auxTop hΨ hc)

include G in
/-- The theorem on BRST reduction with coefficients for this case: in the ghost number zero the cohomology is the space
of the invariants, and in all other ghost numbers it vanishes. -/
theorem gauge_brst_coefficients : Function.Bijective ((gaugeCoefficients X NA μ hΨ hNA hX hc).toH Set.univ) ∧
    ∀ i : ℤ, i ≠ 0 → Subsingleton (gaugeCoeffH X NA μ i) := by
  have h := brst_coefficients (sub_one_irrational hΨ) G hNA hX (auxTop hΨ hc) (c₀ := -c) (by
    have : CharZero K := algebraRat.charZero K
    change 2 * -((2 * (Ψ - 1))⁻¹ * (c : K)) = _
    rw [mul_inv]; push_cast; ring)
  exact ⟨h.1 Set.univ, h.2.2⟩

include hΨ G hNA hX hc in
/-- **For irrational `Ψ` the BRST cohomology with coefficients vanishes in all ghost numbers except zero.** The action
of the currents on the matter algebra is graded, and the Casimir operator of `μ` is an integer. -/
theorem subsingleton_gaugeCoeffH {i : ℤ} (hi : i ≠ 0) : Subsingleton (gaugeCoeffH X NA μ i) :=
  (gauge_brst_coefficients hΨ G hNA hX hc).2 i hi

variable [Fintype J]

/-- The isomorphism from the invariant families to the invariants in `NA ⊗ μ ⊗ 1`. -/
def gaugeInvEquiv : invFamilies X NA μ.act ≃ₗ[K] (gaugeCoefficients X NA μ hΨ hNA hX hc).inv :=
  invFamiliesEquiv (m := letterVec (μ.letters (1 - Ψ - sdim K p) 1)) (ρ := μ.act) (level K p (Ψ - 1))
    (subInverse (sub_one_irrational hΨ)) hNA hX (auxTop hΨ hc) (linearIndependent_letterVec _ (glOPE_isLie p _ _))
    (range_letterMap _) fun a j => by rw [auxExtCurrents_prod, op_letterVec_zero]; rfl

/-- **The BRST cohomology with coefficients in the ghost number zero** is the space `Hom_{𝔤[t]}(μ*, NA)` of the
homomorphisms from the dual representation of `μ` to the matter module `NA`, for irrational `Ψ`. The action of the
currents on the matter algebra is graded, the basis of `μ` is finite, and the Casimir operator of `μ` is an integer. -/
def gaugeCoeffEquiv : homSpace X NA μ.dual ≃ₗ[K] gaugeCoeffH X NA μ 0 :=
  ((dualFamiliesEquiv X hNA μ).trans (gaugeInvEquiv hΨ hNA hX hc)).trans
    (LinearEquiv.ofBijective _ (gauge_brst_coefficients hΨ G hNA hX hc).1)

variable (Ψ μ) in
/-- **The vector `∑_j (-1)^{|j||Φ_j|} Φ_j ⊗ m_j ⊗ 1`** of the BRST complex that belongs to a family `Φ` of vectors of
the matter algebra. Here `m_j` are the letters of `μ`. -/
def lineVec (Φ : J → A) : A ⊗[K] (AuxExt Ψ μ ⊗[K] Ghosts K p) :=
  ∑ j, signTwist (𝕜 := K) (μ.par j) (Φ j) ⊗ₜ[K] (letterVec (μ.letters (1 - Ψ - sdim K p) 1) j ⊗ₜ[K] vac (𝕜 := K))

/-- The invariant that belongs to a homomorphism from the dual representation. -/
theorem coe_gaugeInvEquiv (Φ : homSpace X NA μ.dual) :
    (gaugeInvEquiv hΨ hNA hX hc (dualFamiliesEquiv X hNA μ Φ)).1 = lineVec Ψ μ Φ.1 :=
  Cohomology.familyVec_apply _ _

include hΨ hNA hX hc in
/-- The vector of a homomorphism from the dual representation is a cocycle. -/
theorem lineVec_mem_cocycles (Φ : homSpace X NA μ.dual) :
    lineVec Ψ μ Φ.1 ∈ (gaugeCoeffData X μ).matter.coeffCocycles (gaugeCoeffSpace Ψ NA μ) Set.univ 0 :=
  coe_gaugeInvEquiv hΨ hNA hX hc Φ ▸ (gaugeCoefficients X NA μ hΨ hNA hX hc).inv_le_cocycles Set.univ
    (gaugeInvEquiv hΨ hNA hX hc (dualFamiliesEquiv X hNA μ Φ)).2

/-- **The formula for the isomorphism**: a homomorphism `Φ` from the dual representation is mapped to the class of the
vector `∑_j (-1)^{|j||Φ_j|} Φ_j ⊗ m_j ⊗ 1`. -/
theorem gaugeCoeffEquiv_apply (Φ : homSpace X NA μ.dual) : gaugeCoeffEquiv hΨ G hNA hX hc Φ =
    (gaugeCoeffData X μ).matter.coeffClass (gaugeCoeffSpace Ψ NA μ) Set.univ 0
      ⟨lineVec Ψ μ Φ.1, lineVec_mem_cocycles hΨ hNA hX hc Φ⟩ :=
  congrArg ((gaugeCoeffData X μ).matter.coeffClass (gaugeCoeffSpace Ψ NA μ) Set.univ 0)
    (Subtype.ext (coe_gaugeInvEquiv hΨ hNA hX hc Φ))

/-- **The isomorphism is an isomorphism of modules** over every even vertex algebra `C` with a homomorphism `F : C → A`
such that the vectors `F(c)` commute with the currents and their modes preserve `NA`. On the homomorphisms from the dual
representation `C` acts by the modes of `F(c)` on every vector `Φ_j`, see `homModule`. -/
theorem isHom_gaugeCoeffEquiv (F : VertexAlgHom K C A)
    (hF : ∀ (c : C) (x : I × I) (n : ℕ), prod (𝕜 := K) (n : ℤ) (X.X x) (F c) = 0) (hs : ∀ c, F c ∈ stab NA) :
    letI := homModule μ.dual F hF hs
    letI := gaugeCoeffHomAct μ F hF hs 0
    VertexModule.IsHom K C (gaugeCoeffEquiv hΨ G hNA hX hc).toLinearMap := by
  intro n a Φ
  refine congrArg ((gaugeCoeffData X μ).matter.coeffClass (gaugeCoeffSpace Ψ NA μ) Set.univ 0) (Subtype.ext ?_)
  refine (coe_gaugeInvEquiv hΨ hNA hX hc _).trans (Eq.trans ?_ (congrArg
    (prod (𝕜 := K) n (F a ⊗ₜ[K] vac (𝕜 := K) (V := AuxExt Ψ μ ⊗[K] Ghosts K p)))
    (coe_gaugeInvEquiv hΨ hNA hX hc Φ)).symm)
  rw [lineVec, lineVec, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  -- the vectors `F(a)` are even, so their modes commute with the signs
  have h3 := signTwist_prod (𝕜 := K) (μ.par j) (proj_even_hom F a) n (Φ.1 j)
  rw [Parity.koszulSign_even_right, one_smul] at h3
  exact (congrArg (· ⊗ₜ[K] _) h3).trans (CosetInvariants.tensor_prod_vac_right_tmul n (F a) _ _).symm

/-- **The isomorphism is linear over the BRST reduction of the matter algebra.** Let `f₁ : A₀ → A` be a homomorphism
that maps the currents `X₀` to the currents `X`, such that the modes of the vectors `f₁(a)` preserve `NA`. Let `C` be an
even vertex algebra with a homomorphism `f` to the commutant of the currents in `A₀`. Then `C` acts on the homomorphisms
from the dual representation by the modes of the vectors `f₁(f(c))`, and on the cohomology with coefficients by the
classes `[f(c) ⊗ 1 ⊗ 1]` in the BRST cohomology of `A₀`. The isomorphism commutes with these actions. -/
theorem isHom_gaugeCoeffEquiv_gaugeHom {A₀ : Type*} [AddCommGroup A₀] [Module K A₀] [VertexSuperAlgebra K A₀]
    {X₀ : Currents (glForm K p (Ψ - 1 - sdim K p) 1) A₀} {f₁ : VertexAlgHom K A₀ A}
    (h₁ : ∀ x, f₁ (X₀.X x) = X.X x) (hf₁ : ∀ a, f₁ a ∈ stab NA)
    (f : VertexAlgHom K C (commutant K X₀.par).carrier) :
    letI := homModule μ.dual (f₁.comp ((commutant K X₀.par).valHom.comp f)) (commute_of_commutant h₁ f)
      fun c => hf₁ (f c).1
    letI := gaugeCoeffAct μ X₀ h₁ hNA hf₁ ((gaugeHom X₀ Set.univ).comp f) 0
    VertexModule.IsHom K C (gaugeCoeffEquiv hΨ G hNA hX hc).toLinearMap := fun n a Φ =>
  (isHom_gaugeCoeffEquiv hΨ G hNA hX hc _ (commute_of_commutant h₁ f) (fun c => hf₁ (f c).1) n a Φ).trans
    (LinearMap.congr_fun (gaugeCoeffAct_gaugeHom μ h₁ hNA hf₁ f 0 n a) _).symm

end Main

end W1Infinity.BRST
