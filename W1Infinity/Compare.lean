module

public import W1Infinity.Presentation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Comparison with the parameters `(α, λ)`

The Miura construction gives `W_{1+∞}` over `ℚ[α, λ]`, following §4 of
Gaiotto–Rapčák–Zhou (arXiv:2309.16929). For invertible `ε₁, ε₂` the algebra `W1Inf R ε₁ ε₂ ψ` is isomorphic to it at
`α = ε₃/ε₁` and `λ = -ε₁ε₂ψ`, with `gen s ↦ ε₁^s ε₂⁻¹ U_{s+1}` (`W1Inf.toRational`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.VOA W1Infinity.Fock VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact

/-! ### Base change in the parameters `(α, λ)` -/

section RationalMap

variable {R R' : Type*} [CommRing R] [Algebra ℚ R] [CommRing R'] [Algebra ℚ R'] (f : R →+* R')

theorem map_eval2Param (α l : R) (P : MvPolynomial (Fin 2) ℚ) :
    f (eval2Param α l P) = eval2Param (f α) (f l) P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [eval2Param, MvPolynomial.aeval_C]
    exact map_ratAlgebraMap f c
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp]
    congr 1
    fin_cases i <;> simp [eval2Param]

variable {α l : R} {α' l' : R'}

/-- Base change of `UniversalW1InfAt`. -/
def rationalMap (_hα : f α = α') (_hl : f l = l') :
    UniversalW1InfAt R α l →ₛₗ[f] UniversalW1InfAt R' α' l' where
  toFun x := ⟨x.toFinsupp.mapRange f (map_zero f)⟩
  map_add' x y := UniversalW1InfAt.ext
    (Finsupp.mapRange_add (hf := map_zero f) (map_add f) x.toFinsupp y.toFinsupp)
  map_smul' c x := UniversalW1InfAt.ext (by
    ext m
    change f (c * x.toFinsupp m) = f c * f (x.toFinsupp m)
    exact map_mul _ _ _)

variable (hα : f α = α') (hl : f l = l')

theorem rationalMap_basisVec (m : WMonomial) :
    rationalMap f hα hl (UniversalW1InfAt.basisVec m) = UniversalW1InfAt.basisVec m := by
  apply UniversalW1InfAt.ext
  change (Finsupp.single m 1).mapRange f (map_zero f) = _
  rw [Finsupp.mapRange_single, map_one]; rfl

theorem rationalMap_isVertexHom : IsVertexHom (rationalMap f hα hl) := by
  refine ⟨rationalMap_basisVec f hα hl 0, fun n a b => ?_⟩
  have ha := (UniversalW1InfAt.pbwBasis (R := R) (α := α) (lam := l)).mem_span a
  have hb := (UniversalW1InfAt.pbwBasis (R := R) (α := α) (lam := l)).mem_span b
  induction ha using Submodule.span_induction with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x y _ _ hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | smul c x _ hx =>
    simp only [map_smulₛₗ, LinearMap.smul_apply, hx, RingHom.id_apply]
  | mem x hx =>
    obtain ⟨m₁, rfl⟩ := hx
    induction hb using Submodule.span_induction with
    | zero => simp only [map_zero]
    | add x y _ _ hx hy => simp only [map_add, hx, hy]
    | smul c x _ hx => simp only [map_smulₛₗ, hx, RingHom.id_apply]
    | mem y hy =>
      obtain ⟨m₂, rfl⟩ := hy
      rw [UniversalW1InfAt.pbwBasis_apply, UniversalW1InfAt.pbwBasis_apply, rationalMap_basisVec,
        rationalMap_basisVec, UniversalW1InfAt.prod_eq, UniversalW1InfAt.prod_eq,
        UniversalW1InfAt.prod_basisVec, UniversalW1InfAt.prod_basisVec]
      unfold UniversalW1InfAt.prodOnBasis
      split
      · rw [map_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [map_smulₛₗ, map_eval2Param, rationalMap_basisVec, hα, hl]
      · rw [map_zero]

end RationalMap

namespace W1Inf

variable {R : Type*} [CommRing R] [Algebra ℚ R] (ε₁ ε₂ : Rˣ) (ψ : R)

theorem isUnit_paramHom :
    IsUnit (paramHom (ε₁ : R) ε₂ ψ (Par.e₁ * Par.e₂)) := by
  rw [map_mul, paramHom_e₁, paramHom_e₂]
  exact ε₁.isUnit.mul ε₂.isUnit

/-- The specialization of parameters, extended to the localization at `ε₁ε₂`. -/
def locHom : ParLoc →+* R := IsLocalization.Away.lift (Par.e₁ * Par.e₂) (isUnit_paramHom ε₁ ε₂ ψ)

theorem locHom_algebraMap (x : Par) :
    locHom ε₁ ε₂ ψ (algebraMap Par ParLoc x) = paramHom (ε₁ : R) ε₂ ψ x :=
  IsLocalization.Away.lift_eq _ _ x

theorem locHom_E₁ : Units.map (locHom ε₁ ε₂ ψ).toMonoidHom E₁ = ε₁ := by
  ext
  change locHom ε₁ ε₂ ψ (E₁ : ParLoc) = _
  rw [coe_E₁, locHom_algebraMap, paramHom_e₁]

theorem locHom_E₂ : Units.map (locHom ε₁ ε₂ ψ).toMonoidHom E₂ = ε₂ := by
  ext
  change locHom ε₁ ε₂ ψ (E₂ : ParLoc) = _
  rw [coe_E₂, locHom_algebraMap, paramHom_e₂]

theorem locHom_unit (u : ParLocˣ) :
    locHom ε₁ ε₂ ψ (u : ParLoc) = (Units.map (locHom ε₁ ε₂ ψ).toMonoidHom u : Rˣ) := rfl

theorem locHom_alpha : locHom ε₁ ε₂ ψ (alphaOf E₁ E₂) = alphaOf ε₁ ε₂ := by
  unfold alphaOf
  rw [map_sub, map_neg, map_one, map_mul, locHom_unit, locHom_unit, map_inv, locHom_E₁, locHom_E₂]

theorem locHom_lam : locHom ε₁ ε₂ ψ Λ = lamOf (ε₁ : R) ε₂ ψ := by
  unfold Λ lamOf Ψ
  rw [map_neg, map_mul, map_mul, locHom_unit, locHom_unit, locHom_E₁, locHom_E₂, locHom_algebraMap,
    paramHom_ψ]

theorem locHom_monUnit (m : WMonomial) :
    locHom ε₁ ε₂ ψ (monUnit E₁ E₂ m : ParLoc) = monUnit ε₁ ε₂ m := by
  rw [locHom_unit]
  congr 1
  unfold monUnit genUnit
  rw [map_finsuppProd]
  refine Finsupp.prod_congr fun p _ => ?_
  rw [map_pow, map_mul, map_pow, map_inv, locHom_E₁, locHom_E₂]

/-- The linear isomorphism that rescales the basis. -/
def toRationalLinear :
    W1Inf R ε₁ ε₂ ψ ≃ₗ[R] UniversalW1InfAt R (alphaOf ε₁ ε₂) (lamOf ε₁ ε₂ ψ) :=
  basis.equiv (UniversalW1InfAt.pbwBasis.unitsSMul fun m => monUnit ε₁ ε₂ m) (Equiv.refl _)

theorem toRationalLinear_basis (m : WMonomial) :
    toRationalLinear ε₁ ε₂ ψ (basis m) =
      (monUnit ε₁ ε₂ m : R) • UniversalW1InfAt.basisVec m := by
  unfold toRationalLinear
  rw [Module.Basis.equiv_apply, Module.Basis.unitsSMul_apply]; rfl

theorem toRationalLinear_spec (x : WMonomial →₀ Par) :
    toRationalLinear ε₁ ε₂ ψ (spec (ε₁ : R) ε₂ ψ x) =
      rationalMap (locHom ε₁ ε₂ ψ) (locHom_alpha ε₁ ε₂ ψ) (locHom_lam ε₁ ε₂ ψ) (latticeMap x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add f g hf hg => simp only [map_add, hf, hg]
  | single m c =>
    have h : (Finsupp.single m c : WMonomial →₀ Par) = c • Finsupp.single m 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    have e1 : spec (ε₁ : R) ε₂ ψ (c • Finsupp.single m 1) = paramHom (ε₁ : R) ε₂ ψ c • basis m := by
      rw [map_smulₛₗ, spec_single]
    have e2 : latticeMap (c • Finsupp.single m 1) = algebraMap Par ParLoc c • locBasis m := by
      rw [map_smulₛₗ, latticeMap_single, map_one, one_smul]
    rw [h, e1, e2, map_smul, toRationalLinear_basis, map_smulₛₗ, locHom_algebraMap]
    unfold locBasis
    rw [map_smulₛₗ, rationalMap_basisVec, locHom_monUnit]

theorem toRationalLinear_isVertexHom :
    IsVertexHom (toRationalLinear ε₁ ε₂ ψ :
      W1Inf R ε₁ ε₂ ψ →ₗ[R] UniversalW1InfAt R (alphaOf ε₁ ε₂) (lamOf ε₁ ε₂ ψ)) := by
  let _ := latticeVertexAlgebra
  have h1 := rationalMap_isVertexHom (locHom ε₁ ε₂ ψ) (locHom_alpha ε₁ ε₂ ψ) (locHom_lam ε₁ ε₂ ψ)
  have h2 := latticeMap_isVertexHom
  refine isVertexHom_of_spanning (span_spec (ε₁ := (ε₁ : R)) (ε₂ := ε₂) (ψ := ψ))
    spec_isVertexHom ?_ fun n a b => ?_
  · refine (toRationalLinear_spec ε₁ ε₂ ψ _).trans ?_
    rw [h2.map_vac, h1.map_vac]
  · refine (toRationalLinear_spec ε₁ ε₂ ψ _).trans ?_
    rw [h2.map_prod, h1.map_prod]
    congr 2
    · rw [← toRationalLinear_spec]; rfl
    · rw [← toRationalLinear_spec]; rfl

/-- **Comparison with the `(α, λ)` form.** For units `ε₁, ε₂`, `W1Inf R ε₁ ε₂ ψ` is `W_{1+∞}` with
`α = ε₃/ε₁` and `λ = -ε₁ε₂ψ`. -/
def toRational :
    VertexAlgEquiv R (W1Inf R ε₁ ε₂ ψ) (UniversalW1InfAt R (alphaOf ε₁ ε₂) (lamOf ε₁ ε₂ ψ)) where
  toLinearEquiv := toRationalLinear ε₁ ε₂ ψ
  map_vac' := (toRationalLinear_isVertexHom ε₁ ε₂ ψ).map_vac
  map_prod' := (toRationalLinear_isVertexHom ε₁ ε₂ ψ).map_prod

theorem toRational_basis (m : WMonomial) :
    toRational ε₁ ε₂ ψ (basis m) = (monUnit ε₁ ε₂ m : R) • UniversalW1InfAt.basisVec m :=
  toRationalLinear_basis ε₁ ε₂ ψ m

theorem toRational_gen (s : ℕ) :
    toRational ε₁ ε₂ ψ (gen (ε₁ : R) ε₂ ψ s) =
      (genUnit ε₁ ε₂ s : R) • UniversalW1InfAt.W_gen s := by
  rw [gen_eq_basis, toRational_basis, monUnit_single]; rfl

end W1Inf

end W1Infinity
