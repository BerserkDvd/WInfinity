module

public import W1Infinity.Coproduct
public import W1Infinity.Spin3
public import Mathlib.RingTheory.Localization.FractionRing

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rescaling the parameters

For a unit `t` of the base ring there is an isomorphism (`W1Inf.scaling`)

`W(t ε₁, t ε₂; ψ) ≅ W(ε₁, ε₂; t² ψ)`, `u_s ↦ t^(s-2) u_s`.

So the isomorphism class depends on `(ε₁ : ε₂ : ε₃)` and the products `εᵢεⱼψ` only: up to rescaling
`W_{1+∞}` is a two-parameter family. The parameters `λᵢ = -ψσ₃/εᵢ` are invariant.

The isomorphism maps the fields `J`, `T`, `V` of the spins one, two and three to `t⁻¹J`, `T`, `tV` (`W1Inf.scaling_J`,
`W1Inf.scaling_stress`, `W1Inf.scaling_spin3`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.VOA W1Infinity.Fock VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact

section CastRational

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Transport along equalities of `α` and `λ`. -/
def castRational {α α' l l' : R} (hα : α = α') (hl : l = l') :
    VertexAlgHom R (UniversalW1InfAt R α l) (UniversalW1InfAt R α' l') := by
  subst hα; subst hl; exact VertexAlgHom.id (𝕜 := R) _

theorem castRational_W_gen {α α' l l' : R} (hα : α = α') (hl : l = l') (s : ℕ) :
    castRational hα hl (UniversalW1InfAt.W_gen s) = UniversalW1InfAt.W_gen s := by
  subst hα; subst hl; rfl

end CastRational

namespace W1Inf

section Units

variable {R : Type*} [CommRing R] [Algebra ℚ R] (ε₁ ε₂ t : Rˣ) (ψ : R)

omit [Algebra ℚ R] in
theorem alphaOf_scale : alphaOf (t * ε₁) (t * ε₂) = alphaOf ε₁ ε₂ := by
  unfold alphaOf
  rw [← Units.val_mul, ← Units.val_mul]
  congr 2
  rw [mul_inv, mul_mul_mul_comm, mul_inv_cancel, one_mul]

omit [Algebra ℚ R] in
theorem lamOf_scale : lamOf ((t * ε₁ : Rˣ) : R) ((t * ε₂ : Rˣ) : R) ψ =
    lamOf (ε₁ : R) ε₂ (t ^ 2 * ψ) := by
  unfold lamOf
  rw [Units.val_mul, Units.val_mul]
  ring

/-- The rescaling for invertible `ε₁`, `ε₂`. -/
def scaleUnits : VertexAlgHom R (W1Inf R ((t * ε₁ : Rˣ) : R) ((t * ε₂ : Rˣ) : R) ψ)
    (W1Inf R ε₁ ε₂ (t ^ 2 * ψ)) :=
  (toRational ε₁ ε₂ ((t : R) ^ 2 * ψ)).symm.hom.comp
    ((castRational (alphaOf_scale ε₁ ε₂ t) (lamOf_scale ε₁ ε₂ t ψ)).comp
      (toRational (t * ε₁) (t * ε₂) ψ).hom)

theorem scaleUnits_gen (s : ℕ) :
    scaleUnits ε₁ ε₂ t ψ (gen ((t * ε₁ : Rˣ) : R) ((t * ε₂ : Rˣ) : R) ψ s) =
      ((t ^ s * t⁻¹ : Rˣ) : R) • gen (ε₁ : R) ε₂ ((t : R) ^ 2 * ψ) s := by
  have h1 : castRational (alphaOf_scale ε₁ ε₂ t) (lamOf_scale ε₁ ε₂ t ψ)
      (toRational (t * ε₁) (t * ε₂) ψ (gen ((t * ε₁ : Rˣ) : R) ((t * ε₂ : Rˣ) : R) ψ s)) =
      toRational ε₁ ε₂ ((t : R) ^ 2 * ψ)
        (((t ^ s * t⁻¹ : Rˣ) : R) • gen (ε₁ : R) ε₂ ((t : R) ^ 2 * ψ) s) := by
    have h2 : toRational ε₁ ε₂ ((t : R) ^ 2 * ψ)
        (((t ^ s * t⁻¹ : Rˣ) : R) • gen (ε₁ : R) ε₂ ((t : R) ^ 2 * ψ) s) =
        ((t ^ s * t⁻¹ : Rˣ) : R) • toRational ε₁ ε₂ ((t : R) ^ 2 * ψ)
          (gen (ε₁ : R) ε₂ ((t : R) ^ 2 * ψ) s) := map_smul (toRational ε₁ ε₂ _).toLinearEquiv _ _
    rw [h2, toRational_gen, toRational_gen, map_smul, castRational_W_gen, smul_smul, ← Units.val_mul]
    congr 2
    unfold genUnit
    rw [mul_pow, mul_inv]
    exact mul_mul_mul_comm _ _ _ _
  change (toRational ε₁ ε₂ ((t : R) ^ 2 * ψ)).symm (castRational _ _ (toRational _ _ _ _)) = _
  rw [h1, VertexAlgEquiv.symm_apply_apply]

end Units

/-! ### The universal case -/

section Universal

/-- `ℚ[ε₁, ε₂, ψ, t, t⁻¹]`. The fourth variable is `t`. -/
abbrev ScalePar : Type := Localization.Away Par4.χ

theorem scalePar_le : Submonoid.powers Par4.χ ≤ nonZeroDivisors Par4 :=
  powers_le_nonZeroDivisors_of_noZeroDivisors (MvPolynomial.X_ne_zero 3)

instance : IsDomain ScalePar := IsLocalization.isDomain_localization scalePar_le

theorem scalePar_injective : Function.Injective (algebraMap Par4 ScalePar) :=
  IsLocalization.injective _ scalePar_le

/-- The invertible element `t`. -/
def scaleT : ScaleParˣ := (IsLocalization.Away.algebraMap_isUnit (S := ScalePar) Par4.χ).unit

theorem coe_scaleT : (scaleT : ScalePar) = algebraMap Par4 ScalePar Par4.χ := rfl

theorem map_injective_of_injective {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S]
    [Algebra ℚ S] {ε₁ ε₂ ψ : R} {ε₁' ε₂' ψ' : S} (f : R →+* S) (h₁ : f ε₁ = ε₁') (h₂ : f ε₂ = ε₂')
    (h₃ : f ψ = ψ') (hf : Function.Injective f) : Function.Injective (map f h₁ h₂ h₃) := by
  intro x y h
  apply W1Inf.ext
  refine Finsupp.ext fun m => hf ?_
  exact congrArg (fun z => z.coeff m) h

/-- The rescaled generators have the right operator products if this holds after an injective change
of rings that makes `ε₁` and `ε₂` invertible. -/
theorem scale_satisfiesOPE_of_injective {S L : Type*} [CommRing S] [Algebra ℚ S] [CommRing L]
    [Algebra ℚ L] (j : S →+* L) (hj : Function.Injective j) {ε₁ ε₂ : S} (ψ : S) {t : Sˣ}
    {a b u : Lˣ} (h₁ : j ε₁ = a) (h₂ : j ε₂ = b) (h₃ : Units.map j.toMonoidHom t = u) :
    SatisfiesOPE ((t : S) * ε₁) ((t : S) * ε₂) ψ
      fun s => ((t ^ s * t⁻¹ : Sˣ) : S) • gen ε₁ ε₂ ((t : S) ^ 2 * ψ) s := by
  intro s r n
  have ht : j (t : S) = u := by rw [← h₃]; rfl
  have e1 : j ((t : S) * ε₁) = ((u * a : Lˣ) : L) := by rw [map_mul, Units.val_mul, ht, h₁]
  have e2 : j ((t : S) * ε₂) = ((u * b : Lˣ) : L) := by rw [map_mul, Units.val_mul, ht, h₂]
  have e3 : j ((t : S) ^ 2 * ψ) = (u : L) ^ 2 * j ψ := by rw [map_mul, map_pow, ht]
  have hφ : IsVertexHom ((scaleUnits a b u (j ψ)).toLinearMap ∘ₛₗ map j e1 e2 rfl) :=
    (isVertexHom_of_hom _).comp (map_isVertexHom _ _ _ _)
  have hgen : ∀ s : ℕ, ((scaleUnits a b u (j ψ)).toLinearMap ∘ₛₗ map j e1 e2 rfl)
      (gen ((t : S) * ε₁) ((t : S) * ε₂) ψ s) = map j h₁ h₂ e3
        (((t ^ s * t⁻¹ : Sˣ) : S) • gen ε₁ ε₂ ((t : S) ^ 2 * ψ) s) := by
    intro s
    change scaleUnits a b u (j ψ) (map j e1 e2 rfl (gen _ _ _ s)) = _
    rw [map_gen, map_smulₛₗ, map_gen, scaleUnits_gen]
    congr 1
    change _ = ((Units.map j.toMonoidHom (t ^ s * t⁻¹) : Lˣ) : L)
    rw [map_mul, map_pow, map_inv, h₃]
  have key := ope_image (v := fun s : ℕ => ((t ^ s * t⁻¹ : Sˣ) : S) •
    gen ε₁ ε₂ ((t : S) ^ 2 * ψ) s) (map_isVertexHom j h₁ h₂ e3) hφ hgen s r (n : ℤ)
  exact map_injective_of_injective j h₁ h₂ e3 hj key

theorem scale_satisfiesOPE_univ :
    SatisfiesOPE ((scaleT : ScalePar) * algebraMap Par4 ScalePar Par4.e₁)
      ((scaleT : ScalePar) * algebraMap Par4 ScalePar Par4.e₂) (algebraMap Par4 ScalePar Par4.ψ)
      fun s => ((scaleT ^ s * scaleT⁻¹ : ScaleParˣ) : ScalePar) •
        gen (algebraMap Par4 ScalePar Par4.e₁) (algebraMap Par4 ScalePar Par4.e₂)
          ((scaleT : ScalePar) ^ 2 * algebraMap Par4 ScalePar Par4.ψ) s := by
  have hj : Function.Injective (algebraMap ScalePar (FractionRing ScalePar)) :=
    IsFractionRing.injective ScalePar (FractionRing ScalePar)
  have h1 : algebraMap ScalePar (FractionRing ScalePar) (algebraMap Par4 ScalePar Par4.e₁) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ hj, map_eq_zero_iff _ scalePar_injective]
    exact MvPolynomial.X_ne_zero 0
  have h2 : algebraMap ScalePar (FractionRing ScalePar) (algebraMap Par4 ScalePar Par4.e₂) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ hj, map_eq_zero_iff _ scalePar_injective]
    exact MvPolynomial.X_ne_zero 1
  exact scale_satisfiesOPE_of_injective (algebraMap ScalePar (FractionRing ScalePar)) hj _
    (a := Units.mk0 _ h1) (b := Units.mk0 _ h2) rfl rfl rfl

end Universal

/-! ### The general case -/

section General

variable {R : Type*} [CommRing R] [Algebra ℚ R] (ε₁ ε₂ ψ : R) (t : Rˣ)

theorem isUnit_scale : IsUnit (par4Hom ε₁ ε₂ ψ (t : R) Par4.χ) := by
  rw [Par4.hom_χ]; exact t.isUnit

/-- Specialization of `ℚ[ε₁, ε₂, ψ, t, t⁻¹]`. -/
def scaleSpec : ScalePar →+* R := IsLocalization.Away.lift Par4.χ (isUnit_scale ε₁ ε₂ ψ t)

theorem scaleSpec_algebraMap (x : Par4) :
    scaleSpec ε₁ ε₂ ψ t (algebraMap Par4 ScalePar x) = par4Hom ε₁ ε₂ ψ (t : R) x :=
  IsLocalization.Away.lift_eq _ _ x

theorem scaleSpec_T : Units.map (scaleSpec ε₁ ε₂ ψ t).toMonoidHom scaleT = t := by
  ext
  change scaleSpec ε₁ ε₂ ψ t (scaleT : ScalePar) = _
  rw [coe_scaleT, scaleSpec_algebraMap, Par4.hom_χ]

theorem scaleSpec_coe_T : scaleSpec ε₁ ε₂ ψ t (scaleT : ScalePar) = t := by
  rw [coe_scaleT, scaleSpec_algebraMap, Par4.hom_χ]

theorem scale_satisfiesOPE : SatisfiesOPE ((t : R) * ε₁) ((t : R) * ε₂) ψ
    fun s => ((t ^ s * t⁻¹ : Rˣ) : R) • gen ε₁ ε₂ ((t : R) ^ 2 * ψ) s := by
  let σ := scaleSpec ε₁ ε₂ ψ t
  have e1 : σ (algebraMap Par4 ScalePar Par4.e₁) = ε₁ := by
    rw [scaleSpec_algebraMap, Par4.hom_e₁]
  have e2 : σ (algebraMap Par4 ScalePar Par4.e₂) = ε₂ := by
    rw [scaleSpec_algebraMap, Par4.hom_e₂]
  have e3 : σ (algebraMap Par4 ScalePar Par4.ψ) = ψ := by
    rw [scaleSpec_algebraMap, Par4.hom_ψ]
  have et : σ (scaleT : ScalePar) = t := scaleSpec_coe_T ε₁ ε₂ ψ t
  have e4 : σ ((scaleT : ScalePar) ^ 2 * algebraMap Par4 ScalePar Par4.ψ) = (t : R) ^ 2 * ψ := by
    rw [map_mul, map_pow, et, e3]
  let E := lift _ scale_satisfiesOPE_univ
  have h := satisfiesOPE_of_semilinear
    (show σ ((scaleT : ScalePar) * algebraMap Par4 ScalePar Par4.e₁) = (t : R) * ε₁ by
      rw [map_mul, et, e1])
    (show σ ((scaleT : ScalePar) * algebraMap Par4 ScalePar Par4.e₂) = (t : R) * ε₂ by
      rw [map_mul, et, e2]) e3 (φ := map σ e1 e2 e4 ∘ₛₗ E.toLinearMap)
    ((map_isVertexHom _ _ _ _).comp (isVertexHom_of_hom E))
  have e : (fun s => (map σ e1 e2 e4 ∘ₛₗ E.toLinearMap)
      (gen ((scaleT : ScalePar) * algebraMap Par4 ScalePar Par4.e₁)
        ((scaleT : ScalePar) * algebraMap Par4 ScalePar Par4.e₂)
        (algebraMap Par4 ScalePar Par4.ψ) s)) =
      fun s => ((t ^ s * t⁻¹ : Rˣ) : R) • gen ε₁ ε₂ ((t : R) ^ 2 * ψ) s := by
    funext s
    change map σ e1 e2 e4 (E (gen _ _ _ s)) = _
    rw [lift_gen, map_smulₛₗ, map_gen]
    congr 1
    change ((Units.map σ.toMonoidHom (scaleT ^ s * scaleT⁻¹) : Rˣ) : R) = _
    rw [map_mul, map_pow, map_inv, scaleSpec_T]
  rwa [e] at h

/-- The rescaling homomorphism `u_{s+1} ↦ t^(s-1) u_{s+1}`. -/
def scaleHom : VertexAlgHom R (W1Inf R ((t : R) * ε₁) ((t : R) * ε₂) ψ)
    (W1Inf R ε₁ ε₂ ((t : R) ^ 2 * ψ)) := lift _ (scale_satisfiesOPE ε₁ ε₂ ψ t)

theorem scaleHom_gen (s : ℕ) : scaleHom ε₁ ε₂ ψ t (gen ((t : R) * ε₁) ((t : R) * ε₂) ψ s) =
    ((t ^ s * t⁻¹ : Rˣ) : R) • gen ε₁ ε₂ ((t : R) ^ 2 * ψ) s := lift_gen _ _ s

/-- Transport along equalities of all parameters. -/
def castParams {ε₁ ε₂ ψ ε₁' ε₂' ψ' : R} (h₁ : ε₁ = ε₁') (h₂ : ε₂ = ε₂') (h₃ : ψ = ψ') :
    VertexAlgHom R (W1Inf R ε₁ ε₂ ψ) (W1Inf R ε₁' ε₂' ψ') :=
  (map_isVertexHom (RingHom.id R) h₁ h₂ h₃).toHom

theorem castParams_gen {ε₁ ε₂ ψ ε₁' ε₂' ψ' : R} (h₁ : ε₁ = ε₁') (h₂ : ε₂ = ε₂') (h₃ : ψ = ψ')
    (s : ℕ) : castParams h₁ h₂ h₃ (gen ε₁ ε₂ ψ s) = gen ε₁' ε₂' ψ' s :=
  map_gen (RingHom.id R) h₁ h₂ h₃ s

omit [Algebra ℚ R] in
theorem inv_mul_self_unit : ((t⁻¹ : Rˣ) : R) * t = 1 := Units.inv_mul t

/-- The inverse of `scaleHom`. -/
def scaleInv : VertexAlgHom R (W1Inf R ε₁ ε₂ ((t : R) ^ 2 * ψ))
    (W1Inf R ((t : R) * ε₁) ((t : R) * ε₂) ψ) :=
  (castParams rfl rfl (show ((t⁻¹ : Rˣ) : R) ^ 2 * ((t : R) ^ 2 * ψ) = ψ by
      linear_combination (ψ * (((t⁻¹ : Rˣ) : R) * t + 1)) * inv_mul_self_unit t)).comp
    ((scaleHom ((t : R) * ε₁) ((t : R) * ε₂) ((t : R) ^ 2 * ψ) t⁻¹).comp
      (castParams
        (show ε₁ = ((t⁻¹ : Rˣ) : R) * ((t : R) * ε₁) by
          linear_combination (-ε₁) * inv_mul_self_unit t)
        (show ε₂ = ((t⁻¹ : Rˣ) : R) * ((t : R) * ε₂) by
          linear_combination (-ε₂) * inv_mul_self_unit t) rfl))

theorem scaleInv_gen (s : ℕ) : scaleInv ε₁ ε₂ ψ t (gen ε₁ ε₂ ((t : R) ^ 2 * ψ) s) =
    ((t⁻¹ ^ s * t⁻¹⁻¹ : Rˣ) : R) • gen ((t : R) * ε₁) ((t : R) * ε₂) ψ s := by
  unfold scaleInv
  rw [hom_comp_apply, hom_comp_apply, castParams_gen, scaleHom_gen, map_smul, castParams_gen]

theorem scaleInv_scaleHom (x : W1Inf R ((t : R) * ε₁) ((t : R) * ε₂) ψ) :
    scaleInv ε₁ ε₂ ψ t (scaleHom ε₁ ε₂ ψ t x) = x := by
  have h : (scaleInv ε₁ ε₂ ψ t).comp (scaleHom ε₁ ε₂ ψ t) = VertexAlgHom.id (𝕜 := R) _ :=
    hom_ext fun s => by
      have h1 : t ^ s * t⁻¹ * (t⁻¹ ^ s * t⁻¹⁻¹) = 1 := by
        rw [mul_mul_mul_comm, ← mul_pow, mul_inv_cancel, one_pow, one_mul, mul_inv_cancel]
      rw [hom_comp_apply, scaleHom_gen, map_smul, scaleInv_gen, smul_smul, ← Units.val_mul, h1,
        Units.val_one, one_smul, hom_id_apply]
  exact DFunLike.congr_fun h x

theorem scaleHom_scaleInv (x : W1Inf R ε₁ ε₂ ((t : R) ^ 2 * ψ)) :
    scaleHom ε₁ ε₂ ψ t (scaleInv ε₁ ε₂ ψ t x) = x := by
  have h : (scaleHom ε₁ ε₂ ψ t).comp (scaleInv ε₁ ε₂ ψ t) = VertexAlgHom.id (𝕜 := R) _ :=
    hom_ext fun s => by
      have h1 : t⁻¹ ^ s * t⁻¹⁻¹ * (t ^ s * t⁻¹) = 1 := by
        rw [mul_mul_mul_comm, ← mul_pow, inv_mul_cancel, one_pow, one_mul, inv_mul_cancel]
      rw [hom_comp_apply, scaleInv_gen, map_smul, scaleHom_gen, smul_smul, ← Units.val_mul, h1,
        Units.val_one, one_smul, hom_id_apply]
  exact DFunLike.congr_fun h x

/-- **Rescaling of the parameters**: `W(t ε₁, t ε₂; ψ) ≅ W(ε₁, ε₂; t² ψ)`. -/
def scaling : VertexAlgEquiv R (W1Inf R ((t : R) * ε₁) ((t : R) * ε₂) ψ)
    (W1Inf R ε₁ ε₂ ((t : R) ^ 2 * ψ)) :=
  VertexAlgEquiv.ofHoms (scaleHom ε₁ ε₂ ψ t) (scaleInv ε₁ ε₂ ψ t) (scaleInv_scaleHom ε₁ ε₂ ψ t)
    (scaleHom_scaleInv ε₁ ε₂ ψ t)

/-! ### The fields of the spins one, two and three -/

/-- The rescaling of the parameters maps the current `J` to `t⁻¹J`. -/
theorem scaling_J : scaling ε₁ ε₂ ψ t (J ((t : R) * ε₁) ((t : R) * ε₂) ψ) =
    ((t⁻¹ : Rˣ) : R) • J ε₁ ε₂ ((t : R) ^ 2 * ψ) :=
  (scaleHom_gen ε₁ ε₂ ψ t 0).trans (by rw [pow_zero, one_mul])

/-- The rescaling of the parameters maps the stress tensor `T` to the stress tensor. -/
theorem scaling_stress : scaling ε₁ ε₂ ψ t (stress ((t : R) * ε₁) ((t : R) * ε₂) ψ) =
    stress ε₁ ε₂ ((t : R) ^ 2 * ψ) := by
  have h := inv_mul_self_unit t
  have hJ : scaleHom ε₁ ε₂ ψ t (J _ _ _) = ((t⁻¹ : Rˣ) : R) • J ε₁ ε₂ _ := scaling_J ε₁ ε₂ ψ t
  change scaleHom ε₁ ε₂ ψ t _ = _
  unfold stress sigma₃ eps₃
  simp only [map_sub, map_smul, VertexAlgHom.map_prod, VertexAlgHom.map_T, hJ, scaleHom_gen, LinearMap.smul_apply,
    pow_one, mul_inv_cancel, Units.val_one, one_smul]
  match_scalars
  · ring
  · linear_combination (-half R * ε₁ * ε₂ * (((t⁻¹ : Rˣ) : R) * t + 1)) * h
  · linear_combination (half R * (ε₁ * ε₂ * (ε₁ + ε₂) * ψ * t ^ 2 + ε₁ + ε₂)) * h

/-- The rescaling of the parameters maps the field `V` of spin three to `tV`. -/
theorem scaling_spin3 : scaling ε₁ ε₂ ψ t (spin3 ((t : R) * ε₁) ((t : R) * ε₂) ψ) =
    (t : R) • spin3 ε₁ ε₂ ((t : R) ^ 2 * ψ) := by
  have h := inv_mul_self_unit t
  have hJ : scaleHom ε₁ ε₂ ψ t (J _ _ _) = ((t⁻¹ : Rˣ) : R) • J ε₁ ε₂ _ := scaling_J ε₁ ε₂ ψ t
  have hT : scaleHom ε₁ ε₂ ψ t (stress _ _ _) = stress ε₁ ε₂ _ := scaling_stress ε₁ ε₂ ψ t
  change scaleHom ε₁ ε₂ ψ t _ = _
  unfold spin3 sigma₃ eps₃
  simp only [map_sub, map_add, map_smul, VertexAlgHom.map_prod, VertexAlgHom.map_T, hJ, hT, scaleHom_gen,
    LinearMap.smul_apply, pow_one, mul_inv_cancel, Units.val_one, one_smul, Units.val_mul, Units.val_pow_eq_pow_val]
  match_scalars
  · linear_combination (t : R) * h
  · linear_combination (-(ε₁ * ε₂ * t)) * h
  · linear_combination (third R * (ε₁ * ε₂) ^ 2 * t * ((((t⁻¹ : Rˣ) : R) * t) ^ 2 + ((t⁻¹ : Rˣ) : R) * t + 1)) * h
  · ring
  · linear_combination (half R * (ε₁ * ε₂ * (ε₁ + ε₂)) * t * (((t⁻¹ : Rˣ) : R) * t + 1)) * h
  · linear_combination (-(half R * third R * ((ε₁ * ε₂ * (ε₁ + ε₂) * (t ^ 2 * ψ) + (ε₁ + ε₂)) *
      (ε₁ * ε₂ * (ε₁ + ε₂) * (t ^ 2 * ψ) + 2 * (ε₁ + ε₂))) * t)) * h

end General

end W1Inf

end W1Infinity
