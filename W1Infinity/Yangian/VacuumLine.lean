module

public import W1Infinity.Counit
public import W1Infinity.Yangian.M2Vacuum

/-!
# The vacuum line and the missing creation mode

The M2 action preserves the vacuum line at every level, with the same character.
The map taking the coefficient of the vacuum at level `ψ` to the vacuum at level `χ`
is M2-equivariant exactly when `ψ = 0`. In particular, at level zero the vacuum
projection commutes with every M2 operator and fails to commute with `J₋₁` over
any nonzero coefficient ring. Thus the extra condition in `isHom_iff_m2` is essential.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Inf

open W1Infinity.VOA W1Infinity.Fock VertexSuperAlgebra
open Yangian.Shifted

attribute [local instance] VertexModule.adjoint

variable {R : Type*} [CommRing R] [Algebra ℚ R] (ε₁ ε₂ ψ χ : R)

local notation "V" => W1Inf R ε₁ ε₂ ψ
local notation "U" => W1Inf R ε₁ ε₂ χ
local notation "Ω" => vac (𝕜 := R)

/-- Transport the vacuum coefficient from level `ψ` to the vacuum line at level `χ`. -/
def vacuumMap : V →ₗ[R] U := (vacCoeff R ε₁ ε₂ ψ).smulRight Ω

/-- The vacuum is preserved across levels. -/
@[simp] theorem vacuumMap_vac : vacuumMap ε₁ ε₂ ψ χ Ω = Ω := by
  rw [vacuumMap, LinearMap.smulRight_apply, vacCoeff_vac, one_smul]

/-- The current has zero vacuum coefficient. -/
@[simp] theorem vacuumMap_J : vacuumMap ε₁ ε₂ ψ χ (J ε₁ ε₂ ψ) = 0 := by
  rw [vacuumMap, LinearMap.smulRight_apply, vacCoeff_of_wt (by decide) (gen_mem_wt 0), zero_smul]

/-- At level zero, the vacuum coefficient transforms by the M2 vacuum character. -/
theorem vacCoeff_m2Action_zero (a : M2 (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂)) (r : R)
    (hr : m2Action ε₁ ε₂ 0 (W1Inf R ε₁ ε₂ 0) a Ω = r • Ω) (v : W1Inf R ε₁ ε₂ 0) :
    vacCoeff R ε₁ ε₂ 0 (m2Action ε₁ ε₂ 0 (W1Inf R ε₁ ε₂ 0) a v) =
      vacCoeff R ε₁ ε₂ 0 v * r := by
  let := VertexModule.comap (M := Trivial R) (counit ε₁ ε₂)
  have hf : VertexModule.IsHom R (W1Inf R ε₁ ε₂ 0) (counit ε₁ ε₂).toLinearMap :=
    fun n x y => (counit ε₁ ε₂).map_prod n x y
  have h (x : W1Inf R ε₁ ε₂ 0) :
      counit ε₁ ε₂ (m2Action ε₁ ε₂ 0 (W1Inf R ε₁ ε₂ 0) a x) =
        m2Action ε₁ ε₂ 0 (Trivial R) a (counit ε₁ ε₂ x) :=
    (isHom_iff_m2.mp hf).2 a x
  have hΩ := h Ω
  rw [hr, map_smul, VertexAlgHom.map_vac] at hΩ
  have hv := h v
  rw [counit_apply, counit_apply, map_smul, ← hΩ, smul_smul] at hv
  have he := congrArg MultiHeisenbergVOA.counit hv
  simpa only [map_smul, MultiHeisenbergVOA.vac_eq, MultiHeisenbergVOA.counit_vac,
    smul_eq_mul, mul_one] using he

/-- The source level alone determines when the vacuum map intertwines M2.
The positive mode `J₁` detects the source level by acting on the current. -/
theorem vacuumMap_intertwines_m2_iff :
    (∀ a v, vacuumMap ε₁ ε₂ ψ χ (m2Action ε₁ ε₂ ψ V a v) =
      m2Action ε₁ ε₂ χ U a (vacuumMap ε₁ ε₂ ψ χ v)) ↔ ψ = 0 := by
  constructor
  · intro h
    have hv := h (M2.t _ _ 0 1) (J ε₁ ε₂ ψ)
    rw [m2Action_vertical, vacuumMap_J, map_zero] at hv
    change vacuumMap ε₁ ε₂ ψ χ (prod (𝕜 := R) 1 (J ε₁ ε₂ ψ) (J ε₁ ε₂ ψ)) = 0 at hv
    rw [current_one, map_smul, vacuumMap_vac] at hv
    simpa only [map_smul, vacCoeff_vac, smul_eq_mul, mul_one, map_zero] using
      congrArg (vacCoeff R ε₁ ε₂ χ) hv
  · rintro rfl a v
    obtain ⟨r, hr⟩ := m2Action_vac ε₁ ε₂ a
    simp only [vacuumMap, LinearMap.smulRight_apply, vacCoeff_m2Action_zero ε₁ ε₂ a r (hr 0),
      map_smul, hr, smul_smul]

/-- Even on the vacuum, the creation mode obstructs intertwining across any two levels. -/
theorem vacuumMap_modeJ_ne [Nontrivial R] :
    vacuumMap ε₁ ε₂ ψ χ (modeJ ε₁ ε₂ ψ V (-1) Ω) ≠ modeJ ε₁ ε₂ χ U (-1) (vacuumMap ε₁ ε₂ ψ χ Ω) := by
  rw [vacuumMap_vac]
  change vacuumMap ε₁ ε₂ ψ χ (prod (𝕜 := R) (-1) (J ε₁ ε₂ ψ) Ω) ≠ prod (𝕜 := R) (-1) (J ε₁ ε₂ χ) Ω
  rw [prod_neg_one_vac, prod_neg_one_vac, vacuumMap_J]
  intro h
  have he := congrArg (fun x : U => x.coeff (Finsupp.single (0, 0) 1)) h
  simp only [J, gen_eq_basis, coeff_zero, Finsupp.zero_apply, coeff_basis, Finsupp.single_eq_same] at he
  exact zero_ne_one he

/-- The vacuum projection at level zero is an M2 endomorphism which is not a W endomorphism. -/
theorem exists_m2_endomorphism_not_isHom [Nontrivial R] :
    ∃ F : Module.End R (W1Inf R ε₁ ε₂ 0),
      (∀ a v, F (m2Action ε₁ ε₂ 0 (W1Inf R ε₁ ε₂ 0) a v) =
        m2Action ε₁ ε₂ 0 (W1Inf R ε₁ ε₂ 0) a (F v)) ∧
      ¬ VertexModule.IsHom R (W1Inf R ε₁ ε₂ 0) F := by
  refine ⟨vacuumMap ε₁ ε₂ 0 0, (vacuumMap_intertwines_m2_iff ε₁ ε₂ 0 0).mpr rfl, ?_⟩
  exact fun h => vacuumMap_modeJ_ne ε₁ ε₂ 0 0 ((isHom_iff_m2.mp h).1 Ω)

/-- Restriction to the entire shifted Yangian also admits extra intertwiners at level zero. -/
theorem exists_shifted_endomorphism_not_isHom [Nontrivial R] :
    ∃ F : Module.End R (W1Inf R ε₁ ε₂ 0),
      (∀ a ∈ shifted (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂), ∀ v,
        F (yangianAction ε₁ ε₂ 0 (W1Inf R ε₁ ε₂ 0) a v) =
          yangianAction ε₁ ε₂ 0 (W1Inf R ε₁ ε₂ 0) a (F v)) ∧
      ¬ VertexModule.IsHom R (W1Inf R ε₁ ε₂ 0) F := by
  obtain ⟨F, h, hn⟩ := exists_m2_endomorphism_not_isHom ε₁ ε₂
  refine ⟨F, fun a ha v => ?_, hn⟩
  have hx : yangianAction ε₁ ε₂ 0 (W1Inf R ε₁ ε₂ 0) a ∈
      (m2Action ε₁ ε₂ 0 (W1Inf R ε₁ ε₂ 0)).range := by
    rw [← shiftedAction_eq_m2Action]
    exact ⟨a, ha, rfl⟩
  obtain ⟨b, hb⟩ := hx
  rw [← hb]
  exact h b v

end W1Infinity.W1Inf
