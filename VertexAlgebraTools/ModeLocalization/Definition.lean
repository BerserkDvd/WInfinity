module

public import VertexAlgebraTools.ModeLocalization.AdNilpotent

/-!
# The localization of a vector space at one operator

Let `e` be a linear operator on a vector space `M`. The powers of `e` form a left Ore set in the algebra `adNil e` of
the operators on which `ad e` is locally nilpotent (`ModeLocalization.AdNilpotent`). This file contains the localization
`M[e⁻¹]` (`Loc e`) and the quotient `T_e(M) = M[e⁻¹]/M` (`Tw e`), with the action of the operators of `adNil e`.

* `locOf e`: the map `m ↦ m/1` from `M` to `M[e⁻¹]`. Its kernel consists of the vectors that are annihilated by a
  power of `e` (`locOf_eq_zero_iff`), so it is injective if `e` is (`locOf_injective`).
* `locAct e x`: the action of `x ∈ adNil e` on `M[e⁻¹]`. It is multiplicative (`locAct_mul`), it extends the action on
  `M` (`locAct_locOf`), and `e` acts bijectively (`locAct_self_bijective`). Every vector of `M[e⁻¹]` is mapped to
  `locOf e m` by a power of `e` (`exists_pow_locAct_eq`).
* `Tw e`, `twAct e x`: the quotient of `M[e⁻¹]` by the image of `M`, and the action of `adNil e` on it.

*Proof.* `M[e⁻¹]` is Mathlib's `OreLocalization`, a module over the localized algebra `adNil e [S⁻¹]`, in which the
powers of `e` are units. The action of `x` is the action of `x/1`.

*Sources.* For modules over affine Lie algebras and root vectors `e` the quotient `M[e⁻¹]/M` is in Futorny and Křižka,
*Positive energy representations of affine vertex algebras*, arXiv:2002.05586v1, Section 4.3, and in Futorny,
Grantcharov and Martins, *Localization of free field realizations of affine Lie algebras*, arXiv:1404.7148v2.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.ModeLocalization

open OreLocalization

variable {R M : Type*} [Field R] [AddCommGroup M] [Module R M] (e : Module.End R M)

/-- **The localization `M[e⁻¹]`** of `M` at the operator `e`. -/
abbrev Loc : Type _ := OreLocalization (powersSet e) M

/-- The action of `adNil e` on `M`. This instance shortcuts a slow search. -/
instance instDistribMulActionAdNil : DistribMulAction (adNil e) M := inferInstance

/-- The localization is an additive group. This instance shortcuts a slow search. -/
instance instAddCommGroupLoc : AddCommGroup (Loc e) := inferInstance

/-- The localization is a module over `R`. This instance shortcuts a slow search. -/
instance instModuleLoc : Module R (Loc e) := inferInstance

/-- The map `m ↦ m/1` from `M` to `M[e⁻¹]`. -/
def locOf : M →ₗ[R] Loc e where
  toFun m := m /ₒ (1 : powersSet e)
  map_add' _ _ := add_oreDiv.symm
  map_smul' c m := (smul_oreDiv_one c m).symm

/-- The map `M → M[e⁻¹]` sends `m` to `m/1`. -/
theorem locOf_apply (m : M) : locOf e m = m /ₒ (1 : powersSet e) := rfl

/-- **The action of an operator `x ∈ adNil e` on `M[e⁻¹]`.** -/
def locAct : adNil e →ₗ[R] Module.End R (Loc e) where
  toFun x := DistribSMul.toLinearMap R (Loc e) x
  map_add' x y := LinearMap.ext fun w => add_smul x y w
  map_smul' c x := LinearMap.ext fun w => smul_assoc c x w

/-- The action of `x ∈ adNil e` on `M[e⁻¹]` is the scalar action of the Ore localization. -/
theorem locAct_apply (x : adNil e) (w : Loc e) : locAct e x w = x • w := rfl

/-- The action is multiplicative. -/
theorem locAct_mul (x y : adNil e) : locAct e (x * y) = locAct e x * locAct e y :=
  LinearMap.ext fun w => mul_smul x y w

/-- The identity acts as the identity. -/
theorem locAct_one : locAct e 1 = 1 := LinearMap.ext fun w => one_smul _ w

/-- The action extends the action on `M`. -/
theorem locAct_locOf (x : adNil e) (m : M) : locAct e x (locOf e m) = locOf e ((x : Module.End R M) m) :=
  smul_oreDiv_one x m

/-- `m/1 = 0` if and only if a power of `e` annihilates `m`. -/
theorem locOf_eq_zero_iff {m : M} : locOf e m = 0 ↔ ∃ k : ℕ, (e ^ k) m = 0 := by
  constructor
  · intro h
    rw [locOf_apply, ← zero_oreDiv (1 : powersSet e), oreDiv_eq_iff] at h
    obtain ⟨u, v, h1, h2⟩ := h
    rw [smul_zero] at h1
    rw [OneMemClass.coe_one, mul_one, mul_one] at h2
    -- `u = v` is a power of `e`, and it annihilates `m`
    obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff _ _).mp u.2
    refine ⟨k, ?_⟩
    have h3 : (v : Module.End R M) m = 0 := h1.symm
    rw [← h2, ← hk, SubmonoidClass.coe_pow] at h3
    exact h3
  · rintro ⟨k, hk⟩
    rw [locOf_apply, ← zero_oreDiv (1 : powersSet e), oreDiv_eq_iff]
    refine ⟨⟨adNilSelf e ^ k, Submonoid.pow_mem _ (Submonoid.mem_powers _) k⟩, adNilSelf e ^ k, ?_, ?_⟩
    · rw [smul_zero]
      change 0 = (e ^ k) m
      exact hk.symm
    · rfl

/-- If `e` is injective, so is `m ↦ m/1`. -/
theorem locOf_injective (he : Function.Injective e) : Function.Injective (locOf e) := by
  refine (injective_iff_map_eq_zero _).mpr fun m hm => ?_
  obtain ⟨k, hk⟩ := (locOf_eq_zero_iff e).mp hm
  have : Function.Injective (e ^ k) := by
    rw [FunLike.coe_pow_eq_iterate]
    exact he.iterate k
  exact this (hk.trans (map_zero _).symm)

/-- **The operator `e` acts bijectively on `M[e⁻¹]`.** -/
theorem locAct_self_bijective : Function.Bijective (locAct e (adNilSelf e)) := by
  -- `e/1` is a unit of the localized algebra
  obtain ⟨u, hu⟩ := numerator_isUnit (⟨adNilSelf e, Submonoid.mem_powers _⟩ : powersSet e)
  have h : ∀ w : Loc e, locAct e (adNilSelf e) w = (u : (adNil e)[(powersSet e)⁻¹]) • w := fun w => by
    rw [hu, locAct_apply, numeratorHom_apply, oreDiv_one_smul]
  refine ⟨fun w w' hw => ?_, fun w => ⟨(↑u⁻¹ : (adNil e)[(powersSet e)⁻¹]) • w, ?_⟩⟩
  · rw [h, h] at hw
    have := congrArg (fun z => (↑u⁻¹ : (adNil e)[(powersSet e)⁻¹]) • z) hw
    simpa [smul_smul] using this
  · rw [h, smul_smul, Units.mul_inv, one_smul]

/-- **Every vector of `M[e⁻¹]` is `e^{-k}(m/1)`**: a power of `e` maps it to `m/1`. -/
theorem exists_pow_locAct_eq (w : Loc e) : ∃ (k : ℕ) (m : M), locAct e (adNilSelf e ^ k) w = locOf e m := by
  induction w using OreLocalization.ind with
  | c m s =>
    refine ⟨powExp e s, m, ?_⟩
    rw [locAct_apply, pow_powExp e s, locOf_apply, ← oreDiv_one_smul, OreLocalization.smul_cancel]

/-- **The quotient `T_e(M) = M[e⁻¹]/M`.** -/
abbrev Tw : Type _ := Loc e ⧸ LinearMap.range (locOf e)

/-- The action of `x ∈ adNil e` on `T_e(M)`. -/
def twAct (x : adNil e) : Module.End R (Tw e) :=
  (LinearMap.range (locOf e)).mapQ (LinearMap.range (locOf e)) (locAct e x) <| by
    rintro w ⟨m, rfl⟩
    exact ⟨_, (locAct_locOf e x m).symm⟩

/-- The action on `M[e⁻¹]/M` on the class of a vector `w` is the class of the action on `w`. -/
theorem twAct_mk (x : adNil e) (w : Loc e) :
    twAct e x (Submodule.Quotient.mk w) = Submodule.Quotient.mk (locAct e x w) := rfl

end VertexAlgebraTools.ModeLocalization
