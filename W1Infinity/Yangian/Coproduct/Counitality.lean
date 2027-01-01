module

public import W1Infinity.Yangian.Coproduct.Coassociativity
public import W1Infinity.Counit
public import VertexAlgebraTools.Constructions.TrivialAlgebra

/-!
# The counit for the ordered Yangian and mode coproducts

Evaluate at the scalar module at level zero. The currents and
the image `Q = [e₂, e₁]` of `t_{2,0}` act by zero, so the interaction vanishes with a scalar factor
on either side. Generation and naturality give the two unit
identities. Compare Gaiotto, Rapčák and Zhou, arXiv:2309.16929,
Proposition 7.3.2.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.Coproduct

open VertexAlgebraTools GeneratingFunctions W1Infinity.W1Inf VertexSuperAlgebra
open scoped TensorProduct

universe u

variable {R : Type u} [CommRing R] [Algebra ℚ R] (a b : R)

local notation "s" => sigma₂ a b
local notation "p" => sigma₃ a b
local notation "Y" => AffineYangian (s) (p)
local notation "Q" => Shifted.energy (s) (p)

attribute [local instance] VertexModule.adjoint

/-- The vertex counit with values in the trivial vertex algebra on R. -/
def scalarMap : VertexAlgHom R (W1Inf R a b 0) R :=
  W1Inf.lift _ (zero_satisfiesOPE a b)

/-- The tensor unit at level zero. -/
abbrev scalarUnit : Weak.{u} a b 0 where
  space := R
  act := VertexModule.comap (scalarMap a b)

local notation "U" => scalarUnit a b

/-- The scalar by which a completed mode acts on the tensor unit. -/
def modeCounit : completed.{u} a b 0 →ₐ[R] R where
  toFun T := T.val (U) (1 : R)
  map_one' := rfl
  map_add' _ _ := rfl
  map_zero' := rfl
  map_mul' T S := by
    let f : Module.End R R := T.val (U)
    let r : R := S.val (U) (1 : R)
    change f r = f 1 * r
    simpa only [smul_eq_mul, mul_one, one_mul, mul_comm r] using f.map_smul r (1 : R)
  commutes' r := by change r * 1 = r; exact mul_one r

/-- The augmentation of the Yangian. -/
def augmentation : (Y) →ₐ[R] R := (modeCounit a b).comp (toModes a b 0)

local instance scalarAct : VertexModule R (W1Inf R a b 0) R := (U).act

private theorem unit_current (n : ℤ) (r : R) : modeJ a b 0 R n r = 0 := by
  change prod (𝕜 := R) n (scalarMap a b (gen a b 0 0)) r = 0
  rw [scalarMap, lift_gen, map_zero, LinearMap.zero_apply]

private theorem unit_energy (r : R) : energyOp a b 0 R r = 0 := by
  have h : yangianAction a b 0 (U).space (AffineYangian.e (s) (p) 1) = 0 := by
    rw [yangianAction_e, yangianE_one]
    apply LinearMap.ext
    intro x
    change prod (𝕜 := R) (-1+1) (scalarMap a b (stress a b 0)) x = 0
    rw [scalarMap, map_eq_vacCoeff_smul_of_gen_eq_zero _ (lift_gen _ (zero_satisfiesOPE (V := R) a b)),
      vacCoeff_of_wt (by decide) (stress_mem_wt a b 0), zero_smul, map_zero, LinearMap.zero_apply]
  rw [← yangianAction_e_two_e_one, Ring.lie_def, map_sub, map_mul, map_mul, h, mul_zero, zero_mul, sub_zero]
  rfl

/-- The augmentation kills the current modes. -/
theorem augmentation_current (n : ℤ) : augmentation a b (current (s) (p) n) = 0 := by
  change yangianAction a b 0 (U).space _ (1 : R) = 0
  rw [current_act]
  exact unit_current a b n 1

/-- The augmentation kills the remaining generator. -/
theorem augmentation_energy : augmentation a b (Q) = 0 := by
  change yangianAction a b 0 (U).space _ (1 : R) = 0
  rw [Shifted.energy, yangianAction_e_two_e_one]
  exact unit_energy a b 1

variable {a b} {z : R} (M : Weak.{u} a b z)

local notation "L" => TensorProduct.lid R M.space
local notation "H" => TensorProduct.rid R M.space

/-- Applying the counit on the left recovers the original Yangian action. -/
theorem counit_left (d : Y) (v : R ⊗[R] M.space) :
    L (paired (U) M d v) = yangianAction a b z M.space d (L v) := by
  suffices h : ((L).conjAlgEquiv R).toAlgHom.comp (paired (U) M) = yangianAction a b z M.space by
    exact LinearMap.congr_fun ((AffineYangian.conj_eq_iff _ _ _).mp (DFunLike.congr_fun h d)) v
  apply ext_currents
  · intro n _
    rw [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, AffineYangian.conj_eq_iff, current_act]
    apply TensorProduct.ext'
    intro r x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, current_pair (U) M n r x]
    simp only [LinearEquiv.coe_coe, unit_current, TensorProduct.zero_tmul,
      zero_add, TensorProduct.lid_tmul, map_smul]
  · rw [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, AffineYangian.conj_eq_iff]
    apply TensorProduct.ext'
    intro r x
    obtain ⟨k, hk⟩ := cut_exists M x
    have h : Cut (U) r k := fun n _ => unit_current a b n r
    rw [LinearMap.comp_apply, LinearMap.comp_apply, energy_pair (U) M h hk, Shifted.energy,
      yangianAction_e_two_e_one]
    simp only [LinearEquiv.coe_coe, unit_energy, unit_current, TensorProduct.zero_tmul, zero_add, smul_zero,
      Finset.sum_const_zero, add_zero, TensorProduct.lid_tmul, map_smul]

/-- Applying the counit on the right recovers the original Yangian action. -/
theorem counit_right (d : Y) (v : M.space ⊗[R] R) :
    H (paired M (U) d v) = yangianAction a b z M.space d (H v) := by
  suffices h : ((H).conjAlgEquiv R).toAlgHom.comp (paired M (U)) = yangianAction a b z M.space by
    exact LinearMap.congr_fun ((AffineYangian.conj_eq_iff _ _ _).mp (DFunLike.congr_fun h d)) v
  apply ext_currents
  · intro n _
    rw [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, AffineYangian.conj_eq_iff, current_act]
    apply TensorProduct.ext'
    intro x r
    rw [LinearMap.comp_apply, LinearMap.comp_apply, current_pair M (U) n x r]
    simp only [LinearEquiv.coe_coe, unit_current, TensorProduct.tmul_zero,
      add_zero, TensorProduct.rid_tmul, map_smul]
  · rw [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, AffineYangian.conj_eq_iff]
    apply TensorProduct.ext'
    intro x r
    obtain ⟨k, hk⟩ := cut_exists M x
    have h : Cut (U) r k := fun n _ => unit_current a b n r
    rw [LinearMap.comp_apply, LinearMap.comp_apply, energy_pair M (U) hk h, Shifted.energy,
      yangianAction_e_two_e_one]
    simp only [LinearEquiv.coe_coe, unit_energy, unit_current, TensorProduct.tmul_zero, add_zero, smul_zero,
      Finset.sum_const_zero, TensorProduct.rid_tmul, map_smul]

/-- The left counit identity on every completed mode at this level. -/
theorem mode_counit_left (T : completed.{u} a b (0+z)) (v : R ⊗[R] M.space) :
    L ((modeDelta a b 0 z T).val (U, M) v) = (zero_add z ▸ T : completed.{u} a b z).val M (L v) :=
  map_completed (zero_add z) (pair (U) M) M (L).toLinearMap (counit_left M) T v

/-- The right counit identity on every completed mode at this level. -/
theorem mode_counit_right (T : completed.{u} a b (z+0)) (v : M.space ⊗[R] R) :
    H ((modeDelta a b z 0 T).val (M, U) v) = (add_zero z ▸ T : completed.{u} a b z).val M (H v) :=
  map_completed (add_zero z) (pair M (U)) M (H).toLinearMap (counit_right M) T v

end W1Infinity.Yangian.Coproduct
