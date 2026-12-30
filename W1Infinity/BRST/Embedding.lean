module

public import W1Infinity.BRST.FreeCurrents

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import W1Infinity.BRST.LineSystems

/-!
# The free field map for the coset of `𝔤𝔩(M|L)` in `𝔤𝔩(M+1|L)`

Let `Ψ ≠ 0, 1`, and let `j` be a current with `j(z)j(w) ~ Ψ⁻¹/(z-w)²` in a vertex superalgebra `H`. The main theorem
`exists_embedding` gives a homomorphism

    r : V^Ψ(𝔤𝔩(M+1|L)) → H ⊗ V^Ψ(𝔤𝔩(M|L)) ⊗ Sb

with the following properties. The currents of `𝔤𝔩(M|L)` are mapped to the total currents `A_ab + y_a x_b` of the case
`N = M`, and the elements `J`, `T`, `V` of the coset for `N = M + 1` are mapped to the coproduct of the fields

    j,      t = (Ψ/2) jj,      v = (Ψ²/3) jjj

of the free boson with the elements `J`, `T`, `V` of the coset for `N = M`. The formulas for the coproduct are the
ones of `W_{1+∞}` (`copJ`, `copT`, `copV`).

*Proof.* The images of the currents are the fields `freeCurrent` with `h = -Ψ j`; by `freeCurrent_hasOPE` they are
currents of `𝔤𝔩(M+1|L)`, so they define a homomorphism. The images of `J`, `T`, `V` are computed with the calculus for
operator products, in any vertex superalgebra with free fields `h`, `A_ab`, `x_a`, `y_a`: in `oneJ'_freeCurrent`,
`oneT'_freeCurrent`, `oneV'_freeCurrent` they are expressed by `h` and by the elements `matterJ'`, `matterT'`,
`matterV'` of the case `N = M`. In the tensor product these are the formulas for the coproduct.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open VertexAlgebraTools VertexSuperAlgebra LinearOPE IndexCalculus W1Infinity.Calc IndexCalculus.Poly
open scoped TensorProduct

namespace OneCalc

open MatterFields

/-! ### The formulas -/

section Formulas

local infixr:75 " ⊙ " => Expr.mul (-1)
local prefix:max "∂" => Expr.der
local notation "h" => Expr.gen 1 0 0
local notation "J" => matterJFormula freeE
local notation "T" => matterTFormula freeE pd
local notation "V" => matterVFormula freeE pd

/-- The formula for the image of `oneJ'`. -/
private def imageJFormula : Expr := J - (pΨ - 1) • h

/-- The formula for the image of `oneT'`. -/
private def imageTFormula : Expr := (pΨ - 1) • (h ⊙ h) + T - (pΨ - 1) • ∂ J + (pd * (pΨ - 1)) • ∂ h

/-- The formula for the image of `oneV'`. -/
private def imageVFormula : Expr :=
  V - (4 * (pΨ - 1)) • (h ⊙ h ⊙ h) + (6 * (pΨ - 1)) • (h ⊙ ∂ J - ∂ h ⊙ J) - (3 * (pΨ - 1)) • ∂ T -
    (3 * pd * (pΨ - 1)) • ∂ (h ⊙ h) - (pd * (pΨ - 1) * (pd - 1 + pΨ)) • ∂ (∂ h) +
    ((pΨ - 1) * (pΨ - 1 + pd)) • ∂ (∂ J)

/- The next three theorems are computations: the normal form of the difference of the two formulas is zero. -/

private theorem imageJ_eq_zero : (oneJFormula imageA imageU - imageJFormula).isZero freeSig [] = true := by
  decide +kernel

private theorem imageT_eq_zero :
    (oneTFormula imageA imageP imageQ imageU - imageTFormula).isZero freeSig [] = true := by
  decide +kernel

private theorem imageV_eq_zero :
    (oneVFormula imageA imageP imageQ imageU - imageVFormula).isZero freeSig [] = true := by
  decide +kernel

end Formulas

/-! ### The images of the fields of low spin -/

section Images

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {W : Type*} [AddCommGroup W]
  [Module K W] [VertexSuperAlgebra K W] {p : I → Parity} {Ψ : K} {h : W} {A : I × I → W} {ψ : I ⊕ I → W}
  (H : FreeFields p Ψ h A ψ)

/-- the values of the labels in a formula without free labels -/
private def env0 : ℕ → Ix I := args .none .none .none .none

/-- if the difference of two formulas without free labels passes the test, their values agree -/
private theorem val_eq {e e' : Expr} (he : (e - e').isZero freeSig [] = true) :
    e.val (freeReal H) env0 = e'.val (freeReal H) env0 := by
  have h1 := Expr.val_eq_zero (freeReal H) freeSig_wf (ρ := env0) ⟨rfl, rfl, by simp⟩ he
  rwa [Expr.val_sub, sub_eq_zero] at h1

private theorem val_J : (matterJFormula freeE).val (freeReal H) env0 = matterJ' K Ψ A ψ :=
  (represents_freeReal H).val_J (ev_pΨ _ _) rfl

private theorem val_T : (matterTFormula freeE pd).val (freeReal H) env0 = matterT' K p Ψ A ψ :=
  (represents_freeReal H).val_T (ev_pΨ _ _) rfl (ev_pd _ _)

private theorem val_V : (matterVFormula freeE pd).val (freeReal H) env0 = (2 : K) • matterV' K p Ψ A ψ :=
  (represents_freeReal H).val_V (ev_pΨ _ _) rfl (ev_pd _ _)

local infixr:75 " ⊙ " => prod (𝕜 := K) (V := W) (-1)
local notation "∂" => T (𝕜 := K) (V := W)

include H

/-- **The image of `J`** under the free field map, multiplied by `Ψ(Ψ-1)`. -/
theorem oneJ'_freeCurrent : oneJ' K Ψ (freeCurrent p Ψ h A ψ) = matterJ' K Ψ A ψ - (Ψ - 1) • h := by
  have e := val_eq H imageJ_eq_zero
  rw [val_oneJFormula (represents_image H) rfl rfl rfl, imageJFormula, Expr.val_sub, Expr.val_smul, val_J, ev_hSub,
    ev_one, show ev (freeReal H).val pΨ = Ψ from ev_pΨ _ _] at e
  exact e

/-- **The image of `T`** under the free field map, multiplied by `2Ψ(Ψ-1)`. -/
theorem oneT'_freeCurrent : oneT' K p Ψ (freeCurrent p Ψ h A ψ) = (Ψ - 1) • h ⊙ h + matterT' K p Ψ A ψ -
    (Ψ - 1) • ∂ (matterJ' K Ψ A ψ) + (sdim K p * (Ψ - 1)) • ∂ h := by
  have e := val_eq H imageT_eq_zero
  rw [val_oneTFormula (represents_image H) rfl rfl rfl rfl, imageTFormula] at e
  simp only [Expr.val_sub, Expr.val_smul, Expr.val, val_J, val_T, ev_hSub, ev_hMul, ev_one,
    show ev (freeReal H).val pΨ = Ψ from ev_pΨ _ _, show ev (freeReal H).val pd = sdim K p from ev_pd _ _] at e
  exact e

/-- **The image of `V`** under the free field map, multiplied by `12Ψ(Ψ-1)`. -/
theorem oneV'_freeCurrent : oneV' K p Ψ (freeCurrent p Ψ h A ψ) =
    (2 : K) • matterV' K p Ψ A ψ - (4 * (Ψ - 1)) • h ⊙ h ⊙ h +
      (6 * (Ψ - 1)) • (h ⊙ ∂ (matterJ' K Ψ A ψ) - ∂ h ⊙ matterJ' K Ψ A ψ) - (3 * (Ψ - 1)) • ∂ (matterT' K p Ψ A ψ) -
      (3 * sdim K p * (Ψ - 1)) • ∂ (h ⊙ h) - (sdim K p * (Ψ - 1) * (sdim K p - 1 + Ψ)) • ∂ (∂ h) +
      ((Ψ - 1) * (Ψ - 1 + sdim K p)) • ∂ (∂ (matterJ' K Ψ A ψ)) := by
  have e := val_eq H imageV_eq_zero
  rw [val_oneVFormula (represents_image H) rfl rfl rfl rfl, imageVFormula] at e
  simp only [Expr.val_sub, Expr.val_smul, Expr.val, val_J, val_T, val_V, ev_hSub, ev_hAdd, ev_hMul, ev_one, ev_ofNat,
    show ev (freeReal H).val pΨ = Ψ from ev_pΨ _ _,
    show ev (freeReal H).val pd = sdim K p from ev_pd _ _] at e
  exact e

end Images

/-! ### The free fields in the tensor product -/

section Tensor

variable {K : Type*} [Field K] [Algebra ℚ K] {H : Type*} [AddCommGroup H] [Module K H] [VertexSuperAlgebra K H]
  {I : Type*} [Fintype I] [DecidableEq I]

/-- **The free fields** `h = -Ψ j`, `A_ab`, `x_a`, `y_a` in `H ⊗ V^Ψ(𝔤𝔩(M|L)) ⊗ Sb`, where `j` is a current of the level
`Ψ⁻¹` in `H`. -/
private theorem freeFields_tensor (p : I → Parity) {Ψ : K} (h0 : Ψ ≠ 0) {j : H}
    (hj : HasOPE (heisOPE fun _ : Unit => Ψ⁻¹) fun _ => j) :
    FreeFields (W := H ⊗[K] Matter p Ψ) p Ψ (-Ψ • j ⊗ₜ[K] vac (𝕜 := K)) (fun x => vac (𝕜 := K) ⊗ₜ[K] matterCurr p Ψ x)
      fun a => vac (𝕜 := K) ⊗ₜ[K] matterPair p Ψ a := by
  have h1 := heisOPE_smul (κ' := Ψ) (r := -Ψ)
    (hj.map (VertexAlgebraTools.tensorInlHom (𝕜 := K) (V := H) (W := Matter p Ψ))) (by field_simp)
  have h2 := (matter_hasOPE p Ψ).map (VertexAlgebraTools.tensorInrHom (𝕜 := K) (V := H))
  have h3 := h1.sum h2 fun a b n => by
    rw [map_smul, LinearMap.smul_apply]
    exact (congrArg _ (VertexAlgebraTools.tensor_prod_left_right_nonneg (Int.natCast_nonneg n) _ _)).trans (smul_zero _)
  refine (congrArg (HasOPE _) (funext fun x => ?_)).mp h3
  rcases x with _ | _ | _ <;> rfl

end Tensor

end OneCalc

/-! ### The main theorem -/

open OneCalc

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I]

/-- **The free field map for `N = M + 1`.** Let `Ψ ≠ 0, 1`, and let `j` be a current of the level `1/Ψ` in a vertex
superalgebra `H`. There is a homomorphism `r` from `V^Ψ(𝔤𝔩(M+1|L))` to the tensor product of `H` and the matter algebra
`V^Ψ(𝔤𝔩(M|L)) ⊗ Sb` of the case `N = M`. It maps the currents of `𝔤𝔩(M|L)` to the total currents, and the elements `J`,
`T`, `V` of the coset for `N = M + 1` to the coproduct of the fields `j`, `(Ψ/2) jj`, `(Ψ²/3) jjj` with the elements
`J`, `T`, `V` of the coset for `N = M`. The first factor of the coproduct has the level `1/Ψ`, the second one the level
`-(M-L)/(Ψ(Ψ-1))`, and `σ₃ = -Ψ(Ψ-1)`. -/
theorem exists_embedding (p : I → Parity) {Ψ : K} (h0 : Ψ ≠ 0) (h1 : Ψ ≠ 1) {H : Type*} [AddCommGroup H] [Module K H]
    [VertexSuperAlgebra K H] {j : H} (hj : HasOPE (heisOPE fun _ : Unit => Ψ⁻¹) fun _ => j) :
    let jj := prod (𝕜 := K) (-1) j j
    let t := (Ψ / 2) • jj
    let v := (Ψ ^ 2 / 3) • prod (𝕜 := K) (-1) j jj
    ∃ r : VertexAlgHom K (VGl (oneParity p) Ψ) (H ⊗[K] Matter p Ψ),
      (∀ x : I × I, r (curr (oneParity p) (Ψ - sdim K (oneParity p)) 1 (some x.1, some x.2)) =
        vac (𝕜 := K) ⊗ₜ totalCurrent p Ψ x) ∧
      r (oneJ p Ψ) = copJ K j (cosetJ p Ψ) ∧
      r (oneT p Ψ) = copT (-(Ψ * (Ψ - 1))) Ψ⁻¹ (-(sdim K p) / (Ψ * (Ψ - 1))) j t (cosetJ p Ψ) (cosetT p Ψ) ∧
      r (oneV p Ψ) = copV (-(Ψ * (Ψ - 1))) Ψ⁻¹ (-(sdim K p) / (Ψ * (Ψ - 1))) j t v
        (cosetJ p Ψ) (cosetT p Ψ) (cosetV p Ψ) := by
  intro jj t v
  have HF := freeFields_tensor p h0 hj
  have h2 : Ψ - 1 ≠ 0 := sub_ne_zero.mpr h1
  have : CharZero K := algebraRat.charZero K
  have e2 : ratHalf K = 1 / 2 := by simp [ratHalf]
  have e12 : algebraMap ℚ K (1 / 12) = 1 / 12 := by simp
  let r := (freeCurrent_hasOPE HF).lift
  have hr : ∀ x, r (curr (oneParity p) (Ψ - sdim K (oneParity p)) 1 x) = _ := (freeCurrent_hasOPE HF).lift_gen
  -- the elements of the case `N = M` lie in the second factor
  let inr := VertexAlgebraTools.tensorInrHom (𝕜 := K) (V := H) (W := Matter p Ψ)
  have eJ : matterJ' K Ψ (fun x => vac (𝕜 := K) (V := H) ⊗ₜ[K] matterCurr p Ψ x)
      (fun a => vac (𝕜 := K) ⊗ₜ[K] matterPair p Ψ a) =
      vac (𝕜 := K) ⊗ₜ[K] matterJ' K Ψ (matterCurr p Ψ) (matterPair p Ψ) := (map_matterJ' inr Ψ _ _).symm
  have eT : matterT' K p Ψ (fun x => vac (𝕜 := K) (V := H) ⊗ₜ[K] matterCurr p Ψ x)
      (fun a => vac (𝕜 := K) ⊗ₜ[K] matterPair p Ψ a) =
      vac (𝕜 := K) ⊗ₜ[K] matterT' K p Ψ (matterCurr p Ψ) (matterPair p Ψ) := (map_matterT' inr p Ψ _ _).symm
  have eV : matterV' K p Ψ (fun x => vac (𝕜 := K) (V := H) ⊗ₜ[K] matterCurr p Ψ x)
      (fun a => vac (𝕜 := K) ⊗ₜ[K] matterPair p Ψ a) =
      vac (𝕜 := K) ⊗ₜ[K] matterV' K p Ψ (matterCurr p Ψ) (matterPair p Ψ) := (map_matterV' inr p Ψ _ _).symm
  refine ⟨r, fun x => ?_, ?_, ?_, ?_⟩
  · rw [hr, totalCurrent_eq]
    refine Eq.trans ?_ (map_add inr _ _).symm
    exact congrArg (_ + ·) (inr.map_prod (-1) _ _).symm
  · rw [oneJ, map_smul, map_oneJ']
    simp only [hr]
    rw [oneJ'_freeCurrent HF, eJ, cosetJ, copJ]
    generalize matterJ' K Ψ (matterCurr p Ψ) (matterPair p Ψ) = J'
    rw [TensorProduct.tmul_smul]
    match_scalars <;> field_simp
  · rw [oneT, map_smul, map_oneT']
    simp only [hr]
    rw [oneT'_freeCurrent HF, eJ, eT, cosetJ, cosetT]
    generalize matterJ' K Ψ (matterCurr p Ψ) (matterPair p Ψ) = J'
    generalize matterT' K p Ψ (matterCurr p Ψ) (matterPair p Ψ) = T'
    simp only [map_smul, LinearMap.smul_apply, VertexAlgebraTools.tensor_prod_vac_right_tmul, T_tmul_vac, T_vac_tmul,
      copT, TensorProduct.tmul_smul, e2, t, ← TensorProduct.smul_tmul']
    match_scalars <;> field_simp
  · rw [oneV, map_smul, map_oneV']
    simp only [hr]
    rw [oneV'_freeCurrent HF, eJ, eT, eV, cosetJ, cosetT, cosetV]
    generalize matterJ' K Ψ (matterCurr p Ψ) (matterPair p Ψ) = J'
    generalize matterT' K p Ψ (matterCurr p Ψ) (matterPair p Ψ) = T'
    generalize matterV' K p Ψ (matterCurr p Ψ) (matterPair p Ψ) = V'
    simp only [map_smul, LinearMap.smul_apply, VertexAlgebraTools.tensor_prod_vac_right_tmul, prod_vac_neg_one,
      T_tmul_vac, T_vac_tmul, copV, TensorProduct.tmul_smul, e2, e12, t, v, ← TensorProduct.smul_tmul']
    match_scalars <;> field_simp <;> ring

end W1Infinity.BRST
