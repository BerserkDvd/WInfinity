module

public import W1Infinity.BRST.LineCalculus
public import W1Infinity.Boxes.Fock.BosonModules

import W1Infinity.BRST.CoproductHom
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# One odd index

For one odd index the pair `y`, `x` consists of fermions, and `N = y₍₋₁₎x` is a current of the level `1`. Products with
two equal creation operators of a fermion vanish. So the powers of `N` are bilinears in the fermions,

    N₍₋₁₎N = ∂y x - y ∂x,        N₍₋₁₎N₍₋₁₎N = (∂²y x - 4 ∂y ∂x + y ∂²x)/2,

and the explicit fields `T` and `V` for one odd index are powers of the current `J` of the level `ψ = -1/(ε₂ε₃)`
(`lineT_odd`, `lineV_odd`):

    T = JJ/(2ψ),        V = JJJ/(3ψ²).

These are the images of `T` and `V` in the realization of `W_{1+∞}` in one boson of the level `ψ`, which exists because
the central charge is `1` (`W1Inf.oneBoson`). So this realization, followed by the map of the boson to `J`, is a
homomorphism from `W_{1+∞}` to the algebra of the free fields that maps `J`, `T`, `V` to the explicit fields. It
annihilates the vector `T - JJ/(2ψ)` of weight two, and therefore its kernel is the ideal of the box `(1, 0, 0)`
(`exists_odd_hom`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Line

open VertexAlgebraTools VertexSuperAlgebra LinearOPE GeneratingFunctions W1Infinity.W1Inf IndexCalculus
  IndexCalculus.Poly

/-! ### The powers of `J` -/

section Formulas

local infixr:75 " ⊙ " => Expr.mul (-1)
local prefix:max "∂" => Expr.der
local notation "h" => Expr.gen 1 0 0
local notation "y" => Expr.gen 2 0 0
local notation "x" => Expr.gen 3 0 0
local notation "σ" => Expr.sign (signOf Parity.odd)

/- The next two theorems are computations. The calculus does not know that `yy = 0` and `xx = 0`. So the formulas
contain the products with these factors. -/

private theorem jF_sq : (jF ⊙ jF - (h ⊙ h - (2 * p₂) • h ⊙ y ⊙ x +
    (p₂ * p₂) • (∂y ⊙ x - y ⊙ ∂x + y ⊙ y ⊙ σ (x ⊙ x)))).isZero (lineSig .odd) [] = true := by
  decide +kernel

private theorem jF_cube : ((2 : Poly) • jF ⊙ jF ⊙ jF - ((6 * p₂) • h ⊙ h ⊙ y ⊙ x - (2 : Poly) • h ⊙ h ⊙ h -
    (6 * p₂ * p₂) • h ⊙ (∂y ⊙ x - y ⊙ ∂x + y ⊙ y ⊙ σ (x ⊙ x)) +
    (p₂ * p₂ * p₂) • (∂(∂y) ⊙ x - (4 : Poly) • ∂y ⊙ ∂x + y ⊙ ∂(∂x) +
      ∂y ⊙ y ⊙ ((4 : Poly) • x ⊙ x + (2 : Poly) • σ (x ⊙ x)) -
      y ⊙ y ⊙ ((4 : Poly) • ∂x ⊙ x + (2 : Poly) • σ (∂x ⊙ x - y ⊙ x ⊙ x ⊙ x))))).isZero
        (lineSig .odd) [] = true := by
  decide +kernel

end Formulas

variable {K W : Type*} [Field K] [Algebra ℚ K] [AddCommGroup W] [Module K W] [VertexSuperAlgebra K W]
  {φ : Unit ⊕ (Unit ⊕ Unit) → W}

/- the current `h` and the fermions `y`, `x` -/
local notation "𝔥" => φ (Sum.inl ())
local notation "𝔶" => φ (Sum.inr (Sum.inr ()))
local notation "𝔵" => φ (Sum.inr (Sum.inl ()))

section Powers

variable {ε₂ ε₃ : K} (hφ : HasOPE (linesOPE (fun _ : Unit => Parity.odd) (ε₂ * (ε₂ + ε₃))) φ)
include hφ

/-- The square of the creation operator of a fermion is zero. -/
private theorem square_zero (a : Unit ⊕ Unit) (v : W) :
    prod (𝕜 := K) (-1) (φ (.inr a)) (prod (𝕜 := K) (-1) (φ (.inr a)) v) = 0 := by
  have h1 := hφ.inr.comm_of_eq_zero (a := a) (b := a) rfl (by cases a <;> rfl) rfl
  have h2 := hφ.inr.homog a
  rw [show (pairOPE K fun _ : Unit => Parity.odd).par a = Parity.odd by cases a <;> rfl] at h2
  exact eq_zero_of_eq_neg (R := K) ((super_modes_comm h2 h2 h1 (-1) (-1) v).trans (by simp))

private theorem square_zero_vac (a : Unit ⊕ Unit) : prod (𝕜 := K) (-1) (φ (.inr a)) (φ (.inr a)) = 0 := by
  have e := square_zero hφ a (vac (𝕜 := K))
  rwa [prod_vac_neg_one] at e

/-- `T = JJ/(2ψ)` for one odd index, `ψ = -e`. -/
theorem lineT_odd (ε₁ : K) {e : K} (he : e ≠ 0) : lineT .odd ε₁ ε₂ e 𝔥 𝔶 𝔵 =
    (ratHalf K * (-e)⁻¹) • prod (𝕜 := K) (-1) (lineJ ε₂ e 𝔥 𝔶 𝔵) (lineJ ε₂ e 𝔥 𝔶 𝔵) := by
  have _ : CharZero K := algebraRat.charZero K
  have h1 := lineVal_eq hφ jF_sq
  eval_line [square_zero_vac hφ, smul_zero, map_zero, add_zero] at h1
  have c1 : ratHalf K = 1 / 2 := by simp [ratHalf]
  rw [lineJ_eq hφ, map_smul, map_smul, LinearMap.smul_apply, h1, lineT, sgn_odd, square_zero_vac hφ, c1]
  simp only [map_zero]
  match_scalars <;> field_simp <;> ring

/-- `V = JJJ/(3ψ²)` for one odd index, `ψ = -e`. -/
theorem lineV_odd (ε₁ e : K) : lineV .odd ε₁ ε₂ e 𝔥 𝔶 𝔵 = (ratThird K * (-e)⁻¹ ^ 2) •
    prod (𝕜 := K) (-1) (lineJ ε₂ e 𝔥 𝔶 𝔵) (prod (𝕜 := K) (-1) (lineJ ε₂ e 𝔥 𝔶 𝔵) (lineJ ε₂ e 𝔥 𝔶 𝔵)) := by
  have _ : CharZero K := algebraRat.charZero K
  have h1 := lineVal_eq hφ jF_cube
  eval_line [square_zero_vac hφ, square_zero hφ, smul_zero, map_zero, add_zero, sub_zero, map_sub] at h1
  have c1 : algebraMap ℚ K (1 / 6) = 1 / 6 := by simp
  have c2 : ratHalf K = 1 / 2 := by simp [ratHalf]
  have c3 : ratThird K = 1 / 3 := by simp [ratThird]
  rw [lineJ_eq hφ, lineV, sgn_odd, c1, c2, c3]
  simp only [map_smul, LinearMap.smul_apply, square_zero_vac hφ, square_zero hφ, map_zero, smul_zero, sub_zero,
    add_zero]
  linear_combination (norm := skip) (-(1 / 6) * e) • h1
  match_scalars <;> field_simp <;> ring

end Powers

/-! ### The homomorphism -/

/-- **One odd index.** Let `h` be a current of the level `ε₁ε₂` and `y`, `x` a pair of fermions in a vertex
superalgebra, and let `ε₁ + ε₂ + ε₃ = 0`, `e = 1/(ε₂ε₃)`. There is a homomorphism from `W_{1+∞}(ε₁, ε₂, ψ)`, `ψ = -e`,
that maps `J`, `T`, `V` to the explicit fields `lineJ`, `lineT`, `lineV`. If `|0⟩ ≠ 0`, and `ε₁`, `ε₂` are linearly
independent over `ℚ`, its kernel is the ideal of the box `(1, 0, 0)`. -/
theorem exists_odd_hom {ε₁ ε₂ ε₃ e : K} (hs : ε₁ + ε₂ + ε₃ = 0) (he : e * (ε₂ * ε₃) = 1)
    (hφ : HasOPE (linesOPE (fun _ : Unit => Parity.odd) (-(ε₁ * ε₂))) φ) :
    ∃ f : VertexAlgHom K (W1Inf K ε₁ ε₂ (-e)) (evenPart K W).carrier,
      (f (J ε₁ ε₂ _)).1 = lineJ ε₂ e 𝔥 𝔶 𝔵 ∧ (f (stress ε₁ ε₂ _)).1 = lineT .odd ε₁ ε₂ e 𝔥 𝔶 𝔵 ∧
      (f (spin3 ε₁ ε₂ _)).1 = lineV .odd ε₁ ε₂ e 𝔥 𝔶 𝔵 ∧
      (vac (𝕜 := K) (V := W) ≠ 0 → ∀ hε : LinearIndependent ℚ ![ε₁, ε₂],
        LinearMap.ker f.toLinearMap = boxIdeal hε (-e) ![1, 0, 0]) := by
  rw [show -(ε₁ * ε₂) = ε₂ * (ε₂ + ε₃) by linear_combination -ε₂ * hs] at hφ
  have he0 : e ≠ 0 := left_ne_zero_of_mul_eq_one he
  have h3 : eps₃ ε₁ ε₂ = ε₃ := by unfold eps₃; linear_combination -hs
  have hψ : ε₂ * ε₃ * -e = -1 := by linear_combination -he
  have hc : centralCharge ε₁ ε₂ (-e) = 1 := by
    have e1 := one_sub_centralCharge ε₁ ε₂ (-e)
    rw [h3, hψ, add_neg_cancel, mul_zero, zero_mul] at e1
    exact (sub_eq_zero.mp e1).symm
  have ha : IsCurrent (R := K) (⟨_, lineJ_mem hφ e⟩ : (evenPart K W).carrier) (-e) :=
    isCurrent_of_prod fun n => Subtype.ext ((lineJ_level hφ he n).trans (by rw [sgn_odd, neg_one_mul]; rfl))
  let f := (heisenbergHom ha).comp (oneBoson (neg_ne_zero.mpr he0) hc)
  have f1 : f (J ε₁ ε₂ (-e)) = ⟨_, lineJ_mem hφ e⟩ := by
    rw [hom_comp_apply, oneBoson_J, heisenbergHom_J]
  have f2 : f (stress ε₁ ε₂ (-e)) =
      (ratHalf K * (-e)⁻¹) • prod (𝕜 := K) (-1) (f (J ε₁ ε₂ (-e))) (f (J ε₁ ε₂ (-e))) := by
    rw [f1, hom_comp_apply, oneBoson_stress, map_smul, VertexAlgHom.map_prod, heisenbergHom_J]
  have f3 : f (spin3 ε₁ ε₂ (-e)) = (ratThird K * (-e)⁻¹ ^ 2) • prod (𝕜 := K) (-1) (f (J ε₁ ε₂ (-e)))
      (prod (𝕜 := K) (-1) (f (J ε₁ ε₂ (-e))) (f (J ε₁ ε₂ (-e)))) := by
    rw [f1, hom_comp_apply, oneBoson_spin3, map_smul, VertexAlgHom.map_prod, VertexAlgHom.map_prod, heisenbergHom_J]
  refine ⟨f, congrArg Subtype.val f1, ?_, ?_, fun hv hε => ?_⟩
  · rw [f2, f1, lineT_odd hφ _ he0]
    rfl
  · rw [f3, f1, lineV_odd hφ]
    rfl
  · -- the vector `T - JJ/(2ψ)` lies in the kernel
    have hN : Nontrivial (evenPart K W).carrier := ⟨⟨vac (𝕜 := K), 0, fun e => hv (congrArg Subtype.val e)⟩⟩
    refine ker_eq_boxIdeal f hε ?_ ⟨1, rfl⟩ (x := coStress ε₁ ε₂ (-e)) ?_ ?_ ?_
    · simp only [sigma₃, h3, boxWeight, Matrix.cons_val, Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul]
      linear_combination ε₁ * hψ
    · exact_mod_cast coStress_mem_wt ε₁ ε₂ (-e)
    · exact coStress_ne_zero _ _ _
    · rw [coStress, map_sub, f2, map_smul, VertexAlgHom.map_prod, sub_self]

end W1Infinity.BRST.Line
