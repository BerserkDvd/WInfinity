module

public import RectangularW.Degenerate.Multiplets
public import RectangularW.Sphere.MiuraOperators

import RectangularW.Degenerate.ExchangeLines
import RectangularW.Degenerate.IrreducibleSpin
import RectangularW.Generation
import VertexAlgebraTools.Modules.ModesOfProducts
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The equation at level one and the translation operator

Let `N` be a module of `W_{1+∞}` with matrix coefficients and at least two matrix indices, and let `D = ε₂⁻¹P₍₀₎` be the
translation operator on `N`. The vectors `w_f` that a degenerate field `φ⁺` of one of the two kinds creates from the
vacuum satisfy (`RectangularW.Degenerate.Multiplets`)

`J^{ab}_n w = 0` for `n > 0`,   `J^{ab}_0 w = -w X^{ab}`,   `𝓔^{ab} w = e D J^{ab}_0 w` for `a ≠ b`,

with the mass `e` and the matrices `X^{ab}` of the kind. The last equation is
`(u₁^{ab})₍₀₎ w = e D J^{ab}_0 w + ε₁ ∑_h J^{ah}_{-1} J^{hb}_0 w`, a linear relation between vectors at level one.

* `hom_eq_zero_of_level_one`: **these equations determine the operator `D` on the vectors `w_f`.** Let `τ` be an
  endomorphism of the module, and let the equations hold with `D + τ` in the place of `D`. Then `τ w_f = 0`.

This is used as follows. A module can have another operator `D'` of translations, with `[D', a₍ₙ₎] = -n a₍ₙ₋₁₎` for all
vectors `a` of the algebra. For example, on a space of functions of `x` with values in a module the operator `D - ∂ₓ`
can have this property. Then `τ = D' - D` commutes with the algebra. If the equations hold for `D'`, then `D' = D` on
the vectors `w_f`, and so on the submodule that they generate. For an application see
`RectangularW.Degenerate.PairExistence`.

*Proof for the second kind*, where `e = ε₂` and `J^{ab}_0 w_f = δ_bf w_a`. Let `T' = ε₂(D + τ)`, `p = ε₃(ε₁c - 1)` and
`v_a = T'w_a + ε₁ ∑_h J^{ah}_{-1}w_h`. The equation at level one is `(u₁^{ab})₍₀₎w_f = δ_bf v_a` for `a ≠ b`. The
commutators with `J^{ab}_0` give `(u₁^{aa})₍₀₎w_f = δ_af v_a + y_f` with vectors `y_f` that do not depend on `a`, and
those with `J^{aa}_1` give `(u₁^{ab})₍₁₎w_f = p δ_bf w_a` for `a ≠ b`. The operator product `u₁^{ab}₍₁₎u₁^{ba}` contains
`-ε₃(u₁^{aa} + u₁^{bb})` and products of entries of `u₀`. Its zero mode, applied to `w_b`, is a combination of products
of the operators above. This gives the equation `2ε₃y_b = 0`, so `y_b = 0`. Then the formula for `P₍₀₎` as a sum over
the diagonal entries of `u₁` says `P₍₀₎w_b = v_b - ε₁ ∑_h J^{bh}_{-1}w_h = T'w_b`. The first kind is the second kind for
the algebra with `ε₂` and `ε₃` exchanged (`exchangeModule`).
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra MatW1Inf
open VertexModule (act)
open Finset (range)

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I] [Fintype I] [Nontrivial I]

/-! ### Commutators of modes of weight one and two -/

section Commutators

variable {ε₁ ε₃ c : R} {N : Type*} [AddCommGroup N] [Module R N] [VertexModule R (MatW1Inf I R ε₁ ε₃ c) N]

/-- The commutator of `J^{aa}_1` with the zero mode of `u₁^{ab}`, `a ≠ b`:
`[J^{aa}_1, (u₁^{ab})₍₀₎] = (u₁^{ab})₍₁₎ + ε₁(ε₁c - 1) J^{ab}_0`. -/
private theorem modeJ_one_act_zero {a b : I} (hab : a ≠ b) (x : N) :
    modeJ ε₁ ε₃ c N a a 1 (act (R := R) 0 (gen ε₁ ε₃ c 1 a b) x) =
      act (R := R) 0 (gen ε₁ ε₃ c 1 a b) (modeJ ε₁ ε₃ c N a a 1 x) + act (R := R) 1 (gen ε₁ ε₃ c 1 a b) x +
        (ε₁ * (ε₁ * c - 1)) • modeJ ε₁ ε₃ c N a b 0 x := by
  have h := VertexModule.comm_formula_nat (R := R) (gen ε₁ ε₃ c 0 a a) (gen ε₁ ε₃ c 1 a b) x 1 0
  have h0 := gen_matrixOPE (I := I) (ε₁ := ε₁) (ε₃ := ε₃) (c := c)
  have h1 := h0.one_succ 0 0 a a a b
  rw [Finset.sum_range_succ, Finset.sum_range_one, Nat.cast_zero, h0.one_zero, h1, dl_ne hab, dl_self] at h
  simp only [Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, one_smul, add_zero, zero_add, sub_zero, sub_self,
    zero_smul, pow_zero, one_mul, mul_zero, mul_one, map_smul, LinearMap.smul_apply, descPoch_succ, descPoch_zero,
    Nat.cast_zero] at h
  rw [modeJ, modeJ, h, smul_smul, mul_comm (ε₁ * c - 1)]
  abel

/-- The commutator of `(u₁^{ba})₍₁₎` with `J^{ap}_{-1}`:
`-δ_bp (u₁^{aa})₍₀₎ + (u₁^{bp})₍₀₎ + (ε₁c - 1) (ε₃ J^{bp}_{-1} + ε₁ δ_ap J^{ba}_{-1})`. -/
private theorem act_one_modeJ (a b p : I) (x : N) :
    act (R := R) 1 (gen ε₁ ε₃ c 1 b a) (modeJ ε₁ ε₃ c N a p (-1) x) =
      modeJ ε₁ ε₃ c N a p (-1) (act (R := R) 1 (gen ε₁ ε₃ c 1 b a) x) -
        dl R b p • act (R := R) 0 (gen ε₁ ε₃ c 1 a a) x + act (R := R) 0 (gen ε₁ ε₃ c 1 b p) x +
          (ε₁ * c - 1) • (ε₃ • modeJ ε₁ ε₃ c N b p (-1) x + (ε₁ * dl R a p) • modeJ ε₁ ε₃ c N b a (-1) x) := by
  have h := VertexModule.comm_formula (R := R) (gen ε₁ ε₃ c 0 a p) (gen ε₁ ε₃ c 1 b a) x (-1) 1
  have h0 := gen_matrixOPE (I := I) (ε₁ := ε₁) (ε₃ := ε₃) (c := c)
  have h1 := h0.one_succ 0 0 a p b a
  have h2 := h0.one_top 1 a p b a
  rw [finiteSum_eq_sum_range (N := 3) fun j hj => by
    rw [h0.one_gt (by omega), map_zero, LinearMap.zero_apply, smul_zero], Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, h2, Nat.cast_zero, h0.one_zero, h1] at h
  simp only [genChoose_zero_right, genChoose_one_right, map_smul, map_sub, map_add, LinearMap.smul_apply,
    LinearMap.sub_apply, LinearMap.add_apply, one_smul, pow_zero, one_mul, descPoch_succ, descPoch_zero, Nat.cast_zero,
    sub_zero, dl_self, mul_one, zero_add, Int.cast_neg, Int.cast_one] at h
  rw [VertexModule.vac_ne _ x (by norm_num), smul_zero, smul_zero, add_zero] at h
  change modeJ ε₁ ε₃ c N a p (-1) _ = act (R := R) 1 _ (modeJ ε₁ ε₃ c N a p (-1) x) + _ at h
  have e1 : act (R := R) (-1 + 1) (gen ε₁ ε₃ c 1 a a) x = act (R := R) 0 (gen ε₁ ε₃ c 1 a a) x := by
    rw [neg_add_cancel]
  have e2 : act (R := R) (-1 + 1) (gen ε₁ ε₃ c 1 b p) x = act (R := R) 0 (gen ε₁ ε₃ c 1 b p) x := by
    rw [neg_add_cancel]
  have e3 (q r : I) : act (R := R) (-1 + 1 - ((1 : ℕ) : ℤ)) (gen ε₁ ε₃ c 0 q r) x = modeJ ε₁ ε₃ c N q r (-1) x := by
    rw [neg_add_cancel, Nat.cast_one, zero_sub]
    rfl
  rw [e1, e2, e3, e3] at h
  linear_combination (norm := module) -h

end Commutators

/-! ### The second kind -/

section SecondKind

variable {ε₁ ε₃ c : R} {N : Type*} [AddCommGroup N] [Module R N] [VertexModule R (MatW1Inf I R ε₁ ε₃ c) N]
  {τ : N →ₗ[R] N} {w v y : I → N}

/-- The equation at level one for the zero modes of the entries of `u₁` off the diagonal:
`(u₁^{ab})₍₀₎ w_f = δ_bf v_a` for `a ≠ b`, with `v_a = P₍₀₎w_a + τw_a + ε₁ ∑_h J^{ah}_{-1}w_h`. -/
private theorem act_zero_of_ne (h1 : ∀ (a b : I) (n : ℤ), 0 < n → ∀ f, modeJ ε₁ ε₃ c N a b n (w f) = 0)
    (h0 : ∀ a b f, modeJ ε₁ ε₃ c N a b 0 (w f) = dl R b f • w a)
    (h2 : ∀ a b : I, a ≠ b → ∀ f, chargeOp ε₁ ε₃ c N a b (w f) =
      dl R b f • (act (R := R) 0 (preStress (I := I) ε₁ ε₃ c) (w a) + τ (w a)))
    (hv : ∀ a, v a = act (R := R) 0 (preStress (I := I) ε₁ ε₃ c) (w a) + τ (w a) +
      ε₁ • ∑ p, modeJ ε₁ ε₃ c N a p (-1) (w p)) {a b : I} (hab : a ≠ b) (f : I) :
    act (R := R) 0 (gen ε₁ ε₃ c 1 a b) (w f) = dl R b f • v a := by
  have e := h2 a b hab f
  rw [chargeOp_of_positive (fun a b n hn => h1 a b n hn f), sub_eq_iff_eq_add] at e
  rw [e, hv]
  simp only [h0, map_smul, ← Finset.smul_sum]
  module

/-- The zero modes of all entries of `u₁`: `(u₁^{ab})₍₀₎ w_f = δ_bf v_a + δ_ab y_f`, where
`y_f = (u₁^{ff})₍₀₎w_f - v_f`. For the diagonal entries one uses the commutators with `J^{ab}_0`. -/
private theorem act_zero_eq (h0 : ∀ a b f, modeJ ε₁ ε₃ c N a b 0 (w f) = dl R b f • w a)
    (h3 : ∀ a b, a ≠ b → ∀ f, act (R := R) 0 (gen ε₁ ε₃ c 1 a b) (w f) = dl R b f • v a)
    (hy : ∀ f, y f = act (R := R) 0 (gen ε₁ ε₃ c 1 f f) (w f) - v f) (a b f : I) :
    act (R := R) 0 (gen ε₁ ε₃ c 1 a b) (w f) = dl R b f • v a + dl R a b • y f := by
  by_cases hab : a = b
  · subst hab
    by_cases haf : a = f
    · subst haf
      simp only [hy, dl_self, one_smul, add_sub_cancel]
    · have e := act_prod_zero (R := R) (gen ε₁ ε₃ c 0 a f) (gen ε₁ ε₃ c 1 f a) 0 (w f)
      rw [gen_matrixOPE.one_zero, dl_self, dl_self, one_smul, one_smul, map_sub, LinearMap.sub_apply,
        h3 f a (Ne.symm haf), dl_ne haf, zero_smul, map_zero, zero_sub] at e
      change _ = -act (R := R) 0 _ (modeJ ε₁ ε₃ c N a f 0 (w f)) at e
      rw [h0, dl_self, one_smul, h3 f a (Ne.symm haf), dl_self, one_smul, sub_eq_iff_eq_add] at e
      rw [e, dl_ne haf, dl_self, hy]
      module
  · rw [h3 a b hab, dl_ne hab, zero_smul, add_zero]

/-- The first modes of the entries of `u₁` off the diagonal: `(u₁^{ab})₍₁₎ w_f = ε₃(ε₁c - 1) δ_bf w_a` for `a ≠ b`. One
uses the commutators with `J^{aa}_1`. -/
private theorem act_one_of_ne (hτ : VertexModule.IsHom R (MatW1Inf I R ε₁ ε₃ c) τ)
    (h1 : ∀ (a b : I) (n : ℤ), 0 < n → ∀ f, modeJ ε₁ ε₃ c N a b n (w f) = 0)
    (h0 : ∀ a b f, modeJ ε₁ ε₃ c N a b 0 (w f) = dl R b f • w a)
    (hv : ∀ a, v a = act (R := R) 0 (preStress (I := I) ε₁ ε₃ c) (w a) + τ (w a) +
      ε₁ • ∑ p, modeJ ε₁ ε₃ c N a p (-1) (w p))
    (h3 : ∀ a b, a ≠ b → ∀ f, act (R := R) 0 (gen ε₁ ε₃ c 1 a b) (w f) = dl R b f • v a) {a b : I} (hab : a ≠ b)
    (f : I) : act (R := R) 1 (gen ε₁ ε₃ c 1 a b) (w f) = (dl R b f * (ε₃ * (ε₁ * c - 1))) • w a := by
  have e1 : modeJ ε₁ ε₃ c N a a 1 (act (R := R) 0 (preStress (I := I) ε₁ ε₃ c) (w a)) = eps₂ I ε₁ ε₃ • w a := by
    have e := act_preStress_act (gen ε₁ ε₃ c 0 a a) 1 (w a)
    rw [show act (R := R) 1 (gen ε₁ ε₃ c 0 a a) (w a) = 0 from h1 a a 1 one_pos a, map_zero, Int.cast_one, one_mul,
      sub_self] at e
    refine (sub_eq_zero.mp e.symm).trans (congrArg _ ((h0 a a a).trans ?_))
    rw [dl_self, one_smul]
  have e2 : modeJ ε₁ ε₃ c N a a 1 (τ (w a)) = 0 := by
    rw [modeJ, ← hτ]
    change τ (modeJ ε₁ ε₃ c N a a 1 (w a)) = _
    rw [h1 a a 1 one_pos, map_zero]
  have e3 (p : I) : modeJ ε₁ ε₃ c N a a 1 (modeJ ε₁ ε₃ c N a p (-1) (w p)) =
      w a - dl R a p • w p + dl R a p • (c * (ε₃ + ε₁)) • w p := by
    rw [modeJ_modeJ, h1 a a 1 one_pos, map_zero, zero_add, ite_eq_left (by norm_num), dl_self,
      show (1 : ℤ) + -1 = 0 by norm_num, h0, h0, dl_self, one_smul]
    by_cases hp : a = p
    · subst hp
      simp only [dl_self]
      push_cast
      module
    · simp only [dl_ne hp]
      module
  have e4 : modeJ ε₁ ε₃ c N a a 1 (v a) = ((ε₁ + ε₃) * (ε₁ * c - 1)) • w a := by
    simp only [hv, map_add, map_smul, map_sum, e1, e2, e3, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      sum_dl_smul, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul R, eps₂]
    module
  have e := modeJ_one_act_zero (ε₁ := ε₁) (ε₃ := ε₃) (c := c) hab (w f)
  rw [h3 a b hab, map_smul, e4, h1 a a 1 one_pos, map_zero, zero_add, h0] at e
  linear_combination (norm := module) -e

/-- The first modes of `u₁^{ba}`, `a ≠ b`, on the vector `v_a`. -/
private theorem act_one_level_one (hτ : VertexModule.IsHom R (MatW1Inf I R ε₁ ε₃ c) τ)
    (hv : ∀ a, v a = act (R := R) 0 (preStress (I := I) ε₁ ε₃ c) (w a) + τ (w a) +
      ε₁ • ∑ p, modeJ ε₁ ε₃ c N a p (-1) (w p))
    (h4 : ∀ a b f, act (R := R) 0 (gen ε₁ ε₃ c 1 a b) (w f) = dl R b f • v a + dl R a b • y f)
    (h5 : ∀ a b, a ≠ b → ∀ f, act (R := R) 1 (gen ε₁ ε₃ c 1 a b) (w f) = (dl R b f * (ε₃ * (ε₁ * c - 1))) • w a)
    {a b : I} (hab : a ≠ b) : act (R := R) 1 (gen ε₁ ε₃ c 1 b a) (v a) = (ε₃ * (ε₁ * c - 1) - ε₃) • v b +
      (ε₁ * (ε₃ * (ε₁ * c - 1))) • modeJ ε₁ ε₃ c N a a (-1) (w b) +
        (ε₁ ^ 2 * (ε₁ * c - 1)) • modeJ ε₁ ε₃ c N b a (-1) (w a) := by
  have e1 : act (R := R) 1 (gen ε₁ ε₃ c 1 b a) (act (R := R) 0 (preStress (I := I) ε₁ ε₃ c) (w a)) =
      (ε₃ * (ε₁ * c - 1)) • act (R := R) 0 (preStress (I := I) ε₁ ε₃ c) (w b) + eps₂ I ε₁ ε₃ • v b := by
    have e := act_preStress_act (gen ε₁ ε₃ c 1 b a) 1 (w a)
    rw [Int.cast_one, one_mul, sub_self, h5 b a hab.symm, h4, dl_self, dl_ne hab.symm, one_mul, one_smul, zero_smul,
      add_zero, map_smul] at e
    exact sub_eq_iff_eq_add.mp e.symm
  have e2 : act (R := R) 1 (gen ε₁ ε₃ c 1 b a) (τ (w a)) = (ε₃ * (ε₁ * c - 1)) • τ (w b) := by
    rw [← hτ, h5 b a hab.symm, dl_self, one_mul, map_smul]
  have e3 (p : I) : act (R := R) 1 (gen ε₁ ε₃ c 1 b a) (modeJ ε₁ ε₃ c N a p (-1) (w p)) =
      dl R a p • (ε₃ * (ε₁ * c - 1)) • modeJ ε₁ ε₃ c N a p (-1) (w b) - dl R b p • (dl R a p • v a + y p) +
        (v b + dl R b p • y p) + (ε₃ * (ε₁ * c - 1)) • modeJ ε₁ ε₃ c N b p (-1) (w p) +
          dl R a p • (ε₁ * (ε₁ * c - 1)) • modeJ ε₁ ε₃ c N b a (-1) (w p) := by
    rw [act_one_modeJ, h5 b a hab.symm, h4, h4, dl_self, dl_self, map_smul]
    module
  rw [hv a]
  simp only [map_add, map_smul, map_sum, e1, e2, e3, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    sum_dl_smul, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul R, dl_ne hab, zero_smul,
    ← Finset.smul_sum]
  simp only [hv b, eps₂]
  module

/-- **The vectors `y_b` vanish**, if `ε₃` is invertible: the zero mode of the operator product `u₁^{ab}₍₁₎u₁^{ba}`,
`a ≠ b`, applied to `w_b`, gives the equation `2ε₃ y_b = 0`. -/
private theorem diagonal_eq_zero (hε₃ : IsUnit ε₃)
    (h1 : ∀ (a b : I) (n : ℤ), 0 < n → ∀ f, modeJ ε₁ ε₃ c N a b n (w f) = 0)
    (h0 : ∀ a b f, modeJ ε₁ ε₃ c N a b 0 (w f) = dl R b f • w a)
    (h4 : ∀ a b f, act (R := R) 0 (gen ε₁ ε₃ c 1 a b) (w f) = dl R b f • v a + dl R a b • y f)
    (h5 : ∀ a b, a ≠ b → ∀ f, act (R := R) 1 (gen ε₁ ε₃ c 1 a b) (w f) = (dl R b f * (ε₃ * (ε₁ * c - 1))) • w a)
    (h6 : ∀ a b, a ≠ b → act (R := R) 1 (gen ε₁ ε₃ c 1 b a) (v a) = (ε₃ * (ε₁ * c - 1) - ε₃) • v b +
      (ε₁ * (ε₃ * (ε₁ * c - 1))) • modeJ ε₁ ε₃ c N a a (-1) (w b) +
        (ε₁ ^ 2 * (ε₁ * c - 1)) • modeJ ε₁ ε₃ c N b a (-1) (w a)) (b : I) : y b = 0 := by
  obtain ⟨a, hab⟩ := exists_ne b
  have e1 := act_zero_prod_one (R := R) (gen ε₁ ε₃ c 1 a b) (gen ε₁ ε₃ c 1 b a) (w b)
  have e2 := (gen_spinTwoOPE (I := I) (ε₁ := ε₁) (ε₃ := ε₃) (c := c)).two_one 1 a b b a
  have e3 (p r p' r' : I) : act (R := R) 0 (prod (𝕜 := R) (-1) (gen ε₁ ε₃ c 0 p r) (gen ε₁ ε₃ c 0 p' r')) (w b) =
      modeJ ε₁ ε₃ c N p r (-1) (modeJ ε₁ ε₃ c N p' r' 0 (w b)) +
        modeJ ε₁ ε₃ c N p' r' (-1) (modeJ ε₁ ε₃ c N p r 0 (w b)) :=
    act_zero_normal_of_positive (fun n hn => h1 p r n hn b) fun n hn => h1 p' r' n hn b
  have e4 (p r : I) : act (R := R) 0 (prod (𝕜 := R) (-2) (gen ε₁ ε₃ c 0 p r) (vac (𝕜 := R))) (w b) = 0 := by
    rw [prod_neg_two_vac, act_zero_T]
  have e5 : descPoch (ε₁ * c - 1) 1 = ε₁ * c - 1 := by
    rw [descPoch_succ, descPoch_zero, Nat.cast_zero, sub_zero, one_mul]
  -- the commutators of the modes
  rw [h5 a b hab, h5 b a hab.symm] at e1
  simp only [h4, dl_self, dl_ne hab, dl_ne hab.symm, zero_smul, zero_mul, one_mul, one_smul, add_zero, map_zero,
    map_smul, h6 a b hab] at e1
  -- the operator product
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Finset.sum_range_one] at e2
  simp only [ite_true, zero_mul, zero_smul, zero_add, one_ne_zero, ite_false, Nat.sub_self, pow_zero, one_mul,
    Nat.cast_one, dl_self, dl_ne hab, dl_ne hab.symm, mul_zero, mul_one, sub_zero, e5,
    show (1 + 1 : ℕ) = 2 from rfl, Nat.cast_ofNat] at e2
  rw [e2] at e1
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, e3, e4, h0,
    dl_self, dl_ne hab, one_smul, zero_smul, map_zero, smul_zero, add_zero, zero_add, h4] at e1
  have e6 : (2 * ε₃) • y b = 0 := by linear_combination (norm := module) -e1
  have e7 : IsUnit (((2 : ℕ) : R) * ε₃) := (isUnit_natCast_of_pos (by norm_num)).mul hε₃
  exact e7.smul_eq_zero.mp (by rwa [Nat.cast_ofNat])

/-- The statement for the second kind, see `hom_eq_zero_of_level_one`. -/
private theorem hom_eq_zero_secondKind (hτ : VertexModule.IsHom R (MatW1Inf I R ε₁ ε₃ c) τ)
    (h1 : ∀ (a b : I) (n : ℤ), 0 < n → ∀ f, modeJ ε₁ ε₃ c N a b n (w f) = 0)
    (h0 : ∀ a b f, modeJ ε₁ ε₃ c N a b 0 (w f) = dl R b f • w a)
    (h2 : ∀ a b : I, a ≠ b → ∀ f, chargeOp ε₁ ε₃ c N a b (w f) =
      dl R b f • (act (R := R) 0 (preStress (I := I) ε₁ ε₃ c) (w a) + τ (w a))) (hε₃ : IsUnit ε₃) (f : I) :
    τ (w f) = 0 := by
  obtain ⟨v, hv⟩ : ∃ v : I → N, ∀ a, v a = act (R := R) 0 (preStress (I := I) ε₁ ε₃ c) (w a) + τ (w a) +
    ε₁ • ∑ p, modeJ ε₁ ε₃ c N a p (-1) (w p) := ⟨_, fun a => rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : I → N, ∀ f, y f = act (R := R) 0 (gen ε₁ ε₃ c 1 f f) (w f) - v f := ⟨_, fun f => rfl⟩
  have h3 := fun a b hab => act_zero_of_ne h1 h0 h2 hv (a := a) (b := b) hab
  have h4 := act_zero_eq h0 h3 hy
  have h5 := fun a b hab => act_one_of_ne hτ h1 h0 hv h3 (a := a) (b := b) hab
  have h6 := diagonal_eq_zero hε₃ h1 h0 h4 h5 fun a b hab => act_one_level_one hτ hv h4 h5 hab
  -- the operator `P₍₀₎` as a sum over the diagonal entries of `u₁`
  have e := act_preStress_zero (ε₁ := ε₁) (ε₃ := ε₃) (c := c) fun a b n hn => h1 a b n hn f
  simp only [h4, h6, h0, smul_zero, add_zero, map_smul, sum_dl_smul'] at e
  rw [Finset.sum_comm] at e
  simp only [sum_dl_smul', hv] at e
  linear_combination (norm := module) -e

end SecondKind

/-! ### Both kinds -/

section Kinds

variable {ε₁ : R} {ε₂ ε₃ : Rˣ} {c : R} {N : Type*} [AddCommGroup N] [Module R N]

/-- The statement for the second kind, in terms of the operator `D = ε₂⁻¹P₍₀₎`. -/
private theorem hom_eq_zero_false [VertexModule R (MatW1Inf I R ε₁ (ε₃ : R) c) N] {τ : N →ₗ[R] N}
    (hτ : VertexModule.IsHom R (MatW1Inf I R ε₁ (ε₃ : R) c) τ) {w : I → N}
    (h1 : ∀ (a b : I) (n : ℤ), 0 < n → ∀ f, modeJ ε₁ (ε₃ : R) c N a b n (w f) = 0)
    (h0 : ∀ a b f, modeJ ε₁ (ε₃ : R) c N a b 0 (w f) = dl R b f • w a)
    (h2 : ∀ a b : I, a ≠ b → ∀ f, chargeOp ε₁ (ε₃ : R) c N a b (w f) =
      (ε₂ : R) • (translationOp (I := I) ε₁ ε₂ (ε₃ : R) c N (modeJ ε₁ (ε₃ : R) c N a b 0 (w f)) +
        τ (modeJ ε₁ (ε₃ : R) c N a b 0 (w f)))) (f : I) : τ (w f) = 0 := by
  refine ε₂.isUnit.smul_eq_zero.mp (hom_eq_zero_secondKind (τ := (ε₂ : R) • τ) (fun n a x => ?_) h1 h0
    (fun a b hab f => ?_) ε₃.isUnit f)
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, hτ, map_smul]
  · rw [h2 a b hab, h0, map_smul, map_smul, ← smul_translationOp (ε₂ := ε₂), LinearMap.smul_apply]
    module

/-- **The equation at level one determines the translation.** Let `D = ε₂⁻¹P₍₀₎` be the translation operator on a module
`N`, and let `τ` be an endomorphism of the module. Suppose that the vectors `w_f`, `f ∈ I`, satisfy the conditions for
the vectors that a degenerate field `φ⁺` of the kind `k` creates from the vacuum, but with `D + τ` in the place of `D`:

`J^{ab}_n w = 0` for `n > 0`,   `J^{ab}_0 w = -w X^{ab}`,   `𝓔^{ab} w = e (D + τ) J^{ab}_0 w` for `a ≠ b`.

Then `τ w_f = 0`. So the vectors are a multiplet of `φ⁺`. -/
theorem hom_eq_zero_of_level_one (hε : (Fintype.card I : R) * ε₁ + ε₂ + ε₃ = 0) (k : Bool)
    [VertexModule R (MatW1Inf I R ε₁ (ε₃ : R) c) N] {τ : N →ₗ[R] N}
    (hτ : VertexModule.IsHom R (MatW1Inf I R ε₁ (ε₃ : R) c) τ) {w : I → N}
    (h1 : ∀ (a b : I) (n : ℤ), 0 < n → ∀ f, modeJ ε₁ (ε₃ : R) c N a b n (w f) = 0)
    (h0 : ∀ a b f, modeJ ε₁ (ε₃ : R) c N a b 0 (w f) = -∑ g, kindData k (kindShift ε₁ ε₃ k) a b g f • w g)
    (h2 : ∀ a b : I, a ≠ b → ∀ f, chargeOp ε₁ (ε₃ : R) c N a b (w f) =
      (kindMass ε₂ ε₃ k : R) • (translationOp (I := I) ε₁ ε₂ (ε₃ : R) c N (modeJ ε₁ (ε₃ : R) c N a b 0 (w f)) +
        τ (modeJ ε₁ (ε₃ : R) c N a b 0 (w f)))) (f : I) : τ (w f) = 0 := by
  cases k with
  | false =>
    refine hom_eq_zero_false hτ h1 (fun a b f => ?_) h2 f
    rw [h0, sum_kindData_false', kindShift, ite_eq_right Bool.false_ne_true, zero_mul, zero_smul, add_zero, neg_neg]
  | true =>
    -- the first kind is the second kind for the algebra with `ε₂` and `ε₃` exchanged
    have hε' : (Fintype.card I : R) * ε₁ + ε₃ + ε₂ = 0 := by linear_combination hε
    have hc : (ε₂ : R) * ((ε₂⁻¹ : Rˣ) * (ε₃ * c)) = ε₃ * c := Units.mul_inv_cancel_left ε₂ (ε₃ * c)
    let inst := exchangeModule hε' hc (M := N)
    have e1 (a b f : I) : modeJ ε₁ (ε₃ : R) c N a b 0 (w f) =
        -(dl R a f • w b + (ε₁ * (ε₃⁻¹ : Rˣ) * dl R a b) • w f) := by
      rw [h0, sum_kindData_true', kindShift, ite_eq_left rfl]
    have hτ' : VertexModule.IsHom R (MatW1Inf I R ε₁ (ε₂ : R) ((ε₂⁻¹ : Rˣ) * (ε₃ * c))) τ := fun n a x =>
      hτ n (dualConjHom I (κ := ε₁ * (ε₂⁻¹ : Rˣ)) (Units.inv_mul_cancel_right _ _) ε₂.isUnit hε' hc a) x
    refine hom_eq_zero_false (ε₂ := ε₃) hτ' (fun a b n hn f => ?_) (fun a b f => ?_) (fun a b hab f => ?_) f
    · simp only [modeJ_exchangeModule hε' hc, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.sum_apply, h1 _ _ n hn, Finset.sum_const_zero, smul_zero, add_zero, neg_zero]
    · have e2 : ε₁ * (ε₃⁻¹ : Rˣ) + ε₁ * (ε₂⁻¹ : Rˣ) + Fintype.card I * (ε₁ * (ε₃⁻¹ : Rˣ)) * (ε₁ * (ε₂⁻¹ : Rˣ)) = 0 := by
        refine ε₃.isUnit.mul_left_cancel (ε₂.isUnit.mul_left_cancel ?_)
        linear_combination ε₁ * hε + (ε₂ * ε₁ + Fintype.card I * ε₁ ^ 2 * (ε₂ * (ε₂⁻¹ : Rˣ))) * ε₃.mul_inv +
          (ε₃ * ε₁ + Fintype.card I * ε₁ ^ 2) * ε₂.mul_inv
      simp only [modeJ_exchangeModule hε' hc, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.sum_apply, e1, dl_self, mul_one, Finset.sum_neg_distrib, Finset.sum_add_distrib, sum_dl_smul',
        Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul R]
      linear_combination (norm := module) (dl R b a * e2) • w f
    · rw [chargeOp_exchangeModule hε' hc hab, h2 b a hab.symm, translationOp_exchangeModule hε' hc]
      simp only [modeJ_exchangeModule hε' hc, LinearMap.neg_apply, dl_ne hab.symm, mul_zero, zero_smul, add_zero,
        map_neg, kindMass, ite_true]
      module

end Kinds

end RectangularW
