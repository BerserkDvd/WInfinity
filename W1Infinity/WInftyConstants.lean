module

public import W1Infinity.WInftyContent
public import W1Infinity.Spin3Norm
public import W1Infinity.VertexAlgebra.SymbolIdentity

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The structure constants of `W_∞`

The algebra `W_∞` at the parameters `(ε₁, ε₂, ψ)` is the member of the universal two-parameter family
of operator products with

* central charge `c - 1 = -1 - σ₂ψ - σ₃²ψ³`;
* `μ = -(8 + 4σ₂ψ + σ₃²ψ³)/(2ψ)`;
* `ρ = 1/(2ψ)`

(`wInftyOPE`). The constant `ρ` is computed from symbols in free bosons, and `μ` from the norm of the
field of spin three.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.VOA W1Infinity.Fock VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact

open MvPolynomial (X C pderiv psum)

namespace W1Inf

/-! ### The constant `ρ` in free bosons -/

section FreeBosons

variable (a b : ℚˣ) (N : ℕ) (hN : ((N : ℚ) * level₃ a b) ≠ 0)

/-- The symbol of a vector of `W_∞` in `N` free bosons. -/
def wSymbol : WInf (a : ℚ) b (Units.mk0 _ hN) →ₗ[ℚ] MvPolynomial (Fin N) ℚ :=
  symbol ∘ₗ (toFock a b N).toLinearMap ∘ₗ (wInfty (a : ℚ) b (Units.mk0 _ hN)).carrier.subtype

/-- Compute the symbol of a commutant state by first taking its finite free-boson image. -/
theorem wSymbol_apply (x : WInf (a : ℚ) b (Units.mk0 _ hN)) :
    wSymbol a b N hN x = symbol (toFock a b N x.1) := rfl

/-- The symbol on the commutant kills translations and zeroth products and respects normal products. -/
theorem wSymbol_symbolMap : SymbolMap (wSymbol a b N hN) where
  map_T x := by
    rw [wSymbol_apply]
    exact (congrArg symbol (VertexAlgHom.map_T (toFock a b N) x.1)).trans (symbol_T _)
  map_mul x y := by
    rw [wSymbol_apply, wSymbol_apply, wSymbol_apply]
    exact (congrArg symbol (VertexAlgHom.map_prod (toFock a b N) (-1) x.1 y.1)).trans
      (symbol_mul _ _)
  map_zero_prod x y := by
    rw [wSymbol_apply]
    refine (congrArg symbol (VertexAlgHom.map_prod (toFock a b N) 0 x.1 y.1)).trans ?_
    rw [(symbol_prod_aux _ _).1 0 le_rfl, ite_eq_right (by norm_num)]

/-- The symbol of the first product is the boson level times the pairing of the two gradients. -/
theorem wSymbol_one (x y : WInf (a : ℚ) b (Units.mk0 _ hN)) :
    wSymbol a b N hN (prod (𝕜 := ℚ) 1 x y) = algebraMap ℚ _ (level₃ a b) *
      ∑ i, pderiv i (wSymbol a b N hN x) * pderiv i (wSymbol a b N hN y) := by
  rw [← Algebra.smul_def]
  exact (congrArg symbol (VertexAlgHom.map_prod (toFock a b N) 1 x.1 y.1)).trans (symbol_one _ _)

/-- The centred variables. -/
def centred (k : Fin N) : MvPolynomial (Fin N) ℚ := X k - C ((N : ℚ)⁻¹) * ∑ j, X j

/-- The Jacobian of centering subtracts the projection onto the diagonal. -/
theorem pderiv_centred (k j : Fin N) : pderiv k (centred N j) =
    (if j = k then 1 else 0) - algebraMap ℚ _ ((N : ℚ)⁻¹) := by
  have h : ∀ i, pderiv k (X i : MvPolynomial (Fin N) ℚ) = if i = k then 1 else 0 := fun i => by
    by_cases h : i = k
    · rw [ite_eq_left h, h, MvPolynomial.pderiv_X_self]
    · rw [ite_eq_right h, MvPolynomial.pderiv_X_of_ne h]
  unfold centred
  rw [map_sub, h, MvPolynomial.pderiv_C_mul, map_sum, Finset.sum_congr rfl fun i _ => h i,
    Finset.sum_ite_eq' Finset.univ k, ite_eq_left (Finset.mem_univ k), mul_one]
  rfl

/-- For the coordinate variables the power sum agrees with `psum`. -/
theorem powSum_X (r : ℕ) : powSum (X : Fin N → MvPolynomial (Fin N) ℚ) r = psum (Fin N) ℚ r := rfl

include hN in
/-- The positive rank cancels its rational inverse in the polynomial ring. -/
theorem card_mul_inv : (N : MvPolynomial (Fin N) ℚ) * C ((N : ℚ)⁻¹) = 1 := by
  have h : (N : ℚ) ≠ 0 := left_ne_zero_of_mul hN
  rw [← map_natCast C, ← map_mul, mul_inv_cancel₀ h, map_one]

include hN in
/-- The centered variables sum to zero. -/
theorem powSum_centred_one : powSum (centred N) 1 = 0 := by
  have h : ∀ k, centred N k ^ 1 = X k - C ((N : ℚ)⁻¹) * ∑ j, X j := fun k => pow_one _
  unfold powSum
  rw [Finset.sum_congr rfl fun k _ => h k, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linear_combination (-∑ j, (X j : MvPolynomial (Fin N) ℚ)) * card_mul_inv a b N hN

include hN in
/-- The second centered power sum subtracts the squared diagonal component. -/
theorem powSum_centred_two : powSum (centred N) 2 =
    psum (Fin N) ℚ 2 - C ((N : ℚ)⁻¹) * psum (Fin N) ℚ 1 ^ 2 := by
  have hS : ∑ j, (X j : MvPolynomial (Fin N) ℚ) = psum (Fin N) ℚ 1 := (MvPolynomial.psum_one _ _).symm
  have e := sum_expand (X : Fin N → MvPolynomial (Fin N) ℚ)
    ((C ((N : ℚ)⁻¹) * psum (Fin N) ℚ 1) ^ 2) (-(2 * (C ((N : ℚ)⁻¹) * psum (Fin N) ℚ 1))) 1 0 0 0 0
  rw [powSum, Finset.sum_congr rfl fun k _ => show centred N k ^ 2 =
    (C ((N : ℚ)⁻¹) * psum (Fin N) ℚ 1) ^ 2 + -(2 * (C ((N : ℚ)⁻¹) * psum (Fin N) ℚ 1)) * X k +
    1 * X k ^ 2 + 0 * X k ^ 3 + 0 * X k ^ 4 + 0 * X k ^ 5 + 0 * X k ^ 6 by
      unfold centred; rw [hS]; ring, e]
  simp only [powSum_X]
  linear_combination (C ((N : ℚ)⁻¹) * psum (Fin N) ℚ 1 ^ 2) * card_mul_inv a b N hN

include hN in
/-- Expand the third centered power sum in the first three ordinary power sums. -/
theorem powSum_centred_three : powSum (centred N) 3 =
    psum (Fin N) ℚ 3 - 3 * C ((N : ℚ)⁻¹) * psum (Fin N) ℚ 1 * psum (Fin N) ℚ 2 +
      2 * C ((N : ℚ)⁻¹) ^ 2 * psum (Fin N) ℚ 1 ^ 3 := by
  have hS : ∑ j, (X j : MvPolynomial (Fin N) ℚ) = psum (Fin N) ℚ 1 := (MvPolynomial.psum_one _ _).symm
  have e := sum_expand (X : Fin N → MvPolynomial (Fin N) ℚ)
    (-(C ((N : ℚ)⁻¹) * psum (Fin N) ℚ 1) ^ 3) (3 * (C ((N : ℚ)⁻¹) * psum (Fin N) ℚ 1) ^ 2)
    (-(3 * (C ((N : ℚ)⁻¹) * psum (Fin N) ℚ 1))) 1 0 0 0
  rw [powSum, Finset.sum_congr rfl fun k _ => show centred N k ^ 3 =
    -(C ((N : ℚ)⁻¹) * psum (Fin N) ℚ 1) ^ 3 + 3 * (C ((N : ℚ)⁻¹) * psum (Fin N) ℚ 1) ^ 2 * X k +
    -(3 * (C ((N : ℚ)⁻¹) * psum (Fin N) ℚ 1)) * X k ^ 2 + 1 * X k ^ 3 + 0 * X k ^ 4 + 0 * X k ^ 5 +
    0 * X k ^ 6 by unfold centred; rw [hS]; ring, e]
  simp only [powSum_X]
  linear_combination (-(C ((N : ℚ)⁻¹) ^ 2 * psum (Fin N) ℚ 1 ^ 3)) * card_mul_inv a b N hN

/-- The symbols of `J`, `T`, `V`. -/
theorem symbol_JTV : symbol (toFock a b N (J (a : ℚ) b _)) = psum (Fin N) ℚ 1 ∧
    symbol (toFock a b N (stress (a : ℚ) b _)) = C (-(a * b / 2 : ℚ)) * psum (Fin N) ℚ 2 ∧
    symbol (toFock a b N (spin3 (a : ℚ) b _)) = C ((a * b : ℚ) ^ 2 / 3) * psum (Fin N) ℚ 3 := by
  refine ⟨?_, ?_, ?_⟩
  · refine (symbol_invGen a b N 0).trans ?_
    rw [MvPolynomial.smul_eq_C_mul, ratInv_rat]; norm_num
  · refine (symbol_invGen a b N 1).trans ?_
    rw [MvPolynomial.smul_eq_C_mul, ratInv_rat]
    congr 2; push_cast; ring
  · refine (symbol_invGen a b N 2).trans ?_
    rw [MvPolynomial.smul_eq_C_mul, ratInv_rat]
    congr 2; push_cast; ring

/-- Express the reciprocal of the finite-rank level using the two roots and the rank. -/
theorem inv_level : ((Units.mk0 _ hN)⁻¹ : ℚˣ).val = -(a * b * (N : ℚ)⁻¹ : ℚ) := by
  have h := mul_level₃ a b
  have h1 : (N : ℚ) ≠ 0 := left_ne_zero_of_mul hN
  have h2 : level₃ a b ≠ 0 := right_ne_zero_of_mul hN
  rw [Units.val_inv_eq_inv_val, Units.val_mk0]
  field_simp
  linear_combination h

/-- The symbol of `T'` is quadratic in the centred variables. -/
theorem wSymbol_wT : wSymbol a b N hN (wT (a : ℚ) b (Units.mk0 _ hN)) =
    algebraMap ℚ _ (-(a * b / 2 : ℚ)) * powSum (centred N) 2 := by
  obtain ⟨h1, h2, -⟩ := symbol_JTV a b N
  have h : wSymbol a b N hN (wT (a : ℚ) b (Units.mk0 _ hN)) =
      symbol (toFock a b N (stress (a : ℚ) b _)) - (half ℚ * ((Units.mk0 _ hN)⁻¹ : ℚˣ).val) •
        (symbol (toFock a b N (J (a : ℚ) b _)) * symbol (toFock a b N (J (a : ℚ) b _))) := by
    rw [← symbol_mul, ← VertexAlgHom.map_prod, ← map_smul, ← map_smul, ← map_sub, ← map_sub]
    rfl
  rw [h, h1, h2, powSum_centred_two a b N hN, inv_level, half_rat, MvPolynomial.smul_eq_C_mul,
    MvPolynomial.algebraMap_eq]
  have e : (1 / 2 * -(a * b * (N : ℚ)⁻¹) : ℚ) = -(a * b / 2) * (N : ℚ)⁻¹ := by ring
  rw [e, map_mul]
  ring

/-- The symbol of `W` is cubic in the centred variables. -/
theorem wSymbol_wW : wSymbol a b N hN (wW (a : ℚ) b (Units.mk0 _ hN)) =
    algebraMap ℚ _ ((a * b : ℚ) ^ 2 / 3) * powSum (centred N) 3 := by
  obtain ⟨h1, -, h3⟩ := symbol_JTV a b N
  have h2 := wSymbol_wT a b N hN
  have h : wSymbol a b N hN (wW (a : ℚ) b (Units.mk0 _ hN)) =
      symbol (toFock a b N (spin3 (a : ℚ) b _)) - (2 * ((Units.mk0 _ hN)⁻¹ : ℚˣ).val) •
        (symbol (toFock a b N (J (a : ℚ) b _)) *
          wSymbol a b N hN (wT (a : ℚ) b (Units.mk0 _ hN))) -
        (third ℚ * ((Units.mk0 _ hN)⁻¹ : ℚˣ).val ^ 2) •
          (symbol (toFock a b N (J (a : ℚ) b _)) * (symbol (toFock a b N (J (a : ℚ) b _)) *
            symbol (toFock a b N (J (a : ℚ) b _)))) := by
    let τ : W1Inf ℚ (a : ℚ) b (N * level₃ a b) := (wT (a : ℚ) b (Units.mk0 _ hN)).1
    refine Eq.trans (show _ = symbol (toFock a b N (spin3 (a : ℚ) b _ -
      (2 * ((Units.mk0 _ hN)⁻¹ : ℚˣ).val) • prod (𝕜 := ℚ) (-1) (J (a : ℚ) b _) τ -
      (third ℚ * ((Units.mk0 _ hN)⁻¹ : ℚˣ).val ^ 2) • prod (𝕜 := ℚ) (-1) (J (a : ℚ) b _)
        (prod (𝕜 := ℚ) (-1) (J (a : ℚ) b _) (J (a : ℚ) b _)))) from rfl) ?_
    rw [map_sub, map_sub, map_sub, map_sub, map_smul, map_smul, map_smul, map_smul,
      VertexAlgHom.map_prod, VertexAlgHom.map_prod, VertexAlgHom.map_prod, symbol_mul, symbol_mul,
      symbol_mul]
    rfl
  rw [h, h1, h2, h3, powSum_centred_two a b N hN, powSum_centred_three a b N hN, inv_level, third_rat,
    MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, MvPolynomial.algebraMap_eq]
  have e1 : (2 * -(a * b * (N : ℚ)⁻¹) : ℚ) = -6 * ((a * b) * (1 / 3)) * (N : ℚ)⁻¹ := by ring
  have e2 : (1 / 3 * (-(a * b * (N : ℚ)⁻¹)) ^ 2 : ℚ) =
    (a * b) * ((a * b) * (1 / 3)) * (N : ℚ)⁻¹ * (N : ℚ)⁻¹ := by ring
  have e3 : ((a * b : ℚ) ^ 2 / 3) = (a * b) * ((a * b) * (1 / 3)) := by ring
  have e4 : (-(a * b / 2) : ℚ) = -((a * b) * (1 / 2)) := by ring
  have e5 : (C (1 / 2) : MvPolynomial (Fin N) ℚ) * 2 = 1 := by
    rw [← map_ofNat C 2, ← map_mul]; norm_num
  rw [e1, e2, e3, e4]
  simp only [map_mul, map_neg, map_ofNat]
  linear_combination (-(3 * C (a : ℚ) ^ 2 * C (b : ℚ) ^ 2 * C (1 / 3) * C ((N : ℚ)⁻¹) *
    psum (Fin N) ℚ 1 * (psum (Fin N) ℚ 2 - C ((N : ℚ)⁻¹) * psum (Fin N) ℚ 1 ^ 2))) * e5

/-- The point `(1, -1, 0, …, 0)`. For `N ≥ 3` the Gram polynomial `P₂P₄ - P₂³/N - P₃²` does not vanish there. -/
def gramWitness (N : ℕ) (k : Fin N) : ℚ := if k.1 = 0 then 1 else if k.1 = 1 then -1 else 0

/-- Only the first two coordinates contribute to a positive power sum at the Gram witness. -/
theorem gramWitness_sum {N : ℕ} (h3 : 3 ≤ N) (r : ℕ) :
    ∑ k, gramWitness N k ^ (r + 1) = 1 + (-1) ^ (r + 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h : ∀ i : Fin n, gramWitness (n + 2) i.succ.succ ^ (r + 1) = 0 := fun i => by
    simp [gramWitness]
  rw [Finset.sum_eq_zero fun i _ => h i]
  simp [gramWitness]

/-- The centered power sums at the Gram witness vanish in odd degree and equal two in positive even degree. -/
theorem eval_powSum {N : ℕ} (h3 : 3 ≤ N) (r : ℕ) :
    MvPolynomial.eval (gramWitness N) (powSum (centred N) (r + 1)) = 1 + (-1) ^ (r + 1) := by
  have h0 : ∑ j, gramWitness N j = 0 := by
    have h := gramWitness_sum h3 0
    simpa using h
  have h : ∀ k, MvPolynomial.eval (gramWitness N) (centred N k) = gramWitness N k := fun k => by
    unfold centred
    rw [map_sub, map_mul, map_sum, MvPolynomial.eval_X, MvPolynomial.eval_C,
      Finset.sum_congr rfl fun j _ => MvPolynomial.eval_X j, h0, mul_zero, sub_zero]
  unfold powSum
  rw [map_sum, Finset.sum_congr rfl fun k _ => by rw [map_pow, h], gramWitness_sum h3]

/-- The constant `ρ` for three or more free bosons: `ρ = 1/(2ψ)`. -/
theorem rho_fock {c μ ρ : ℚ} (h3 : 3 ≤ N) (h : WInfinityOPE ℚ c μ ρ
    (wT (a : ℚ) b (Units.mk0 _ hN)) (wW (a : ℚ) b (Units.mk0 _ hN))) :
    2 * (N * level₃ a b) * ρ = 1 := by
  have hN0 : (N : ℚ) ≠ 0 := left_ne_zero_of_mul hN
  have hp := mul_level₃ a b
  have hid := h.symbol_identity (wSymbol_symbolMap a b N hN)
  simp only [Algebra.smul_def, map_ofNat] at hid
  have key := rho_of_power_sums (x := centred N) (D := fun k => pderiv k) (u := (N : ℚ)⁻¹)
    (pderiv_centred N) (mul_inv_cancel₀ hN0) (powSum_centred_one a b N hN) (ρ := ρ) hp
    (wSymbol_wT a b N hN) (wSymbol_wW a b N hN) (wSymbol_one a b N hN _ _) (wSymbol_one a b N hN _ _)
    (wSymbol_one a b N hN _ _) (wSymbol_one a b N hN _ _) hid
  have key' := congrArg (MvPolynomial.eval (gramWitness N)) key
  have e2 := eval_powSum h3 1
  have e3 := eval_powSum h3 2
  have e4 := eval_powSum h3 3
  norm_num at e2 e3 e4
  rw [map_mul, map_sub, map_sub, map_mul, map_mul, map_pow, map_pow, e2, e3, e4, map_zero,
    MvPolynomial.algebraMap_eq, MvPolynomial.eval_C, MvPolynomial.eval_C] at key'
  have hN3 : (3 : ℚ) ≤ N := by exact_mod_cast h3
  have hG : (2 * 2 - (N : ℚ)⁻¹ * 2 ^ 3 - 0 ^ 2 : ℚ) ≠ 0 := by
    intro h0
    have h1 : (N : ℚ) = 2 := by field_simp at h0; linarith
    rw [h1] at hN3; norm_num at hN3
  have h1 := (mul_eq_zero.mp key').resolve_right hG
  have ha := a.ne_zero
  have hb := b.ne_zero
  have hab : (a * b : ℚ) ≠ 0 := mul_ne_zero ha hb
  -- divide by `16 p⁴`
  have h2 : 2 * ρ + (a * b : ℚ) * (N : ℚ)⁻¹ = 0 := by
    have h4 : (16 * (a * b : ℚ) ^ 4) * (2 * ρ + (a * b : ℚ) * (N : ℚ)⁻¹) = 0 := by
      linear_combination h1
    exact (mul_eq_zero.mp h4).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hab))
  have h5 : (N : ℚ) * (N : ℚ)⁻¹ = 1 := mul_inv_cancel₀ hN0
  linear_combination (N * level₃ a b) * h2 - (a * b * level₃ a b) * h5 - hp

end FreeBosons

end W1Inf

end W1Infinity
