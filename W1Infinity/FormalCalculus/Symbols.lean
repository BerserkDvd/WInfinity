module

public import W1Infinity.FormalCalculus.LaurentOperators
public import W1Infinity.Yangian.Commutator
public import W1Infinity.VertexAlgebra.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Multiplication of symbols from the right

A Miura operator is a series `∑ₛ cₛ(x) (a∂)^(λ-s)`, and functions of `x` and derivatives act on it from both sides.
The multiplication from the left is simple. This file describes the multiplication from the right by the operators `Z`
on the space `H` of the coefficients. Let `δ` be the derivative, and write `p` for `a∂`. From `p Z = Z p + a [δ, Z]`
one gets

`p^(λ-s) Z = ∑ₖ C(λ-s, k) aᵏ (ad δ)ᵏ(Z) p^(λ-s-k)`.

So the multiplication by `Z` from the right maps the coefficients `cₛ` to `∑ₖ aᵏ C(λ-s+k, k) (ad δ)ᵏ(Z) cₛ₋ₖ`
(`symbolHom`). **This is a homomorphism of algebras in `Z`**, by the Leibniz rule for `ad δ` and the identity
`C(λ-s+k, k) C(λ-s+n, n-k) = C(λ-s+n, n) C(n, k)`. Its commutator with the multiplication by `p` is `-a` times the
multiplication by `[δ, Z]` from the right (`lie_mulX_symbolHom`).

The symbols are Laurent series in `p⁻¹` with coefficients in `H`, and `H` is an arbitrary module.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.FormalCalculus

open Yangian
open W1Infinity.VOA
open W1Infinity.Algebra hiding invFact
open Finset (range)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- `C(x+k, k) C(x+n, n-k) = C(x+n, n) C(n, k)` for `k ≤ n`. -/
theorem genChoose_mul_genChoose (x : R) {n k : ℕ} (hk : k ≤ n) :
    genChoose (x + k) k * genChoose (x + n) (n - k) = genChoose (x + n) n * (n.choose k : R) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hk
  have e1 := descPoch_add_nat (x + ((k + l : ℕ) : R)) l k
  have e2 : invFact R (k + l) * ((k + l).choose k : R) = invFact R k * invFact R (k + l - k) :=
    invFact_mul_choose R (Nat.le_add_right k l)
  rw [show x + ((k + l : ℕ) : R) - l = x + k by push_cast; ring, add_comm l k] at e1
  rw [Nat.add_sub_cancel_left] at e2 ⊢
  rw [← invFact_mul_descPoch, ← invFact_mul_descPoch, ← invFact_mul_descPoch, e1]
  linear_combination (-(descPoch (x + ((k + l : ℕ) : R)) l * descPoch (x + (k : R)) k)) * e2

/-- Pascal's rule: `C(x+k+1, k+1) = C(x+k, k+1) + C(x+k, k)`. -/
theorem genChoose_pascal (x : R) (k : ℕ) :
    genChoose (x + (k + 1 : ℕ)) (k + 1) = genChoose (x + k) (k + 1) + genChoose (x + k) k := by
  have e1 := descPoch_succ_left (x + (k + 1 : ℕ)) k
  have e2 := descPoch_succ (x + (k : R)) k
  have e3 := invFact_succ_mul (𝕜 := R) k
  rw [show x + ((k + 1 : ℕ) : R) - 1 = x + k by push_cast; ring] at e1
  rw [← invFact_mul_descPoch, ← invFact_mul_descPoch, ← invFact_mul_descPoch, e1, e2]
  push_cast at e3 ⊢
  linear_combination descPoch (x + (k : R)) k * e3

omit [Algebra ℚ R] in
/-- `(ad ∂)ᵏ(xⁿ) = n(n-1)⋯(n-k+1) xⁿ⁻ᵏ`. -/
theorem adIter_derivX_mulX {Y : Type*} [AddCommGroup Y] [Module R Y] (s : R) (n : ℤ) (k : ℕ) :
    adIter (derivX s : Module.End R (HahnSeries ℤ Y)) k (mulX n) = descPoch (n : R) k • mulX (n - k) := by
  induction k with
  | zero => rw [adIter, descPoch_zero, one_smul, Nat.cast_zero, sub_zero]
  | succ k ih =>
    rw [adIter, ih, laurent_lie_smul, Ring.lie_def, derivX_mul_mulX, add_sub_cancel_left, smul_smul, descPoch_succ,
      Nat.cast_succ, sub_sub]
    push_cast
    rfl

section Hom

variable {H : Type*} [AddCommGroup H] [Module R H]

/-- The coefficients of the operator `symbolHom a lam δ Z`. -/
def symbolCoeff (a lam : R) (δ Z : Module.End R H) (s : ℤ) (k : ℕ) : Module.End R H :=
  (a ^ k * genChoose (lam - s + k) k) • adIter δ k Z

/-- **The multiplication of symbols from the right.** Let `δ` be an operator on `H`, and let `p` be a formal symbol with
`p Z - Z p = a [δ, Z]` for all operators `Z` on `H`. For the series `∑ₛ cₛ p^(λ-s)` with coefficients `cₛ` the
multiplication by `Z` from the right is `∑ₛ cₛ p^(λ-s) Z = ∑ₛ ∑ₖ C(λ-s, k) aᵏ (ad δ)ᵏ(Z) cₛ p^(λ-s-k)`. This is a
homomorphism of algebras in `Z`. -/
def symbolHom (a lam : R) (δ : Module.End R H) : Module.End R H →ₐ[R] Module.End R (HahnSeries ℤ H) :=
  AlgHom.ofLinearMap
    { toFun := fun Z => triangularOp (symbolCoeff a lam δ Z)
      map_add' := fun Z W => by
        rw [← map_add]
        congr 1
        funext s k
        simp only [symbolCoeff, adIter_add, smul_add, Pi.add_apply]
      map_smul' := fun c Z => by
        rw [RingHom.id_apply, ← map_smul]
        congr 1
        funext s k
        simp only [symbolCoeff, adIter_smul, Pi.smul_apply, smul_comm c] }
    (by
      refine laurent_hom_ext fun Ψ i => ?_
      obtain ⟨K, hK⟩ := exists_coeff_eq_zero Ψ
      have h1 : i < K + (1 + (i - K + 1).toNat : ℕ) := by push_cast; omega
      change (triangularOp (symbolCoeff a lam δ 1) Ψ).coeff i = Ψ.coeff i
      rw [coeff_triangularOp _ hK h1, Finset.sum_eq_single 0 (fun k _ hk => ?_) fun h => absurd
        (Finset.mem_range.mpr (by omega)) h]
      · simp [symbolCoeff, adIter, genChoose_zero_right]
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
        have e : ⁅δ, (1 : Module.End R H)⁆ = 0 := by rw [Ring.lie_def, mul_one, one_mul, sub_self]
        rw [symbolCoeff, Nat.succ_eq_add_one, adIter_succ', e, adIter_zero_right, smul_zero, LinearMap.zero_apply])
    fun Z W => by
      change triangularOp (symbolCoeff a lam δ (Z * W)) =
        triangularOp (symbolCoeff a lam δ Z) * triangularOp (symbolCoeff a lam δ W)
      rw [triangularOp_mul]
      congr 1
      funext s n
      rw [symbolCoeff, adIter_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have e := genChoose_mul_genChoose (lam - (s : R)) hk'
      have e2 : lam - ((s - (k : ℤ) : ℤ) : R) + ((n - k : ℕ) : R) = lam - s + n := by
        push_cast [hk']
        ring
      rw [symbolCoeff, symbolCoeff, e2, smul_mul_smul_comm, ← Nat.cast_smul_eq_nsmul R, smul_smul]
      congr 1
      have e3 : a ^ n = a ^ k * a ^ (n - k) := by rw [← pow_add, Nat.add_sub_cancel' hk']
      rw [e3]
      linear_combination (-(a ^ k * a ^ (n - k))) * e

/-- The value of `symbolHom`. -/
theorem symbolHom_apply (a lam : R) (δ Z : Module.End R H) :
    symbolHom a lam δ Z = triangularOp (symbolCoeff a lam δ Z) := rfl

/-- An operator that commutes with `δ` commutes with `p`, and so its multiplication from the right is `mapCoeff`. -/
theorem symbolHom_of_commute (a lam : R) {δ Z : Module.End R H} (h : ⁅δ, Z⁆ = 0) :
    symbolHom a lam δ Z = mapCoeff Z := laurent_hom_ext fun Ψ i => by
  obtain ⟨K, hK⟩ := exists_coeff_eq_zero Ψ
  have h1 : i < K + (1 + (i - K + 1).toNat : ℕ) := by push_cast; omega
  rw [symbolHom_apply, coeff_triangularOp _ hK h1, Finset.sum_eq_single 0 (fun k _ hk => ?_) fun h => absurd
    (Finset.mem_range.mpr (by omega)) h]
  · simp [symbolCoeff, adIter, genChoose_zero_right]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [symbolCoeff, Nat.succ_eq_add_one, adIter_succ', h, adIter_zero_right, smul_zero, LinearMap.zero_apply]

/-- The commutator of the multiplication by `p` with the multiplication by `Z` from the right. Here `mulX (-1)` maps
`∑ₛ cₛ p^(λ-s)` to `∑ₛ cₛ p^(λ-s+1)`. -/
theorem lie_mulX_symbolHom (a lam : R) (δ Z : Module.End R H) :
    ⁅(mulX (-1) : Module.End R (HahnSeries ℤ H)), symbolHom a lam δ Z⁆ = -(a • symbolHom a lam δ ⁅δ, Z⁆) :=
  laurent_hom_ext fun Ψ i => by
    obtain ⟨K, hK⟩ := exists_coeff_eq_zero Ψ
    have h1 : i < K + (i - K + 1).toNat := by omega
    generalize (i - K + 1).toNat = k at h1
    rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, HahnSeries.coeff_sub, coeff_mulX,
      LinearMap.neg_apply, LinearMap.smul_apply, HahnSeries.coeff_neg, HahnSeries.coeff_smul, symbolHom_apply,
      symbolHom_apply, coeff_triangularOp _ hK (k := k + 1) (by push_cast; omega), coeff_triangularOp _ hK h1,
      coeff_triangularOp _ (K := K - 1) (fun j hj => by rw [coeff_mulX, hK _ (by omega)]) (k := k + 1)
        (by push_cast; omega), ← Finset.sum_sub_distrib, Finset.sum_range_succ', Finset.smul_sum,
      ← Finset.sum_neg_distrib]
    have e0 : symbolCoeff a lam δ Z (i - -1) 0 (Ψ.coeff (i - -1 - ((0 : ℕ) : ℤ))) -
        symbolCoeff a lam δ Z i 0 ((mulX (R := R) (-1) Ψ).coeff (i - ((0 : ℕ) : ℤ))) = 0 := by
      simp only [symbolCoeff, genChoose_zero_right, coeff_mulX, Nat.cast_zero, sub_zero, sub_self]
    rw [e0, add_zero]
    refine Finset.sum_congr rfl fun m _ => ?_
    have e := genChoose_pascal (lam - (i : R)) m
    simp only [symbolCoeff, coeff_mulX, LinearMap.smul_apply, adIter_succ']
    rw [show i - -1 - ((m + 1 : ℕ) : ℤ) = i - m by push_cast; ring,
      show i - ((m + 1 : ℕ) : ℤ) - -1 = i - m by push_cast; ring]
    push_cast at e ⊢
    rw [show lam - ((i : R) - -1) + ((m : R) + 1) = lam - i + m by ring, e, pow_succ]
    module

/-- Multiplications from the left and from the right commute, if the operator on the left commutes with all iterated
commutators. -/
theorem commute_mapCoeff_symbolHom (a lam : R) {δ Y Z : Module.End R H} (h : ∀ k, Commute Y (adIter δ k Z)) :
    Commute (mapCoeff Y) (symbolHom a lam δ Z) := laurent_hom_ext fun Ψ i => by
  obtain ⟨K, hK⟩ := exists_coeff_eq_zero Ψ
  have h1 : i < K + (i - K + 1).toNat := by omega
  rw [mul_apply_eq_comp, mul_apply_eq_comp, symbolHom_apply, coeff_mapCoeff, coeff_triangularOp _ hK h1,
    coeff_triangularOp _ (fun j hj => by rw [coeff_mapCoeff, hK j hj, map_zero]) h1, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e := LinearMap.congr_fun (h k).eq (Ψ.coeff (i - k))
  rw [mul_apply_eq_comp, mul_apply_eq_comp] at e
  rw [coeff_mapCoeff, symbolCoeff, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, e]

end Hom

end W1Infinity.FormalCalculus
