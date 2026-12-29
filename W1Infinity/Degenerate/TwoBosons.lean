module

public import W1Infinity.Degenerate.LineComposition
public import W1Infinity.Degenerate.SurfaceLines

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Lines of all three kinds on two free bosons

On a free boson of the kind `j` the lines of the two other kinds can end: these are the vertex operators with the
charges `∓1/εₖ`, `k ≠ j`. A line of the kind `j` crosses the boson. Its Miura operator is `-εⱼ∂ + εₖεₗJ(x)`, where
`k`, `l` are the two other kinds.

* `oneBoson_miuraField`, `act_miuraField_fock`: the fields `t⁽ʲ⁾ₛ` with `s ≥ 2` act by zero, so the Miura operator has
  the order one.
* `throughBosonLeft`: a line of the kind `j` that crosses the boson and ends on the module in the second factor from
  the left, as a line end on the tensor product. If this module is a Fock module of a boson of another kind, this is
  the last example in §3.5 of Gaiotto and Rapčák, arXiv:2012.04118, (3.38). `throughBosonRight` is the same for a line
  that ends on the module in the first factor from the right. So lines of all three kinds end on two bosons of
  different kinds.
* `leftHom_twoBosons`: for products of any lines on two bosons, applied to the vacuum, the actions of the algebra of M2
  branes from the left and from the right agree.

**The correlator with one line of each kind.** Let the first boson have the kind `k₂`. The fields `φ₀`, `φ₁` of the
kinds `k₀` and `k₁` end on it. The line of the kind `k₂` crosses it and ends on the second boson. The correlator

`G(x₀, x₁, x₂) = ⟨φ₀(x₀) φ₁(x₁) (Oφ₂)(x₂)⟩`, `|x₀| > |x₁| > |x₂|`,

is computed in `threeKindsCorrelator_eq`, and `threeKindsCorrelator_mul` says that it is the expansion of

`G = (ε_{k₀}x₀ + ε_{k₁}x₁ + ε_{k₂}x₂)/((x₀-x₁)(x₀-x₂)(x₁-x₂))`.

This is the ground state of the Calogero Hamiltonian for one particle of each kind (`threeKinds_ground_state`). One
boson is not enough for it, because lines of the kind of the boson do not end on it. Gaiotto and Rapčák remark this
after their equation (2.34) and suggest the algebra `W_{0,1,1}`, which has a realization in two bosons.

*Proof.* The matrix element of `φ₂` in the vacuum of the second boson is the constant `1`. So only the term
`ε_{k₀}ε_{k₁}J(x₂)` of the Miura operator contributes. By the commutators of `J` with the two fields it multiplies
their correlator `(x₀-x₁)⁻¹` by `ε_{k₁}/(x₀-x₂) + ε_{k₀}/(x₁-x₂)`. -/

@[expose] public section

noncomputable section

namespace W1Infinity.Degenerate

open Calogero Exponential FormalCalculus
open W1Infinity.VOA W1Infinity.Fock VertexSuperAlgebra W1Inf
open W1Infinity.Algebra hiding invFact
open Yangian.Shifted
open scoped TensorProduct
open Finset (range)

universe v

/-! ### The Miura operator of the kind of the boson -/

section Order

variable {K : Type*} [Field K] [Algebra ℚ K]

variable {ε : Fin 3 → K} (hs : ∑ i, ε i = 0) {ψ : K} (hψ : ψ ≠ 0) (hc : centralCharge (ε 0) (ε 1) ψ = 1) {j : Fin 3}
  (hj : exponent ε ψ j = 1)
include hj

omit [Algebra ℚ K] hs hj in
/-- The level `-εⱼ/(ε₀ε₁ε₂)` of a boson of the kind `j`: the exponent `λⱼ` is one. -/
theorem exponent_boson (h0 : ∀ i, ε i ≠ 0) (j : Fin 3) : exponent ε (-(ε j / ∏ i, ε i)) j = 1 := by
  have h := Finset.prod_ne_zero_iff.mpr fun i (_ : i ∈ Finset.univ) => h0 i
  rw [exponent, mul_neg, neg_neg, mul_div_assoc', mul_rot, div_self h]

/-- **On one boson of the kind `j` the Miura operator of the kind `j` has the order one**: the fields `t⁽ʲ⁾ₛ` with
`s ≥ 2` are mapped to zero. The boson has the kind `j` if the exponent `λⱼ` is one. -/
theorem oneBoson_miuraField {s : ℕ} (hs2 : 2 ≤ s) : oneBoson hψ hc (miuraField ε hs ψ j s) = 0 := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    refine eq_zero_of_prod_boson hψ (fun i q => ?_) ?_
    · rw [Subsingleton.elim i 0]
      have h := ((isMiura_miuraField ε hs ψ j).map (oneBoson hψ hc)).current_nat s q
      rw [oneBoson_J] at h
      rw [h, hj]
      split_ifs with hq
      · rw [zero_smul]
      push Not at hq
      rcases lt_or_ge (q + 1) s with hq' | hq'
      · rw [ih (s - q) (by omega) (by omega), smul_zero]
      · rw [descPoch_add_natCast, Finset.prod_eq_zero (Finset.mem_range.mpr (show s - 2 < q by omega)), mul_zero,
          neg_zero, zero_smul]
        rw [Nat.cast_sub hs2]
        push_cast
        ring
    · rw [counit_oneBoson]
      exact vacCoeff_eq_zero _ s (by omega) _ (miuraField_mem_wt ε hs ψ j s)

/-- The fields `t⁽ʲ⁾ₛ` with `s ≥ 2` act by zero on the Fock modules of a boson of the kind `j`. -/
theorem act_miuraField_fock {s : ℕ} (hs2 : 2 ≤ s) (p : K) (n : ℤ) :
    VertexModule.act (R := K) (M := FockSpace hψ hc p) n (miuraField ε hs ψ j s) = 0 := by
  have h := oneBoson_miuraField hs hψ hc hj hs2
  exact (congrArg (fun a => (heisenbergModule (ψ := ψ) p).act n a) h).trans (map_zero _)

end Order

/-! ### Lines through a boson -/

section Through

variable {K : Type v} [Field K] [Algebra ℚ K] {ε : Fin 3 → K} (hs : ∑ i, ε i = 0) {ψ χ : K} (hψ : ψ ≠ 0)
  (hc : centralCharge (ε 0) (ε 1) ψ = 1) {j : Fin 3} (p : K)

/-- The coefficients of the Miura operator of the kind `j` on a Fock module. -/
def fockMiura (j : Fin 3) (x : ℤ × ℕ) : Module.End K (FockSpace hψ hc p) :=
  VertexModule.act (R := K) (-x.1 - 1) (miuraField ε hs ψ j x.2)

/-- The coefficients are bounded below on every vector. -/
theorem isBoundedField_fockMiura (s : ℕ) : IsBoundedField fun i => fockMiura hs hψ hc p j (i, s) := fun v => by
  obtain ⟨L, hL⟩ := VertexModule.truncation_nat (R := K) (miuraField ε hs ψ j s) v 0
  refine ⟨-L, fun i hi => ?_⟩
  have e := hL (-i - 1).toNat (by omega)
  rwa [zero_add, show (((-i - 1).toNat : ℕ) : ℤ) = -i - 1 by omega] at e

/-- The leading coefficient is the identity. -/
theorem fockMiura_zero (i : ℤ) : fockMiura hs hψ hc p j (i, 0) = if i = 0 then LinearMap.id else 0 := by
  rw [fockMiura, miuraField_zero, VertexModule.act_vac]
  split_ifs <;> first | rfl | omega

variable (hj : exponent ε ψ j = 1) (h0 : ε j ≠ 0) {M N : Type v} [AddCommGroup M] [Module K M] [AddCommGroup N]
  [Module K N] [VertexModule K (W1Inf K (ε 0) (ε 1) χ) M] [VertexModule K (W1Inf K (ε 0) (ε 1) χ) N]
include hj h0

/-- On a boson of the kind `j` the Miura operator of the kind `j` is an insertion of the order one. -/
theorem isInsertion_fockMiura : IsInsertion (ε 0) (ε 1) ψ (miuraLine (-ε j) (ε j)⁻¹ ((1 : ℕ) : K))
    (fieldOp (fockMiura hs hψ hc p j)) := by
  rw [Nat.cast_one, ← hj]
  exact isInsertion_miuraField ε hs ψ j (inv_mul_cancel₀ h0) _

attribute [local instance] tensorModule

/-- **A line of the kind `j` through a boson of the same kind.** Such a line does not end on the boson, but it can
cross the boson and end on the module in the second factor. -/
def throughBosonLeft {s₀ : K} {φ : ℤ → M →ₗ[K] N} (hφ : IsBoundedField φ)
    (hO : IsInsertion (ε 0) (ε 1) χ (leftEnd (ε j) (ε j)⁻¹ s₀) (fieldOp φ)) :
    SurfaceLine (ε 0) (ε 1) (ψ + χ) (FockSpace hψ hc p ⊗[K] M) (FockSpace hψ hc p ⊗[K] N) :=
  crossThenLeft (lineKind ε hs j (inv_mul_cancel₀ h0)) 1 s₀ (isBoundedField_fockMiura hs hψ hc p)
    (fun i hi => by rw [fockMiura_zero, ite_eq_right hi]) (fun i s hs2 => act_miuraField_fock hs hψ hc hj hs2 p _)
    (isInsertion_fockMiura hs hψ hc p hj h0) hφ hO

/-- **A line of the kind `j` that ends from the right and crosses a boson of the same kind.** It ends on the module in
the first factor, and the boson is in the second factor. -/
def throughBosonRight {s₀ : K} {φ : ℤ → M →ₗ[K] N} (hφ : IsBoundedField φ)
    (hO : IsInsertion (ε 0) (ε 1) χ (rightEnd (ε j) (ε j)⁻¹ s₀) (fieldOp φ)) :
    SurfaceLine (ε 0) (ε 1) (χ + ψ) (M ⊗[K] FockSpace hψ hc p) (N ⊗[K] FockSpace hψ hc p) :=
  rightThenCross (lineKind ε hs j (inv_mul_cancel₀ h0)) 1 s₀ hφ hO (isBoundedField_fockMiura hs hψ hc p)
    (fun i hi => by rw [fockMiura_zero, ite_eq_right hi]) (fun i s hs2 => act_miuraField_fock hs hψ hc hj hs2 p _)
    (isInsertion_fockMiura hs hψ hc p hj h0)

end Through

/-! ### Junctions on two bosons -/

section Junction

variable {K : Type v} [Field K] [Algebra ℚ K] {ε₁ ε₂ ψ χ : K} (hψ : ψ ≠ 0) (hc : centralCharge ε₁ ε₂ ψ = 1) (hχ : χ ≠ 0)
  (hcχ : centralCharge ε₁ ε₂ χ = 1)

attribute [local instance] tensorModule

/-- **Junctions on two bosons, for the whole algebra of M2 branes.** The lines act between tensor products of Fock
modules with the momenta `(p₀, q₀), …, (pₙ, qₙ)`, where `pₙ = qₙ = 0`. If the two bosons have different kinds, lines of
all three kinds end on them from both sides: `leftTensor`, `rightTensor`, `throughBosonLeft` and `throughBosonRight`. -/
theorem leftHom_twoBosons {n : ℕ} {p q : Fin (n + 1) → K} (hp : p (Fin.last n) = 0) (hq : q (Fin.last n) = 0)
    (L : ∀ i : Fin n, SurfaceLine ε₁ ε₂ (ψ + χ) (FockSpace hψ hc (p i.succ) ⊗[K] FockSpace hχ hcχ (q i.succ))
      (FockSpace hψ hc (p i.castSucc) ⊗[K] FockSpace hχ hcχ (q i.castSucc))) (a : M2 (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂)) :
    letI M : Fin (n + 1) → Type v := fun i => FockSpace hψ hc (p i) ⊗[K] FockSpace hχ hcχ (q i)
    letI v : M (Fin.last n) := fockVac hψ hc (p (Fin.last n)) ⊗ₜ fockVac hχ hcχ (q (Fin.last n))
    (junctionSpace (M := M) L).leftHom a (junction (M := M) L v) =
      (junctionSpace (M := M) L).rightHom (M2.transpose _ _ a).unop (junction (M := M) L v) := by
  have hJ : ∀ p q : K, p = 0 → q = 0 → ∀ m : ℕ, modeJ ε₁ ε₂ (ψ + χ) (FockSpace hψ hc p ⊗[K] FockSpace hχ hcχ q) m
      (fockVac hψ hc p ⊗ₜ fockVac hχ hcχ q) = 0 := by
    rintro _ _ rfl rfl m
    rw [modeJ_tmul, modeJ_fockVac, modeJ_fockVac, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]
  have hE : ∀ p q : K, p = 0 → q = 0 → energyOp ε₁ ε₂ (ψ + χ) (FockSpace hψ hc p ⊗[K] FockSpace hχ hcχ q)
      (fockVac hψ hc p ⊗ₜ fockVac hχ hcχ q) = 0 := by
    rintro _ _ rfl rfl
    obtain ⟨k, hk⟩ := (eventually_energyOp_tmul (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ) (χ := χ) (fockVac hψ hc 0)
      (fockVac hχ hcχ 0)).exists
    rw [hk, energyOp_fockVac, energyOp_fockVac, TensorProduct.zero_tmul, TensorProduct.tmul_zero, zero_add, zero_add,
      Finset.sum_eq_zero fun m _ => by rw [modeJ_fockVac, TensorProduct.zero_tmul, smul_zero], smul_zero]
  exact leftHom_junction (M := fun i => FockSpace hψ hc (p i) ⊗[K] FockSpace hχ hcχ (q i)) L (hE _ _ hp hq)
    (hJ _ _ hp hq) a

end Junction

/-! ### Products of two degenerate fields -/

section TwoPoint

variable {K : Type*} [Field K] [Algebra ℚ K] {ε₁ ε₂ ψ : K} (hψ : ψ ≠ 0) (hc : centralCharge ε₁ ε₂ ψ = 1) (p : K)

/-- The coefficients of `φ(x)|p⟩` with a negative index vanish. -/
theorem fockField_vac_neg (q : K) {b : ℤ} (hb : b < 0) : fockField hψ hc p q b (fockVac hψ hc p) = 0 := by
  rw [fockField_vac_eq, creationExp, expSeq_neg hb, LinearMap.zero_apply]
  rfl

/-- The derivative of `φ(x)|p⟩`: a sum of the modes `J₋₁, J₋₂, …`. -/
theorem smul_fockField_vac (q : K) {b : ℤ} {L : ℕ} (hL : b ≤ L) : (b : K) • fockField hψ hc p q b (fockVac hψ hc p) =
    (q * ψ⁻¹) • ∑ l ∈ range L, modeJ ε₁ ε₂ ψ (FockSpace hψ hc (p + q)) (-1 - (l : ℤ))
      (fockField hψ hc p q (b - 1 - l) (fockVac hψ hc p)) := by
  have h := LinearMap.congr_fun (intCast_smul_expSeq (R := K)
    (creation_comm (boson_isCurrent (ψ := ψ)) (q * ψ⁻¹)) hL) (vac (𝕜 := K))
  rw [LinearMap.smul_apply, LinearMap.sum_apply] at h
  simp only [fockField_vac_eq, modeJ_fock]
  refine h.trans ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_apply_eq_comp, LinearMap.smul_apply, momentumMode, ite_eq_right (by omega), add_zero]
  rfl

/-- `⟨p + q|φ(x)|p⟩ = x^{qp/ψ}`. -/
theorem fockCovac_fockField (q : K) (b : ℤ) :
    fockCovac hψ hc (p + q) (fockField hψ hc p q b (fockVac hψ hc p)) = if b = 0 then 1 else 0 := by
  have _ : CharZero K := algebraRat.charZero K
  split_ifs with hb
  · rw [hb, fockField_vac, fockCovac_vac]
  · have h := congrArg (fockCovac hψ hc (p + q)) (smul_fockField_vac hψ hc p q (Int.self_le_toNat b))
    rw [map_smul, map_smul, map_sum, Finset.sum_eq_zero fun l _ => fockCovac_modeJ hψ hc _ l _, smul_zero,
      smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (Int.cast_ne_zero.mpr hb)

/-- A creation mode next to the vertex operator, under the functional `⟨p + q|`. -/
theorem fockCovac_fockField_modeJ (q : K) (a : ℤ) (l : ℕ) (u : FockSpace hψ hc p) :
    fockCovac hψ hc (p + q) (fockField hψ hc p q a (modeJ ε₁ ε₂ ψ (FockSpace hψ hc p) (-1 - (l : ℤ)) u)) =
      -(q * fockCovac hψ hc (p + q) (fockField hψ hc p q (a + 1 + l) u)) := by
  have h := congrArg (fockCovac hψ hc (p + q)) ((isExponential_fockField hψ hc p q).current (-1 - (l : ℤ)) a u)
  rw [fockCovac_modeJ, map_add, map_smul, smul_eq_mul, show a - (-1 - (l : ℤ)) = a + 1 + l by ring] at h
  linear_combination -h

/-- **The product of two vertex operators** with the charges `q₁`, `q₂` and `q₁q₂ = -ψ`:
`⟨φ₁(x)φ₂(x')⟩ = ∑_{b ≥ 0} x^{-b} x'^b`, up to the powers of `x` and `x'` in front. This is the expansion of
`(1 - x'/x)⁻¹`. -/
theorem fockCovac_fockField_fockField {q₁ q₂ : K} (h : q₁ * q₂ = -ψ) (a b : ℤ) :
    fockCovac hψ hc (p + q₂ + q₁) (fockField hψ hc (p + q₂) q₁ a (fockField hψ hc p q₂ b (fockVac hψ hc p))) =
      if 0 ≤ b ∧ a + b = 0 then 1 else 0 := by
  have _ : CharZero K := algebraRat.charZero K
  rcases lt_or_ge b 0 with hb | hb
  · rw [fockField_vac_neg hψ hc p q₂ hb, map_zero, map_zero, ite_eq_right (by omega)]
  obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le hb
  have hq : q₂ * ψ⁻¹ * -q₁ = 1 := by
    rw [show q₂ * ψ⁻¹ * -q₁ = -(q₁ * q₂) * ψ⁻¹ by ring, h, neg_neg, mul_inv_cancel₀ hψ]
  suffices H : ∀ (b : ℕ) (a : ℤ), fockCovac hψ hc (p + q₂ + q₁) (fockField hψ hc (p + q₂) q₁ a
      (fockField hψ hc p q₂ b (fockVac hψ hc p))) = if a + b = 0 then 1 else 0 by
    rw [H]
    exact if_congr ⟨fun h => ⟨hb, h⟩, fun h => h.2⟩ rfl rfl
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro a
    rcases Nat.eq_zero_or_pos b with rfl | hb0
    · rw [Nat.cast_zero, fockField_vac, fockCovac_fockField, add_zero]
    · have e := congrArg (fun u => fockCovac hψ hc (p + q₂ + q₁) (fockField hψ hc (p + q₂) q₁ a u))
        (smul_fockField_vac hψ hc p q₂ (le_refl (b : ℤ)))
      simp only [map_smul, map_sum, smul_eq_mul, fockCovac_fockField_modeJ] at e
      rw [Finset.sum_congr rfl fun l hl => show _ = -(q₁ * if a + (b : ℤ) = 0 then 1 else 0) by
        have hl' := Finset.mem_range.mp hl
        rw [show (b : ℤ) - 1 - l = ((b - 1 - l : ℕ) : ℤ) by omega, ih (b - 1 - l) (by omega),
          show a + 1 + (l : ℤ) + ((b - 1 - l : ℕ) : ℤ) = a + b by omega], Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, Int.cast_natCast] at e
      refine mul_left_cancel₀ (Nat.cast_ne_zero.mpr hb0.ne' : (b : K) ≠ 0) (e.trans ?_)
      linear_combination ((b : K) * if a + (b : ℤ) = 0 then 1 else 0) * hq

/-- The product of the two vertex operators, applied to `J_{-1-d}|p⟩`. -/
theorem fockCovac_fockField_fockField_modeJ {q₁ q₂ : K} (h : q₁ * q₂ = -ψ) (a b : ℤ) (d : ℕ) :
    fockCovac hψ hc (p + q₂ + q₁) (fockField hψ hc (p + q₂) q₁ a (fockField hψ hc p q₂ b
      (modeJ ε₁ ε₂ ψ (FockSpace hψ hc p) (-1 - (d : ℤ)) (fockVac hψ hc p)))) =
        -(q₂ * if 0 ≤ b + 1 + d ∧ a + b + 1 + d = 0 then 1 else 0) -
          q₁ * if 0 ≤ b ∧ a + b + 1 + d = 0 then 1 else 0 := by
  have h1 := (isExponential_fockField hψ hc p q₂).current (-1 - (d : ℤ)) b (fockVac hψ hc p)
  rw [show b - (-1 - (d : ℤ)) = b + 1 + d by ring, ← sub_eq_iff_eq_add] at h1
  rw [← h1, map_sub, map_sub, map_smul, map_smul, fockCovac_fockField_modeJ, fockCovac_fockField_fockField hψ hc p h,
    fockCovac_fockField_fockField hψ hc p h, smul_eq_mul, show a + (b + 1 + (d : ℤ)) = a + b + 1 + d by ring,
    show a + 1 + (d : ℤ) + b = a + b + 1 + d by ring]
  ring

end TwoPoint

/-! ### A correlator with one line of each kind -/

section Correlator

variable {K : Type v} [Field K] [Algebra ℚ K]

/-- The product of two linear functionals, as a functional on the tensor product. -/
def tensorFunctional {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] (f : M →ₗ[K] K)
    (g : N →ₗ[K] K) : M ⊗[K] N →ₗ[K] K := LinearMap.mul' K K ∘ₗ TensorProduct.map f g

omit [Algebra ℚ K] in
/-- The composition of a Miura operator with a field, if the matrix element of the field is the constant function `1`:
only the coefficient without derivatives contributes. -/
theorem tensorFunctional_composeLeft {M₁ N₁ M₂ N₂ : Type*} [AddCommGroup M₁] [Module K M₁] [AddCommGroup N₁]
    [Module K N₁] [AddCommGroup M₂] [Module K M₂] [AddCommGroup N₂] [Module K N₂] (ε : K) (n : ℕ)
    {c : ℤ × ℕ → M₁ →ₗ[K] N₁}
    (hc : ∀ s, IsBoundedField fun i => c (i, s)) {φ : ℤ → M₂ →ₗ[K] N₂} (hφ : IsBoundedField φ) (f : N₁ →ₗ[K] K)
    (g : N₂ →ₗ[K] K) (v : M₁) {w : M₂} (hg : ∀ i, g (φ i w) = if i = 0 then 1 else 0) (d : ℤ) :
    tensorFunctional f g (composeLeft ε 0 n c hc φ hφ d (v ⊗ₜ w)) = f (c (d, n) v) := by
  have h1 := congrArg (fun Ψ => HahnSeries.coeff Ψ d) (mapCoeff_symbolApply (B := TensorProduct.mk K N₁ N₂)
    (B' := LinearMap.mul K K) (f := f) (g := g) (h := tensorFunctional f g) (-ε) 0 n (fun x y => rfl)
    (crossComp LinearMap.id c hc v) (fieldComp LinearMap.id φ hφ w))
  have h2 : mapCoeff g (fieldComp LinearMap.id φ hφ w) = HahnSeries.single 0 1 :=
    HahnSeries.ext (funext fun i => by
      rw [coeff_mapCoeff, coeff_fieldComp, LinearMap.id_apply, hg, HahnSeries.coeff_single]
      split_ifs <;> rfl)
  have h3 : ∀ j ≠ 0, ((-ε • derivX 0 : Module.End K (HahnSeries ℤ K)) ^ j) (HahnSeries.single 0 1) = 0 := fun j hj => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    rw [pow_succ, mul_apply_eq_comp, LinearMap.smul_apply, show derivX (0 : K) (HahnSeries.single 0 (1 : K)) = 0 from
      HahnSeries.ext (funext fun i => by
        rw [coeff_derivX, HahnSeries.coeff_single, HahnSeries.coeff_zero, add_zero]
        split_ifs with hi
        · rw [show (i : K) + 1 = ((i + 1 : ℤ) : K) by push_cast; ring, hi, Int.cast_zero, zero_smul]
        · rw [smul_zero]), smul_zero, map_zero]
  refine h1.trans ?_
  rw [h2, symbolApply_eq _ (-ε) 0 n (S := 0) (fun s hs => by rw [coeff_mapCoeff, coeff_crossComp_neg hc v hs, map_zero])
    (J := n + 1) (by push_cast; omega), Finset.sum_eq_single 0 (fun j _ hj => by rw [h3 j hj, map_zero])
      fun h => absurd (Finset.mem_range.mpr (by omega)) h, pow_zero, Nat.cast_zero, sub_zero, coeff_mapCoeff]
  refine (congrArg (fun Ψ => HahnSeries.coeff Ψ d) (laurentProduct_single (LinearMap.mul K K) _ (1 : K))).trans ?_
  rw [coeff_mapCoeff, coeff_mapCoeff, coeff_crossComp]
  exact mul_one _

omit [Algebra ℚ K] in
/-- The coefficients of `x₀(y₀x₀ + y₁x₁ - (y₀ + y₁)x₂)/((x₀-x₁)(x₀-x₂)(x₁-x₂))`, expanded for `|x₀| > |x₁| > |x₂|`:
the product with the denominator. -/
theorem groundState_mul (y₀ y₁ : K) (a b d : ℤ) :
    letI G : ℤ → ℤ → ℤ → K := fun a b d =>
      if 0 ≤ d ∧ a + b + d + 1 = 0 then (if 0 ≤ b + d + 1 then y₀ else 0) + (if 0 ≤ b then y₁ else 0) else 0
    G (a - 2) (b - 1) d - G (a - 2) b (d - 1) - G (a - 1) (b - 2) d + G (a - 1) b (d - 2) + G a (b - 2) (d - 1) -
      G a (b - 1) (d - 2) = (if a = 2 ∧ b = 0 ∧ d = 0 then y₀ else 0) + (if a = 1 ∧ b = 1 ∧ d = 0 then y₁ else 0) +
        if a = 1 ∧ b = 0 ∧ d = 1 then -y₀ - y₁ else 0 := by
  dsimp only
  by_cases h : a + b + d = 2
  swap
  · iterate 9 rw [ite_eq_right (by omega)]
    ring
  obtain rfl : a = 2 - b - d := by omega
  clear h
  -- the six terms, with the conditions in a common form
  obtain ⟨U, hU⟩ : ∃ U : ℤ → K, ∀ k, U k = if k ≤ b + d then y₀ else 0 := ⟨_, fun _ => rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : ℤ → K, ∀ k, V k = if k ≤ b then y₁ else 0 := ⟨_, fun _ => rfl⟩
  have T : ∀ (P P₀ P₁ : Prop) [Decidable P] [Decidable P₀] [Decidable P₁] (m k l : ℤ), (P ↔ m ≤ d) →
      (P₀ ↔ k ≤ b + d) → (P₁ ↔ l ≤ b) → (if P then (if P₀ then y₀ else 0) + (if P₁ then y₁ else 0) else 0) =
        if m ≤ d then U k + V l else 0 := fun P P₀ P₁ _ _ _ m k l h h₀ h₁ => by
    rw [hU, hV]
    exact if_congr h (congrArg₂ (· + ·) (if_congr h₀ rfl rfl) (if_congr h₁ rfl rfl)) rfl
  rw [T (0 ≤ d ∧ _) (0 ≤ b - 1 + d + 1) (0 ≤ b - 1) 0 0 1 (by omega) (by omega) (by omega),
    T (0 ≤ d - 1 ∧ _) (0 ≤ b + (d - 1) + 1) (0 ≤ b) 1 0 0 (by omega) (by omega) (by omega),
    T (0 ≤ d ∧ _) (0 ≤ b - 2 + d + 1) (0 ≤ b - 2) 0 1 2 (by omega) (by omega) (by omega),
    T (0 ≤ d - 2 ∧ _) (0 ≤ b + (d - 2) + 1) (0 ≤ b) 2 1 0 (by omega) (by omega) (by omega),
    T (0 ≤ d - 1 ∧ _) (0 ≤ b - 2 + (d - 1) + 1) (0 ≤ b - 2) 1 2 2 (by omega) (by omega) (by omega),
    T (0 ≤ d - 2 ∧ _) (0 ≤ b - 1 + (d - 2) + 1) (0 ≤ b - 1) 2 2 1 (by omega) (by omega) (by omega)]
  clear T
  obtain hd | rfl | rfl | hd : d < 0 ∨ d = 0 ∨ d = 1 ∨ 2 ≤ d := by omega
  · clear hU hV
    iterate 9 rw [ite_eq_right (by omega)]
    ring
  · rw [ite_eq_left le_rfl, ite_eq_right (by omega), ite_eq_left le_rfl, ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), hU, hU, hV, hV]
    clear hU hV
    obtain hb | rfl | rfl | hb : b < 0 ∨ b = 0 ∨ b = 1 ∨ 2 ≤ b := by omega
    · iterate 7 rw [ite_eq_right (by omega)]
      ring
    · norm_num
    · norm_num
    · iterate 4 rw [ite_eq_left (by omega)]
      iterate 3 rw [ite_eq_right (by omega)]
      ring
  · rw [ite_eq_left zero_le_one, ite_eq_left le_rfl, ite_eq_left zero_le_one, ite_eq_right (by omega),
      ite_eq_left le_rfl, ite_eq_right (by omega),
      show U 0 + V 1 - (U 0 + V 0) - (U 1 + V 2) + 0 + (U 2 + V 2) - 0 = V 1 - V 0 - U 1 + U 2 by ring, hU, hU, hV, hV]
    clear hU hV
    obtain hb | rfl | rfl | hb : b < 0 ∨ b = 0 ∨ b = 1 ∨ 2 ≤ b := by omega
    · iterate 7 rw [ite_eq_right (by omega)]
      ring
    · norm_num
      ring
    · norm_num
    · iterate 4 rw [ite_eq_left (by omega)]
      iterate 3 rw [ite_eq_right (by omega)]
      ring
  · clear hU hV
    rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
      ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
    ring

variable {ε : Fin 3 → K} (hs : ∑ i, ε i = 0) {ψ χ : K} (hψ : ψ ≠ 0) (hc : centralCharge (ε 0) (ε 1) ψ = 1)
  (hχ : χ ≠ 0) (hcχ : centralCharge (ε 0) (ε 1) χ = 1)

/-- **The coefficients of the correlator with one line of each kind.** Let `k₀, k₁, k₂` be the three kinds, in any
order. The first two lines are fields on a boson of the kind `k₂`, and the third one crosses this boson and ends on
another boson. This is the coefficient of `x₀^(a-1) x₁^b x₂^d`. -/
def threeKindsCorrelator (k₀ k₁ k₂ : Fin 3) (a b d : ℤ) : K :=
  tensorFunctional (fockCovac hψ hc (0 + -(ε k₁)⁻¹ + -(ε k₀)⁻¹)) (fockCovac hχ hcχ (0 + -(ε k₂)⁻¹))
    ((fockField hψ hc (0 + -(ε k₁)⁻¹) (-(ε k₀)⁻¹) a).rTensor _ ((fockField hψ hc 0 (-(ε k₁)⁻¹) b).rTensor _
      (composeLeft (ε k₂) 0 1 (fockMiura hs hψ hc 0 k₂) (isBoundedField_fockMiura hs hψ hc 0)
        (fockField hχ hcχ 0 (-(ε k₂)⁻¹)) (isBoundedField_fockField hχ hcχ 0 _) d
          (fockVac hψ hc 0 ⊗ₜ fockVac hχ hcχ 0))))

/-- **The coefficients of the correlator**, for `x₀G`. -/
theorem threeKindsCorrelator_eq {k₀ k₁ k₂ : Fin 3} (h01 : k₀ ≠ k₁) (h02 : k₀ ≠ k₂) (h12 : k₁ ≠ k₂) (h0 : ∀ i, ε i ≠ 0)
    (hk : exponent ε ψ k₂ = 1) (a b d : ℤ) : threeKindsCorrelator hs hψ hc hχ hcχ k₀ k₁ k₂ a b d =
      if 0 ≤ d ∧ a + b + d + 1 = 0 then (if 0 ≤ b + d + 1 then ε k₀ else 0) + (if 0 ≤ b then ε k₁ else 0) else 0 := by
  have hβ : ε (rot k₂ 0) * ε (rot k₂ 1) = ε k₀ * ε k₁ := by
    refine mul_right_cancel₀ (h0 k₂) ((mul_rot ε k₂).trans ?_)
    rw [Fin.prod_univ_three]
    fin_cases k₀ <;> fin_cases k₁ <;> fin_cases k₂ <;> first
      | exact absurd rfl h01
      | exact absurd rfl h02
      | exact absurd rfl h12
      | rfl
      | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; ring)
  have hq : -(ε k₀)⁻¹ * -(ε k₁)⁻¹ = -ψ := by
    rw [exponent, hβ] at hk
    have a0 := h0 k₀
    have a1 := h0 k₁
    field_simp
    linear_combination -hk
  -- the two fields on the first boson as one functional
  let F : FockSpace hψ hc 0 →ₗ[K] K := fockCovac hψ hc (0 + -(ε k₁)⁻¹ + -(ε k₀)⁻¹) ∘ₗ
    fockField hψ hc (0 + -(ε k₁)⁻¹) (-(ε k₀)⁻¹) a ∘ₗ fockField hψ hc 0 (-(ε k₁)⁻¹) b
  have e1 : tensorFunctional (fockCovac hψ hc (0 + -(ε k₁)⁻¹ + -(ε k₀)⁻¹)) (fockCovac hχ hcχ (0 + -(ε k₂)⁻¹)) ∘ₗ
      (fockField hψ hc (0 + -(ε k₁)⁻¹) (-(ε k₀)⁻¹) a).rTensor _ ∘ₗ (fockField hψ hc 0 (-(ε k₁)⁻¹) b).rTensor _ =
        tensorFunctional F (fockCovac hχ hcχ (0 + -(ε k₂)⁻¹)) := TensorProduct.ext' fun x y => rfl
  have e2 : threeKindsCorrelator hs hψ hc hχ hcχ k₀ k₁ k₂ a b d =
      F (fockMiura hs hψ hc 0 k₂ (d, 1) (fockVac hψ hc 0)) :=
    (LinearMap.congr_fun e1 _).trans (tensorFunctional_composeLeft (ε k₂) 1 _ _ F _ _
      (fockCovac_fockField hχ hcχ 0 _) d)
  have e3 : fockMiura hs hψ hc 0 k₂ (d, 1) = (ε k₀ * ε k₁) • modeJ (ε 0) (ε 1) ψ (FockSpace hψ hc 0) (-d - 1) := by
    rw [fockMiura, miuraField_one, hβ, map_smul]
    rfl
  rw [e2, e3, LinearMap.smul_apply, map_smul, smul_eq_mul]
  rcases lt_or_ge d 0 with hd | hd
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -d - 1 by omega)
    rw [hm, modeJ_fockVac, map_zero, mul_zero, ite_eq_right (by omega)]
  · obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le hd
    rw [show -(d : ℤ) - 1 = -1 - d by ring]
    refine (congrArg _ (fockCovac_fockField_fockField_modeJ hψ hc 0 hq a b d)).trans ?_
    have a0 := mul_inv_cancel₀ (h0 k₀)
    have a1 := mul_inv_cancel₀ (h0 k₁)
    by_cases h : a + b + d + 1 = 0
    · have c1 : (if 0 ≤ b + 1 + (d : ℤ) ∧ a + b + 1 + d = 0 then (1 : K) else 0) =
          if 0 ≤ b + (d : ℤ) + 1 then 1 else 0 := if_congr (by omega) rfl rfl
      have c2 : (if 0 ≤ b ∧ a + b + 1 + (d : ℤ) = 0 then (1 : K) else 0) = if 0 ≤ b then 1 else 0 :=
        if_congr (by omega) rfl rfl
      have c3 : ∀ (P : Prop) [Decidable P] (x : K), (if P then x else 0) = x * if P then 1 else 0 := fun P _ x => by
        split_ifs <;> simp
      rw [c1, c2, ite_eq_left (show 0 ≤ (d : ℤ) ∧ a + b + d + 1 = 0 from ⟨hd, h⟩), c3 _ (ε k₀), c3 _ (ε k₁)]
      linear_combination (ε k₀ * if 0 ≤ b + (d : ℤ) + 1 then 1 else 0) * a1 + (ε k₁ * if 0 ≤ b then 1 else 0) * a0
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      ring

/-- **The correlator is the ground state** `G = (ε_{k₀}x₀ + ε_{k₁}x₁ + ε_{k₂}x₂)/((x₀-x₁)(x₀-x₂)(x₁-x₂))`: the product
of `x₀G` with the denominator is `x₀(ε_{k₀}x₀ + ε_{k₁}x₁ + ε_{k₂}x₂)`. This is the equation for the coefficients of
`x₀ᵃx₁ᵇx₂ᵈ`. -/
theorem threeKindsCorrelator_mul {k₀ k₁ k₂ : Fin 3} (h01 : k₀ ≠ k₁) (h02 : k₀ ≠ k₂) (h12 : k₁ ≠ k₂) (h0 : ∀ i, ε i ≠ 0)
    (hk : exponent ε ψ k₂ = 1) (a b d : ℤ) :
    letI G : ℤ → ℤ → ℤ → K := threeKindsCorrelator hs hψ hc hχ hcχ k₀ k₁ k₂
    G (a - 2) (b - 1) d - G (a - 2) b (d - 1) - G (a - 1) (b - 2) d + G (a - 1) b (d - 2) + G a (b - 2) (d - 1) -
      G a (b - 1) (d - 2) = (if a = 2 ∧ b = 0 ∧ d = 0 then ε k₀ else 0) + (if a = 1 ∧ b = 1 ∧ d = 0 then ε k₁ else 0) +
        if a = 1 ∧ b = 0 ∧ d = 1 then ε k₂ else 0 := by
  have hsum : ε k₂ = -ε k₀ - ε k₁ := by
    rw [Fin.sum_univ_three] at hs
    fin_cases k₀ <;> fin_cases k₁ <;> fin_cases k₂ <;> first
      | exact absurd rfl h01
      | exact absurd rfl h02
      | exact absurd rfl h12
      | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; linear_combination hs)
  simp only [threeKindsCorrelator_eq hs hψ hc hχ hcχ h01 h02 h12 h0 hk, hsum]
  exact groundState_mul (ε k₀) (ε k₁) a b d

end Correlator

end W1Infinity.Degenerate
