module

public import W1Infinity.Calogero.NormalOrder

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Calogero Hamiltonians

The Hamiltonian of `n` particles on a line with the inverse masses `2eᵢ` and the pair couplings `cᵢⱼ` is

`H = ∑ᵢ eᵢ ∂ᵢ² - ∑_{i≠j} cᵢⱼ (xᵢ - xⱼ)⁻²`.

It is an element of the algebra of pseudo-differential operators with coefficients in the functions of `n` distinct
points. For equal particles, `eᵢ = 1` and `cᵢⱼ = c = β(β-1)`, this is the rational Calogero Hamiltonian (`calogero`).

An operator `A ∂^λ` with exponents `λ₁, …, λₙ` commutes with `H` if `H A = A (∂^λ H ∂^(-λ))` (`CommutesWith`). For
integers `λᵢ` this is the usual commutator (`commutesWith_intCast`). If `A ∂^λ` and `B ∂^μ` commute with `H`, so does
their composition (`CommutesWith.comp`).

`commutesWith_hamiltonian_iff`: for an operator `A = ∑ₛ Jₛ ∂^(-s)` the condition is a system of differential equations
for the coefficients `Jₛ`,

`∑ᵢ eᵢ (2 ∂ᵢ J_{s+1ᵢ} + ∂ᵢ² Jₛ) + ∑_{0 ≠ r ≤ s} C(λ-s+r, r) J_{s-r} ∂ʳV = 0`,   `V = ∑_{i≠j} cᵢⱼ (xᵢ - xⱼ)⁻²`,

together with `eᵢ ∂ᵢ Jₛ = 0` if `sᵢ = 0`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Calogero

open W1Infinity.Algebra W1Infinity.Configuration PsiDS

variable {𝕜 : Type*} [CommRing 𝕜] {n : ℕ}

/-- The potential `V = ∑_{i,j} cᵢⱼ (xᵢ - xⱼ)⁻²`. The terms with `i = j` are zero. -/
def potential (c : Fin n → Fin n → 𝕜) : ConfigRing n 𝕜 := ∑ i, ∑ j, c i j • ConfigRing.invDiff0 i j ^ 2

variable [Algebra ℚ 𝕜]

/-- **The Calogero Hamiltonian** `∑ᵢ eᵢ ∂ᵢ² - ∑_{i≠j} cᵢⱼ (xᵢ - xⱼ)⁻²`. -/
def hamiltonian (e : Fin n → 𝕜) (c : Fin n → Fin n → 𝕜) : MultivarPsiDO n 𝕜 :=
  ∑ i, e i • xi i ^ 2 - ofCoeff (potential c)

variable (n) in
/-- **The rational Calogero Hamiltonian** `∑ᵢ ∂ᵢ² - c ∑_{i≠j} (xᵢ - xⱼ)⁻²` of `n` equal particles. The usual coupling
constant `β` is given by `c = β(β-1)`. -/
def calogero (c : 𝕜) : MultivarPsiDO n 𝕜 := hamiltonian (fun _ => 1) fun _ _ => c

/-- **The operator `A ∂^λ` commutes with `H`**: `H (A ∂^λ) = (A ∂^λ) H`. Since `∂^λ H = tauVec λ H ∂^λ`, this is the
equation `H A = A (tauVec λ H)`. -/
def CommutesWith (H : MultivarPsiDO n 𝕜) (lam : Fin n → 𝕜) (A : MultivarPsiDO n 𝕜) : Prop := H * A = A * tauVec lam H

/-- For integer exponents `k` the operator `A ∂^k` is in the algebra, and the condition is that it commutes with `H`. -/
theorem commutesWith_intCast {H A : MultivarPsiDO n 𝕜} (k : Fin n → ℤ) :
    CommutesWith H (fun i => (k i : 𝕜)) A ↔ Commute H (A * xiPow k) := by
  have h1 : tauVec (fun i => (k i : 𝕜)) H * xiPow k = xiPow k * H := (xiPow_mul_eq k H).symm
  have h2 : xiPow k * xiPow (-k) = (1 : MultivarPsiDO n 𝕜) := by rw [xiPow_mul_xiPow, add_neg_cancel, xiPow_zero]
  rw [CommutesWith, Commute, SemiconjBy, mul_assoc A, ← h1, ← mul_assoc, ← mul_assoc]
  refine ⟨fun h => by rw [h], fun h => ?_⟩
  have h3 := congrArg (· * xiPow (-k)) h
  simp only [mul_assoc, h2, mul_one] at h3
  exact h3

/-- The operator `1 = 1 ∂^0` commutes with every operator. -/
theorem commutesWith_one (H : MultivarPsiDO n 𝕜) : CommutesWith H 0 1 := by
  rw [CommutesWith, tauVec_zero, one_mul, mul_one]

/-- **The composition of operators that commute with `H` commutes with `H`.** The composition of `A ∂^λ` and `B ∂^μ` is
`A (tauVec λ B) ∂^(λ+μ)`. -/
theorem CommutesWith.comp {H A B : MultivarPsiDO n 𝕜} {lam mu : Fin n → 𝕜} (hA : CommutesWith H lam A)
    (hB : CommutesWith H mu B) : CommutesWith H (lam + mu) (A * tauVec lam B) := by
  unfold CommutesWith at *
  rw [← mul_assoc, hA, mul_assoc, ← map_mul, hB, map_mul, tauVec_comp, mul_assoc]

/-! ### The equations for the coefficients -/

/-- Conjugation by a power does not change the powers of the derivatives. -/
theorem tauVec_xiPow (lam : Fin n → 𝕜) (α : Fin n → ℤ) : tauVec lam (xiPow α : MultivarPsiDO n 𝕜) = xiPow α := by
  refine ext_coeff fun k => ?_
  have h0 : ∀ x < min (-totalDegZ α) k, (xiPow α : MultivarPsiDO n 𝕜).toHahn.coeff x = 0 := fun x hx => by
    rw [xiPow, toHahn_singleMon, HahnSeries.coeff_single_of_ne (lt_of_lt_of_le hx (min_le_left _ _)).ne]
  refine (tauVecFun_toHahn_coeff_box lam _ k _ (k - min (-totalDegZ α) k).toNat h0 (Int.self_le_toNat _)).trans ?_
  rw [Finset.sum_eq_single 0]
  · simp
  · intro m _ hm
    by_cases hk : k - (m : ℤ) = -totalDegZ α
    · rw [hk, xiPow, toHahn_singleMon, HahnSeries.coeff_single_same, symTauDrop, LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun r hr => ?_
      have hr0 : r ≠ 0 := fun h => hm (by rw [← mem_multiIdxOfSum.mp hr, h, natWeight_zero])
      rw [LinearMap.smul_apply, symShiftDeriv_single, CommDerivFamily.iterMulti_one_ring, ite_eq_right hr0,
        AddMonoidAlgebra.single_zero, smul_zero]
    · rw [xiPow, toHahn_singleMon, HahnSeries.coeff_single_of_ne hk, map_zero]
  · exact fun h => absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h

/-- `∂^λ H ∂^(-λ)`: the kinetic term does not change, and the potential is conjugated. -/
theorem tauVec_hamiltonian (lam e : Fin n → 𝕜) (c : Fin n → Fin n → 𝕜) :
    tauVec lam (hamiltonian e c) = ∑ i, e i • xi i ^ 2 - tauVec lam (ofCoeff (potential c)) := by
  rw [hamiltonian, map_sub, map_sum]
  refine congrArg (· - _) (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_smul, map_pow, xi, tauVec_xiPow]

omit [Algebra ℚ 𝕜] in
/-- The coefficients of a difference. -/
theorem coeffMono_sub (F G : MultivarPsiDO n 𝕜) (α : Fin n → ℤ) :
    (F - G).coeffMono α = F.coeffMono α - G.coeffMono α := by
  rw [eq_sub_iff_add_eq, ← coeffMono_add, sub_add_cancel]

omit [Algebra ℚ 𝕜] in
/-- The coefficients of a multiple. -/
theorem coeffMono_smul (c : 𝕜) (F : MultivarPsiDO n 𝕜) (α : Fin n → ℤ) :
    (c • F).coeffMono α = c • F.coeffMono α := by
  unfold coeffMono
  rw [toHahn_smul, HahnSeries.coeff_smul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply]

/-- The coefficients of the commutator with `∂ᵢ²`. -/
theorem coeffMono_xi_sq_mul (i : Fin n) (A : MultivarPsiDO n 𝕜) (α : Fin n → ℤ) :
    (xi i ^ 2 * A).coeffMono α - (A * xi i ^ 2).coeffMono α =
      2 * ConfigRing.pderiv i (A.coeffMono (α - Pi.single i 1)) +
        ConfigRing.pderiv i (ConfigRing.pderiv i (A.coeffMono α)) := by
  have h (F : MultivarPsiDO n 𝕜) (β : Fin n → ℤ) : (xi i * F).coeffMono β =
      F.coeffMono (β - Pi.single i 1) + ConfigRing.pderiv i (F.coeffMono β) := coeffMono_xi_mul i F β
  rw [pow_two, mul_assoc, h, h, h, ← mul_assoc, xi, coeffMono_mul_xiPow, coeffMono_mul_xiPow, map_add]
  ring

/-- **The coefficients of `H A - A (tauVec λ H)`.** -/
theorem coeffMono_commutator (e : Fin n → 𝕜) (c : Fin n → Fin n → 𝕜) (lam : Fin n → 𝕜) (A : MultivarPsiDO n 𝕜)
    (α : Fin n → ℤ) : (hamiltonian e c * A - A * tauVec lam (hamiltonian e c)).coeffMono α =
      ∑ i, e i • (2 * ConfigRing.pderiv i (A.coeffMono (α - Pi.single i 1)) +
        ConfigRing.pderiv i (ConfigRing.pderiv i (A.coeffMono α))) - potential c * A.coeffMono α +
          (A * tauVec lam (ofCoeff (potential c))).coeffMono α := by
  rw [tauVec_hamiltonian, hamiltonian, sub_mul, mul_sub, coeffMono_sub, coeffMono_sub, coeffMono_sub,
    coeffMono_ofCoeff_mul, Finset.sum_mul, Finset.mul_sum, coeffMono_sum, coeffMono_sum]
  have h : ∑ i, (e i • xi i ^ 2 * A).coeffMono α - ∑ i, (A * e i • xi i ^ 2).coeffMono α =
      ∑ i, e i • (2 * ConfigRing.pderiv i (A.coeffMono (α - Pi.single i 1)) +
        ConfigRing.pderiv i (ConfigRing.pderiv i (A.coeffMono α))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, coeffMono_smul, coeffMono_smul, ← smul_sub, coeffMono_xi_sq_mul]
  rw [← h]
  ring

omit [Algebra ℚ 𝕜] in
/-- A function contains no positive power of a derivative. -/
theorem nonPos_ofCoeff (f : ConfigRing n 𝕜) : NonPos (ofCoeff f : MultivarPsiDO n 𝕜) := fun β k hk => by
  rw [ofCoeff, coeffMono_singleMon, ite_eq_right]
  rintro rfl
  exact lt_irrefl _ hk

/-- The coefficients of `A ∂^λ f ∂^(-λ)` for a function `f`. -/
theorem coeffFam_mul_tauVec_ofCoeff {A : MultivarPsiDO n 𝕜} (hA : NonPos A) (lam : Fin n → 𝕜) (f : ConfigRing n 𝕜)
    (s : Fin n → ℕ) : coeffFam (A * tauVec lam (ofCoeff f)) s = ∑ r ∈ multiIdxLeCoord s,
      multiGenChooseVec (fun i => lam i - s i + r i) r •
        (coeffFam A (s - r) * (CommDerivFamily.configRing n 𝕜).iterMulti r f) := by
  have hf (b : Fin n → ℕ) : coeffFam (ofCoeff f : MultivarPsiDO n 𝕜) b = if b = 0 then f else 0 := by
    unfold coeffFam
    rw [ofCoeff, coeffMono_singleMon]
    refine if_congr ⟨fun h => funext fun i => ?_, fun h => ?_⟩ rfl rfl
    · have h1 : (0 : ℤ) = -(b i : ℤ) := congrFun h i
      change b i = 0
      omega
    · rw [h]; funext i; simp
  have hle {a : Fin n → ℕ} (ha : a ∈ multiIdxLeCoord s) : s - (s - a) = a := funext fun i =>
    Nat.sub_sub_self (mem_multiIdxLeCoord.mp ha i)
  have hmem {a : Fin n → ℕ} : s - a ∈ multiIdxLeCoord s := mem_multiIdxLeCoord.mpr fun i => Nat.sub_le _ _
  rw [coeffFam_mul_tauVec hA (nonPos_ofCoeff f)]
  refine Finset.sum_bij' (fun a _ => s - a) (fun r _ => s - r) (fun _ _ => hmem) (fun _ _ => hmem) (fun a ha => hle ha)
    (fun r hr => hle hr) fun a ha => ?_
  rw [Finset.sum_eq_single (s - a)]
  · have h0 : s - a - (s - a) = 0 := funext fun i => Nat.sub_self _
    rw [hf, ite_eq_left h0, hle ha]
    congr 2
    funext i
    have := mem_multiIdxLeCoord.mp ha i
    rw [Pi.sub_apply, Nat.cast_sub this]
    ring
  · intro r hr hne
    rw [hf, ite_eq_right, map_zero, mul_zero, smul_zero]
    intro h
    refine hne (funext fun i => le_antisymm (mem_multiIdxLeCoord.mp hr i) ?_)
    exact Nat.sub_eq_zero_iff_le.mp (congrFun h i)
  · exact fun h => absurd (mem_multiIdxLeCoord.mpr fun i => le_rfl) h

/-- **The coefficients of an operator that commutes with a Calogero Hamiltonian.** Let `A = ∑ₛ Jₛ ∂^(-s)`. The operator
`A ∂^λ` commutes with `H` if and only if the coefficients `Jₛ` satisfy the differential equations below, and
`eᵢ ∂ᵢ Jₛ = 0` whenever `sᵢ = 0`. If `eᵢ` is invertible, the last condition says that `Jₛ` does not depend on `xᵢ`. -/
theorem commutesWith_hamiltonian_iff {A : MultivarPsiDO n 𝕜} (hA : NonPos A) (e : Fin n → 𝕜) (c : Fin n → Fin n → 𝕜)
    (lam : Fin n → 𝕜) : CommutesWith (hamiltonian e c) lam A ↔
      (∀ s, ∑ i, e i • (2 * ConfigRing.pderiv i (coeffFam A (s + Pi.single i 1)) +
          ConfigRing.pderiv i (ConfigRing.pderiv i (coeffFam A s))) +
        ∑ r ∈ (multiIdxLeCoord s).erase 0, multiGenChooseVec (fun i => lam i - s i + r i) r •
          (coeffFam A (s - r) * (CommDerivFamily.configRing n 𝕜).iterMulti r (potential c)) = 0) ∧
      ∀ s i, s i = 0 → e i • ConfigRing.pderiv i (coeffFam A s) = 0 := by
  have hexp (s : Fin n → ℕ) (i : Fin n) : negExp s - Pi.single i 1 = negExp (s + Pi.single i 1) := by
    funext j
    rw [Pi.sub_apply]
    change -(s j : ℤ) - (Pi.single i 1 : Fin n → ℤ) j = -((s j + (Pi.single i 1 : Fin n → ℕ) j : ℕ) : ℤ)
    by_cases h : j = i
    · subst h; rw [Pi.single_eq_same, Pi.single_eq_same]; push_cast; ring
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h]; push_cast; ring
  have hcoeff (s : Fin n → ℕ) : (hamiltonian e c * A - A * tauVec lam (hamiltonian e c)).coeffMono (negExp s) =
      ∑ i, e i • (2 * ConfigRing.pderiv i (coeffFam A (s + Pi.single i 1)) +
          ConfigRing.pderiv i (ConfigRing.pderiv i (coeffFam A s))) +
        ∑ r ∈ (multiIdxLeCoord s).erase 0, multiGenChooseVec (fun i => lam i - s i + r i) r •
          (coeffFam A (s - r) * (CommDerivFamily.configRing n 𝕜).iterMulti r (potential c)) := by
    have h1 := coeffFam_mul_tauVec_ofCoeff hA lam (potential c) s
    have h0 : s - 0 = s := funext fun i => Nat.sub_zero _
    rw [← Finset.add_sum_erase _ _ (mem_multiIdxLeCoord.mpr fun i => Nat.zero_le _ : 0 ∈ multiIdxLeCoord s),
      multiGenChooseVec_zero, one_smul, h0, CommDerivFamily.iterMulti_zero] at h1
    rw [coeffMono_commutator]
    simp only [hexp]
    change _ - potential c * coeffFam A s + coeffFam (A * tauVec lam (ofCoeff (potential c))) s = _
    rw [h1]
    unfold coeffFam
    ring
  have hzero : CommutesWith (hamiltonian e c) lam A ↔
      ∀ α, (hamiltonian e c * A - A * tauVec lam (hamiltonian e c)).coeffMono α = 0 := by
    rw [CommutesWith, ← sub_eq_zero]
    exact ⟨fun h α => by rw [h]; rfl, fun h => ext_coeffMono h⟩
  have hprod := NonPos.mul hA (NonPos.tauVec (nonPos_ofCoeff (potential c)) lam)
  rw [hzero]
  constructor
  · refine fun h => ⟨fun s => (hcoeff s).symm.trans (h _), fun s i hi => ?_⟩
    -- the coefficient of `∂^(-s) ∂ᵢ`
    have h1 := h (negExp s + Pi.single i 1)
    have hpos : 0 < (negExp s + Pi.single i 1 : Fin n → ℤ) i := by simp [hi]
    rw [coeffMono_commutator, hprod _ i hpos, hA _ i hpos, mul_zero, sub_zero, add_zero,
      Finset.sum_eq_single i] at h1
    · rw [add_sub_cancel_right, map_zero, map_zero, add_zero, ← mul_smul_comm] at h1
      have h2 : algebraMap ℚ (ConfigRing n 𝕜) (1 / 2) * 2 = 1 := by
        rw [← map_ofNat (algebraMap ℚ (ConfigRing n 𝕜)) 2, ← map_mul]; norm_num
      calc _ = (algebraMap ℚ (ConfigRing n 𝕜) (1 / 2) * 2) * (e i • ConfigRing.pderiv i (coeffFam A s)) := by
            rw [h2, one_mul]
        _ = 0 := by rw [mul_assoc]; exact (congrArg _ h1).trans (mul_zero _)
    · intro j _ hj
      have hpos' : 0 < (negExp s + Pi.single i 1 - Pi.single j 1 : Fin n → ℤ) i := by
        rw [Pi.sub_apply, Pi.single_eq_of_ne (Ne.symm hj), sub_zero]; exact hpos
      rw [hA _ i hpos', map_zero, map_zero, mul_zero, add_zero, smul_zero]
    · exact fun h => absurd (Finset.mem_univ i) h
  · rintro ⟨h1, h2⟩ α
    by_cases hp : ∃ k, 0 < α k
    · obtain ⟨k, hk⟩ := hp
      rw [coeffMono_commutator, hprod _ k hk, hA _ k hk, mul_zero, sub_zero, add_zero]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_zero, map_zero, add_zero]
      by_cases h : ∃ l, 0 < (α - Pi.single i 1 : Fin n → ℤ) l
      · obtain ⟨l, hl⟩ := h
        rw [hA _ l hl, map_zero, mul_zero, smul_zero]
      · push Not at h
        -- only the term with `αᵢ = 1` is left
        have hki : k = i := by
          by_contra hki
          have := h k
          rw [Pi.sub_apply, Pi.single_eq_of_ne hki] at this
          omega
        subst hki
        let s : Fin n → ℕ := fun l => (-(α - Pi.single k 1 : Fin n → ℤ) l).toNat
        have hs : negExp s = α - Pi.single k 1 := funext fun l => by
          change -(((-(α - Pi.single k 1 : Fin n → ℤ) l).toNat : ℕ) : ℤ) = _
          rw [Int.toNat_of_nonneg (neg_nonneg.mpr (h l)), neg_neg]
        have hsk : s k = 0 := by
          have h3 := h k
          have h4 : (α - Pi.single k 1 : Fin n → ℤ) k = α k - 1 := by rw [Pi.sub_apply, Pi.single_eq_same]
          change (-(α - Pi.single k 1 : Fin n → ℤ) k).toNat = 0
          omega
        have h5 := h2 s k hsk
        rw [← hs, ← mul_smul_comm]
        exact (congrArg _ h5).trans (mul_zero _)
    · push Not at hp
      let s : Fin n → ℕ := fun l => (-α l).toNat
      have hs : negExp s = α := funext fun l => by
        change -(((-α l).toNat : ℕ) : ℤ) = _
        rw [Int.toNat_of_nonneg (neg_nonneg.mpr (hp l)), neg_neg]
      rw [← hs, hcoeff]
      exact h1 s

end W1Infinity.Calogero
