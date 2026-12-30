module

public import W1Infinity.Calogero.SphereCorrelators

import VertexAlgebraTools.DifferentialOperators.MatrixUniqueness
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The powers of the matching operator and the Calogero Hamiltonian

Let `F_n(c)` be the sum over all sets of disjoint pairs of `n` points of the operators
`∏_{pairs} c/(xᵢ-xⱼ)² ∏_{others} ∂ₗ` (`wickOperator`), for example

`F₂(c) = ∂₁∂₂ + c/(x₁-x₂)²`,
`F₃(c) = ∂₁∂₂∂₃ + c/(x₁-x₂)² ∂₃ + c/(x₁-x₃)² ∂₂ + c/(x₂-x₃)² ∂₁`.

It is the correlator of `n` Miura operators `∂ + a(x)` of one free boson `a` with the operator product
`a(x)a(y) ∼ c/(x-y)²`. The power `F_n(c)^λ` is defined for every `λ`, as an operator `A ∏ᵢ ∂ᵢ^λ` with
`A = wickPowerFactor n c λ`.

`eq_wickPowerFactor_iff`: **for every coupling `c` and every exponent `λ` the power `F_n(c)^λ` is the only normalized
operator with the exponent `λ` that commutes with the rational Calogero Hamiltonian** `∑ᵢ ∂ᵢ² - c ∑_{i≠j} (xᵢ-xⱼ)⁻²`.
The numbers `c` and `λ` are elements of any commutative `ℚ`-algebra.

## Proof

For `c = β(β-1)` and `λ = cψ` the operator is the correlator of the Miura operators of `W_{1+∞}` with the parameters
`(β, 1-β, -1)` and the level `ψ`, so it commutes with the Hamiltonian. In particular `F_n(c)` commutes with it for
`c = (k+1)(k+2)`, `k = 0, 1, 2, …`. The coefficients of the commutator are polynomials in `c`, so they vanish for all
`c`. An operator that commutes with `F_n(c)` commutes with its powers.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Calogero

open VertexAlgebraTools Calogero W1Infinity.Fock
open W1Inf PsiDS
open Finset (range)

variable {R : Type*} [CommRing R] [Algebra ℚ R] {n : ℕ}

/-! ### The parameters `(β, 1-β, -1)` -/

/-- The parameters `(ε₁, ε₂, ε₃) = (β, 1-β, -1)`. -/
def betaEps (β : R) : Fin 3 → R := ![β, 1 - β, -1]

omit [Algebra ℚ R] in
/-- The three parameters add up to zero. -/
theorem sum_betaEps (β : R) : ∑ i, betaEps β i = 0 := by
  rw [Fin.sum_univ_three]
  change β + (1 - β) + -1 = 0
  ring

omit [Algebra ℚ R] in
/-- `ε₁ε₂ε₃ = β(β-1)`. -/
theorem prod_betaEps (β : R) : ∏ i, betaEps β i = β * (β - 1) := by
  rw [Fin.prod_univ_three]
  change β * (1 - β) * -1 = _
  ring

omit [Algebra ℚ R] in
/-- The exponent of the last direction is `λ = β(β-1)ψ`. -/
theorem exponent_betaEps (β ψ : R) : exponent (betaEps β) ψ 2 = β * (β - 1) * ψ := by
  rw [exponent, show rot 2 0 = 0 from rfl, show rot 2 1 = 1 from rfl]
  change -(β * (1 - β) * ψ) = _
  ring

/-- For the last direction and the parameters `(β, 1-β, -1)` the Hamiltonian is the rational Calogero Hamiltonian with
`c = β(β-1)`. -/
theorem miuraHamiltonian_betaEps (n : ℕ) (β : R) :
    miuraHamiltonian (betaEps β) (fun _ : Fin n => 2) = calogero n (β * (β - 1)) := by
  have h : (betaEps β) 2 = -1 := rfl
  unfold miuraHamiltonian calogero
  simp only [h, prod_betaEps, neg_neg, neg_mul_neg, mul_one, Ring.inverse_one]

/-- For the last direction and the parameters `(β, 1-β, -1)` the correlators are the powers `F_n(c)^λ` with
`c = β(β-1)` and `λ = cψ`. -/
theorem miuraCorrelator_betaEps (β ψ : R) : miuraCorrelator (betaEps β) (sum_betaEps β) ψ (fun _ : Fin n => 2) =
    wickPowerFactor n (β * (β - 1)) (β * (β - 1) * ψ) := by
  have h1 : IsUnit (betaEps β 2) := (isUnit_one.neg : IsUnit (-1 : R))
  have h2 : Ring.inverse (betaEps β 2) = -1 := by
    have h3 : betaEps β 2 = ((-1 : Rˣ) : R) := rfl
    rw [h3, Ring.inverse_unit]
    simp
  rw [miuraCorrelator_const _ _ _ h1, exponent_betaEps, prod_betaEps, h2]
  congr 1
  ring

/-! ### Polynomials in the coupling -/

/-- A polynomial function that vanishes at the numbers `(k+1)(k+2)`, `k = 0, 1, 2, …`, vanishes. -/
theorem eq_zero_of_pronic {M : Type*} [AddCommGroup M] [Module R M] {F : R → M} (hF : IsPolyFun R F)
    (h : ∀ k : ℕ, F (((k : R) + 1) * (k + 2)) = 0) (a : R) : F a = 0 := by
  obtain ⟨N, v, hv⟩ := hF
  let p : Polynomial R := (Polynomial.X + Polynomial.C 1) * (Polynomial.X + Polynomial.C 2)
  have hp (x : R) : p.eval x = (x + 1) * (x + 2) := by simp [p]
  have hdeg : p.natDegree ≤ 2 := by simp only [p]; compute_degree
  have hlead : p.coeff 2 = 1 := by
    have h1 : p = Polynomial.X ^ 2 + (Polynomial.C 3 * Polynomial.X + Polynomial.C 2) := by
      simp only [p]
      rw [show (Polynomial.C 3 : Polynomial R) = Polynomial.C 1 + Polynomial.C 2 by rw [← map_add]; norm_num,
        Polynomial.C_1]
      ring
    rw [h1]
    simp
  -- all coefficients vanish
  suffices H : ∀ (N : ℕ) (v : ℕ → M), (∀ k : ℕ, ∑ d ∈ range N, (((k : R) + 1) * (k + 2)) ^ d • v d = 0) →
      ∀ d < N, v d = 0 by
    rw [hv]
    exact Finset.sum_eq_zero fun d hd => by
      rw [H N v (fun k => by rw [← hv, h]) d (Finset.mem_range.mp hd), smul_zero]
  clear hv h v N
  intro N
  induction N with
  | zero => exact fun _ _ d hd => absurd hd (Nat.not_lt_zero d)
  | succ N ih =>
    intro v h
    -- the coefficient of the highest power of `k`
    have h1 : ∀ j < 2 * N + 1, ∑ d ∈ range (N + 1), (p ^ d).coeff j • v d = 0 := by
      refine IsPolyFun.coeff_eq_zero_of_nat (𝕜 := R) (2 * N + 1) (fun j => ∑ d ∈ range (N + 1), (p ^ d).coeff j • v d)
        fun k => ?_
      rw [← h k]
      simp only [Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd' := Finset.mem_range.mp hd
      rw [← hp, ← Polynomial.eval_pow, Polynomial.eval_eq_sum_range' (n := 2 * N + 1) (lt_of_le_of_lt
        (Polynomial.natDegree_pow_le_of_le d hdeg) (by omega)), Finset.sum_smul]
      exact Finset.sum_congr rfl fun j _ => by rw [smul_smul, mul_comm]
    have h2 := h1 (N * 2) (by omega)
    rw [Finset.sum_range_succ, Polynomial.coeff_pow_of_natDegree_le hdeg, hlead, one_pow, one_smul,
      Finset.sum_eq_zero fun d hd => by
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (Polynomial.natDegree_pow_le_of_le d hdeg)
          (by have := Finset.mem_range.mp hd; omega)), zero_smul], zero_add] at h2
    intro d hd
    rcases Nat.lt_succ_iff_lt_or_eq.mp hd with hd' | rfl
    · refine ih v (fun k => ?_) d hd'
      have h3 := h k
      rwa [Finset.sum_range_succ, h2, smul_zero, add_zero] at h3
    · exact h2

omit [Algebra ℚ R] in
/-- A monomial `cᵏ v` is a polynomial function of `c`. -/
theorem isPolyFun_pow_smul {M : Type*} [AddCommGroup M] [Module R M] (k : ℕ) (v : M) :
    IsPolyFun R fun c => c ^ k • v :=
  ⟨k + 1, fun d => if d = k then v else 0, fun a => by
    dsimp only
    rw [Finset.sum_eq_single k]
    · rw [ite_eq_left rfl]
    · intro d _ hd; rw [ite_eq_right hd, smul_zero]
    · exact fun h => absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) h⟩

/-! ### The operator `F_n(c)` -/

/-- The coefficients of `F_n(c) ∏ᵢ ∂ᵢ⁻¹`. -/
theorem coeffFam_wickPowerFactor_one (c : R) (s : Fin n → ℕ) : coeffFam (wickPowerFactor n c 1) s =
    ∑ σ ∈ matchingSet (Finset.univ : Finset (Fin n)),
      if fixedExponents σ = fun i => 1 - (s i : ℤ) then matchingCoeff Finset.univ c σ else 0 := by
  have h : (fun i => -(s i : ℤ)) - (fun _ => -1) = fun i => 1 - (s i : ℤ) := funext fun i => by
    rw [Pi.sub_apply]; ring
  unfold coeffFam wickPowerFactor
  rw [fractionalPowFactor_one, prodDerivPow, coeffMono_mul_xiPow, h, wickOperator, coeffMono_sum]
  exact Finset.sum_congr rfl fun σ _ => coeffMono_singleMon _ _ _

/-- The coefficients of `F_n(c) ∏ᵢ ∂ᵢ⁻¹` are polynomials in `c`. -/
theorem isPolyFun_coeffFam (s : Fin n → ℕ) : IsPolyFun R fun c => coeffFam (wickPowerFactor n c 1) s := by
  simp only [coeffFam_wickPowerFactor_one]
  refine IsPolyFun.sum _ fun σ _ => ?_
  split
  · have h (c : R) : matchingCoeff (Finset.univ : Finset (Fin n)) c σ =
        c ^ (Finset.univ.filter fun i => i < σ i).card • matchingCoeff Finset.univ (1 : R) σ := by
      unfold matchingCoeff
      rw [Finset.prod_smul, Finset.prod_const]
      simp only [one_smul]
    rw [funext h]
    exact isPolyFun_pow_smul _ _
  · exact IsPolyFun.const 0

/-- The number of points in the pairs of a matching is twice the number of pairs. -/
theorem natWeight_of_matching {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ matchingSet (Finset.univ : Finset (Fin n)))
    {s : Fin n → ℕ} (hs : fixedExponents σ = fun i => 1 - (s i : ℤ)) :
    natWeight s = 2 * (Finset.univ.filter fun i => i < σ i).card := by
  have hinv (i : Fin n) : σ (σ i) = i := by
    simpa [Equiv.Perm.mul_apply] using Equiv.Perm.ext_iff.mp (mem_matchingSet.mp hσ).1 i
  have h1 (i : Fin n) : s i = (if i < σ i then 1 else 0) + if σ i < i then 1 else 0 := by
    have h2 : (if σ i = i then (1 : ℤ) else 0) = 1 - (s i : ℤ) := congrFun hs i
    rcases lt_trichotomy i (σ i) with h | h | h
    · rw [ite_eq_right h.ne'] at h2
      rw [ite_eq_left h, ite_eq_right h.not_gt]
      omega
    · rw [ite_eq_left h.symm] at h2
      rw [ite_eq_right (by rw [← h]; exact lt_irrefl _), ite_eq_right (by rw [← h]; exact lt_irrefl _)]
      omega
    · rw [ite_eq_right h.ne] at h2
      rw [ite_eq_right h.not_gt, ite_eq_left h]
      omega
  have h3 : (Finset.univ.filter fun i => σ i < i).card = (Finset.univ.filter fun i => i < σ i).card := by
    refine Finset.card_bij (fun i _ => σ i) (fun i hi => ?_) (fun i _ j _ h => σ.injective h) fun j hj => ?_
    · rw [Finset.mem_filter] at hi ⊢
      exact ⟨Finset.mem_univ _, by rw [hinv]; exact hi.2⟩
    · rw [Finset.mem_filter] at hj
      exact ⟨σ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hinv]; exact hj.2⟩, hinv j⟩
  unfold natWeight
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib, ← Finset.card_filter, ← Finset.card_filter, h3,
    two_mul]

/-- The operator `F_n(c)` is normalized: a set of `m` pairs contributes a homogeneous polynomial of degree `2m`. -/
theorem isNormalized_wickPowerFactor_one (c : R) : IsNormalized (wickPowerFactor n c 1) where
  nonPos := nonPos_correlatorFactor c 1
  leading := by
    have h1 : (fun i : Fin n => 1 - ((0 : Fin n → ℕ) i : ℤ)) = fun _ => 1 := funext fun i => by simp
    rw [coeffFam_wickPowerFactor_one, h1, Finset.sum_eq_single 1]
    · rw [ite_eq_left (funext fun i => by simp [fixedExponents])]
      simp [matchingCoeff]
    · intro σ _ hσ
      refine ite_eq_right fun h => hσ (Equiv.ext fun i => ?_)
      have h2 : (if σ i = i then (1 : ℤ) else 0) = 1 := congrFun h i
      change σ i = i
      by_contra h3
      rw [ite_eq_right h3] at h2
      exact zero_ne_one h2
    · exact fun h => absurd (one_mem_matchingSet _) h
  mem s := by
    rw [coeffFam_wickPowerFactor_one]
    refine sum_mem fun σ hσ => ?_
    split
    · rename_i hs
      rw [natWeight_of_matching hσ hs, pow_mul, matchingCoeff]
      exact prod_mem_pow _ _ _ fun i _ => Submodule.smul_mem _ _ (Submodule.pow_mem_pow _ (invDiff_mem_invSpan _ _) 2)
    · exact zero_mem _

/-! ### The commutator -/

omit [Algebra ℚ R] in
/-- The potential of equal particles is proportional to the coupling. -/
theorem potential_const (c : R) : potential (fun _ _ : Fin n => c) = c • potential fun _ _ => 1 := by
  unfold potential
  simp only [Finset.smul_sum, one_smul]

/-- **The operator `F_n(c)` commutes with the Calogero Hamiltonian** `∑ᵢ ∂ᵢ² - c ∑_{i≠j} (xᵢ-xⱼ)⁻²`. -/
theorem commute_calogero_wickOperator (n : ℕ) (c : R) : Commute (calogero n c) (wickOperator n c) := by
  have h1 : (fun _ : Fin n => (1 : R)) = fun i => (((fun _ => 1 : Fin n → ℤ) i : ℤ) : R) := funext fun _ => by simp
  have h2 (c : R) : wickPowerFactor n c 1 * xiPow (fun _ => 1) = wickOperator n c := by
    rw [wickPowerFactor, fractionalPowFactor_one, mul_assoc, prodDerivPow, xiPow_mul_xiPow]
    exact mul_one _
  -- the values `c = (k+1)(k+2)`
  have h3 (k : ℕ) : CommutesWith (calogero n (((k : R) + 1) * (k + 2))) (fun _ => 1)
      (wickPowerFactor n (((k : R) + 1) * (k + 2)) 1) := by
    obtain ⟨u, hu⟩ : IsUnit (((k : R) + 1) * (k + 2)) := by
      have h4 := isUnit_natCast_of_pos (R := R) (n := (k + 1) * (k + 2)) (Nat.succ_le_of_lt (by positivity))
      push_cast at h4
      exact h4
    have h4 : ((k : R) + 2) * ((k + 2) - 1) = ((k : R) + 1) * (k + 2) := by ring
    have h5 := commutesWith_miuraCorrelator (betaEps ((k : R) + 2)) (sum_betaEps _) ((u⁻¹ : Rˣ) : R)
      (kind := fun _ : Fin n => 2) fun _ => (isUnit_one.neg : IsUnit (-1 : R))
    rw [miuraHamiltonian_betaEps, miuraCorrelator_betaEps] at h5
    simp only [exponent_betaEps, h4] at h5
    rw [← hu, Units.mul_inv] at h5
    rwa [← hu]
  -- the coefficients of the commutator are polynomials in `c`
  let A (s : Fin n → ℕ) (c : R) : ConfigRing n R := coeffFam (wickPowerFactor n c 1) s
  let Q (s : Fin n → ℕ) (c : R) : ConfigRing n R := ∑ i, (1 : R) • (2 * ConfigRing.pderiv i (A (s + Pi.single i 1) c) +
      ConfigRing.pderiv i (ConfigRing.pderiv i (A s c))) + ∑ r ∈ (multiIdxLeCoord s).erase 0,
        multiGenChooseVec (fun i => (1 : R) - s i + r i) r • (A (s - r) c *
          (CommDerivFamily.configRing n R).iterMulti r (c • potential fun _ _ => 1))
  have key (c : R) : CommutesWith (calogero n c) (fun _ => 1) (wickPowerFactor n c 1) ↔
      (∀ s, Q s c = 0) ∧ ∀ s i, s i = 0 → (1 : R) • ConfigRing.pderiv i (A s c) = 0 := by
    rw [calogero, commutesWith_hamiltonian_iff (nonPos_correlatorFactor c 1), potential_const]
  have hA (s : Fin n → ℕ) : IsPolyFun R (A s) := isPolyFun_coeffFam s
  have hD (i : Fin n) {F : R → ConfigRing n R} (hF : IsPolyFun R F) : IsPolyFun R fun c => ConfigRing.pderiv i (F c) :=
    IsPolyFun.map_linear (ConfigRing.pderiv i).toLinearMap hF
  have hQ (s : Fin n → ℕ) : IsPolyFun R (Q s) := by
    refine IsPolyFun.add (IsPolyFun.sum _ fun i _ => ?_) (IsPolyFun.sum _ fun r _ => ?_)
    · refine IsPolyFun.map_linear (LinearMap.lsmul R (ConfigRing n R) (1 : R)) (IsPolyFun.add ?_ (hD i (hD i (hA s))))
      exact IsPolyFun.map_linear (LinearMap.mulLeft R (2 : ConfigRing n R)) (hD i (hA _))
    · refine IsPolyFun.map_linear (LinearMap.lsmul R (ConfigRing n R) (multiGenChooseVec _ r)) ?_
      exact IsPolyFun.mul_bilinear (LinearMap.mul R (ConfigRing n R)) (hA (s - r)) (IsPolyFun.map_linear
        ((CommDerivFamily.configRing n R).iterMulti r) (IsPolyFun.id_smul (IsPolyFun.const (potential fun _ _ => 1))))
  rw [← h2, ← commutesWith_intCast, ← h1, key]
  exact ⟨fun s => eq_zero_of_pronic (hQ s) (fun k => ((key _).mp (h3 k)).1 s) c, fun s i hi =>
    eq_zero_of_pronic (IsPolyFun.map_linear (LinearMap.lsmul R (ConfigRing n R) (1 : R)) (hD i (hA s)))
      (fun k => ((key _).mp (h3 k)).2 s i hi) c⟩

/-- **The powers of `F_n(c)` commute with the Calogero Hamiltonian**, for every exponent. -/
theorem commutesWith_wickPowerFactor (n : ℕ) (c lam : R) :
    CommutesWith (calogero n c) (fun _ => lam) (wickPowerFactor n c lam) :=
  fractionalPow_comm_of_comm (wickOperator_isMonic c) (commute_calogero_wickOperator n c) lam

/-- The powers of `F_n(c)` are normalized operators. -/
theorem isNormalized_wickPowerFactor (n : ℕ) (c lam : R) : IsNormalized (wickPowerFactor n c lam) := by
  -- natural powers
  have h (N : ℕ) : IsNormalized (wickPowerFactor n c (N : R)) := by
    induction N with
    | zero => rw [Nat.cast_zero, wickPowerFactor, fractionalPowFactor_zero]; exact isNormalized_one
    | succ N ih =>
      rw [Nat.cast_succ, add_comm, wickPowerFactor, ← fractionalPowFactor_add]
      exact (isNormalized_wickPowerFactor_one c).comp ih fun _ => 1
  -- the coefficients are polynomials in the exponent
  refine ⟨nonPos_correlatorFactor c lam, ?_, fun s => ?_⟩
  · exact IsPolyFun.eq_of_nat (coeffFam_isPolyFun c 0) (IsPolyFun.const 1) (fun N => (h N).leading) lam
  · rw [← Submodule.ker_mkQ (invSpan R n ^ natWeight s), LinearMap.mem_ker]
    refine IsPolyFun.eq_zero_of_nat (IsPolyFun.map_linear (invSpan R n ^ natWeight s).mkQ (coeffFam_isPolyFun c s))
      (fun N => ?_) lam
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact (h N).mem s

/-- **The power `F_n(c)^λ` is the only normalized operator with the exponent `λ` that commutes with the rational
Calogero Hamiltonian** `∑ᵢ ∂ᵢ² - c ∑_{i≠j} (xᵢ-xⱼ)⁻²`, for every coupling `c` and every exponent `λ`. -/
theorem eq_wickPowerFactor_iff {c lam : R} {A : MultivarPsiDO n R} :
    A = wickPowerFactor n c lam ↔ IsNormalized A ∧ CommutesWith (calogero n c) (fun _ => lam) A := by
  refine ⟨?_, fun h => ?_⟩
  · rintro rfl
    exact ⟨isNormalized_wickPowerFactor n c lam, commutesWith_wickPowerFactor n c lam⟩
  · exact eq_of_commutesWith (fun _ => isUnit_one) h.1 (isNormalized_wickPowerFactor n c lam) h.2
      (commutesWith_wickPowerFactor n c lam)

end W1Infinity.Calogero
