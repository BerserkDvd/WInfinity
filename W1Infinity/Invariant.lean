module

public import W1Infinity.Triality
public import W1Infinity.Triangular

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Triality-invariant generators

Put `w₁ = J`, `w₂ = T`, `w₃ = V` and `w_{s+1} = V₍₁₎w_s/(s+1)` for `s ≥ 3` (`invGen`, with indices
starting at zero). These fields are fixed by all triality isomorphisms (`triality_invGen`). In free
bosons with derivatives set to zero, `w_s` becomes the power sum `(-p)^(s-1) (∑ xᵢˢ)/s`, `p = ε₁ε₂`
(`symbol_invGen`), whereas `u_s` becomes `p^(s-1) e_s`. By Newton's identities `w_s = u_s + ⋯`, so the
ordered monomials in the `w_s` and their derivatives form a basis over every base ring
(`invBasis`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.VOA W1Infinity.Fock VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact

open MvPolynomial (X C pderiv esymm psum rename)

/-! ### Power sums -/

section PowerSums

variable {R : Type*} [CommRing R]

/-- `∑ᵢ xᵢ² ∂ᵢ` maps `∑ xᵢᵏ` to `k ∑ xᵢᵏ⁺¹`. -/
theorem sqDeriv_psum (N k : ℕ) :
    sqDeriv R N (psum (Fin N) R k) = (k : R) • psum (Fin N) R (k + 1) := by
  unfold sqDeriv
  rw [psum, psum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj => by
    rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_of_ne hj, mul_zero]]
  rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self, mul_one, MvPolynomial.smul_eq_C_mul,
    map_natCast]
  cases k with
  | zero => simp
  | succ k => rw [Nat.add_sub_cancel]; ring

/-- Newton's identities: the power sum of degree `k ≤ N` is a polynomial in the `e_j` with linear part
`(-1)^(k-1) k e_k`. -/
theorem exists_psum_eq (N k : ℕ) (hk : 0 < k) (hkN : k ≤ N) :
    ∃ f : MvPolynomial (Fin N) R, psum (Fin N) R k = esymmSubst R N f ∧
      MvPolynomial.constantCoeff f = 0 ∧
      linCoeff ⟨k - 1, by omega⟩ f = (-1) ^ (k + 1) * (k : R) := by
  classical
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hX : ∀ (j : ℕ) (hj : 0 < j) (hjN : j ≤ N),
        esymm (Fin N) R j = esymmSubst R N (X ⟨j - 1, by omega⟩) := by
      intro j hj hjN
      rw [esymmSubst, MvPolynomial.aeval_X]
      congr 1
      simp only
      omega
    -- a polynomial for every term of Newton's identity
    have hterm : ∀ a ∈ (Finset.HasAntidiagonal.antidiagonal k).filter
        (fun a : ℕ × ℕ => a.1 ∈ Set.Ioo 0 k), ∃ g : MvPolynomial (Fin N) R,
        (-1) ^ a.1 * esymm (Fin N) R a.1 * psum (Fin N) R a.2 = esymmSubst R N g ∧
        MvPolynomial.constantCoeff g = 0 ∧ linCoeff ⟨k - 1, by omega⟩ g = 0 := by
      intro a ha
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp ha
      have h3 := Finset.HasAntidiagonal.mem_antidiagonal.mp h1
      have h4 : 0 < a.1 ∧ a.1 < k := h2
      obtain ⟨f, hf, hf0, _⟩ := ih a.2 (by omega) (by omega) (by omega)
      refine ⟨(-1) ^ a.1 * X ⟨a.1 - 1, by omega⟩ * f, ?_, ?_, ?_⟩
      · rw [map_mul, map_mul, map_pow, map_neg, map_one, ← hf, ← hX a.1 h4.1 (by omega)]
      · rw [map_mul, hf0, mul_zero]
      · rw [linCoeff_mul, hf0, mul_zero, zero_add, map_mul, MvPolynomial.constantCoeff_X, mul_zero,
          zero_mul]
    choose! g hg hg0 hg1 using hterm
    refine ⟨(-1) ^ (k + 1) * C (k : R) * X ⟨k - 1, by omega⟩ -
      ∑ a ∈ (Finset.HasAntidiagonal.antidiagonal k).filter
        (fun a : ℕ × ℕ => a.1 ∈ Set.Ioo 0 k), g a, ?_, ?_, ?_⟩
    · rw [MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin N) R k hk, map_sub, map_sum]
      congr 1
      · rw [map_mul, map_mul, map_pow, map_neg, map_one, ← hX k hk hkN, ← MvPolynomial.algebraMap_eq,
          AlgHom.commutes, MvPolynomial.algebraMap_eq, map_natCast]
      · exact Finset.sum_congr rfl fun a ha => hg a ha
    · rw [map_sub, map_sum, Finset.sum_eq_zero fun a ha => hg0 a ha, map_mul,
        MvPolynomial.constantCoeff_X, mul_zero, sub_zero]
    · rw [map_sub, map_sum, Finset.sum_eq_zero fun a ha => hg1 a ha, sub_zero, linCoeff_mul,
        linCoeff_X, ite_eq_left rfl, MvPolynomial.constantCoeff_X, mul_zero, zero_add, mul_one,
        map_mul, map_pow, map_neg, map_one, MvPolynomial.constantCoeff_C]

end PowerSums

/-! ### The invariant generators -/

namespace W1Inf

section InvGen

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The triality-invariant generators `w_{s+1}`: `J`, `T`, `V`, and then
`w_{s+1} = V₍₁₎w_s/(s+1)`. -/
def invGen (ε₁ ε₂ ψ : R) : ℕ → W1Inf R ε₁ ε₂ ψ
  | 0 => J ε₁ ε₂ ψ
  | 1 => stress ε₁ ε₂ ψ
  | 2 => spin3 ε₁ ε₂ ψ
  | s + 3 => ratInv R (s + 4) • prod (𝕜 := R) 1 (spin3 ε₁ ε₂ ψ) (invGen ε₁ ε₂ ψ (s + 2))

theorem invGen_succ (ε₁ ε₂ ψ : R) (s : ℕ) : invGen ε₁ ε₂ ψ (s + 3) =
    ratInv R (s + 4) • prod (𝕜 := R) 1 (spin3 ε₁ ε₂ ψ) (invGen ε₁ ε₂ ψ (s + 2)) := rfl

theorem invGen_mem_wt (ε₁ ε₂ ψ : R) : ∀ s : ℕ, invGen ε₁ ε₂ ψ s ∈ wt R ε₁ ε₂ ψ (s + 1)
  | 0 => gen_mem_wt 0
  | 1 => by have h := stress_mem_wt ε₁ ε₂ ψ; norm_num; exact h
  | 2 => by have h := spin3_mem_wt ε₁ ε₂ ψ; norm_num; exact h
  | s + 3 => by
    have h := prod_mem_wt (spin3_mem_wt ε₁ ε₂ ψ) (invGen_mem_wt ε₁ ε₂ ψ (s + 2)) 1
    have e : (3 : ℤ) + (((s + 2 : ℕ) : ℤ) + 1) - 1 - 1 = ((s + 3 : ℕ) : ℤ) + 1 := by push_cast; ring
    rw [e] at h
    rw [invGen_succ]
    exact Submodule.smul_mem _ _ h

theorem map_invGen {S : Type*} [CommRing S] [Algebra ℚ S] {ε₁ ε₂ ψ : R} {ε₁' ε₂' ψ' : S}
    (f : R →+* S) (h₁ : f ε₁ = ε₁') (h₂ : f ε₂ = ε₂') (h₃ : f ψ = ψ') :
    ∀ s : ℕ, map f h₁ h₂ h₃ (invGen ε₁ ε₂ ψ s) = invGen ε₁' ε₂' ψ' s
  | 0 => map_gen f h₁ h₂ h₃ 0
  | 1 => map_stress f h₁ h₂ h₃
  | 2 => map_spin3 f h₁ h₂ h₃
  | s + 3 => by
    rw [invGen_succ, invGen_succ, map_smulₛₗ, (map_isVertexHom f h₁ h₂ h₃).map_prod, map_spin3,
      map_invGen f h₁ h₂ h₃ (s + 2), map_ratInv]

/-- A homomorphism between two such algebras that fixes `J`, `T`, `V` fixes all `w_s`. -/
theorem hom_invGen {ε₁ ε₂ ψ ε₁' ε₂' ψ' : R}
    (f : VertexAlgHom R (W1Inf R ε₁ ε₂ ψ) (W1Inf R ε₁' ε₂' ψ'))
    (hf : ∀ i, f (lowSpin ε₁ ε₂ ψ i) = lowSpin ε₁' ε₂' ψ' i) :
    ∀ s : ℕ, f (invGen ε₁ ε₂ ψ s) = invGen ε₁' ε₂' ψ' s
  | 0 => hf 0
  | 1 => hf 1
  | 2 => hf 2
  | s + 3 => by
    have h2 : f (spin3 ε₁ ε₂ ψ) = spin3 ε₁' ε₂' ψ' := hf 2
    rw [invGen_succ, invGen_succ, map_smul, VertexAlgHom.map_prod, h2, hom_invGen f hf (s + 2)]

/-- **The generators `w_s` are fixed by triality.** -/
theorem triality_invGen (ε : Fin 3 → R) (hε : ∑ i, ε i = 0) (π : Equiv.Perm (Fin 3)) (ψ : R)
    (s : ℕ) : triality ε hε π ψ (invGen (ε (π 0)) (ε (π 1)) ψ s) = invGen (ε 0) (ε 1) ψ s :=
  hom_invGen (triality ε hε π ψ).hom (triality_lowSpin ε hε π ψ) s

end InvGen

/-! ### Symbols -/

section Symbols

variable {R : Type*} [CommRing R] [Algebra ℚ R] (ε₁ ε₂ : Rˣ) (N : ℕ)

/-- The symbol of `V₍₁₎y`. -/
theorem symbol_spin3_mul (y : W1Inf R ε₁ ε₂ (N * level₃ ε₁ ε₂)) :
    symbol (toFock ε₁ ε₂ N (prod (𝕜 := R) 1 (spin3 (ε₁ : R) ε₂ _) y)) =
      (-(ε₁ * ε₂ : R)) • sqDeriv R N (symbol (toFock ε₁ ε₂ N y)) := by
  rw [VertexAlgHom.map_prod, symbol_one, symbol_spin3]
  have h3 : (3 : MvPolynomial (Fin N) R) * C (third R) = 1 := by
    rw [← map_ofNat C 3, ← map_mul, three_mul_third, map_one]
  have hp : C (ε₁ : R) * C (ε₂ : R) * C (level₃ ε₁ ε₂) = (-1 : MvPolynomial (Fin N) R) := by
    rw [← map_mul, ← map_mul, mul_level₃, map_neg, map_one]
  unfold sqDeriv
  rw [Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Derivation.map_smul, pderiv_psum_three]
  simp only [MvPolynomial.smul_eq_C_mul, map_mul, map_pow, map_neg]
  linear_combination (C (ε₁ : R) * C (ε₂ : R) * X i ^ 2 *
    pderiv i (symbol (toFock ε₁ ε₂ N y)) * 3 * C (third R)) * hp -
    (C (ε₁ : R) * C (ε₂ : R) * X i ^ 2 * pderiv i (symbol (toFock ε₁ ε₂ N y))) * h3

omit [Algebra ℚ R] in
theorem psum_one_eq : psum (Fin N) R 1 = esymm (Fin N) R 1 := by
  rw [MvPolynomial.psum_one, MvPolynomial.esymm_one]

theorem psum_two_eq : psum (Fin N) R 2 =
    esymm (Fin N) R 1 ^ 2 - 2 * esymm (Fin N) R 2 := by
  have h1 := sqDeriv_psum (R := R) N 1
  have h2 := sqDeriv_esymm (R := R) N 1
  rw [psum_one_eq, h2] at h1
  push_cast at h1
  rw [one_smul] at h1
  rw [← h1]
  ring

/-- **The symbol of `w_{s+1}` is the power sum `(-p)^s/(s+1) ∑ xᵢ^(s+1)`.** -/
theorem symbol_invGen : ∀ s : ℕ, symbol (toFock ε₁ ε₂ N (invGen (ε₁ : R) ε₂ _ s)) =
    ((-(ε₁ * ε₂ : R)) ^ s * ratInv R (s + 1)) • psum (Fin N) R (s + 1)
  | 0 => by
    have h := symbol_toFock_gen ε₁ ε₂ N 0
    have h1 : ratInv R 1 = 1 := by unfold ratInv; simp
    rw [pow_zero, one_smul] at h
    rw [pow_zero, one_mul, h1, one_smul, psum_one_eq]
    exact h
  | 1 => by
    change symbol (toFock ε₁ ε₂ N (stress (ε₁ : R) ε₂ _)) =
      ((-(ε₁ * ε₂ : R)) ^ 1 * ratInv R 2) • psum (Fin N) R 2
    unfold stress
    rw [← half_eq_ratInv, psum_two_eq]
    simp only [map_sub, map_smul, VertexAlgHom.map_prod, VertexAlgHom.map_T, symbol_mul, symbol_T,
      smul_zero, sub_zero, symbol_toFock_gen]
    have h2 : (2 : MvPolynomial (Fin N) R) * C (half R) = 1 := by
      rw [← map_ofNat C 2, ← map_mul, two_mul_half, map_one]
    simp only [MvPolynomial.smul_eq_C_mul, map_mul, map_pow, map_neg]
    linear_combination (-(C (ε₁ : R) * C (ε₂ : R) * esymm (Fin N) R 2)) * h2
  | 2 => by
    change symbol (toFock ε₁ ε₂ N (spin3 (ε₁ : R) ε₂ _)) = _
    rw [symbol_spin3, neg_sq, third_eq_ratInv]
  | s + 3 => by
    rw [invGen_succ, map_smul, map_smul, symbol_spin3_mul, symbol_invGen (s + 2)]
    have h1 : sqDeriv R N (((-(ε₁ * ε₂ : R)) ^ (s + 2) * ratInv R (s + 2 + 1)) •
        psum (Fin N) R (s + 2 + 1)) = ((-(ε₁ * ε₂ : R)) ^ (s + 2) * ratInv R (s + 2 + 1)) •
          (((s + 2 + 1 : ℕ) : R) • psum (Fin N) R (s + 2 + 1 + 1)) := by
      rw [← sqDeriv_psum]
      unfold sqDeriv
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [Derivation.map_smul, mul_smul_comm]
    rw [h1, smul_smul, smul_smul, smul_smul]
    congr 1
    have h2 := mul_ratInv R (Nat.succ_pos (s + 2))
    linear_combination (ratInv R (s + 4) * (-(ε₁ * ε₂ : R)) ^ (s + 3)) * h2

end Symbols

/-! ### The basis -/

section Basis

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The coefficient of `u_{s+1}` in `w_{s+1}` is one. -/
theorem invGen_coeff (ε₁ ε₂ ψ : R) (s : ℕ) :
    (invGen ε₁ ε₂ ψ s).coeff (Finsupp.single (s, 0) 1) = 1 := by
  have hU : (invGen Par.e₁ Par.e₂ Par.ψ s).coeff (Finsupp.single (s, 0) 1) - 1 = 0 := by
    refine par_eq_zero (s + 1) fun a b N hN => ?_
    obtain ⟨f, hf, _, hf1⟩ := exists_psum_eq (R := ℚ) N (s + 1) (Nat.succ_pos s) hN
    have h := coeff_gen_of_symbol a b N ⟨s, by omega⟩ (invGen (a : ℚ) b _ s)
      (((-(a * b : ℚ)) ^ s * ratInv ℚ (s + 1)) • f) (by rw [symbol_invGen, hf, map_smul])
    have h1 : linCoeff (⟨s, by omega⟩ : Fin N) f = (-1) ^ (s + 1 + 1) * ((s + 1 : ℕ) : ℚ) := hf1
    rw [map_smul, h1, smul_eq_mul] at h
    have h2 : ((a * b : ℚ) ^ s) ≠ 0 := pow_ne_zero _ (mul_ne_zero a.ne_zero b.ne_zero)
    have h3 : (invGen (a : ℚ) b (N * level₃ a b) s).coeff (Finsupp.single (s, 0) 1) = 1 := by
      refine mul_right_cancel₀ h2 (h.trans ?_)
      have h4 := mul_ratInv ℚ (Nat.succ_pos s)
      have h5 : (-(a * b : ℚ)) ^ s * (-1) ^ (s + 1 + 1) = (a * b : ℚ) ^ s := by
        rw [neg_pow, pow_add, pow_add]
        have h6 : ((-1 : ℚ) ^ s) * (-1) ^ s = 1 := by rw [← mul_pow]; simp
        linear_combination ((a * b : ℚ) ^ s) * h6
      linear_combination (((s + 1 : ℕ) : ℚ) * ratInv ℚ (s + 1)) * h5 + ((a * b : ℚ) ^ s) * h4
    have h7 := congrArg (fun y => y.coeff (Finsupp.single (s, 0) 1))
      (map_invGen (paramHom (a : ℚ) b (N * level₃ a b)) (paramHom_e₁ _ _ _) (paramHom_e₂ _ _ _)
        (paramHom_ψ _ _ _) s)
    rw [map_sub, map_one, sub_eq_zero]
    exact h7.trans h3
  have h := congrArg (paramHom ε₁ ε₂ ψ) hU
  rw [map_sub, map_zero, map_one, sub_eq_zero] at h
  have h7 := congrArg (fun y => y.coeff (Finsupp.single (s, 0) 1))
    (map_invGen (paramHom ε₁ ε₂ ψ) (paramHom_e₁ _ _ _) (paramHom_e₂ _ _ _) (paramHom_ψ _ _ _) s)
  exact h7.symm.trans h

theorem invGen_isGenerating (ε₁ ε₂ ψ : R) : IsGenerating (invGen ε₁ ε₂ ψ) :=
  ⟨invGen_mem_wt ε₁ ε₂ ψ, fun s => by rw [invGen_coeff]; exact isUnit_one⟩

/-- **The basis of ordered monomials in the triality-invariant generators.** -/
def invBasis (ε₁ ε₂ ψ : R) : Module.Basis WMonomial R (W1Inf R ε₁ ε₂ ψ) :=
  generatorBasis (invGen_isGenerating ε₁ ε₂ ψ)

theorem invBasis_apply (ε₁ ε₂ ψ : R) (m : WMonomial) :
    invBasis ε₁ ε₂ ψ m = derivWord R (invGen ε₁ ε₂ ψ) (wMonList m) := generatorBasis_apply _ m

theorem map_invBasis {S : Type*} [CommRing S] [Algebra ℚ S] {ε₁ ε₂ ψ : R} {ε₁' ε₂' ψ' : S}
    (f : R →+* S) (h₁ : f ε₁ = ε₁') (h₂ : f ε₂ = ε₂') (h₃ : f ψ = ψ') (m : WMonomial) :
    map f h₁ h₂ h₃ (invBasis ε₁ ε₂ ψ m) = invBasis ε₁' ε₂' ψ' m := by
  rw [invBasis_apply, invBasis_apply, (map_isVertexHom f h₁ h₂ h₃).map_derivWord]
  congr 1
  funext s
  exact map_invGen f h₁ h₂ h₃ s

/-- Triality fixes the basis. -/
theorem triality_invBasis (ε : Fin 3 → R) (hε : ∑ i, ε i = 0) (π : Equiv.Perm (Fin 3)) (ψ : R)
    (m : WMonomial) :
    triality ε hε π ψ (invBasis (ε (π 0)) (ε (π 1)) ψ m) = invBasis (ε 0) (ε 1) ψ m := by
  rw [invBasis_apply, invBasis_apply]
  refine ((isVertexHom_of_hom (triality ε hε π ψ).hom).map_derivWord _ _).trans ?_
  congr 1
  funext s
  exact triality_invGen ε hε π ψ s

end Basis

end W1Inf

end W1Infinity
