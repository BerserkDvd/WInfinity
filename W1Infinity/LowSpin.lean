module

public import W1Infinity.BosonStress
public import W1Infinity.Parameters

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The current `J`, the stress tensor and the central charge

Let `ε₃ = -ε₁ - ε₂`, `σ₂ = ε₁ε₂ + ε₂ε₃ + ε₃ε₁`, `σ₃ = ε₁ε₂ε₃` and `λ = -ε₁ε₂ψ`. In
`W1Inf R ε₁ ε₂ ψ`, over any base ring:

* `current_gen`: the products of `J = u₁` with every generator,
  `J₍ₖ₎ u_s = -(-ε₃)^(k-1) (λ-s+1)⋯(λ-s+k) u_{s-k}` for `1 ≤ k < s`, and `J₍ₛ₎u_s` is a multiple of
  the vacuum (`current_gen_vac`). In particular `J₍₁₎J = ψ`.
* `stress = u₂ - (ε₁ε₂/2) J₍₋₁₎J - ((σ₃ψ + ε₃)/2) TJ` is a conformal vector (`virasoro`) with
  `L₋₁ = T`, `L₀` = conformal weight, and `J` primary. No parameter has to be inverted.
* The central charge is `c = -σ₂ψ - σ₃²ψ³` (`centralCharge`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.VOA W1Infinity.Fock VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact

section Params

variable {R : Type*} [CommRing R]

/-- The central charge `c = -σ₂ψ - σ₃²ψ³` of `W_{1+∞}`. -/
def centralCharge (ε₁ ε₂ ψ : R) : R := -(sigma₂ ε₁ ε₂ * ψ) - sigma₃ ε₁ ε₂ ^ 2 * ψ ^ 3

variable {S : Type*} [CommRing S] (f : R →+* S)

theorem map_lamOf (ε₁ ε₂ ψ : R) : f (lamOf ε₁ ε₂ ψ) = lamOf (f ε₁) (f ε₂) (f ψ) := by
  simp [lamOf]

theorem map_centralCharge (ε₁ ε₂ ψ : R) :
    f (centralCharge ε₁ ε₂ ψ) = centralCharge (f ε₁) (f ε₂) (f ψ) := by
  simp [centralCharge, map_sigma₂, map_sigma₃]

theorem map_currCoeff (q x : R) (j : ℕ) : f (currCoeff q x j) = currCoeff (f q) (f x) j := by
  simp [currCoeff]

end Params

namespace W1Inf

variable {R : Type*} [CommRing R] [Algebra ℚ R]

section Defs

variable (ε₁ ε₂ ψ : R)

/-- The conformal vector `u₂ - (ε₁ε₂/2) J₍₋₁₎J - ((σ₃ψ + ε₃)/2) TJ`. -/
def stress : W1Inf R ε₁ ε₂ ψ :=
  gen ε₁ ε₂ ψ 1 - (half R * (ε₁ * ε₂)) • prod (𝕜 := R) (-1) (J ε₁ ε₂ ψ) (J ε₁ ε₂ ψ) -
    (half R * (sigma₃ ε₁ ε₂ * ψ + eps₃ ε₁ ε₂)) • T (𝕜 := R) (J ε₁ ε₂ ψ)

end Defs

section Map

variable {S : Type*} [CommRing S] [Algebra ℚ S] {ε₁ ε₂ ψ : R} {ε₁' ε₂' ψ' : S} (f : R →+* S)
  (h₁ : f ε₁ = ε₁') (h₂ : f ε₂ = ε₂') (h₃ : f ψ = ψ')

@[simp] theorem map_stress : map f h₁ h₂ h₃ (stress ε₁ ε₂ ψ) = stress ε₁' ε₂' ψ' := by
  have h := map_isVertexHom f h₁ h₂ h₃
  unfold stress
  rw [map_sub, map_sub, map_smulₛₗ, map_smulₛₗ, h.map_prod, h.map_T, map_gen, map_gen]
  simp only [map_mul, map_add, map_half, map_sigma₃, map_eps₃, h₁, h₂, h₃]

/-- `σ₃` is not zero in the ring of universal parameters. -/
theorem sigma₃_univ_ne_zero : sigma₃ Par.e₁ Par.e₂ ≠ 0 := fun h => by
  have h1 := congrArg (paramHom (1 : ℚ) 1 0) h
  norm_num [map_sigma₃, sigma₃, eps₃] at h1

end Map

/-! ### Images in free bosons -/

section Fock

variable (ε₁ ε₂ : Rˣ) (N : ℕ)

theorem toFock_J : toFock ε₁ ε₂ N (J (ε₁ : R) ε₂ _) =
    miura (ε₁ * ε₂ : R) (eps₃ ε₁ ε₂) (level₃ ε₁ ε₂) N 1 := toFock_gen ε₁ ε₂ N 0

theorem toFock_stress : toFock ε₁ ε₂ N (stress (ε₁ : R) ε₂ (N * level₃ ε₁ ε₂)) =
    bosonStress (ε₁ * ε₂ : R) (eps₃ ε₁ ε₂) (level₃ ε₁ ε₂) N := by
  unfold stress bosonStress
  rw [map_sub, map_sub, map_smul, map_smul, VertexAlgHom.map_prod, VertexAlgHom.map_T, toFock_J,
    toFock_gen]
  have h := mul_level₃ ε₁ ε₂
  have e : half R * eps₃ (ε₁ : R) ε₂ * ((N : R) - 1) =
      -(half R * (sigma₃ (ε₁ : R) ε₂ * (N * level₃ ε₁ ε₂) + eps₃ (ε₁ : R) ε₂)) := by
    unfold sigma₃
    linear_combination (half R * eps₃ (ε₁ : R) ε₂ * N) * h
  rw [e, neg_smul, ← sub_eq_add_neg]
  rfl

end Fock

/-! ### Identities over the universal parameters, and their specializations -/

section OPE

variable (ε₁ ε₂ ψ : R)

/-- The zero mode of `J` vanishes. -/
theorem current_zero (x : W1Inf R ε₁ ε₂ ψ) : prod (𝕜 := R) 0 (J ε₁ ε₂ ψ) x = 0 := by
  -- it is a derivation, so it is enough to treat the generators
  have hU : ∀ s, prod (𝕜 := Par) 0 (J Par.e₁ Par.e₂ Par.ψ) (gen Par.e₁ Par.e₂ Par.ψ s) = 0 := by
    intro s
    refine eq_zero_of_fock fun a b N => ?_
    rw [(ofUniv_isVertexHom _ _ _).map_prod, map_gen, VertexAlgHom.map_prod, toFock_J]
    exact miura_one_zero (mul_level₃ a b) N _
  have hg : ∀ s, prod (𝕜 := R) 0 (J ε₁ ε₂ ψ) (gen ε₁ ε₂ ψ s) = 0 := by
    intro s
    have h := congrArg (ofUniv ε₁ ε₂ ψ) (hU s)
    rwa [(ofUniv_isVertexHom _ _ _).map_prod, map_gen, map_gen, map_zero] at h
  have hle : allWords R (gen ε₁ ε₂ ψ) ≤ LinearMap.ker (prod (𝕜 := R) 0 (J ε₁ ε₂ ψ)) := by
    refine allWords_le ?_ fun i r y hy => ?_
    · rw [LinearMap.mem_ker, prod_vac_nonneg _ _ (le_refl 0)]
    · rw [LinearMap.mem_ker] at hy ⊢
      rw [prod_zero_leibniz, hg, hy, map_zero, LinearMap.zero_apply, map_zero, add_zero]
  exact LinearMap.mem_ker.mp (hle (allWords_gen ε₁ ε₂ ψ ▸ Submodule.mem_top))

/-- **Products with the current**: `J₍ⱼ₊₁₎ u_{s+1}` for `j < s`. -/
theorem current_gen {s j : ℕ} (hj : j < s) :
    prod (𝕜 := R) ((j : ℤ) + 1) (J ε₁ ε₂ ψ) (gen ε₁ ε₂ ψ s) =
      currCoeff (eps₃ ε₁ ε₂) (lamOf ε₁ ε₂ ψ - (s + 1)) j • gen ε₁ ε₂ ψ (s - (j + 1)) := by
  have hU : prod (𝕜 := Par) ((j : ℤ) + 1) (J Par.e₁ Par.e₂ Par.ψ) (gen Par.e₁ Par.e₂ Par.ψ s) =
      currCoeff (eps₃ Par.e₁ Par.e₂) (lamOf Par.e₁ Par.e₂ Par.ψ - (s + 1)) j •
        gen Par.e₁ Par.e₂ Par.ψ (s - (j + 1)) := by
    refine eq_of_fock fun a b N => ?_
    rw [(ofUniv_isVertexHom _ _ _).map_prod, map_smulₛₗ, map_gen, map_gen, map_gen,
      VertexAlgHom.map_prod, map_smul, toFock_J, toFock_gen, toFock_gen, map_currCoeff, map_sub,
      map_eps₃, map_lamOf, paramHom_e₁, paramHom_e₂, paramHom_ψ, lamOf_level₃]
    have h := miura_current (q := eps₃ (a : ℚ) b) (mul_level₃ a b) N (s + 1) j
    rw [ite_eq_left (by omega)] at h
    have e : s + 1 - (j + 1) = s - (j + 1) + 1 := by omega
    rw [e] at h
    refine h.trans ?_
    congr 2
    simp
  have h := congrArg (ofUniv ε₁ ε₂ ψ) hU
  rwa [(ofUniv_isVertexHom _ _ _).map_prod, map_smulₛₗ, map_gen, map_gen, map_gen, map_currCoeff,
    map_sub, map_eps₃, map_lamOf, paramHom_e₁, paramHom_e₂, paramHom_ψ, map_add, map_natCast,
    map_one] at h

/-- `J₍ₛ₊₁₎ u_{s+1} = ψ (-ε₃)^s (λ-s)⋯(λ-1)`. -/
theorem current_gen_vac (s : ℕ) :
    prod (𝕜 := R) ((s : ℤ) + 1) (J ε₁ ε₂ ψ) (gen ε₁ ε₂ ψ s) =
      (ψ * ((-eps₃ ε₁ ε₂) ^ s * ∏ i ∈ Finset.range s, (lamOf ε₁ ε₂ ψ - s + i))) •
        vac (𝕜 := R) := by
  have hU : prod (𝕜 := Par) ((s : ℤ) + 1) (J Par.e₁ Par.e₂ Par.ψ) (gen Par.e₁ Par.e₂ Par.ψ s) =
      (Par.ψ * ((-eps₃ Par.e₁ Par.e₂) ^ s *
        ∏ i ∈ Finset.range s, (lamOf Par.e₁ Par.e₂ Par.ψ - s + i))) • vac (𝕜 := Par) := by
    refine eq_of_fock fun a b N => ?_
    rw [(ofUniv_isVertexHom _ _ _).map_prod, map_smulₛₗ, (ofUniv_isVertexHom _ _ _).map_vac, map_gen,
      map_gen, VertexAlgHom.map_prod, map_smul, VertexAlgHom.map_vac, toFock_J, toFock_gen]
    have h := miura_current (q := eps₃ (a : ℚ) b) (mul_level₃ a b) N (s + 1) s
    rw [ite_eq_left (le_refl _), Nat.sub_self, miura_zero, smul_neg, smul_smul, ← neg_smul] at h
    refine h.trans ?_
    congr 1
    simp only [map_mul, map_pow, map_neg, map_prod, map_add, map_sub, map_natCast, map_eps₃,
      map_lamOf, paramHom_e₁, paramHom_e₂, paramHom_ψ, lamOf_level₃]
    unfold currCoeff
    rw [Finset.prod_range_succ]
    have e : ∀ i : ℕ, (N : ℚ) - ((s + 1 : ℕ) : ℚ) + i + 1 = N - s + i := by
      intro i; push_cast; ring
    rw [Finset.prod_congr rfl fun i _ => e i]
    push_cast
    ring
  have h := congrArg (ofUniv ε₁ ε₂ ψ) hU
  rw [(ofUniv_isVertexHom _ _ _).map_prod, map_smulₛₗ, (ofUniv_isVertexHom _ _ _).map_vac, map_gen,
    map_gen] at h
  simpa only [map_mul, map_pow, map_neg, map_prod, map_add, map_sub, map_natCast, map_eps₃,
      map_lamOf, paramHom_e₁, paramHom_e₂, paramHom_ψ] using h

/-- `J₍₁₎J = ψ`. -/
theorem current_one : prod (𝕜 := R) 1 (J ε₁ ε₂ ψ) (J ε₁ ε₂ ψ) = ψ • vac (𝕜 := R) := by
  have h := current_gen_vac ε₁ ε₂ ψ 0
  simpa using h

theorem current_of_weight {d : ℕ} {x : W1Inf R ε₁ ε₂ ψ} (hx : x ∈ wt R ε₁ ε₂ ψ d) {k : ℤ}
    (hk : d < k) : prod (𝕜 := R) k (J ε₁ ε₂ ψ) x = 0 :=
  prod_eq_zero_of_wt (by omega) J_mem_wt hx

/-- `L₋₁ = T`. -/
theorem stress_zero (x : W1Inf R ε₁ ε₂ ψ) :
    prod (𝕜 := R) 0 (stress ε₁ ε₂ ψ) x = T (𝕜 := R) x := by
  refine stress_zero_eq_T (allWords_gen ε₁ ε₂ ψ) (fun s => ?_) x
  have hU : prod (𝕜 := Par) 0 (stress Par.e₁ Par.e₂ Par.ψ) (gen Par.e₁ Par.e₂ Par.ψ s) =
      T (𝕜 := Par) (gen Par.e₁ Par.e₂ Par.ψ s) := by
    refine eq_of_fock fun a b N => ?_
    rw [(ofUniv_isVertexHom _ _ _).map_prod, (ofUniv_isVertexHom _ _ _).map_T, map_gen, map_stress,
      VertexAlgHom.map_prod, VertexAlgHom.map_T, toFock_stress]
    exact bosonStress_zero (mul_level₃ a b) N _
  have h := congrArg (ofUniv ε₁ ε₂ ψ) hU
  rwa [(ofUniv_isVertexHom _ _ _).map_prod, (ofUniv_isVertexHom _ _ _).map_T, map_gen,
    map_stress] at h

theorem stress_one_gen (s : ℕ) :
    prod (𝕜 := R) 1 (stress ε₁ ε₂ ψ) (gen ε₁ ε₂ ψ s) = ((s : R) + 1) • gen ε₁ ε₂ ψ s := by
  have hU : prod (𝕜 := Par) 1 (stress Par.e₁ Par.e₂ Par.ψ) (gen Par.e₁ Par.e₂ Par.ψ s) =
      ((s : Par) + 1) • gen Par.e₁ Par.e₂ Par.ψ s := by
    refine eq_of_fock fun a b N => ?_
    rw [(ofUniv_isVertexHom _ _ _).map_prod, map_smulₛₗ, map_gen, map_stress,
      VertexAlgHom.map_prod, map_smul, toFock_stress, toFock_gen]
    refine (bosonStress_one (q := eps₃ (a : ℚ) b) (mul_level₃ a b) N (s + 1)).trans ?_
    congr 1
    simp
  have h := congrArg (ofUniv ε₁ ε₂ ψ) hU
  rwa [(ofUniv_isVertexHom _ _ _).map_prod, map_smulₛₗ, map_gen, map_stress, map_add, map_natCast,
    map_one] at h

theorem stress_one_word (l : List (ℕ × ℕ)) :
    prod (𝕜 := R) 1 (stress ε₁ ε₂ ψ) (modeWord R (gen ε₁ ε₂ ψ) l) =
      (((l.map fun p => p.1 + p.2 + 1).sum : ℕ) : R) • modeWord R (gen ε₁ ε₂ ψ) l := by
  induction l with
  | nil =>
    rw [modeWord_nil, prod_vac_nonneg _ _ (by omega), List.map_nil, List.sum_nil, Nat.cast_zero,
      zero_smul]
  | cons p l ih =>
    rw [modeWord_cons, stress_one_mode (stress_zero ε₁ ε₂ ψ _) (stress_one_gen ε₁ ε₂ ψ p.1), ih,
      map_smul, List.map_cons, List.sum_cons]
    push_cast
    module

/-- `L₀` is the conformal weight. -/
theorem stress_one {d : ℕ} {x : W1Inf R ε₁ ε₂ ψ} (hx : x ∈ wt R ε₁ ε₂ ψ d) :
    prod (𝕜 := R) 1 (stress ε₁ ε₂ ψ) x = (d : R) • x := by
  refine wt_induction (p := fun x => prod (𝕜 := R) 1 (stress ε₁ ε₂ ψ) x = (d : R) • x)
    ?_ ?_ ?_ ?_ hx
  · rw [map_zero, smul_zero]
  · intro x y hx hy; rw [map_add, hx, hy, smul_add]
  · intro c x hx; rw [map_smul, hx, smul_comm]
  · intro m hm
    have h1 := sum_map_wMonList m fun p => p.1 + p.2 + 1
    have h2 : ((wMonList m).map fun p => p.1 + p.2 + 1).sum = d := by
      rw [h1]; exact_mod_cast hm
    rw [basis_eq_derivWord, derivWord_eq, map_smul, stress_one_word, h2, smul_comm]

theorem stress_mem_wt : stress ε₁ ε₂ ψ ∈ wt R ε₁ ε₂ ψ 2 := by
  unfold stress
  have h1 := gen_mem_wt (R := R) (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ) 1
  have h2 := prod_mem_wt (R := R) (J_mem_wt (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ)) J_mem_wt (-1)
  have h3 := T_mem_wt (R := R) (J_mem_wt (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ))
  norm_num at h1 h2 h3
  exact sub_mem (sub_mem h1 (Submodule.smul_mem _ _ h2)) (Submodule.smul_mem _ _ h3)

/-- `J` is primary. -/
theorem stress_current {k : ℤ} (hk : 2 ≤ k) :
    prod (𝕜 := R) k (stress ε₁ ε₂ ψ) (J ε₁ ε₂ ψ) = 0 := by
  have hU : prod (𝕜 := Par) k (stress Par.e₁ Par.e₂ Par.ψ) (J Par.e₁ Par.e₂ Par.ψ) = 0 := by
    refine eq_zero_of_fock fun a b N => ?_
    rw [(ofUniv_isVertexHom _ _ _).map_prod, map_gen, map_stress, VertexAlgHom.map_prod,
      toFock_stress, toFock_J]
    exact bosonStress_current (mul_level₃ a b) N hk
  have h := congrArg (ofUniv ε₁ ε₂ ψ) hU
  rwa [(ofUniv_isVertexHom _ _ _).map_prod, map_gen, map_stress, map_zero] at h

/-- `T₍₃₎T = c/2`. -/
theorem stress_three : prod (𝕜 := R) 3 (stress ε₁ ε₂ ψ) (stress ε₁ ε₂ ψ) =
    (half R * centralCharge ε₁ ε₂ ψ) • vac (𝕜 := R) := by
  have hU : prod (𝕜 := Par) 3 (stress Par.e₁ Par.e₂ Par.ψ) (stress Par.e₁ Par.e₂ Par.ψ) =
      (half Par * centralCharge Par.e₁ Par.e₂ Par.ψ) • vac (𝕜 := Par) := by
    refine eq_of_fock fun a b N => ?_
    rw [(ofUniv_isVertexHom _ _ _).map_prod, map_smulₛₗ, (ofUniv_isVertexHom _ _ _).map_vac,
      map_stress, VertexAlgHom.map_prod, map_smul, VertexAlgHom.map_vac, toFock_stress]
    refine (bosonStress_three (q := eps₃ (a : ℚ) b) (mul_level₃ a b) N).trans ?_
    congr 1
    rw [map_mul, map_half, map_centralCharge, paramHom_e₁, paramHom_e₂, paramHom_ψ]
    have hl := mul_level₃ a b
    unfold centralCharge sigma₂ sigma₃ eps₃
    set φ := level₃ a b
    linear_combination (half ℚ * ((N : ℚ) + (-(a : ℚ) - b) ^ 2 * (N : ℚ) ^ 3 * φ *
      ((a : ℚ) * b * φ - 1))) * hl
  have h := congrArg (ofUniv ε₁ ε₂ ψ) hU
  rwa [(ofUniv_isVertexHom _ _ _).map_prod, map_smulₛₗ, (ofUniv_isVertexHom _ _ _).map_vac,
    map_stress, map_mul, map_half, map_centralCharge, paramHom_e₁, paramHom_e₂, paramHom_ψ] at h

/-- `T₍₂₎T = 0`. -/
theorem stress_two : prod (𝕜 := R) 2 (stress ε₁ ε₂ ψ) (stress ε₁ ε₂ ψ) = 0 := by
  -- both sides have weight one; compare in free bosons through skew-symmetry
  have h1 := skew_formula (R := R) (stress ε₁ ε₂ ψ) (stress ε₁ ε₂ ψ) 2
  have hN : ∀ j : ℕ, 2 ≤ j → (intSign R (2 + 1 + j) * invFact R j) •
      ((T (𝕜 := R))^[j]) (prod (𝕜 := R) (2 + j) (stress ε₁ ε₂ ψ) (stress ε₁ ε₂ ψ)) = 0 := by
    intro j hj
    rw [prod_eq_zero_of_wt (by omega) (stress_mem_wt ε₁ ε₂ ψ) (stress_mem_wt ε₁ ε₂ ψ)]
    have : ∀ k : ℕ, ((T (𝕜 := R))^[k]) (0 : W1Inf R ε₁ ε₂ ψ) = 0 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, map_zero]
    rw [this, smul_zero]
  rw [finiteSum_eq_sum_range hN, Finset.sum_range_succ, Finset.sum_range_one] at h1
  have e1 : prod (𝕜 := R) (2 + ((1 : ℕ) : ℤ)) (stress ε₁ ε₂ ψ) (stress ε₁ ε₂ ψ) =
      (half R * centralCharge ε₁ ε₂ ψ) • vac (𝕜 := R) := stress_three ε₁ ε₂ ψ
  have s0 : intSign R (2 + 1 + ((0 : ℕ) : ℤ)) = -1 := by simp [intSign]
  rw [e1, s0] at h1
  simp only [Function.iterate_zero_apply, Function.iterate_one, map_smul, T_vac, smul_zero,
    add_zero, invFact_zero, mul_one, Nat.cast_zero, neg_one_smul] at h1
  exact eq_zero_of_eq_neg (R := R) h1

/-- **`W_{1+∞}` is a conformal vertex algebra over any base ring**, with central charge
`-σ₂ψ - σ₃²ψ³`. -/
def virasoro : VirasoroElement R (W1Inf R ε₁ ε₂ ψ) where
  omega := stress ε₁ ε₂ ψ
  centralCharge := centralCharge ε₁ ε₂ ψ
  omega_even := VertexAlgebra.proj_even_eq _
  L_neg_one_eq_T := stress_zero ε₁ ε₂ ψ
  omega_zero := stress_zero ε₁ ε₂ ψ _
  omega_one := by
    have h := stress_one ε₁ ε₂ ψ (d := 2) (stress_mem_wt ε₁ ε₂ ψ)
    simpa using h
  omega_two := stress_two ε₁ ε₂ ψ
  omega_three := stress_three ε₁ ε₂ ψ
  omega_ge_four n hn := prod_eq_zero_of_wt (by omega) (stress_mem_wt ε₁ ε₂ ψ)
    (stress_mem_wt ε₁ ε₂ ψ)

instance : ConformalVA R (W1Inf R ε₁ ε₂ ψ) := ⟨virasoro ε₁ ε₂ ψ⟩

end OPE

end W1Inf

end W1Infinity
