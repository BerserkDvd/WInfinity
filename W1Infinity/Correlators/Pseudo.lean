module

public import W1Infinity.Operators.Coefficients
public import W1Infinity.Correlators.MatchingOperator
public import W1Infinity.Correlators.Matchings
public import W1Infinity.Correlators.Miura

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The correlators as coefficients of a power of a pseudo-differential operator

If `ε₃` is invertible, the sphere correlator of `W_{1+∞}` with indices `sᵢ` is `(-ε₃)^{∑ sᵢ}` times the coefficient of
`∏ ∂ᵢ^{λ-sᵢ}` in the operator `F_n(c)^λ` (`sphereCor_eq_coeff`). Here `F_n(c) = ∑ ∏ c/(xᵢ-xⱼ)² ∏ ∂ₖ` is the sum over all
matchings of `n` points, `c = -ε₁ε₂/ε₃²`, `λ = -ε₁ε₂ψ`. On symmetric functions it is the product of the Dunkl operators
`∂ᵢ + (ε₁/ε₃) ∑ⱼ (xᵢ-xⱼ)⁻¹ Pᵢⱼ` (not proved here; compare Gaiotto, Rapčák and Zhou, arXiv:2309.16929v3, Corollary 9).
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.Fock W1Infinity.Configuration W1Infinity.Algebra

/-! ### The operator of one boson -/

section OneBoson

variable {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] {n : ℕ}

open PsiDS

/-- The coefficients of `∏ ∂ᵢ^{-sᵢ}`. -/
def coeffFam (B : MultivarPsiDO n 𝕜) (s : Fin n → ℕ) : ConfigRing n 𝕜 :=
  B.coeffMono fun i => -(s i : ℤ)

/-- No positive powers of the derivatives occur. -/
def NonPos (B : MultivarPsiDO n 𝕜) : Prop :=
  ∀ (β : Fin n → ℤ) (k : Fin n), 0 < β k → B.coeffMono β = 0

/-- The product of the derivatives at the unpaired points of a list. -/
def derivProd (χ : Fin n → Bool) : List (Fin n) → MultivarPsiDO n 𝕜
  | [] => 1
  | k :: l => (if χ k then 1 else xi k) * derivProd χ l

theorem derivProd_eq (χ : Fin n → Bool) : ∀ l : List (Fin n), l.Nodup →
    derivProd (𝕜 := 𝕜) χ l = xiPow fun i => if i ∈ l ∧ χ i = false then 1 else 0
  | [], _ => by
    have e : (fun i : Fin n => if i ∈ ([] : List (Fin n)) ∧ χ i = false then (1 : ℤ) else 0) = 0 :=
      funext fun i => ite_eq_right fun h => List.not_mem_nil h.1
    rw [e, xiPow_zero]; rfl
  | k :: l, hl => by
    have hk := (List.nodup_cons.mp hl).1
    rw [derivProd, derivProd_eq χ l (List.nodup_cons.mp hl).2]
    cases h : χ k with
    | true =>
      rw [ite_eq_left rfl, one_mul]
      congr 1
      funext i
      by_cases hi : i = k
      · subst hi
        rw [ite_eq_right fun h' => hk h'.1, ite_eq_right fun h' => by
          rw [h] at h'; exact Bool.false_ne_true h'.2.symm]
      · simp [hi]
    | false =>
      rw [ite_eq_right Bool.false_ne_true, xi, xiPow_mul_xiPow]
      congr 1
      funext i
      rw [Pi.add_apply]
      by_cases hi : i = k
      · subst hi
        rw [Pi.single_eq_same, ite_eq_right fun h' => hk h'.1,
          ite_eq_left ⟨List.mem_cons_self, h⟩, add_zero]
      · rw [Pi.single_eq_of_ne hi, zero_add]
        simp [hi]

theorem derivProd_cons_coeff (χ : Fin n → Bool) (k : Fin n) (l : List (Fin n)) (B : MultivarPsiDO n 𝕜)
    (β : Fin n → ℤ) : (derivProd χ (k :: l) * B).coeffMono β =
      if χ k then (derivProd χ l * B).coeffMono β else
        (derivProd χ l * B).coeffMono (β - Pi.single k 1) +
          ConfigRing.pderiv k ((derivProd χ l * B).coeffMono β) := by
  rw [derivProd]
  split
  · rw [one_mul]
  · rw [mul_assoc]; exact coeffMono_xi_mul k _ β

theorem derivProd_nonPos {B : MultivarPsiDO n 𝕜} (hB : NonPos B) (χ : Fin n → Bool) :
    ∀ (l : List (Fin n)) (β : Fin n → ℤ) (k : Fin n), k ∉ l → 0 < β k →
      (derivProd χ l * B).coeffMono β = 0
  | [], β, k, _, hk => by rw [derivProd, one_mul]; exact hB β k hk
  | j :: l, β, k, hkl, hk => by
    have hj : k ≠ j := fun h => hkl (h ▸ List.mem_cons_self)
    have hl : k ∉ l := fun h => hkl (List.mem_cons_of_mem _ h)
    rw [derivProd_cons_coeff, derivProd_nonPos hB χ l β k hl hk,
      derivProd_nonPos hB χ l (β - Pi.single j 1) k hl (by
        rw [Pi.sub_apply, Pi.single_eq_of_ne hj, sub_zero]; exact hk), map_zero, add_zero, ite_self]

theorem derivProd_nonPos_two {B : MultivarPsiDO n 𝕜} (hB : NonPos B) (χ : Fin n → Bool) :
    ∀ l : List (Fin n), l.Nodup → ∀ (β : Fin n → ℤ) (k : Fin n), 1 < β k →
      (derivProd χ l * B).coeffMono β = 0
  | [], _, β, k, hk => by rw [derivProd, one_mul]; exact hB β k (by omega)
  | j :: l, hl, β, k, hk => by
    obtain ⟨hj, hl'⟩ := List.nodup_cons.mp hl
    have h1 := derivProd_nonPos_two hB χ l hl' β k hk
    have h2 : (derivProd χ l * B).coeffMono (β - Pi.single j 1) = 0 := by
      by_cases hjk : k = j
      · subst hjk
        exact derivProd_nonPos hB χ l _ k hj (by rw [Pi.sub_apply, Pi.single_eq_same]; omega)
      · exact derivProd_nonPos_two hB χ l hl' _ k (by
          rw [Pi.sub_apply, Pi.single_eq_of_ne hjk, sub_zero]; exact hk)
    rw [derivProd_cons_coeff, h1, h2, map_zero, add_zero, ite_self]

/-- Composition with the derivatives at the unpaired points, in terms of families. -/
theorem coeffMono_derivProd {B : MultivarPsiDO n 𝕜} (hB : NonPos B) (χ : Fin n → Bool) :
    ∀ l : List (Fin n), l.Nodup → ∀ s : Fin n → ℕ,
      (derivProd χ l * B).coeffMono (fun i => (if i ∈ l then 1 else 0) - (s i : ℤ)) =
        steps W1Inf.ratD (-1) χ l (coeffFam B) s
  | [], _, s => by
    rw [derivProd, one_mul]
    have e : (fun i => (if i ∈ ([] : List (Fin n)) then 1 else 0) - (s i : ℤ)) =
        fun i => -(s i : ℤ) := funext fun i => by rw [ite_eq_right List.not_mem_nil, zero_sub]
    rw [e]; rfl
  | k :: l, hl, s => by
    obtain ⟨hk, hl'⟩ := List.nodup_cons.mp hl
    have ih := coeffMono_derivProd hB χ l hl'
    -- the exponent after one step
    have e1 : (fun i => (if i ∈ k :: l then 1 else 0) - (s i : ℤ)) - Pi.single k 1 =
        fun i => (if i ∈ l then 1 else 0) - (s i : ℤ) := by
      funext i
      rw [Pi.sub_apply]
      by_cases hi : i = k
      · subst hi
        rw [ite_eq_left List.mem_cons_self, Pi.single_eq_same, ite_eq_right hk]; ring
      · rw [Pi.single_eq_of_ne hi]
        simp [hi]
    have e2 : (derivProd χ l * B).coeffMono (fun i => (if i ∈ k :: l then 1 else 0) - (s i : ℤ)) =
        lowerAt k (steps W1Inf.ratD (-1) χ l (coeffFam B)) s := by
      rw [lowerAt_apply]
      split
      · rename_i h0
        refine derivProd_nonPos hB χ l _ k hk ?_
        rw [ite_eq_left List.mem_cons_self, h0]; norm_num
      · rename_i h0
        rw [← ih]
        congr 1
        funext i
        by_cases hi : i = k
        · subst hi
          rw [ite_eq_left List.mem_cons_self, ite_eq_right hk, Function.update_self]
          push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr h0)]; ring
        · rw [Function.update_of_ne hi]
          simp [hi]
    rw [derivProd_cons_coeff, steps_cons, e1, ih, e2]
    unfold stepAt
    split
    · rfl
    · rw [derivAt_apply, neg_one_mul, sub_neg_eq_add]; rfl

/-- The fixed-point exponents in the normal form give exactly the derivatives
at unpaired points. -/
theorem wickOperator_eq (c : 𝕜) : wickOperator n c =
    ∑ σ ∈ matchingSet (Finset.univ : Finset (Fin n)),
      ofCoeff (matchingCoeff Finset.univ c σ) * derivProd (moved σ) (List.finRange n) := by
  unfold wickOperator
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [derivProd_eq _ _ (List.nodup_finRange n), ofCoeff_mul_xiPow]
  congr 1
  funext i
  simp [fixedExponents, moved]

omit [Algebra ℚ 𝕜] in
theorem matchingCoeff_eq (c : 𝕜) (σ : Equiv.Perm (Fin n)) : matchingCoeff Finset.univ c σ =
    matchProd (fun i j => algebraMap 𝕜 (ConfigRing n 𝕜) c * ConfigRing.invDiff0 i j ^ 2) σ := by
  unfold matchingCoeff matchProd
  rw [Finset.prod_filter]
  exact Finset.prod_congr rfl fun i _ => by rw [Algebra.smul_def]

variable {B : MultivarPsiDO n 𝕜}

/-- **One step**: if `B` has no positive powers of `∂ᵢ`, `B ↦ F_n(c) B ∏ ∂ᵢ⁻¹` acts on the coefficients by `wickOp`. -/
theorem coeffFam_step (hB : NonPos B) (c : 𝕜) :
    coeffFam (wickOperator n c * B * L0Pow (-1)) =
      wickOp W1Inf.ratD (fun i j => ConfigRing.invDiff0 i j ^ 2)
        (-algebraMap 𝕜 (ConfigRing n 𝕜) c) (-1) (coeffFam B) := by
  funext s
  -- the coefficient as a sum over matchings
  have h1 : coeffFam (wickOperator n c * B * L0Pow (-1)) s =
      ∑ σ ∈ matchingSet (Finset.univ : Finset (Fin n)), matchingCoeff Finset.univ c σ *
        steps W1Inf.ratD (-1) (moved σ) (List.finRange n) (coeffFam B) s := by
    unfold coeffFam L0Pow
    rw [coeffMono_mul_xiPow, wickOperator_eq, Finset.sum_mul, coeffMono_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [mul_assoc, coeffMono_ofCoeff_mul]
    congr 1
    have h2 := coeffMono_derivProd hB (moved σ) (List.finRange n) (List.nodup_finRange n) s
    refine Eq.trans ?_ h2
    congr 1
    funext i
    rw [Pi.sub_apply, ite_eq_left (List.mem_finRange i)]; ring
  rw [h1, wickOp_apply]
  -- group the matchings by the set of moved points
  have h2 : ∀ χ : Fin n → Bool, haf (fun i j => - -algebraMap 𝕜 (ConfigRing n 𝕜) c *
      ConfigRing.invDiff0 i j ^ 2) χ =
      ∑ σ ∈ (matchingSet (Finset.univ : Finset (Fin n))).filter fun σ => moved σ = χ,
        matchingCoeff Finset.univ c σ := by
    intro χ
    rw [neg_neg, haf_eq_sum fun i j => by rw [ConfigRing.invDiff0_swap i j, neg_sq]]
    refine Finset.sum_congr ?_ fun σ _ => (matchingCoeff_eq c σ).symm
    ext σ
    unfold matchings
    rw [Finset.mem_filter, Finset.mem_filter, mem_matchingSet]
    constructor
    · rintro ⟨-, h3, h4⟩; exact ⟨⟨h3, fun i hi => absurd (Finset.mem_univ i) hi⟩, h4⟩
    · rintro ⟨⟨h3, -⟩, h4⟩; exact ⟨Finset.mem_univ _, h3, h4⟩
  rw [← Finset.sum_fiberwise _ (fun σ => moved σ)]
  refine Finset.sum_congr rfl fun χ _ => ?_
  rw [h2, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  rw [(Finset.mem_filter.mp hσ).2]

theorem nonPos_step (hB : NonPos B) (c : 𝕜) :
    NonPos (wickOperator n c * B * L0Pow (-1)) := fun β k hk => by
  unfold L0Pow
  rw [coeffMono_mul_xiPow, wickOperator_eq, Finset.sum_mul, coeffMono_sum]
  refine Finset.sum_eq_zero fun σ _ => ?_
  rw [mul_assoc, coeffMono_ofCoeff_mul, derivProd_nonPos_two hB _ _ (List.nodup_finRange n) _ k,
    mul_zero]
  rw [Pi.sub_apply]; omega

/-- The coefficients of the natural powers. -/
theorem coeffFam_pow (c : 𝕜) (N : ℕ) :
    NonPos (wickOperator n c ^ N * L0Pow (-(N : ℤ))) ∧
    coeffFam (wickOperator n c ^ N * L0Pow (-(N : ℤ))) =
      wickIter W1Inf.ratD (fun i j => ConfigRing.invDiff0 i j ^ 2)
        (-algebraMap 𝕜 (ConfigRing n 𝕜) c) (-1) N := by
  induction N with
  | zero =>
    have e : wickOperator n c ^ 0 * L0Pow (-((0 : ℕ) : ℤ)) = 1 := by
      rw [pow_zero, one_mul, Nat.cast_zero, neg_zero, L0Pow_zero]
    rw [e]
    refine ⟨fun β k hk => ?_, funext fun s => ?_⟩
    · rw [coeffMono_one, ite_eq_right fun h => by rw [h] at hk; exact lt_irrefl _ hk]
    · unfold coeffFam
      rw [coeffMono_one]
      change _ = if s = 0 then 1 else 0
      by_cases hs : s = 0
      · subst hs; rw [ite_eq_left (funext fun i => by simp), ite_eq_left rfl]
      · rw [ite_eq_right hs, ite_eq_right fun h => hs (funext fun i => by
          have h1 := congrFun h i
          simpa using h1)]
  | succ N ih =>
    have e : wickOperator n c ^ (N + 1) * L0Pow (-((N + 1 : ℕ) : ℤ)) =
        wickOperator n c *
          (wickOperator n c ^ N * L0Pow (-(N : ℤ))) * L0Pow (-1) := by
      have e1 : (-((N + 1 : ℕ) : ℤ)) = -(N : ℤ) + -1 := by push_cast; ring
      rw [e1, L0Pow_add, pow_succ']
      simp only [mul_assoc]
    rw [e]
    exact ⟨nonPos_step ih.1 c, by rw [coeffFam_step ih.1, ih.2]; rfl⟩

theorem miuraCorrelatorFactor_natCast (c : 𝕜) (N : ℕ) : wickPowerFactor n c (N : 𝕜) =
    wickOperator n c ^ N * L0Pow (-(N : ℤ)) :=
  fractionalPowFactor_nat (wickOperator_isMonic c) N

/-- The coefficients of the `λ`-th power are polynomials in `λ`. -/
theorem coeffFam_isPolyFun (c : 𝕜) (s : Fin n → ℕ) :
    IsPolyFun 𝕜 fun lam : 𝕜 => coeffFam (wickPowerFactor n c lam) s :=
  coeffMono_fractionalPowFactor_isPolyFun (wickOperator_isMonic c) (fun i => -(s i : ℤ))

/-- Removing the leading power leaves no positive exponent in any individual
derivative, a stronger statement than an upper bound on total order. -/
theorem nonPos_correlatorFactor (c lam : 𝕜) : NonPos (wickPowerFactor n c lam) := by
  intro α i hi
  exact coeffMono_fractionalPowFactor_eq_zero (wickOperator_isMonic c) α
    (fun k => (coeffFam_pow c k).1 α i hi) lam

omit [Algebra ℚ 𝕜] in
/-- On operators supported in the nonpositive orthant, the natural-indexed
coefficient family recovers the entire operator. -/
theorem NonPos.ext {F G : MultivarPsiDO n 𝕜} (hF : NonPos F) (hG : NonPos G)
    (h : ∀ s, coeffFam F s = coeffFam G s) : F = G := by
  apply ext_coeffMono
  intro α
  by_cases hp : ∃ i, 0 < α i
  · obtain ⟨i, hi⟩ := hp
    rw [hF α i hi, hG α i hi]
  · push Not at hp
    have he : (fun i => -(((-α i).toNat : ℕ) : ℤ)) = α := by
      funext i
      rw [Int.toNat_of_nonneg (neg_nonneg.mpr (hp i)), neg_neg]
    have hs := h (fun i => (-α i).toNat)
    unfold coeffFam at hs
    rwa [he] at hs

/-- **The coefficients of the `λ`-th power.** -/
theorem coeffFam_correlatorFactor (c lam : 𝕜) (s : Fin n → ℕ) :
    coeffFam (wickPowerFactor n c lam) s =
      wickPow (algebraMap 𝕜 (ConfigRing n 𝕜)) W1Inf.ratD (fun i j => ConfigRing.invDiff0 i j ^ 2)
        (-algebraMap 𝕜 (ConfigRing n 𝕜) c) (-1) lam s := by
  -- both sides are polynomial in `λ`
  have h2 : IsPolyFun 𝕜 fun lam : 𝕜 => wickPow (algebraMap 𝕜 (ConfigRing n 𝕜)) W1Inf.ratD
      (fun i j => ConfigRing.invDiff0 i j ^ 2) (-algebraMap 𝕜 (ConfigRing n 𝕜) c) (-1) lam s := by
    unfold wickPow
    refine IsPolyFun.sum _ fun k _ => ?_
    have h3 := IsPolyFun.genChoose_smul (𝕜 := 𝕜) k (IsPolyFun.const (𝕜 := 𝕜)
      (nilPow W1Inf.ratD (fun i j => ConfigRing.invDiff0 i j ^ 2)
        (-algebraMap 𝕜 (ConfigRing n 𝕜) c) (-1) k s))
    simpa only [Algebra.smul_def] using h3
  refine IsPolyFun.eq_of_nat (coeffFam_isPolyFun c s) h2 (fun N => ?_) lam
  rw [miuraCorrelatorFactor_natCast, (coeffFam_pow c N).2, wickPow_natCast]

end OneBoson

/-! ### Rescaling -/

section Scale

variable {A : Type*} [CommRing A] {n : ℕ}

theorem haf_scale : ∀ {n : ℕ} (v : Fin n → A) (c : Fin n → Fin n → A) (χ : Fin n → Bool),
    haf (fun i j => v i * v j * c i j) χ = (∏ i, if χ i then v i else 1) * haf c χ
  | 0, _, _, _ => by rw [Finset.univ_eq_empty, Finset.prod_empty, one_mul]; rfl
  | n + 1, v, c, χ => by
    rw [Fin.prod_univ_succ]
    cases h : χ 0 with
    | false =>
      rw [haf_succ_false _ h, haf_succ_false c h, ite_eq_right Bool.false_ne_true, one_mul]
      exact haf_scale (fun i => v i.succ) (fun i k => c i.succ k.succ) (Fin.tail χ)
    | true =>
      rw [haf_succ_true _ h, haf_succ_true c h, ite_eq_left rfl, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : χ j.succ = true
      · rw [ite_eq_left hj, ite_eq_left hj, haf_scale (fun i => v i.succ)]
        have e : (∏ i : Fin n, if χ i.succ then v i.succ else 1) = v j.succ *
            ∏ i : Fin n, if Function.update (Fin.tail χ) j false i then v i.succ else 1 := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
            ← Finset.mul_prod_erase Finset.univ (fun i => if Function.update (Fin.tail χ) j false i
              then v i.succ else 1) (Finset.mem_univ j), ite_eq_left hj, Function.update_self,
            ite_eq_right Bool.false_ne_true, one_mul]
          congr 1
          refine Finset.prod_congr rfl fun i hi => ?_
          rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
          rfl
        rw [e]; ring
      · rw [ite_eq_right hj, ite_eq_right hj, mul_zero]

variable {der : Fin n → A →+ A} {u : A} (hu : ∀ i a, der i (u * a) = u * der i a)

/-- Rescaling of a family. -/
def scaleFam (u : A) (G : (Fin n → ℕ) → A) (s : Fin n → ℕ) : A := u ^ (∑ i, s i) * G s

include hu in
theorem der_pow_mul (i : Fin n) (k : ℕ) (a : A) : der i (u ^ k * a) = u ^ k * der i a := by
  induction k with
  | zero => rw [pow_zero, one_mul, one_mul]
  | succ k ih => rw [pow_succ', mul_assoc, hu, ih, mul_assoc]

theorem lowerAt_scale (i : Fin n) (G : (Fin n → ℕ) → A) (s : Fin n → ℕ) :
    u * lowerAt i (scaleFam u G) s = scaleFam u (lowerAt i G) s := by
  unfold scaleFam
  rw [lowerAt_apply, lowerAt_apply]
  split
  · rw [mul_zero, mul_zero]
  · rename_i h
    rw [← mul_assoc, ← pow_succ', sum_update s i h]

include hu in
theorem steps_scale (q : A) (χ : Fin n → Bool) (G : (Fin n → ℕ) → A) :
    ∀ (l : List (Fin n)) (s : Fin n → ℕ), (l.map fun i => if χ i then u else 1).prod *
      steps der (u * q) χ l (scaleFam u G) s = scaleFam u (steps der q χ l G) s
  | [], s => by rw [List.map_nil, List.prod_nil, one_mul]; rfl
  | i :: l, s => by
    have ih := steps_scale q χ G l
    set P := (l.map fun i => if χ i then u else 1).prod with hP
    -- `P` is a power of `u`
    obtain ⟨k, hk⟩ : ∃ k, P = u ^ k := by
      rw [hP]
      clear ih hP P
      induction l with
      | nil => exact ⟨0, by simp⟩
      | cons j l ih =>
        obtain ⟨k, hk⟩ := ih
        rw [List.map_cons, List.prod_cons, hk]
        split
        · exact ⟨k + 1, (pow_succ' u k).symm⟩
        · exact ⟨k, one_mul _⟩
    -- the lowered families
    have hlow : ∀ s, P * lowerAt i (steps der (u * q) χ l (scaleFam u G)) s =
        lowerAt i (scaleFam u (steps der q χ l G)) s := fun s => by
      rw [lowerAt_apply, lowerAt_apply]
      split
      · exact mul_zero _
      · exact ih _
    rw [List.map_cons, List.prod_cons, ← hP, steps_cons, steps_cons]
    unfold stepAt
    split
    · rw [mul_assoc, hlow, lowerAt_scale]
    · have h1 := lowerAt_scale (u := u) i (steps der q χ l G) s
      rw [one_mul, derivAt_apply, mul_sub, ih]
      have e : scaleFam u (derivAt der q i (steps der q χ l G)) s =
          scaleFam u (steps der q χ l G) s - q * der i (scaleFam u (lowerAt i (steps der q χ l G)) s) := by
        unfold scaleFam
        rw [derivAt_apply, der_pow_mul hu]; ring
      rw [e, ← h1, hu, ← hlow s, hk, der_pow_mul hu]
      ring

include hu in
theorem wickOp_scale (c : Fin n → Fin n → A) (p q : A) (G : (Fin n → ℕ) → A) :
    wickOp der c (u * u * p) (u * q) (scaleFam u G) = scaleFam u (wickOp der c p q G) := by
  funext s
  rw [wickOp_apply]
  have h1 : scaleFam u (wickOp der c p q G) s = ∑ χ : Fin n → Bool,
      haf (fun i j => -p * c i j) χ * scaleFam u (steps der q χ (List.finRange n) G) s := by
    unfold scaleFam
    rw [wickOp_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun χ _ => by ring
  rw [h1]
  refine Finset.sum_congr rfl fun χ _ => ?_
  have h2 : (fun i j => -(u * u * p) * c i j) = fun i j => u * u * (-p * c i j) :=
    funext fun i => funext fun j => by ring
  rw [h2, haf_scale (fun _ => u), ← steps_scale hu, Fin.prod_univ_def]
  ring

include hu in
theorem nilPow_scale (c : Fin n → Fin n → A) (p q : A) : ∀ k : ℕ,
    nilPow der c (u * u * p) (u * q) k = scaleFam u (nilPow der c p q k)
  | 0 => funext fun s => by
    change (if s = 0 then 1 else 0) = u ^ (∑ i, s i) * (if s = 0 then 1 else 0)
    split
    · rename_i h; subst h; simp
    · rw [mul_zero]
  | k + 1 => by
    rw [nilPow, nilPow_scale c p q k, wickOp_scale hu]
    funext s
    change scaleFam u _ s - scaleFam u _ s = u ^ (∑ i, s i) * (_ - _)
    unfold scaleFam
    rw [mul_sub]

include hu in
theorem wickPow_scale {R : Type*} [CommRing R] [Algebra ℚ R] (f : R →+* A) (c : Fin n → Fin n → A)
    (p q : A) (lam : R) (s : Fin n → ℕ) :
    wickPow f der c (u * u * p) (u * q) lam s = u ^ (∑ i, s i) * wickPow f der c p q lam s := by
  unfold wickPow
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [nilPow_scale hu]
  unfold scaleFam
  ring

end Scale

/-! ### The comparison -/

namespace W1Inf

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The coupling `c = -ε₁ε₂/ε₃² = g(g+1)`, `g = ε₁/ε₃`. -/
def coupling (ε₁ ε₂ : R) (e : Rˣ) : R := -(ε₁ * ε₂ * ((e⁻¹ : Rˣ) : R) ^ 2)

/-- **The correlators as coefficients of a pseudo-differential operator.** If `ε₃` is invertible, the sphere
correlator with indices `sᵢ` is `(-ε₃)^{∑ sᵢ}` times the coefficient of `∏ ∂ᵢ^{λ-sᵢ}` in the operator
`F_n(c)^λ`, where `F_n(c)` is the sum over all matchings of `n` points, `c = -ε₁ε₂/ε₃²` and `λ = -ε₁ε₂ψ`. -/
theorem sphereCor_eq_coeff (ε₁ ε₂ ψ : R) (e : Rˣ) (he : eps₃ ε₁ ε₂ = e) {n : ℕ} (s : Fin n → ℕ) :
    sphereCor ε₁ ε₂ ψ s = (-(e : R)) ^ (∑ i, s i) •
      (wickPowerFactor n (coupling ε₁ ε₂ e) (lamOf ε₁ ε₂ ψ)).coeffMono (fun i => -(s i : ℤ)) := by
  let u : ConfigRing n R := algebraMap R _ (-(e : R))
  have hu : ∀ (i : Fin n) (a : ConfigRing n R), ratD i (u * a) = u * ratD i a := fun i a => by
    change ConfigRing.pderiv i (u * a) = u * ConfigRing.pderiv i a
    rw [← Algebra.smul_def, ← Algebra.smul_def, map_smul]
  have h1 := coeffFam_correlatorFactor (coupling ε₁ ε₂ e) (lamOf ε₁ ε₂ ψ) s
  have h2 := wickPow_scale hu (algebraMap R (ConfigRing n R))
    (fun i j => ConfigRing.invDiff0 i j ^ 2) (-algebraMap R (ConfigRing n R) (coupling ε₁ ε₂ e)) (-1)
    (lamOf ε₁ ε₂ ψ) s
  have hinv : (e : R) * ((e⁻¹ : Rˣ) : R) = 1 := Units.mul_inv e
  have e1 : u * u * -algebraMap R (ConfigRing n R) (coupling ε₁ ε₂ e) = algebraMap R _ (ε₁ * ε₂) := by
    rw [← map_neg, ← map_mul, ← map_mul]
    congr 1
    unfold coupling
    linear_combination (ε₁ * ε₂ * ((e : R) * ((e⁻¹ : Rˣ) : R) + 1)) * hinv
  have e2 : u * -1 = algebraMap R (ConfigRing n R) (eps₃ ε₁ ε₂) := by
    rw [he, mul_neg_one, ← map_neg, neg_neg]
  rw [e1, e2] at h2
  unfold sphereCor
  rw [h2, ← h1, Algebra.smul_def, map_pow]
  rfl

/-- For invertible `ε₃` the rational sphere correlators characterize the full
dressing factor among operators with no positive derivative powers. -/
theorem eq_correlatorFactor_iff (ε₁ ε₂ ψ : R) (e : Rˣ) (he : eps₃ ε₁ ε₂ = e) {n : ℕ}
    {B : MultivarPsiDO n R} (hB : NonPos B) :
    B = wickPowerFactor n (coupling ε₁ ε₂ e) (lamOf ε₁ ε₂ ψ) ↔
      ∀ s : Fin n → ℕ, sphereCor ε₁ ε₂ ψ s = (-(e : R)) ^ (∑ i, s i) • coeffFam B s := by
  constructor
  · rintro rfl s
    exact sphereCor_eq_coeff ε₁ ε₂ ψ e he s
  · intro h
    refine hB.ext (nonPos_correlatorFactor _ _) fun s => ?_
    have hs := (h s).symm.trans (sphereCor_eq_coeff ε₁ ε₂ ψ e he s)
    rw [Algebra.smul_def, Algebra.smul_def] at hs
    exact ((e.isUnit.neg.pow (∑ i, s i)).map (algebraMap R (ConfigRing n R))).mul_left_cancel hs

end W1Inf

end W1Infinity
