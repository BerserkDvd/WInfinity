module

public import W1Infinity.BRST.LimitFields
public import VertexAlgebraTools.OperatorProducts.Limits

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The limits of the generators of `W_{1+∞}` in the lines

Consider the realization of `W_{1+∞}` in the free fields `h_a`, `y_a`, `x_a` (`isRealization_lines`), with the
parameters `ε₁ = r`, `ε₂ = -1`, `ε₃ = 1 - r`. In the limit `r → 0` the currents `h_a` go to zero. This file shows that
all generators `u_{m+1}` of `W_{1+∞}` have limits in the algebra of the pairs `y_a`, `x_a`, namely

    `u_{m+1} → ∑_a ∂^m y_a x_a = m! ∑_a y_a₍₋₁₋ₘ₎x_a₍₋₁₎|0⟩`   (`Parameters.hasLimit_gen`).

*Proof.* The formula for the product `V₍₁₎u_{s+1}` (`spin3Products_gen`) expresses `u_{s+2}` by `V₍₁₎u_{s+1}`, by
`∂u_{s+1}`, and by products of derivatives of `J` with the fields `ε₁ε₂u_1, …, ε₁ε₂u_{s+1}` and with the vacuum
(`map_gen_succ`). For `ε₁ → 0` these products do not contribute, and the relation becomes

    `(s + 2) u_{s+2} = V₍₁₎u_{s+1} + ∂u_{s+1}`.

The limit of `V` is `∑_a (∂²y_a x_a - 4 ∂y_a ∂x_a + y_a ∂²x_a)/6` (`Parameters.limit_lines`). Put
`B(r,s) = ∑_a y_a₍ᵣ₎x_a₍ₛ₎`. Then

    `V₍₁₎B(r,s)|0⟩ = r² B(r-1,s)|0⟩ - s² B(r,s-1)|0⟩`,   `∂B(r,s)|0⟩ = -r B(r-1,s)|0⟩ - s B(r,s-1)|0⟩`

(`spinThree_prod`, `T_biModes`). So `(V₍₁₎ + ∂)B(-1-m,-1)|0⟩ = (m+1)(m+2) B(-2-m,-1)|0⟩`, and the statement follows by
induction.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.LevelLimit

open VertexAlgebraTools VertexSuperAlgebra LinearOPE FreePairs

/-! ### The recursion for the generators -/

section Recursion

open GeneratingFunctions W1Infinity.W1Inf

variable {F W : Type*} [Field F] [Algebra ℚ F] [AddCommGroup W] [Module F W] [VertexSuperAlgebra F W] {ε₁ ε₂ ψ : F}

/-- The generator `u_{s+2}` in terms of the generators `u_1, …, u_{s+1}`: the formula for the product `V₍₁₎u_{s+1}`,
solved for `u_{s+2}`, in the image of a homomorphism. -/
private theorem map_gen_succ (ρ : VertexAlgHom F (W1Inf F ε₁ ε₂ ψ) W) (s : ℕ) : ρ (gen ε₁ ε₂ ψ (s + 1)) =
    algebraMap ℚ F (1 / (2 * (s + 2))) • ((2 : F) • prod (𝕜 := F) 1 (ρ (spin3 ε₁ ε₂ ψ)) (ρ (gen ε₁ ε₂ ψ s)) +
      (eps₃ ε₁ ε₂ * (lamOf ε₁ ε₂ ψ + 2)) • T (𝕜 := F) (ρ (gen ε₁ ε₂ ψ s)) +
      (2 : F) • prod (𝕜 := F) (-1) (ρ (J ε₁ ε₂ ψ)) (ρ (tgen ε₁ ε₂ ψ (s + 1))) +
      ∑ k ∈ Finset.range (s + 1), ((2 * ((k : F) + 1) + 1) * (invFact F (k + 1) *
        (-eps₃ ε₁ ε₂) ^ (k + 1) * descPoch (lamOf ε₁ ε₂ ψ - (s + 1 : ℕ) + (k + 1)) (k + 1))) •
          prod (𝕜 := F) (-1) ((T (𝕜 := F))^[k + 1] (ρ (J ε₁ ε₂ ψ))) (ρ (tgen ε₁ ε₂ ψ (s + 1 - (k + 1))))) := by
  have hT : ∀ (k : ℕ) x, ρ ((T (𝕜 := F))^[k] x) = (T (𝕜 := F))^[k] (ρ x) := fun k =>
    Function.Semiconj.iterate_right (f := ρ) (fun x => ρ.map_T x) k
  have h := congrArg ρ (spin3Products_gen ε₁ ε₂ ψ s).one
  simp only [map_sub, map_add, map_smul, map_sum, VertexAlgHom.map_prod, VertexAlgHom.map_T, hT] at h
  have h1 : algebraMap ℚ F (1 / (2 * (s + 2))) * (2 * (((s + 1 : ℕ) : F) + 1)) = 1 := by
    have h2 : (2 * (((s + 1 : ℕ) : F) + 1)) = algebraMap ℚ F (2 * (s + 2)) := by
      rw [map_mul, map_add, map_natCast, map_ofNat]; push_cast; ring
    rw [h2, ← map_mul, one_div_mul_cancel (by positivity), map_one]
  generalize algebraMap ℚ F (1 / (2 * (s + 2))) = q at h1 ⊢
  rw [h]
  linear_combination (norm := module) -h1 • ρ (gen ε₁ ε₂ ψ (s + 1))

end Recursion

/-! ### The limits of the generators -/

section Limit

open GeneratingFunctions W1Infinity.W1Inf

variable {R K F G V : Type*} [CommRing R] [Algebra ℚ R] [Field K] [Algebra ℚ K] [Field F] [Algebra ℚ F]
  [AddCommGroup V] [Module K V] [VertexSuperAlgebra K V] {f : R →+* K} {g : R →+* F} {r e : R} {ε₁ ε₂ ε₃ : Fˣ}
  {D : LinearOPE R G} {D' : LinearOPE F G}

/-- **The limits of the generators of `W_{1+∞}`.** Let the parameters be `ε₁ = r`, `ε₂ = -1`, `ε₃ = 1 - r`, where `r`
goes to zero. Let `φ` be fields `h_a`, `x_a`, `y_a` over `R` such that `h_a` goes to zero and `x_a`, `y_a` go to free
pairs `χ`. Let `ρ` be a homomorphism from `W_{1+∞}` that maps `J`, `T`, `V` to the triple for these fields. Then the
image of the generator `u_{m+1}` has the limit `m! ∑_a y_a₍₋₁₋ₘ₎x_a₍₋₁₎|0⟩ = ∑_a ∂^m y_a x_a`. -/
theorem Parameters.hasLimit_gen (P : Parameters f g r e ε₁ ε₂ ε₃) {k : ℕ} (p : Fin k → Parity)
    (h : IsBaseChangeOf g D D') {Φ : D.Voa →ₛₗ[f] V} (hΦ : IsSemilinearHom Φ) {φ : Fin k ⊕ (Fin k ⊕ Fin k) → D.Voa}
    {χ : Fin k ⊕ Fin k → V} (hχ : HasOPE (pairOPE K p) χ) (hφ : ∀ a, Φ (φ a) = Sum.elim (fun _ => 0) χ a)
    (ρ : VertexAlgHom F (W1Inf F ε₁ ε₂ (sdim F p / ((ε₂ : F) * ε₃))) D'.Voa)
    (hρ : ∀ i, ρ (W1Inf.lowSpin (ε₁ : F) ε₂ _ i) =
      lines (ε₁ : F) ε₂ ((ε₂ : F) * ε₃)⁻¹ k p (fun a => Voa.baseChange h (φ a)) i) (m : ℕ) :
    HasLimit h Φ (ρ (gen (ε₁ : F) ε₂ _ m)) ((m.factorial : K) • biModes K χ (-1 - m) (-1) (vac (𝕜 := K))) := by
  have _ : CharZero K := algebraRat.charZero K
  -- the limits of `J` and `V`
  have hl : ∀ i, Voa.baseChange h (lines r (-1) e k p φ i) = ρ (W1Inf.lowSpin (ε₁ : F) ε₂ _ i) := fun i => by
    rw [P.map_lines p φ i (Voa.baseChange_isSemilinearHom h), hρ]
  obtain ⟨hJ, hV⟩ := P.limit_lines p φ hΦ hφ
  replace hJ : HasLimit h Φ (ρ (J (ε₁ : F) ε₂ _)) (biModes K χ (-1) (-1) (vac (𝕜 := K))) := by
    refine ⟨_, hl 0, hJ.trans ?_⟩
    rw [biModes_apply]
    exact Finset.sum_congr rfl fun a _ => by rw [prod_vac_neg_one]
  replace hV : HasLimit h Φ (ρ (spin3 (ε₁ : F) ε₂ _)) _ := ⟨_, hl 2, hV⟩
  have h2 : ScalarLimit f g 2 2 := ⟨2, map_ofNat g 2, map_ofNat f 2⟩
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | m
    · simpa using hJ
    have hz := ih m (Nat.lt_succ_self m)
    -- the fields `ε₁ε₂u_{j+1}` go to zero
    have ht : ∀ j ≤ m, HasLimit h Φ (ρ (tgen (ε₁ : F) ε₂ _ (j + 1))) 0 := fun j hj => by
      rw [tgen, map_smul]
      exact (ih j (by omega)).smul_zero ⟨-r, by rw [← P.g_r, ← P.g_neg_one, ← map_mul, mul_neg_one], by simp [P.f_r]⟩
    -- the terms with derivatives of `J` go to zero
    have h3 : HasLimit h Φ (∑ j ∈ Finset.range (m + 1), ((2 * ((j : F) + 1) + 1) * (invFact F (j + 1) *
        (-g (1 - r)) ^ (j + 1) * descPoch (g (r * (sdim R p * e)) - (m + 1 : ℕ) + (j + 1)) (j + 1))) •
          prod (𝕜 := F) (-1) ((T (𝕜 := F))^[j + 1] (ρ (J (ε₁ : F) ε₂ _)))
            (ρ (tgen (ε₁ : F) ε₂ _ (m + 1 - (j + 1))))) 0 := HasLimit.sum_zero fun j hj => by
      let c : R := (2 * ((j : R) + 1) + 1) * (invFact R (j + 1) * (-(1 - r)) ^ (j + 1) *
        descPoch (r * (sdim R p * e) - (m + 1 : ℕ) + (j + 1)) (j + 1))
      have hc : g c = (2 * ((j : F) + 1) + 1) * (invFact F (j + 1) * (-g (1 - r)) ^ (j + 1) *
          descPoch (g (r * (sdim R p * e)) - (m + 1 : ℕ) + (j + 1)) (j + 1)) := by
        simp only [c, map_mul, map_add, map_sub, map_neg, map_pow, map_one, map_natCast, map_ofNat g, map_invFact,
          map_descPoch]
      have hJ' := hJ.iter_T hΦ (j + 1)
      rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp hj) with hj | rfl
      · obtain ⟨i, hi⟩ : ∃ i, m + 1 - (j + 1) = i + 1 := ⟨m - j - 1, by omega⟩
        have h4 := (hJ'.prod hΦ (-1) (ht i (by omega))).smul ⟨c, hc, rfl⟩
        rwa [map_zero, smul_zero, ← hi] at h4
      · -- in the term with the vacuum the coefficient goes to zero
        refine (hJ'.prod hΦ (-1) (z' := vac (𝕜 := K)) ?_).smul_zero ⟨c, hc, ?_⟩
        · rw [Nat.sub_self, tgen, ρ.map_vac]
          exact HasLimit.vac hΦ
        · simp only [c, map_mul, map_add, map_sub, map_natCast, map_descPoch, P.f_r, map_one]
          rw [zero_mul, zero_sub, Nat.cast_succ, neg_add_cancel, descPoch_succ_left, zero_mul, mul_zero, mul_zero]
    -- the recursion for the limits
    have h4 := (((hV.prod hΦ 1 hz).smul h2).add ((hz.T hΦ).smul (a := g (1 - r) * (g (r * (sdim R p * e)) + 2)) (b := 2)
      ⟨(1 - r) * (r * (sdim R p * e) + 2), by simp [map_ofNat g], by simp [P.f_r, map_ofNat f]⟩)).add
        ((hJ.prod hΦ (-1) (ht m le_rfl)).smul h2)
    have h5 := (h4.add h3).smul (a := algebraMap ℚ F (1 / (2 * (m + 2)))) (b := algebraMap ℚ K (1 / (2 * (m + 2))))
      ⟨algebraMap ℚ R (1 / (2 * (m + 2))), map_ratAlgebraMap g _, map_ratAlgebraMap f _⟩
    rw [map_gen_succ, P.lam_eq, P.eps₃_eq]
    refine Eq.subst (motive := HasLimit h Φ _) ?_ h5
    have h6 := spinThree_prod hχ (-1 - m) (-1)
    have h7 := T_biModes (R := K) χ (-1 - m) (-1) (vac (𝕜 := K))
    rw [T_vac, map_zero, zero_sub] at h7
    have h8 : algebraMap ℚ K (1 / 6) = 1 / 6 := by simp
    have h9 : algebraMap ℚ K (1 / (2 * (m + 2))) = 1 / (2 * (m + 2)) := by simp
    have h10 : (m : K) + 2 ≠ 0 := by exact_mod_cast (by omega : m + 2 ≠ 0)
    rw [map_zero, smul_zero, add_zero, add_zero, map_smul, map_smul, map_smul, LinearMap.smul_apply, h6, h7, h8, h9,
      Nat.factorial_succ, show (-1 - (m + 1 : ℕ) : ℤ) = -1 - m - 1 by push_cast; ring]
    push_cast
    match_scalars <;> field_simp <;> ring

end Limit

end W1Infinity.BRST.LevelLimit
