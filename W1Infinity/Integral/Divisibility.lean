module

public import W1Infinity.Construction.Interpolation.Truncation
public import W1Infinity.VertexAlgebra.BosonScaling

import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Arithmetic of the structure constants of `W_{1+∞}` in the parameters `(α, λ)`

The Miura construction gives `W_{1+∞}` with generators `U_s`, defined by `∏ (α∂ - Jᵢ) = ∑ₛ (-1)^s U_s (α∂)^{λ-s}` for
`λ` free bosons of level `α + 1`. Its structure constants `wInfStructConst n m₁ m₂ m₃ ∈ ℚ[α, λ]` have three properties
that allow an integral form. For the first two compare Gaiotto, Rapčák and Zhou, arXiv:2309.16929v3, Lemma 4.6.1.

* For `n ≥ 0` they are divisible by `α + 1`, because the bosons commute at `α = -1`
  (`alpha_dvd_structConst`).
* If the first factor is not the vacuum, the coefficient of the vacuum is divisible by `λ`, because
  there are no bosons at `λ = 0` (`lam_dvd_structConst`).
* Under `J ↦ u J` with `α = u α'` and `α + 1 = u² (α' + 1)` they scale by powers of `u`
  (`structConst_scale`). With `α = ε₃/ε₁` and `u = ε₂/ε₁` this exchanges `ε₁` and `ε₂`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.VOA W1Infinity.Fock VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact

/-! ### Divisibility in `ℚ[α, λ]` -/

section Poly2

/-- Division with remainder by `Xᵢ - a`. -/
theorem exists_eq_mul_add (i : Fin 2) (a : ℚ) (P : MvPolynomial (Fin 2) ℚ) :
    ∃ Q, P = (MvPolynomial.X i - MvPolynomial.C a) * Q +
      MvPolynomial.aeval (fun j => if j = i then MvPolynomial.C a else MvPolynomial.X j) P := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨0, by rw [mul_zero, zero_add, MvPolynomial.aeval_C]; rfl⟩
  | add p q hp hq =>
    obtain ⟨Q, hQ⟩ := hp
    obtain ⟨Q', hQ'⟩ := hq
    exact ⟨Q + Q', by rw [map_add]; linear_combination hQ + hQ'⟩
  | mul_X p j hp =>
    obtain ⟨Q, hQ⟩ := hp
    by_cases hj : j = i
    · refine ⟨Q * MvPolynomial.X j + MvPolynomial.aeval
        (fun j => if j = i then MvPolynomial.C a else MvPolynomial.X j) p, ?_⟩
      rw [map_mul, MvPolynomial.aeval_X, ite_eq_left hj, hj]
      linear_combination MvPolynomial.X i * hQ
    · refine ⟨Q * MvPolynomial.X j, ?_⟩
      rw [map_mul, MvPolynomial.aeval_X, ite_eq_right hj]
      linear_combination MvPolynomial.X j * hQ

theorem evalL_aeval_alpha (a : ℚ) (L : ℕ) (P : MvPolynomial (Fin 2) ℚ) :
    evalL L (MvPolynomial.aeval (fun j : Fin 2 => if j = 0 then MvPolynomial.C a
      else MvPolynomial.X j) P) = Polynomial.C (evalAL a L P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [evalL, evalAL]
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp]
    congr 1
    fin_cases j <;> simp [evalL, evalAL]

theorem eval_evalL_aeval_lam (α : ℚ) (L : ℕ) (P : MvPolynomial (Fin 2) ℚ) :
    (evalL L (MvPolynomial.aeval (fun j : Fin 2 => if j = 1 then MvPolynomial.C 0
      else MvPolynomial.X j) P)).eval α = evalAL α 0 P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [evalL, evalAL]
  | add p q hp hq => rw [map_add, map_add, map_add, Polynomial.eval_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, map_mul, map_mul, Polynomial.eval_mul, hp]
    congr 1
    fin_cases j <;> simp [evalL, evalAL]

theorem alpha_dvd_of_eval {P : MvPolynomial (Fin 2) ℚ} {N : ℕ}
    (h : ∀ L : ℕ, N ≤ L → evalAL (-1) L P = 0) : (MvPolynomial.X 0 + 1) ∣ P := by
  obtain ⟨Q, hQ⟩ := exists_eq_mul_add 0 (-1) P
  have h0 : MvPolynomial.aeval (fun j : Fin 2 => if j = 0 then MvPolynomial.C (-1 : ℚ)
      else MvPolynomial.X j) P = 0 := by
    refine mvPoly2_eq_zero_of_evalL_eventually (N₀ := N) fun L hL => ?_
    rw [evalL_aeval_alpha, h L hL, map_zero]
  rw [h0, add_zero] at hQ
  exact ⟨Q, by rw [hQ, map_neg, map_one, sub_neg_eq_add]⟩

theorem lam_dvd_of_eval {P : MvPolynomial (Fin 2) ℚ} (h : ∀ α : ℚ, evalAL α 0 P = 0) :
    MvPolynomial.X 1 ∣ P := by
  obtain ⟨Q, hQ⟩ := exists_eq_mul_add 1 0 P
  have h0 : MvPolynomial.aeval (fun j : Fin 2 => if j = 1 then MvPolynomial.C (0 : ℚ)
      else MvPolynomial.X j) P = 0 := by
    refine mvPoly2_eq_zero_of_evalL_eventually (N₀ := 0) fun L _ => ?_
    refine poly_eq_zero_of_eval_nat_eventually (N₀ := 0) fun a _ => ?_
    rw [eval_evalL_aeval_lam, h]
  rw [h0, add_zero, map_zero, sub_zero] at hQ
  exact ⟨Q, hQ⟩

end Poly2

/-! ### The free-boson realization -/

section Bosons

variable {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜]

/-- `evalMiuraPBW` is the creation word in the Miura generators. -/
theorem evalMiuraPBW_eq_derivWord (α : 𝕜) (L : ℕ) (m : WMonomial) :
    evalMiuraPBW α L m =
      derivWord 𝕜 (fun s => MultiHeisenbergVOA.miuraU α L (s + 1)) (wMonList m) := rfl

theorem linearIndependent_ofWeight (α : 𝕜) {L w : ℕ} (h : w ≤ L) :
    LinearIndependent 𝕜 fun m : WMonomialOfWeight w => evalMiuraPBW α L m.1 := by
  have h1 := evalMiuraPBW_linearIndependent_general α L
  exact h1.comp (fun m : WMonomialOfWeight w =>
    (⟨m.1, inFilt_of_weight_le (m.2.le.trans h)⟩ : { m : WMonomial // inFilt L m }))
    fun m m' hm => Subtype.ext (congrArg (fun x => x.1) hm)

theorem wMonList_eq_nil {m : WMonomial} (h : wMonList m = []) : m = 0 := by
  have h1 := sum_map_wMonList m fun _ => 1
  rw [h, List.map_nil, List.sum_nil] at h1
  ext p
  by_contra hp
  have hp' : p ∈ m.support := Finsupp.mem_support_iff.mpr hp
  have := Finset.single_le_sum (f := fun p => m p * 1) (fun _ _ => Nat.zero_le _) hp'
  rw [Finsupp.sum] at h1
  have h2 : m p * 1 = 0 := by omega
  exact hp (by simpa using h2)

/-- Without bosons every generator vanishes. -/
theorem evalMiuraPBW_rank_zero (α : 𝕜) {m : WMonomial} (h : m ≠ 0) : evalMiuraPBW α 0 m = 0 := by
  rw [evalMiuraPBW_eq_derivWord]
  cases hl : wMonList m with
  | nil => exact absurd (wMonList_eq_nil hl) h
  | cons p l =>
    have hT : ∀ r : ℕ, ((T (𝕜 := 𝕜))^[r]) (0 : MultiHeisenbergVOA 𝕜 0 (α + 1)) = 0 := by
      intro r
      induction r with
      | zero => rfl
      | succ r ih => rw [Function.iterate_succ_apply', ih, map_zero]
    rw [derivWord_cons, MultiHeisenbergVOA.miuraU_zero_rank, hT, map_zero, LinearMap.zero_apply]

theorem prod_nonneg_of_level_zero {L : ℕ} {κ : 𝕜} (hκ : κ = 0) (u v : MultiHeisenbergVOA 𝕜 L κ)
    {n : ℤ} (hn : 0 ≤ n) : prod (𝕜 := 𝕜) n u v = 0 := by
  subst hκ
  exact (MultiHeisenbergVOA.prod_of_kappa_zero u).1 n hn v

end Bosons

/-- Singular structure constants are divisible by `α + 1`. -/
theorem alpha_dvd_structConst {n : ℤ} (hn : 0 ≤ n) (m₁ m₂ m₃ : WMonomial) :
    (MvPolynomial.X 0 + 1) ∣ wInfStructConst n m₁ m₂ m₃ := by
  by_cases hlt : n + 1 ≤ (wMonWeight m₁ : ℤ) + (wMonWeight m₂ : ℤ)
  · by_cases hw : wMonWeight m₃ = prodWeight n m₁ m₂
    · refine alpha_dvd_of_eval (N := prodWeight n m₁ m₂) fun L hL => ?_
      have h := evalMiuraPBW_prod_eq_sum_wInfStructConst_all_L_Q (-1) L n m₁ m₂
      rw [ite_eq_left hlt, prod_nonneg_of_level_zero (by norm_num) _ _ hn] at h
      have h1 := Fintype.linearIndependent_iff.mp (linearIndependent_ofWeight (-1 : ℚ) hL)
        (fun m => evalAL (-1) L (wInfStructConst n m₁ m₂ m.1)) h.symm
      exact h1 ⟨m₃, hw⟩
    · rw [wInfStructConst_eq_zero_of_weight_ne hw]; exact dvd_zero _
  · rw [wInfStructConst_eq_zero_of_lt (by omega)]; exact dvd_zero _

/-- If `m₁ ≠ 0`, the coefficient of the vacuum in the `n`-th product of `m₁` and `m₂` is divisible by `λ`. -/
theorem lam_dvd_structConst (n : ℤ) {m₁ : WMonomial} (h₁ : m₁ ≠ 0) (m₂ : WMonomial) :
    MvPolynomial.X 1 ∣ wInfStructConst n m₁ m₂ 0 := by
  by_cases hlt : n + 1 ≤ (wMonWeight m₁ : ℤ) + (wMonWeight m₂ : ℤ)
  · by_cases hw : wMonWeight 0 = prodWeight n m₁ m₂
    · refine lam_dvd_of_eval fun α => ?_
      have h := evalMiuraPBW_prod_eq_sum_wInfStructConst_all_L_Q α 0 n m₁ m₂
      rw [ite_eq_left hlt, evalMiuraPBW_rank_zero α h₁, map_zero, LinearMap.zero_apply,
        Finset.sum_eq_single (⟨0, hw⟩ : WMonomialOfWeight (prodWeight n m₁ m₂)),
        evalMiuraPBW_zero] at h
      · have h1 := congrArg MultiHeisenbergVOA.counit h
        rw [map_zero, map_smul, MultiHeisenbergVOA.counit_vac, smul_eq_mul, mul_one] at h1
        exact h1.symm
      · intro m _ hm
        rw [evalMiuraPBW_rank_zero α fun h0 => hm (Subtype.ext h0), smul_zero]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    · rw [wInfStructConst_eq_zero_of_weight_ne hw]; exact dvd_zero _
  · rw [wInfStructConst_eq_zero_of_lt (by omega)]; exact dvd_zero _

/-- The coefficient of the vacuum in a singular product is divisible by `(α + 1) λ`. -/
theorem alpha_lam_dvd_structConst {n : ℤ} (hn : 0 ≤ n) {m₁ : WMonomial} (h₁ : m₁ ≠ 0)
    (m₂ : WMonomial) :
    ∃ Q, wInfStructConst n m₁ m₂ 0 = (MvPolynomial.X 0 + 1) * MvPolynomial.X 1 * Q := by
  obtain ⟨Q, hQ⟩ := alpha_dvd_structConst hn m₁ m₂ 0
  have h1 := lam_dvd_structConst n h₁ m₂
  rw [hQ] at h1
  have hp : Prime (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) := MvPolynomial.prime_X
  rcases hp.dvd_or_dvd h1 with h2 | ⟨Q', h2⟩
  · exfalso
    obtain ⟨Q', h3⟩ := h2
    have h4 := congrArg (evalAL 0 0) h3
    rw [map_add, map_one, evalAL_X0, map_mul, evalAL_X1] at h4
    simp at h4
  · exact ⟨Q', by rw [hQ, h2, mul_assoc]⟩

/-! ### Rescaling the bosons -/

section Scale

variable {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] {L : ℕ}

variable {u : 𝕜}

theorem scaleBoson_miuraU {α α' : 𝕜} (hα : α = u * α') (hκ : α + 1 = u ^ 2 * (α' + 1)) (L s : ℕ) :
    scaleBoson u (α + 1) (α' + 1) (MultiHeisenbergVOA.miuraU α L s) =
      u ^ s • MultiHeisenbergVOA.miuraU α' L s := by
  have hemb : ∀ (L : ℕ) (v : MultiHeisenbergVOA 𝕜 L (α + 1)),
      scaleBoson u (α + 1) (α' + 1) (MultiHeisenbergVOA.embedSucc v) =
        MultiHeisenbergVOA.embedSucc (scaleBoson u (α + 1) (α' + 1) v) := by
    intro L v
    apply MultiHeisenbergVOA.ext
    rw [scaleBoson_val, MultiHeisenbergVOA.embedSucc_apply, MultiHeisenbergVOA.embedSucc_apply,
      MultiHeisenbergVOA.renameBosons_val, MultiHeisenbergVOA.renameBosons_val, scaleBoson_val]
    exact scaleBoson_embedSucc_val v.val
  have hvac : ∀ L : ℕ, scaleBoson u (α + 1) (α' + 1)
      (MultiHeisenbergVOA.vac : MultiHeisenbergVOA 𝕜 L (α + 1)) = MultiHeisenbergVOA.vac :=
    fun L => MultiHeisenbergVOA.ext (map_one (scalePoly L u))
  induction L generalizing s with
  | zero =>
    cases s with
    | zero => rw [MultiHeisenbergVOA.miuraU_zero_spin, hvac, pow_zero, one_smul,
        MultiHeisenbergVOA.miuraU_zero_spin]
    | succ s => rw [MultiHeisenbergVOA.miuraU_zero_rank, map_zero,
        MultiHeisenbergVOA.miuraU_zero_rank, smul_zero]
  | succ L ih =>
    cases s with
    | zero => rw [MultiHeisenbergVOA.miuraU_zero_spin, hvac, pow_zero, one_smul,
        MultiHeisenbergVOA.miuraU_zero_spin]
    | succ s =>
      have hh := scaleBoson_isVertexHom (L := L + 1) hκ
      have e1 := hh.map_T (MultiHeisenbergVOA.embedSucc (MultiHeisenbergVOA.miuraU α L s))
      rw [hemb, ih] at e1
      have e2 := scaleBoson_mode hκ (0 : Fin (L + 1)) (-1)
        (MultiHeisenbergVOA.embedSucc (MultiHeisenbergVOA.miuraU α L s))
      rw [hemb, ih] at e2
      rw [MultiHeisenbergVOA.miuraU_succ_succ, map_sub, map_add, hemb, ih, e2,
        map_smul (scaleBoson u (α + 1) (α' + 1)) α, ← MultiHeisenbergVOA.T_eq, e1,
        MultiHeisenbergVOA.miuraU_succ_succ, ← MultiHeisenbergVOA.T_eq]
      simp only [map_smul, LinearMap.smul_apply]
      rw [show α • u ^ s • T (𝕜 := 𝕜) (MultiHeisenbergVOA.embedSucc
          (MultiHeisenbergVOA.miuraU α' L s)) = u ^ (s + 1) • α' • T (𝕜 := 𝕜)
          (MultiHeisenbergVOA.embedSucc (MultiHeisenbergVOA.miuraU α' L s)) by
        rw [smul_smul, smul_smul, hα]; congr 1; ring]
      module

end Scale

/-! ### Scaling of the structure constants -/

section StructConst

variable {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜]

/-- The product of `c s` over the generators `U_{s+1}` in a monomial. -/
def monScale (c : ℕ → 𝕜) (m : WMonomial) : 𝕜 := m.prod fun p k => c p.1 ^ k

omit [Algebra ℚ 𝕜] in
theorem monScale_eq_list (c : ℕ → 𝕜) (m : WMonomial) :
    ((wMonList m).map fun p => c p.1).prod = monScale c m := prod_map_wMonList m fun p => c p.1

theorem scaleBoson_evalMiuraPBW {u α α' : 𝕜} (hα : α = u * α')
    (hκ : α + 1 = u ^ 2 * (α' + 1)) (L : ℕ) (m : WMonomial) :
    scaleBoson u (α + 1) (α' + 1) (evalMiuraPBW α L m) =
      monScale (fun s => u ^ (s + 1)) m • evalMiuraPBW α' L m := by
  rw [evalMiuraPBW_eq_derivWord, (scaleBoson_isVertexHom hκ).map_derivWord]
  have h : (fun s => scaleBoson u (α + 1) (α' + 1) (MultiHeisenbergVOA.miuraU α L (s + 1))) =
      fun s => u ^ (s + 1) • MultiHeisenbergVOA.miuraU α' L (s + 1) :=
    funext fun s => scaleBoson_miuraU hα hκ L (s + 1)
  rw [h, derivWord_smul (fun s => u ^ (s + 1)), evalMiuraPBW_eq_derivWord]
  exact congrArg (· • _) (monScale_eq_list (fun s => u ^ (s + 1)) m)

/-- **Symmetry of the structure constants.** For all large ranks `L`. -/
theorem structConst_scale {u α α' : 𝕜} (hα : α = u * α') (hκ : α + 1 = u ^ 2 * (α' + 1))
    (n : ℤ) (m₁ m₂ m₃ : WMonomial) {L : ℕ} (hL : prodWeight n m₁ m₂ ≤ L) :
    eval2Param α (L : 𝕜) (wInfStructConst n m₁ m₂ m₃) * monScale (fun s => u ^ (s + 1)) m₃ =
      monScale (fun s => u ^ (s + 1)) m₁ * monScale (fun s => u ^ (s + 1)) m₂ *
        eval2Param α' (L : 𝕜) (wInfStructConst n m₁ m₂ m₃) := by
  by_cases hlt : n + 1 ≤ (wMonWeight m₁ : ℤ) + (wMonWeight m₂ : ℤ)
  · by_cases hw : wMonWeight m₃ = prodWeight n m₁ m₂
    · have h := congrArg (scaleBoson u (α + 1) (α' + 1))
        (evalMiuraPBW_prod_eq_sum_wInfStructConst_all_L α L n m₁ m₂)
      rw [(scaleBoson_isVertexHom hκ).map_prod, scaleBoson_evalMiuraPBW hα hκ,
        scaleBoson_evalMiuraPBW hα hκ, ite_eq_left hlt, map_sum, map_smul, map_smul,
        LinearMap.smul_apply, evalMiuraPBW_prod_eq_sum_wInfStructConst_all_L, ite_eq_left hlt,
        Finset.smul_sum, Finset.smul_sum] at h
      have h1 := Fintype.linearIndependent_iff.mp (linearIndependent_ofWeight α' hL)
        (fun m => eval2Param α (L : 𝕜) (wInfStructConst n m₁ m₂ m.1) *
            monScale (fun s => u ^ (s + 1)) m.1 -
          monScale (fun s => u ^ (s + 1)) m₁ * monScale (fun s => u ^ (s + 1)) m₂ *
            eval2Param α' (L : 𝕜) (wInfStructConst n m₁ m₂ m.1)) (by
          simp only [sub_smul, Finset.sum_sub_distrib]
          rw [sub_eq_zero]
          refine Eq.trans (Finset.sum_congr rfl fun m _ => ?_)
            (h.symm.trans (Finset.sum_congr rfl fun m _ => ?_))
          · rw [map_smul, scaleBoson_evalMiuraPBW hα hκ, smul_smul]
          · rw [smul_smul, smul_smul]; congr 1; ring)
      exact sub_eq_zero.mp (h1 ⟨m₃, hw⟩)
    · rw [wInfStructConst_eq_zero_of_weight_ne hw]; simp
  · rw [wInfStructConst_eq_zero_of_lt (by omega)]; simp

end StructConst

end W1Infinity
