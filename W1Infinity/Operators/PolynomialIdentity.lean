module

public import W1Infinity.Operators.MultiIndex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Polynomial functions over rational algebras
-/

@[expose] public section

noncomputable section

open scoped Polynomial

namespace W1Infinity.Algebra.PsiDS

section PolynomialIdentity

variable {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜]

/-- A function `F : 𝕜 → V` into a `𝕜`-module `V` is polynomial if it is a finite sum
`a ↦ ∑_{d < N} a^d • c_d`. -/
def IsPolyFun (𝕜 : Type*) {V : Type*} [CommRing 𝕜] [AddCommGroup V] [Module 𝕜 V]
    (F : 𝕜 → V) : Prop :=
  ∃ (N : ℕ) (c : ℕ → V), ∀ a : 𝕜, F a = ∑ d ∈ Finset.range N, a ^ d • c d

namespace IsPolyFun

variable {V W U : Type*} [AddCommGroup V] [Module 𝕜 V]
  [AddCommGroup W] [Module 𝕜 W] [AddCommGroup U] [Module 𝕜 U]

/-- **Coefficient vanishing for polynomial functions over any commutative `ℚ`-algebra `𝕜`**:
if `∑_{d < N} k^d • c_d = 0` for all `k : ℕ`, then `c_d = 0` for every `d < N`.
The proof is by induction on `N`, with forward differences. It does not need `Field` or `IsDomain`. -/
theorem coeff_eq_zero_of_nat (N : ℕ) (c : ℕ → V)
    (h0 : ∀ k : ℕ, ∑ d ∈ Finset.range N, (k : 𝕜) ^ d • c d = 0) :
    ∀ d < N, c d = 0 := by
  induction N generalizing c with
  | zero => intro d hd; omega
  | succ N ih =>
    cases N with
    | zero =>
      intro d hd
      have hd0 : d = 0 := by omega
      subst hd0
      simpa using h0 0
    | succ M =>
      -- `N + 1 = M + 2 ≥ 2`. The forward difference has degree `< M + 1` with top coeff `(M + 1) • c (M + 1)`.
      let c' : ℕ → V := fun j =>
        ∑ d ∈ Finset.range (M + 2), if j < d then (Nat.choose d j : 𝕜) • c d else 0
      have hdiff : ∀ k : ℕ,
          ∑ j ∈ Finset.range (M + 1), (k : 𝕜) ^ j • c' j = 0 := by
        intro k
        have h1 : (∑ d ∈ Finset.range (M + 2), ((k : 𝕜) + 1) ^ d • c d) -
            (∑ d ∈ Finset.range (M + 2), (k : 𝕜) ^ d • c d) = 0 := by
          have hk1 : ∑ d ∈ Finset.range (M + 2), ((k : 𝕜) + 1) ^ d • c d = 0 := by
            simpa [Nat.cast_succ] using h0 (k + 1)
          rw [hk1, h0 k, sub_self]
        rw [← h1, ← Finset.sum_sub_distrib]
        have hterm : ∀ d ∈ Finset.range (M + 2),
            ((k : 𝕜) + 1) ^ d • c d - (k : 𝕜) ^ d • c d =
              ∑ j ∈ Finset.range (M + 1),
                (k : 𝕜) ^ j • (if j < d then (Nat.choose d j : 𝕜) • c d else 0) := by
          intro d hd
          have hdle : d ≤ M + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
          rw [add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one,
            one_pow, mul_one, add_smul, add_sub_cancel_right, Finset.sum_smul]
          symm
          rw [← Finset.sum_subset (Finset.range_mono hdle)]
          · refine Finset.sum_congr rfl fun j hj => ?_
            have hjd : j < d := Finset.mem_range.mp hj
            simp only [hjd, ↓reduceIte, one_pow, mul_one, smul_smul]
          · intro j _ hj'
            have hge : d ≤ j := not_lt.mp (by simpa [Finset.mem_range] using hj')
            simp [not_lt.mpr hge]
        rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [c']; rw [Finset.smul_sum]
      have hc'0 : ∀ j < M + 1, c' j = 0 := ih c' hdiff
      have htop : c' M = ((M + 1 : ℕ) : 𝕜) • c (M + 1) := by
        dsimp only [c']
        rw [Finset.sum_eq_single (M + 1)]
        · simp [Nat.choose_succ_self_right]
        · intro d hd hdne
          have hdle : d ≤ M := by have := Finset.mem_range.mp hd; omega
          simp [not_lt.mpr hdle]
        · intro h; exfalso; exact h (Finset.mem_range.mpr (Nat.lt_succ_self _))
      have hM1_smul : ((M + 1 : ℕ) : 𝕜) • c (M + 1) = 0 := htop.symm.trans (hc'0 M (Nat.lt_succ_self M))
      have hinv : algebraMap ℚ 𝕜 (((M + 1 : ℕ) : ℚ)⁻¹) * ((M + 1 : ℕ) : 𝕜) = 1 := by
        rw [show ((M + 1 : ℕ) : 𝕜) = algebraMap ℚ 𝕜 ((M + 1 : ℕ) : ℚ) by simp, ← map_mul,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero M)), map_one]
      have hcM1 : c (M + 1) = 0 := by
        calc c (M + 1)
            = (1 : 𝕜) • c (M + 1) := (one_smul 𝕜 _).symm
          _ = (algebraMap ℚ 𝕜 (((M + 1 : ℕ) : ℚ)⁻¹) * ((M + 1 : ℕ) : 𝕜)) • c (M + 1) := by rw [hinv]
          _ = algebraMap ℚ 𝕜 (((M + 1 : ℕ) : ℚ)⁻¹) • (((M + 1 : ℕ) : 𝕜) • c (M + 1)) := mul_smul _ _ _
          _ = 0 := by rw [hM1_smul, smul_zero]
      have h0_red : ∀ k : ℕ, ∑ d ∈ Finset.range (M + 1), (k : 𝕜) ^ d • c d = 0 := by
        intro k
        have hk := h0 k
        rw [Finset.sum_range_succ, hcM1, smul_zero, add_zero] at hk
        exact hk
      intro d hd
      by_cases hdM : d = M + 1
      · subst hdM; exact hcM1
      · exact ih c h0_red d (by omega)

/-- **1-variable polynomial identity principle** over any `[CommRing 𝕜] [Algebra ℚ 𝕜]`. -/
theorem eq_zero_of_nat {F : 𝕜 → V} (hF : IsPolyFun 𝕜 F) (hnat : ∀ k : ℕ, F (k : 𝕜) = 0) :
    ∀ a : 𝕜, F a = 0 := by
  rcases hF with ⟨N, c, hc⟩
  have hcoeff := coeff_eq_zero_of_nat N c (fun k => by rw [← hc k, hnat k])
  intro a
  rw [hc a]
  exact Finset.sum_eq_zero fun d hd => by rw [hcoeff d (Finset.mem_range.mp hd), smul_zero]

omit [Algebra ℚ 𝕜] in
theorem const (v : V) : IsPolyFun 𝕜 (fun _ : 𝕜 => v) :=
  ⟨1, fun _ => v, fun a => by simp⟩

omit [Algebra ℚ 𝕜] in
theorem add {F G : 𝕜 → V} (hF : IsPolyFun 𝕜 F) (hG : IsPolyFun 𝕜 G) :
    IsPolyFun 𝕜 (fun a => F a + G a) := by
  rcases hF with ⟨N₁, c₁, hc₁⟩
  rcases hG with ⟨N₂, c₂, hc₂⟩
  let N := max N₁ N₂
  refine ⟨N, fun d => (if d < N₁ then c₁ d else 0) + (if d < N₂ then c₂ d else 0), fun a => ?_⟩
  simp_rw [smul_add, Finset.sum_add_distrib]
  have h1 : ∑ d ∈ Finset.range N, a ^ d • (if d < N₁ then c₁ d else 0) =
      ∑ d ∈ Finset.range N₁, a ^ d • c₁ d := by
    symm
    rw [← Finset.sum_subset (Finset.range_mono (le_max_left N₁ N₂))]
    · refine Finset.sum_congr rfl fun d hd => by simp [Finset.mem_range.mp hd]
    · intro d _ hd'; simp [not_lt.mpr (not_lt.mp (by simpa [Finset.mem_range] using hd'))]
  have h2 : ∑ d ∈ Finset.range N, a ^ d • (if d < N₂ then c₂ d else 0) =
      ∑ d ∈ Finset.range N₂, a ^ d • c₂ d := by
    symm
    rw [← Finset.sum_subset (Finset.range_mono (le_max_right N₁ N₂))]
    · refine Finset.sum_congr rfl fun d hd => by simp [Finset.mem_range.mp hd]
    · intro d _ hd'; simp [not_lt.mpr (not_lt.mp (by simpa [Finset.mem_range] using hd'))]
  rw [h1, h2, ← hc₁ a, ← hc₂ a]

omit [Algebra ℚ 𝕜] in
theorem neg {F : 𝕜 → V} (hF : IsPolyFun 𝕜 F) : IsPolyFun 𝕜 (fun a => -F a) := by
  rcases hF with ⟨N, c, hc⟩
  exact ⟨N, fun d => -c d, fun a => by simp [hc a, Finset.sum_neg_distrib]⟩

omit [Algebra ℚ 𝕜] in
theorem sub {F G : 𝕜 → V} (hF : IsPolyFun 𝕜 F) (hG : IsPolyFun 𝕜 G) :
    IsPolyFun 𝕜 (fun a => F a - G a) := by
  simpa [sub_eq_add_neg] using hF.add hG.neg

omit [Algebra ℚ 𝕜] in
theorem sum {ι : Type*} (s : Finset ι) {F : ι → 𝕜 → V} (h : ∀ i ∈ s, IsPolyFun 𝕜 (F i)) :
    IsPolyFun 𝕜 (fun a => ∑ i ∈ s, F i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsPolyFun.const (𝕜 := 𝕜) (0 : V)
  | insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    exact (h x (Finset.mem_insert_self x s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

omit [Algebra ℚ 𝕜] in
theorem map_linear (L : V →ₗ[𝕜] W) {F : 𝕜 → V} (hF : IsPolyFun 𝕜 F) :
    IsPolyFun 𝕜 (fun a => L (F a)) := by
  rcases hF with ⟨N, c, hc⟩
  exact ⟨N, fun d => L (c d), fun a => by dsimp only; rw [hc a, map_sum]; simp [map_smul]⟩

omit [Algebra ℚ 𝕜] in
theorem mul_bilinear (B : V →ₗ[𝕜] W →ₗ[𝕜] U) {F : 𝕜 → V} {G : 𝕜 → W}
    (hF : IsPolyFun 𝕜 F) (hG : IsPolyFun 𝕜 G) :
    IsPolyFun 𝕜 (fun a => B (F a) (G a)) := by
  rcases hF with ⟨N₁, c₁, hc₁⟩
  rcases hG with ⟨N₂, c₂, hc₂⟩
  have h1 : ∀ d₁ d₂ : ℕ, IsPolyFun 𝕜 (fun a : 𝕜 => a ^ (d₁ + d₂) • B (c₁ d₁) (c₂ d₂)) := by
    intro d₁ d₂
    refine ⟨d₁ + d₂ + 1, fun d => if d = d₁ + d₂ then B (c₁ d₁) (c₂ d₂) else 0, fun a => ?_⟩
    rw [Finset.sum_eq_single (d₁ + d₂)]
    · simp
    · intro d _ hne; simp [hne]
    · intro h; exfalso; exact h (Finset.mem_range.mpr (Nat.lt_succ_self _))
  have hsum : IsPolyFun 𝕜 (fun a => ∑ d₁ ∈ Finset.range N₁, ∑ d₂ ∈ Finset.range N₂,
      a ^ (d₁ + d₂) • B (c₁ d₁) (c₂ d₂)) :=
    IsPolyFun.sum _ fun d₁ _ => IsPolyFun.sum _ fun d₂ _ => h1 d₁ d₂
  convert hsum using 1
  funext a
  rw [hc₁ a, hc₂ a]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => ?_
  rw [smul_smul, ← pow_add, add_comm]

omit [Algebra ℚ 𝕜] in
theorem poly_smul (p : 𝕜[X]) {F : 𝕜 → V} (hF : IsPolyFun 𝕜 F) :
    IsPolyFun 𝕜 (fun a => p.eval a • F a) := by
  have hp : IsPolyFun 𝕜 (fun a : 𝕜 => p.eval a) := by
    refine ⟨p.natDegree + 1, fun d => p.coeff d, fun a => ?_⟩
    dsimp only
    rw [Polynomial.eval_eq_sum_range]
    refine Finset.sum_congr rfl fun d _ => by rw [smul_eq_mul, mul_comm]
  exact mul_bilinear (LinearMap.lsmul 𝕜 V) hp hF

omit [Algebra ℚ 𝕜] in
theorem id_smul {F : 𝕜 → V} (hF : IsPolyFun 𝕜 F) :
    IsPolyFun 𝕜 (fun a => a • F a) := by
  simpa using poly_smul (Polynomial.X : 𝕜[X]) hF

theorem genChoose_smul (r : ℕ) {F : 𝕜 → V} (hF : IsPolyFun 𝕜 F) :
    IsPolyFun 𝕜 (fun a => genChoose a r • F a) := by
  convert poly_smul (genChoosePoly 𝕜 r) hF using 1
  funext a
  rw [eval_genChoosePoly]

theorem genChoose_shift_smul (b : 𝕜) (r : ℕ) {F : 𝕜 → V} (hF : IsPolyFun 𝕜 F) :
    IsPolyFun 𝕜 (fun a => genChoose (a + b) r • F a) := by
  have hcomp : ∀ a : 𝕜, ((genChoosePoly 𝕜 r).comp (Polynomial.X + Polynomial.C b)).eval a =
      genChoose (a + b) r := fun a => by
    rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      eval_genChoosePoly]
  convert poly_smul ((genChoosePoly 𝕜 r).comp (Polynomial.X + Polynomial.C b)) hF using 1
  funext a
  rw [hcomp]

theorem multiGenChooseDiag_smul {n : ℕ} (γ : Fin n → ℕ) {F : 𝕜 → V} (hF : IsPolyFun 𝕜 F) :
    IsPolyFun 𝕜 (fun a => multiGenChooseVec (fun _ : Fin n => a) γ • F a) := by
  let p : 𝕜[X] := ∏ r : Fin n, genChoosePoly 𝕜 (γ r)
  have hp : ∀ a : 𝕜, p.eval a = multiGenChooseVec (fun _ : Fin n => a) γ := fun a => by
    dsimp only [p]
    rw [Polynomial.eval_prod]
    exact Finset.prod_congr rfl fun r _ => eval_genChoosePoly (γ r) a
  convert poly_smul p hF using 1
  funext a
  rw [hp]

/-- Equality of two 1-variable polynomial functions agreeing on all `k : ℕ`. -/
theorem eq_of_nat {F G : 𝕜 → V} (hF : IsPolyFun 𝕜 F) (hG : IsPolyFun 𝕜 G)
    (hnat : ∀ k : ℕ, F (k : 𝕜) = G (k : 𝕜)) : ∀ a : 𝕜, F a = G a := fun a =>
  sub_eq_zero.mp (eq_zero_of_nat (hF.sub hG) (fun k => sub_eq_zero.mpr (hnat k)) a)

/-- Equality of two 2-variable polynomial functions agreeing on all `(m, k) : ℕ × ℕ`. -/
theorem eq_of_nat₂ {F G : 𝕜 → 𝕜 → V}
    (hF_r : ∀ a : 𝕜, IsPolyFun 𝕜 (F a)) (hG_r : ∀ a : 𝕜, IsPolyFun 𝕜 (G a))
    (hF_l : ∀ b : 𝕜, IsPolyFun 𝕜 (fun a => F a b)) (hG_l : ∀ b : 𝕜, IsPolyFun 𝕜 (fun a => G a b))
    (hnat : ∀ m k : ℕ, F (m : 𝕜) (k : 𝕜) = G (m : 𝕜) (k : 𝕜)) :
    ∀ a b : 𝕜, F a b = G a b := by
  have h1 : ∀ (m : ℕ) (b : 𝕜), F (m : 𝕜) b = G (m : 𝕜) b := fun m =>
    eq_of_nat (hF_r (m : 𝕜)) (hG_r (m : 𝕜)) (hnat m)
  intro a b
  exact eq_of_nat (hF_l b) (hG_l b) (fun m => h1 m b) a

end IsPolyFun

end PolynomialIdentity

end W1Infinity.Algebra.PsiDS
