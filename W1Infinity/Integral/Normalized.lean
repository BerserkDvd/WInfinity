module

public import W1Infinity.Integral.Divisibility
public import W1Infinity.Parameters

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Normalized structure constants

Let `ε₁, ε₂` be units and `ψ` any element of a commutative `ℚ`-algebra. Put `α = ε₃/ε₁`,
`λ = -ε₁ε₂ψ` with `ε₁ + ε₂ + ε₃ = 0`, and rescale the generators of `W_{1+∞}` to
`u_s = ε₁^(s-1) ε₂⁻¹ U_s`. The structure constants in the new basis are `normConst`.

* `normConst_symm`: over an integral domain they are symmetric under the exchange of `ε₁` and `ε₂`.
* `exists_pow_mul_normConst_mem`: for singular products of generators, a power of `ε₁` alone clears
  their denominators.

Together these show that the denominators cancel (`W1Infinity.Integral.Lattice`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools W1Infinity.Fock VertexSuperAlgebra

section Defs

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- `α = ε₃/ε₁ = -1 - ε₂/ε₁`. -/
def alphaOf (ε₁ ε₂ : Rˣ) : R := -1 - ε₂ * (ε₁⁻¹ : Rˣ)

/-- The factor `ε₁^s ε₂⁻¹` that rescales `U_{s+1}`. -/
def genUnit (ε₁ ε₂ : Rˣ) (s : ℕ) : Rˣ := ε₁ ^ s * ε₂⁻¹

/-- The product of the factors over a monomial. -/
def monUnit (ε₁ ε₂ : Rˣ) (m : WMonomial) : Rˣ := m.prod fun p k => genUnit ε₁ ε₂ p.1 ^ k

omit [Algebra ℚ R] in
theorem monUnit_zero (ε₁ ε₂ : Rˣ) : monUnit ε₁ ε₂ 0 = 1 := Finsupp.prod_zero_index

omit [Algebra ℚ R] in
theorem monUnit_single (ε₁ ε₂ : Rˣ) (s r : ℕ) :
    monUnit ε₁ ε₂ (Finsupp.single (s, r) 1) = genUnit ε₁ ε₂ s := by
  have h := Finsupp.prod_single_index (a := (s, r)) (b := 1)
    (h := fun (p : ℕ × ℕ) (k : ℕ) => genUnit ε₁ ε₂ p.1 ^ k) (pow_zero _)
  exact h.trans (pow_one _)

omit [Algebra ℚ R] in
theorem coe_monUnit (ε₁ ε₂ : Rˣ) (m : WMonomial) :
    (monUnit ε₁ ε₂ m : R) = monScale (fun s => (genUnit ε₁ ε₂ s : R)) m := by
  unfold monUnit monScale Finsupp.prod
  rw [Units.coe_prod]
  exact Finset.prod_congr rfl fun p _ => by rw [Units.val_pow_eq_pow_val]

/-- The structure constants of the rescaled generators. -/
def normConst (ε₁ ε₂ : Rˣ) (l : R) (n : ℤ) (m₁ m₂ m₃ : WMonomial) : R :=
  monUnit ε₁ ε₂ m₁ * monUnit ε₁ ε₂ m₂ * ((monUnit ε₁ ε₂ m₃)⁻¹ : Rˣ) *
    eval2Param (alphaOf ε₁ ε₂) l (wInfStructConst n m₁ m₂ m₃)

theorem normConst_mul (ε₁ ε₂ : Rˣ) (l : R) (n : ℤ) (m₁ m₂ m₃ : WMonomial) :
    normConst ε₁ ε₂ l n m₁ m₂ m₃ * monUnit ε₁ ε₂ m₃ =
      monUnit ε₁ ε₂ m₁ * monUnit ε₁ ε₂ m₂ *
        eval2Param (alphaOf ε₁ ε₂) l (wInfStructConst n m₁ m₂ m₃) := by
  unfold normConst
  have h : ((monUnit ε₁ ε₂ m₃)⁻¹ : Rˣ) * (monUnit ε₁ ε₂ m₃ : R) = 1 := Units.inv_mul _
  linear_combination (monUnit ε₁ ε₂ m₁ * monUnit ε₁ ε₂ m₂ *
        eval2Param (alphaOf ε₁ ε₂) l (wInfStructConst n m₁ m₂ m₃) : R) * h

end Defs

/-! ### Symmetry -/

section Symmetry

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Evaluation at `(α, l)` is evaluation at `l` of a polynomial. -/
theorem eval_eval2Param (α l : R) (P : MvPolynomial (Fin 2) ℚ) :
    (eval2Param (Polynomial.C α) (Polynomial.X : Polynomial R) P).eval l = eval2Param α l P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [eval2Param, MvPolynomial.aeval_C]
    rw [IsScalarTower.algebraMap_apply ℚ R (Polynomial R), Polynomial.algebraMap_eq,
      Polynomial.eval_C]
  | add p q hp hq => rw [map_add, map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Polynomial.eval_mul, hp]
    congr 1
    fin_cases i <;> simp [eval2Param]

variable [IsDomain R]

/-- Let `ε₁` and `ε₂` be units of an integral domain that contains `ℚ`. The structure constants of the rescaled
generators (`normConst`) do not change if `ε₁` and `ε₂` are exchanged, for all products of monomials and every value `l`
of the parameter `λ`. -/
theorem normConst_symm (ε₁ ε₂ : Rˣ) (l : R) (n : ℤ) (m₁ m₂ m₃ : WMonomial) :
    normConst ε₁ ε₂ l n m₁ m₂ m₃ = normConst ε₂ ε₁ l n m₁ m₂ m₃ := by
  have : CharZero R := algebraRat.charZero R
  -- the ratio `u = ε₂/ε₁`
  set u : Rˣ := ε₂ * ε₁⁻¹ with hu
  have hα : alphaOf ε₁ ε₂ = (u : R) * alphaOf ε₂ ε₁ := by
    unfold alphaOf
    rw [hu, Units.val_mul]
    have h1 : (ε₁ : R) * ((ε₁⁻¹ : Rˣ) : R) = 1 := Units.mul_inv _
    have h2 : (ε₂ : R) * ((ε₂⁻¹ : Rˣ) : R) = 1 := Units.mul_inv _
    linear_combination ((ε₂ : R) * ((ε₂⁻¹ : Rˣ) : R)) * h1 + h2
  have hκ : alphaOf ε₁ ε₂ + 1 = (u : R) ^ 2 * (alphaOf ε₂ ε₁ + 1) := by
    unfold alphaOf
    rw [hu, Units.val_mul]
    have h1 : (ε₁ : R) * ((ε₁⁻¹ : Rˣ) : R) = 1 := Units.mul_inv _
    have h2 : (ε₂ : R) * ((ε₂⁻¹ : Rˣ) : R) = 1 := Units.mul_inv _
    linear_combination ((ε₂ : R) * ((ε₁⁻¹ : Rˣ) : R) * (ε₂ : R) * ((ε₂⁻¹ : Rˣ) : R)) * h1 +
      ((ε₂ : R) * ((ε₁⁻¹ : Rˣ) : R)) * h2
  have hgen : ∀ s, genUnit ε₂ ε₁ s = u ^ (s + 1) * genUnit ε₁ ε₂ s := by
    intro s
    unfold genUnit
    rw [hu, mul_pow, inv_pow, pow_succ ε₂, pow_succ ε₁, mul_inv]
    have h1 : ε₁ ^ s * (ε₁ ^ s)⁻¹ = 1 := mul_inv_cancel _
    calc ε₂ ^ s * ε₁⁻¹ = ε₂ ^ s * ε₁⁻¹ * (ε₁ ^ s * (ε₁ ^ s)⁻¹) * (ε₂ * ε₂⁻¹) := by
          rw [h1, mul_inv_cancel, mul_one, mul_one]
      _ = _ := by simp only [mul_comm, mul_left_comm, mul_assoc]
  have hmon : ∀ m, (monUnit ε₂ ε₁ m : R) =
      monScale (fun s => (u : R) ^ (s + 1)) m * monUnit ε₁ ε₂ m := by
    intro m
    rw [coe_monUnit, coe_monUnit]
    unfold monScale Finsupp.prod
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    simp only [← mul_pow, hgen, Units.val_mul, Units.val_pow_eq_pow_val]
  -- the identity of polynomials in `l`
  let A : R := monScale (fun s => (u : R) ^ (s + 1)) m₃
  let B : R := monScale (fun s => (u : R) ^ (s + 1)) m₁ * monScale (fun s => (u : R) ^ (s + 1)) m₂
  let P := wInfStructConst n m₁ m₂ m₃
  let F : Polynomial R :=
    eval2Param (Polynomial.C (alphaOf ε₁ ε₂)) Polynomial.X P * Polynomial.C A -
      Polynomial.C B * eval2Param (Polynomial.C (alphaOf ε₂ ε₁)) Polynomial.X P
  have hFl : ∀ x, F.eval x = eval2Param (alphaOf ε₁ ε₂) x P * A -
      B * eval2Param (alphaOf ε₂ ε₁) x P := by
    intro x
    simp only [F, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, eval_eval2Param]
  have hF : F = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot F ?_
    refine Set.Infinite.mono (s := Set.range fun k : ℕ => ((k + prodWeight n m₁ m₂ : ℕ) : R)) ?_
      (Set.infinite_range_of_injective fun a b h => by
        have := Nat.cast_injective (R := R) h; omega)
    rintro _ ⟨k, rfl⟩
    rw [Set.mem_ofPred_eq, Polynomial.IsRoot, hFl, sub_eq_zero]
    exact structConst_scale hα hκ n m₁ m₂ m₃ (by omega)
  have key : eval2Param (alphaOf ε₁ ε₂) l P * A = B * eval2Param (alphaOf ε₂ ε₁) l P := by
    have := hFl l
    rw [hF, Polynomial.eval_zero] at this
    exact (sub_eq_zero.mp this.symm)
  -- cancel the units
  have e1 := normConst_mul ε₁ ε₂ l n m₁ m₂ m₃
  have e2 := normConst_mul ε₂ ε₁ l n m₁ m₂ m₃
  rw [hmon, hmon, hmon] at e2
  have hA : A ≠ 0 := by
    have h1 : A * monUnit ε₁ ε₂ m₃ ≠ 0 := by
      rw [← hmon]; exact (monUnit ε₂ ε₁ m₃).ne_zero
    exact left_ne_zero_of_mul h1
  have h3 : (A * monUnit ε₁ ε₂ m₃) * normConst ε₁ ε₂ l n m₁ m₂ m₃ =
      (A * monUnit ε₁ ε₂ m₃) * normConst ε₂ ε₁ l n m₁ m₂ m₃ := by
    linear_combination A * e1 - e2 + (monUnit ε₁ ε₂ m₁ * monUnit ε₁ ε₂ m₂ : R) * key
  exact mul_left_cancel₀ (mul_ne_zero hA (monUnit ε₁ ε₂ m₃).ne_zero) h3

end Symmetry

/-! ### Denominators -/

section Denominators

variable {R : Type*} [CommRing R] [Algebra ℚ R] (A : Subalgebra ℚ R) {a b : Rˣ} {ψ : R}

/-- Clearing the denominators of a polynomial in `α = -1 - b/a` and `λ = -abψ`. -/
theorem exists_pow_mul_eval_mem (ha : (a : R) ∈ A) (hb : (b : R) ∈ A) (hψ : ψ ∈ A)
    (P : MvPolynomial (Fin 2) ℚ) :
    ∃ M : ℕ, (a : R) ^ M * eval2Param (alphaOf a b) (lamOf (a : R) b ψ) P ∈ A := by
  have hinv : (a : R) * ((a⁻¹ : Rˣ) : R) = 1 := Units.mul_inv _
  induction P using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0, ?_⟩
    rw [pow_zero, one_mul, eval2Param, MvPolynomial.aeval_C]
    exact A.algebraMap_mem c
  | add p q hp hq =>
    obtain ⟨M, hM⟩ := hp
    obtain ⟨M', hM'⟩ := hq
    refine ⟨M + M', ?_⟩
    have e : (a : R) ^ (M + M') * eval2Param (alphaOf a b) (lamOf (a : R) b ψ) (p + q) =
        (a : R) ^ M' * ((a : R) ^ M * eval2Param (alphaOf a b) (lamOf (a : R) b ψ) p) +
        (a : R) ^ M * ((a : R) ^ M' * eval2Param (alphaOf a b) (lamOf (a : R) b ψ) q) := by
      rw [map_add]; ring
    rw [e]
    exact add_mem (mul_mem (pow_mem ha _) hM) (mul_mem (pow_mem ha _) hM')
  | mul_X p i hp =>
    obtain ⟨M, hM⟩ := hp
    fin_cases i
    · refine ⟨M + 1, ?_⟩
      have e : (a : R) ^ (M + 1) *
          eval2Param (alphaOf a b) (lamOf (a : R) b ψ) (p * MvPolynomial.X (0 : Fin 2)) =
          ((a : R) ^ M * eval2Param (alphaOf a b) (lamOf (a : R) b ψ) p) * (-(a : R) - b) := by
        rw [map_mul, eval2Param_X0]
        generalize eval2Param (alphaOf a b) (lamOf (a : R) b ψ) p = v
        unfold alphaOf
        linear_combination (-(a : R) ^ M * v * b) * hinv
      exact e ▸ mul_mem hM (sub_mem (neg_mem ha) hb)
    · refine ⟨M, ?_⟩
      have e : (a : R) ^ M *
          eval2Param (alphaOf a b) (lamOf (a : R) b ψ) (p * MvPolynomial.X (1 : Fin 2)) =
          ((a : R) ^ M * eval2Param (alphaOf a b) (lamOf (a : R) b ψ) p) * lamOf (a : R) b ψ := by
        rw [map_mul, eval2Param_X1]; ring
      exact e ▸ mul_mem hM (neg_mem (mul_mem (mul_mem ha hb) hψ))

/-- The number of generators in a monomial. -/
def genCount (m : WMonomial) : ℕ := m.sum fun _ k => k

/-- The total of `s` over the generators `u_{s+1}` in a monomial. -/
def lowSpin (m : WMonomial) : ℕ := m.sum fun p k => k * p.1

omit [Algebra ℚ R] in
theorem monUnit_eq (a b : Rˣ) (m : WMonomial) :
    monUnit a b m = a ^ lowSpin m * (b⁻¹) ^ genCount m := by
  unfold monUnit genUnit lowSpin genCount Finsupp.prod Finsupp.sum
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  change (a ^ p.1 * b⁻¹) ^ m p = a ^ (m p * p.1) * b⁻¹ ^ m p
  rw [mul_pow, ← pow_mul, mul_comm p.1]

theorem genCount_eq_zero {m : WMonomial} (h : genCount m = 0) : m = 0 := by
  ext p
  by_contra hp
  have hp' : p ∈ m.support := Finsupp.mem_support_iff.mpr hp
  have := Finset.single_le_sum (f := fun p => m p) (fun _ _ => Nat.zero_le _) hp'
  unfold genCount at h
  rw [Finsupp.sum] at h
  exact hp (by simpa using (by omega : m p = 0))

/-- For singular products of generators a power of `ε₁` clears the denominators. -/
theorem exists_pow_mul_normConst_mem (ha : (a : R) ∈ A) (hb : (b : R) ∈ A) (hψ : ψ ∈ A)
    {n : ℤ} (hn : 0 ≤ n) (s t : ℕ) (m : WMonomial) :
    ∃ M : ℕ, (a : R) ^ M * normConst a b (lamOf (a : R) b ψ) n (Finsupp.single (s, 0) 1)
      (Finsupp.single (t, 0) 1) m ∈ A := by
  have hainv : (a : R) * ((a⁻¹ : Rˣ) : R) = 1 := Units.mul_inv _
  have hbinv : (b : R) * ((b⁻¹ : Rˣ) : R) = 1 := Units.mul_inv _
  set l := lamOf (a : R) b ψ with hl
  set c := eval2Param (alphaOf a b) l
    (wInfStructConst n (Finsupp.single (s, 0) 1) (Finsupp.single (t, 0) 1) m) with hc
  -- multiply by `a ^ lowSpin m`
  have hN : (a : R) ^ lowSpin m * normConst a b l n (Finsupp.single (s, 0) 1)
      (Finsupp.single (t, 0) 1) m =
      (a : R) ^ (s + t) * ((b⁻¹ : Rˣ) : R) ^ 2 * (b : R) ^ genCount m * c := by
    unfold normConst
    rw [monUnit_single, monUnit_single, monUnit_eq a b m, mul_inv, inv_pow, inv_inv, ← inv_pow]
    unfold genUnit
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, ← hc]
    have h1 : (a : R) ^ lowSpin m * ((a⁻¹ : Rˣ) : R) ^ lowSpin m = 1 := by
      rw [← mul_pow, hainv, one_pow]
    linear_combination ((a : R) ^ s * ((b⁻¹ : Rˣ) : R) * ((a : R) ^ t * ((b⁻¹ : Rˣ) : R)) *
      (b : R) ^ genCount m * c) * h1
  -- it is enough to clear `b⁻¹ ^ 2 * b ^ genCount m * c`
  suffices h : ∃ M : ℕ, (a : R) ^ M * (((b⁻¹ : Rˣ) : R) ^ 2 * (b : R) ^ genCount m * c) ∈ A by
    obtain ⟨M, hM⟩ := h
    refine ⟨M + lowSpin m, ?_⟩
    have e : (a : R) ^ (M + lowSpin m) * normConst a b l n (Finsupp.single (s, 0) 1)
        (Finsupp.single (t, 0) 1) m =
        (a : R) ^ (s + t) * ((a : R) ^ M * (((b⁻¹ : Rˣ) : R) ^ 2 * (b : R) ^ genCount m * c)) := by
      rw [pow_add, mul_assoc, hN]; ring
    rw [e]
    exact mul_mem (pow_mem ha _) hM
  rcases Nat.lt_or_ge (genCount m) 2 with hq | hq
  · interval_cases hcount : genCount m
    · -- the vacuum coefficient
      have hm := genCount_eq_zero hcount
      subst hm
      have hne : (Finsupp.single (s, 0) 1 : WMonomial) ≠ 0 := by simp
      obtain ⟨Q, hQ⟩ := alpha_lam_dvd_structConst hn hne (Finsupp.single (t, 0) 1)
      obtain ⟨M, hM⟩ := exists_pow_mul_eval_mem A ha hb hψ Q
      refine ⟨M, ?_⟩
      have e : (a : R) ^ M * (((b⁻¹ : Rˣ) : R) ^ 2 * (b : R) ^ 0 * c) =
          ψ * ((a : R) ^ M * eval2Param (alphaOf a b) l Q) := by
        rw [hc, hQ, map_mul, map_mul, map_add, map_one, eval2Param_X0, eval2Param_X1]
        generalize eval2Param (alphaOf a b) l Q = v
        rw [hl]
        unfold alphaOf lamOf
        linear_combination ((a : R) ^ M * ψ * v) *
          ((b : R) ^ 2 * ((b⁻¹ : Rˣ) : R) ^ 2 * hainv + ((b : R) * ((b⁻¹ : Rˣ) : R) + 1) * hbinv)
      rw [e]
      exact mul_mem hψ hM
    · -- terms linear in the generators
      obtain ⟨Q, hQ⟩ := alpha_dvd_structConst hn (Finsupp.single (s, 0) 1)
        (Finsupp.single (t, 0) 1) m
      obtain ⟨M, hM⟩ := exists_pow_mul_eval_mem A ha hb hψ Q
      refine ⟨M + 1, ?_⟩
      have e : (a : R) ^ (M + 1) * (((b⁻¹ : Rˣ) : R) ^ 2 * (b : R) ^ 1 * c) =
          -((a : R) ^ M * eval2Param (alphaOf a b) l Q) := by
        rw [hc, hQ, map_mul, map_add, map_one, eval2Param_X0]
        generalize eval2Param (alphaOf a b) l Q = v
        unfold alphaOf
        linear_combination (-(a : R) ^ M * v) *
          ((b : R) ^ 2 * ((b⁻¹ : Rˣ) : R) ^ 2 * hainv + ((b : R) * ((b⁻¹ : Rˣ) : R) + 1) * hbinv)
      rw [e]
      exact neg_mem hM
  · -- terms with at least two generators
    obtain ⟨M, hM⟩ := exists_pow_mul_eval_mem A ha hb hψ
      (wInfStructConst n (Finsupp.single (s, 0) 1) (Finsupp.single (t, 0) 1) m)
    refine ⟨M, ?_⟩
    obtain ⟨q, hq'⟩ := Nat.exists_eq_add_of_le hq
    have e : (a : R) ^ M * (((b⁻¹ : Rˣ) : R) ^ 2 * (b : R) ^ genCount m * c) =
        (b : R) ^ q * ((a : R) ^ M * c) := by
      rw [hq', pow_add]
      linear_combination ((a : R) ^ M * (b : R) ^ q * c) *
        ((b : R) * ((b⁻¹ : Rˣ) : R) + 1) * hbinv
    rw [e]
    exact mul_mem (pow_mem hb _) hM

end Denominators

end W1Infinity
