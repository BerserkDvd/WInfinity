module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import W1Infinity.Yangian.MiuraLax

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Removal of the factor `ε₁ε₂`

The Lax equation is written for the Miura fields `t₀ = 1`, `t_{s+1} = b u_{s+1}`, `b = ε₁ε₂`, and gives only
`b [t, ψ_n] = 0` (`MiuraModes.conserved`). The commutators of `t` and `J₁` with the modes `W s n = (u_{s+1})_n` of the
generators themselves contain more information if `b` is zero or a zero divisor. They are collected in `GeneratorModes`.
This file proves

**Theorem** (`GeneratorModes.conserved`). If `t`, `J`, `W` satisfy `GeneratorModes`, then `[t, ψ_n] = 0` for all `n`.

The proof has two steps.

1. Let `β` be a scalar with `β² = bβ`. The operators `t'₀ = 1` and `t'_{s+1} = β u_{s+1}` satisfy the relations of the
   Miura fields with `β` in place of `b` and `λ' = -βψ` in place of `λ = -bψ`, because `βt_s = βt'_s` and `βλ = βλ'`
   (`GeneratorModes.miuraModes`). So `β [t, ψ_n] = 0`. For `β = b` these are the relations of the Miura fields.
2. The relations `GeneratorModes` are preserved by an extension of the base ring (`GeneratorModes.baseChange`). In the
   ring `S = R[β]/(β² - bβ)` there is such a scalar `β`, and `1, β` is a basis of `S` over `R`. So `β [t, ψ_n] = 0` on
   `S ⊗ M` implies `[t, ψ_n] = 0` on `M`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian

open W1Infinity.VOA
open W1Infinity.Algebra hiding invFact
open Finset (range)
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### The commutators with the modes of the generators -/

section Generators

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The modes of the Miura fields `t₀ = 1`, `t_{s+1} = b u_{s+1}` in terms of the modes `W s n = (u_{s+1})_n`. -/
def miuraOf (b : R) (W : ℕ → ℤ → Module.End R M) : ℕ → ℤ → Module.End R M
  | 0, n => if n = 0 then 1 else 0
  | s + 1, n => b • W s n

/-- The commutators of `t` and `J₁` with the modes `W s n = (u_{s+1})_n` of the generators. -/
structure GeneratorModes [Algebra ℚ R] (a b ψ : R) (J : ℤ → Module.End R M) (t : Module.End R M)
    (W : ℕ → ℤ → Module.End R M) : Prop where
  smooth : Smooth J
  smooth_W : ∀ s, Smooth (W s)
  /-- `u₁ = J`. -/
  zero : ∀ n, W 0 n = J n
  /-- `[J₁, Jₙ] = ψ δ_{n+1,0}`. -/
  lie_J_zero : ∀ n : ℤ, ⁅J 1, W 0 n⁆ = if n + 1 = 0 then ψ • (1 : Module.End R M) else 0
  /-- `[J₁, (u_{s+2})ₙ] = -(λ-s-1) (u_{s+1})ₙ₊₁`, `λ = -bψ`. -/
  lie_J_succ : ∀ (s : ℕ) (n : ℤ), ⁅J 1, W (s + 1) n⁆ = (b * ψ + (s + 1)) • W s (n + 1)
  /-- `[t, (u_{s+1})ₙ] = -n (u_{s+2})ₙ + a n(s+1+(n-1)/2) (u_{s+1})ₙ
  - ∑_{m ≥ 1} m (J₋ₘ(t_{s+1})ₙ₊ₘ - ∑_{k=0}^{s+1} C(-m,k) aᵏ [λ-s-1+k]ₖ (t_{s+1-k})ₙ₋ₘ Jₘ)`: the terms with two operators
  contain the Miura fields, and no factor `b`. -/
  lie_t : ∀ (s : ℕ) (n : ℤ) (v : M), ⁅t, W s n⁆ v =
    (-(n : R)) • W (s + 1) n v + (a * (n * ((s : R) + 1 + half R * (n - 1)))) • W s n v -
      finiteSum fun m : ℕ => ((m : R) + 1) • (J (-((m : ℤ) + 1)) (miuraOf b W (s + 1) (n + (m + 1)) v) -
        ∑ k ∈ range (s + 2), (genChoose (-((m : R) + 1)) k * a ^ k * descPoch (-(b * ψ) - (s + 1) + k) k) •
          miuraOf b W (s + 1 - k) (n - (m + 1)) (J (m + 1) v))

/-- The modes of the Miura fields are smooth. -/
theorem smooth_miuraOf (b : R) {W : ℕ → ℤ → Module.End R M} (hW : ∀ s, Smooth (W s)) : ∀ s, Smooth (miuraOf b W s)
  | 0 => fun v => ⟨1, fun n hn => by rw [miuraOf, ite_eq_right (by omega), LinearMap.zero_apply]⟩
  | s + 1 => fun v => (hW s v).imp fun N hN n hn => by rw [miuraOf, LinearMap.smul_apply, hN n hn, smul_zero]

/-- For a given vector `v` only finitely many of the terms `c_m (A_m Uₙ₊ₘ₊₁ v - B_m Jₘ₊₁ v)` are nonzero. The sums with
two operators in the commutators with `t` have this form. -/
theorem exists_bound_terms {J U : ℤ → Module.End R M} (hJ : Smooth J) (hU : Smooth U) (A B : ℕ → Module.End R M)
    (c : ℕ → R) (n : ℤ) (v : M) :
    ∃ N, ∀ m, N ≤ m → c m • (A m (U (n + (m + 1)) v) - B m (J (m + 1) v)) = 0 := by
  obtain ⟨N₁, h₁⟩ := hJ v
  obtain ⟨N₂, h₂⟩ := hU v
  exact ⟨N₁ + N₂ + n.natAbs, fun m hm => by
    rw [h₁ _ (by omega), h₂ _ (by omega), map_zero, map_zero, sub_zero, smul_zero]⟩

end Generators

/-! ### From the generators to the Miura fields -/

section Miura

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {a b ψ β : R} {J : ℤ → Module.End R M}
  {t : Module.End R M} {W : ℕ → ℤ → Module.End R M}

/-- If `βx = βy`, then `β[x]ₖ = β[y]ₖ`. -/
theorem mul_descPoch_congr {x y : R} (h : β * x = β * y) (k : ℕ) : β * descPoch x k = β * descPoch y k := by
  induction k with
  | zero => rw [descPoch_zero, descPoch_zero]
  | succ k ih =>
    rw [descPoch_succ, descPoch_succ]
    linear_combination (x - k) * ih + descPoch y k * h

/-- `β t'ₛ = β tₛ` for the Miura fields with the factors `β` and `b`. -/
theorem smul_miuraOf (hβ : β * β = b * β) (s : ℕ) (n : ℤ) : β • miuraOf β W s n = β • miuraOf b W s n := by
  cases s with
  | zero => rfl
  | succ s => rw [miuraOf, miuraOf, smul_smul, smul_smul, hβ, mul_comm]

/-- The commutator of `t` with the constant field `t₀ = 1`: the terms with the current cancel. -/
theorem finiteSum_constant (J : ℤ → Module.End R M) (n : ℤ) (v : M) :
    (finiteSum fun m : ℕ => ((m : R) + 1) •
      (J (-((m : ℤ) + 1)) ((if n + (m + 1) = 0 then (1 : Module.End R M) else 0) v) -
        (if n - (m + 1) = 0 then (1 : Module.End R M) else 0) (J (m + 1) v))) = (-(n : R)) • J n v := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · obtain ⟨p, rfl⟩ : ∃ p : ℕ, n = -((p : ℤ) + 1) := ⟨(-n - 1).toNat, by omega⟩
    rw [finiteSum_eq_single p fun m hm => by
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]; simp]
    rw [ite_eq_left (by omega), ite_eq_right (by omega)]
    simp
  · rw [finiteSum_eq_zero fun m => by
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]; simp]
    simp
  · obtain ⟨p, rfl⟩ : ∃ p : ℕ, n = (p : ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
    rw [finiteSum_eq_single p fun m hm => by
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]; simp]
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    simp only [LinearMap.zero_apply, map_zero, one_apply_eq_self, zero_sub]
    push_cast
    module

/-- **From the generators to the Miura fields.** Let `β² = bβ`, for example `β = b`. The operators `t'₀ = 1` and
`t'_{s+1} = β u_{s+1}` satisfy the relations of the Miura fields with `β` in place of `b` and `λ' = -βψ` in place of
`λ = -bψ`, because `βt_s = βt'_s` and `βλ = βλ'`. -/
theorem GeneratorModes.miuraModes [Algebra ℚ R] (h : GeneratorModes a b ψ J t W) (hβ : β * β = b * β) :
    MiuraModes a β (-(β * ψ)) J t (miuraOf β W) where
  smooth := h.smooth
  smooth_U := smooth_miuraOf β h.smooth_W
  zero n := rfl
  lie_J_one s n := by
    cases s with
    | zero =>
      rw [miuraOf, miuraOf, lie_smul, h.lie_J_zero]
      split_ifs
      · rw [smul_smul]; congr 1; push_cast; ring
      · rw [smul_zero, smul_zero]
    | succ s =>
      rw [miuraOf, miuraOf, lie_smul, h.lie_J_succ, smul_smul, smul_smul]
      congr 1
      push_cast
      linear_combination (-ψ) * hβ
  lie_t s n v := by
    cases s with
    | zero =>
      have e0 : ⁅t, miuraOf β W 0 n⁆ = 0 := by
        rw [miuraOf]
        split
        · rw [Ring.lie_def, mul_one, one_mul, sub_self]
        · rw [lie_zero]
      have e1 : (n : R) • miuraOf β W 0 n v = 0 := by
        rw [miuraOf]
        split_ifs with hn
        · rw [hn, Int.cast_zero, zero_smul]
        · rw [LinearMap.zero_apply, smul_zero]
      simp only [zero_add, Finset.sum_range_one, genChoose_zero_right, pow_zero, descPoch_zero, one_mul, one_smul]
      rw [e0, LinearMap.zero_apply, mul_left_comm, mul_comm (n : R), mul_smul, e1, smul_zero, add_zero, miuraOf,
        LinearMap.smul_apply, h.zero, eq_comm, sub_eq_zero, smul_comm]
      exact congrArg (fun x : M => β • x) (finiteSum_constant J n v).symm
    | succ s =>
      have hs (c : R) := exists_bound_terms h.smooth (smooth_miuraOf c h.smooth_W (s + 1))
        (fun m : ℕ => J (-((m : ℤ) + 1))) (fun m => ∑ k ∈ range (s + 2),
          (genChoose (-((m : R) + 1)) k * a ^ k * descPoch (-(c * ψ) - (s + 1) + k) k) •
            miuraOf c W (s + 1 - k) (n - (m + 1))) (fun m => (m : R) + 1) n v
      simp only [LinearMap.sum_apply, LinearMap.smul_apply] at hs
      have e : ∀ k : ℕ, β * descPoch (-(b * ψ) - (s + 1) + k) k = β * descPoch (-(β * ψ) - (s + 1) + k) k :=
        fun k => mul_descPoch_congr (by linear_combination ψ * hβ) k
      have e' : ∀ (r : ℕ) (p : ℤ) (w : M), β • miuraOf b W r p w = β • miuraOf β W r p w := fun r p w =>
        (LinearMap.congr_fun (smul_miuraOf hβ r p) w).symm
      rw [miuraOf, lie_smul, LinearMap.smul_apply, h.lie_t, smul_sub, smul_add, ← finiteSum_smul β (hs b),
        finiteSum_congr (g := fun m : ℕ => β • ((m : R) + 1) • (J (-((m : ℤ) + 1)) (miuraOf β W (s + 1)
          (n + (m + 1)) v) - ∑ k ∈ range (s + 2),
            (genChoose (-((m : R) + 1)) k * a ^ k * descPoch (-(β * ψ) - (s + 1) + k) k) •
              miuraOf β W (s + 1 - k) (n - (m + 1)) (J (m + 1) v))) fun m => ?_, finiteSum_smul β (hs β)]
      · rw [miuraOf, LinearMap.smul_apply, LinearMap.smul_apply, smul_comm β, smul_comm β]
        push_cast
        rfl
      · refine (smul_comm _ _ _).trans ((congrArg (((m : R) + 1) • ·) ?_).trans (smul_comm _ _ _))
        rw [smul_sub, smul_sub, ← map_smul (J _), e', map_smul, Finset.smul_sum, Finset.smul_sum]
        refine congrArg (_ - ·) (Finset.sum_congr rfl fun k _ => ?_)
        have e'' : β * (genChoose (-((m : R) + 1)) k * a ^ k * descPoch (-(b * ψ) - (s + 1) + k) k) =
            genChoose (-((m : R) + 1)) k * a ^ k * descPoch (-(β * ψ) - (s + 1) + k) k * β := by
          linear_combination (genChoose (-((m : R) + 1)) k * a ^ k) * e k
        rw [smul_smul, e'', mul_smul, e', smul_comm]

end Miura

/-! ### Extension of the base ring -/

section BaseChange

variable {R M : Type*} (S : Type*) [CommRing R] [AddCommGroup M] [Module R M] [CommRing S] [Algebra R S]

/-- Smoothness is preserved by an extension of the base ring. -/
theorem Smooth.baseChange {X : ℤ → Module.End R M} (h : Smooth X) : Smooth fun n => (X n).baseChange S := fun x => by
  induction x using TensorProduct.inductionOn with
  | tmul c v => exact (h v).imp fun N hN n hn => by rw [LinearMap.baseChange_tmul, hN n hn, TensorProduct.tmul_zero]
  | add x y hx hy =>
    obtain ⟨N₁, h₁⟩ := hx
    obtain ⟨N₂, h₂⟩ := hy
    exact ⟨N₁ + N₂, fun n hn => by rw [map_add, h₁ n (by omega), h₂ n (by omega), add_zero]⟩

/-- Commutators are preserved by an extension of the base ring. -/
theorem lie_baseChange (X Y : Module.End R M) :
    ⁅(X.baseChange S : Module.End S (S ⊗[R] M)), (Y.baseChange S : Module.End S (S ⊗[R] M))⁆ =
      LinearMap.baseChange S ⁅X, Y⁆ := by
  rw [Ring.lie_def X, LinearMap.baseChange_sub, LinearMap.baseChange_mul, LinearMap.baseChange_mul]
  rfl

/-- The modes of the Miura fields after an extension of the base ring. -/
theorem miuraOf_baseChange (b : R) (W : ℕ → ℤ → Module.End R M) (s : ℕ) (n : ℤ) :
    miuraOf (algebraMap R S b) (fun s n => (W s n).baseChange S) s n = (miuraOf b W s n).baseChange S := by
  cases s with
  | zero => rw [miuraOf, miuraOf]; split_ifs <;> simp
  | succ s => rw [miuraOf, miuraOf, LinearMap.baseChange_smul, algebraMap_smul]

variable [Algebra ℚ R] [Algebra ℚ S] {a b ψ : R} {J : ℤ → Module.End R M} {t : Module.End R M}
  {W : ℕ → ℤ → Module.End R M}

/-- **Extension of the base ring**: the relations hold for the operators on `S ⊗ M`. -/
theorem GeneratorModes.baseChange (h : GeneratorModes a b ψ J t W) :
    GeneratorModes (algebraMap R S a) (algebraMap R S b) (algebraMap R S ψ) (fun n => (J n).baseChange S)
      (t.baseChange S) fun s n => (W s n).baseChange S where
  smooth := h.smooth.baseChange S
  smooth_W s := (h.smooth_W s).baseChange S
  zero n := by rw [h.zero]
  lie_J_zero n := by
    rw [lie_baseChange, h.lie_J_zero]
    split_ifs
    · rw [LinearMap.baseChange_smul, LinearMap.baseChange_one, algebraMap_smul]
    · exact LinearMap.baseChange_zero
  lie_J_succ s n := by
    rw [lie_baseChange, h.lie_J_succ, LinearMap.baseChange_smul, ← algebraMap_smul S]
    simp only [map_add, map_mul, map_one, map_natCast]
  lie_t s n x := by
    -- the terms with two operators
    let W' : ℕ → ℤ → Module.End S (S ⊗[R] M) := fun s n => (W s n).baseChange S
    let F : S ⊗[R] M → ℕ → S ⊗[R] M := fun x m => ((m : S) + 1) • ((J (-((m : ℤ) + 1))).baseChange S
      (miuraOf (algebraMap R S b) W' (s + 1) (n + (m + 1)) x) - ∑ k ∈ range (s + 2),
        (genChoose (-((m : S) + 1)) k * algebraMap R S a ^ k *
          descPoch (-(algebraMap R S b * algebraMap R S ψ) - (s + 1) + k) k) •
            miuraOf (algebraMap R S b) W' (s + 1 - k) (n - (m + 1)) ((J (m + 1)).baseChange S x))
    have hF (x) : ∃ N, ∀ m, N ≤ m → F x m = 0 := by
      simpa only [LinearMap.sum_apply, LinearMap.smul_apply] using exists_bound_terms (h.smooth.baseChange S)
        (smooth_miuraOf (algebraMap R S b) (fun s => (h.smooth_W s).baseChange S) (s + 1))
        (fun m : ℕ => (J (-((m : ℤ) + 1))).baseChange S) (fun m => ∑ k ∈ range (s + 2),
          (genChoose (-((m : S) + 1)) k * algebraMap R S a ^ k *
            descPoch (-(algebraMap R S b * algebraMap R S ψ) - (s + 1) + k) k) •
              miuraOf (algebraMap R S b) W' (s + 1 - k) (n - (m + 1))) (fun m => (m : S) + 1) n x
    change _ = _ - finiteSum (F x)
    induction x using TensorProduct.inductionOn with
    | tmul c v =>
      have hf := exists_bound_terms h.smooth (smooth_miuraOf b h.smooth_W (s + 1)) (fun m : ℕ => J (-((m : ℤ) + 1)))
        (fun m => ∑ k ∈ range (s + 2), (genChoose (-((m : R) + 1)) k * a ^ k * descPoch (-(b * ψ) - (s + 1) + k) k) •
          miuraOf b W (s + 1 - k) (n - (m + 1))) (fun m => (m : R) + 1) n v
      simp only [LinearMap.sum_apply, LinearMap.smul_apply] at hf
      have e := congrArg (TensorProduct.mk R S M c) (h.lie_t s n v)
      simp only [map_sub (TensorProduct.mk R S M c), map_add (TensorProduct.mk R S M c),
        map_smul (TensorProduct.mk R S M c), map_finiteSum _ hf, map_sum (TensorProduct.mk R S M c),
        ← algebraMap_smul (R := R) S] at e
      rw [lie_baseChange]
      refine e.trans ?_
      simp only [map_neg, map_mul, map_add, map_sub, map_one, map_natCast, map_intCast, map_half, map_pow,
        map_genChoose, map_descPoch, F, W', miuraOf_baseChange, LinearMap.baseChange_tmul, TensorProduct.mk_apply]
    | add x y hx hy =>
      have e : finiteSum (F (x + y)) = finiteSum (F x) + finiteSum (F y) := by
        rw [← finiteSum_add (hF x) (hF y)]
        refine finiteSum_congr fun m => ?_
        simp only [F, map_add, smul_add, Finset.sum_add_distrib]
        module
      rw [map_add, map_add, map_add, hx, hy, e]
      module

end BaseChange

/-! ### The conserved quantities -/

open QuadraticAlgebra in
/-- **The conserved quantities**: `t` commutes with all `ψ_n`. -/
theorem GeneratorModes.conserved {R M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M] {a b ψ : R}
    {J : ℤ → Module.End R M} {t : Module.End R M} {W : ℕ → ℤ → Module.End R M} (h : GeneratorModes a b ψ J t W)
    (n : ℕ) : ⁅t, psiMode t (J (-1)) (-J 1) n⁆ = 0 := by
  -- the ring `S = R[β]/(β² - bβ)`
  let S := QuadraticAlgebra R 0 b
  have hβ : (ω : S) * ω = algebraMap R S b * ω := by rw [omega_mul_omega_eq_algebraMap, map_zero, zero_add]
  have e := ((h.baseChange S).miuraModes hβ).conserved n
  have he : ∀ n, eMode (t.baseChange S) ((J (-1)).baseChange S) n = (eMode t (J (-1)) n).baseChange S := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [eMode, ih, lie_baseChange, eMode]
  rw [psiMode, he, ← LinearMap.baseChange_neg, lie_baseChange, lie_baseChange] at e
  refine LinearMap.ext fun v => ?_
  -- the linear map `S ⊗ M → M` with `β ⊗ v ↦ v`
  have e1 := congrArg (TensorProduct.lift ((LinearMap.lsmul R M).comp (imₗ 0 b))) (LinearMap.congr_fun e (1 ⊗ₜ v))
  simpa [psiMode, TensorProduct.smul_tmul'] using e1

end W1Infinity.Yangian
