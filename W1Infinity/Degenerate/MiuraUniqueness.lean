module

public import W1Infinity.Degenerate.MiuraInsertions

import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The Miura operator is the only normalized insertion with its data

Let `M` be any module of `W_{1+∞}`. The Miura operator of the direction `k` on `M` is a line that crosses the surface
(`isInsertion_miuraField`). This file proves the converse.

* `IsInsertion.eq_zero_of_leading`: let `O` be an insertion with the data of a Miura operator with the exponent
  `λ = -σ₃ψ/ε`, where `ψ` is the level. If its leading coefficient vanishes, then `O = 0`.
* `eq_miuraOp_iff`: **an operator `∑ₛ Oₛ(x) (-εₖ∂)^(λₖ-s)` with `O₀ = 1` on a module is an insertion if and only if it
  is the Miura operator** of the direction `k`, that is, `Oₛ(x)` is the field `t⁽ᵏ⁾ₛ(x)` for every `s`.

This is a local form of the theorem that the correlators of Miura operators are the only normalized operators that
commute with the Hamiltonian. No functional and no product of several operators is needed, and `M` is arbitrary.

*Proof.* Let `Oₛ = A(x)` be the first coefficient that is not zero, with `s ≥ 1`, and let `B(x)` be the next one. The
condition for `energyOp` at the order `s - 1` says `2 ∂A = 0`, so `A` is a constant operator. It commutes with the
modes `J_n`. At the order `s` the condition for `energyOp` says `2 ∂B = 2σ₃ε⁻¹ ∂J(x) A + [E, A]`, where only the
coefficient of `x⁰` contains `[E, A]`. So the coefficient of `x²` in `B` is `σ₃ε⁻¹ J₋₃ A`. The condition for `J₃` at
the order `s + 1` is `[J₃, B₂] = -3(λ - s) A`. Since `[J₃, J₋₃] = 3ψ`, this gives `3(σ₃ψ/ε + λ - s) A = 0`, that is
`-3s A = 0`. -/

@[expose] public section

noncomputable section

namespace W1Infinity.Degenerate

open Calogero
open W1Infinity.VOA W1Infinity.Fock VertexSuperAlgebra W1Inf Filter
open W1Infinity.Algebra hiding invFact
open Finset (range)

variable {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₂ ψ : R} {M N : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [VertexModule R (W1Inf R ε₁ ε₂ ψ) M] [VertexModule R (W1Inf R ε₁ ε₂ ψ) N]
  {P : Type*} [AddCommGroup P] [Module R P]

/-- The difference of two insertions with the same data is an insertion. -/
theorem IsInsertion.sub {d : LineData R P} {O O' : P →ₗ[R] M →ₗ[R] N} (h : IsInsertion ε₁ ε₂ ψ d O)
    (h' : IsInsertion ε₁ ε₂ ψ d O') : IsInsertion ε₁ ε₂ ψ d (O - O') where
  current n f v := by
    simp only [LinearMap.sub_apply, map_sub, h.current, h'.current]
    abel
  energy f v := by
    filter_upwards [h.energy f v, h'.energy f v] with k hk hk'
    simp only [LinearMap.sub_apply, map_sub, hk, hk', smul_sub, Finset.sum_sub_distrib]
    abel

section Conditions

variable {a ε' lam : R} {O : (ℤ × ℕ →₀ R) →ₗ[R] M →ₗ[R] N}

omit [Algebra ℚ R] in
/-- The integral against a multiple of a basis vector. -/
theorem apply_single {I : Type*} (O : (I →₀ R) →ₗ[R] M →ₗ[R] N) (x : I) (c : R) (v : M) :
    O (Finsupp.single x c) v = c • O (Finsupp.single x 1) v := by
  rw [← LinearMap.smul_apply, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- The coefficients of the left action. -/
theorem miuraLine_left (n i : ℤ) (s : ℕ) (v : M) : O ((miuraLine a ε' lam).left n (Finsupp.single (i, s) 1)) v =
    ε' • O (Finsupp.single (i - n, s) 1) v := by
  rw [miuraLine, LinearMap.smul_apply, map_smul, LinearMap.smul_apply, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single]

/-- The coefficients of the right action. -/
theorem miuraLine_right (n i : ℤ) (s : ℕ) (v : M) : O ((miuraLine a ε' lam).right n (Finsupp.single (i, s) 1)) v =
    ε' • ∑ k ∈ range (s + 1), (a ^ k * genChoose (lam - s + k) k * descPoch (n : R) k) •
      O (Finsupp.single (i - n + k, s - k) 1) v := by
  simp only [miuraLine, miuraRight, LinearMap.smul_apply, Finsupp.linearCombination_single, one_smul, map_smul, map_sum,
    LinearMap.sum_apply, apply_single O _ (_ * _)]

/-- The coefficients of the kinetic term. -/
theorem miuraLine_kinetic (i : ℤ) (s : ℕ) (v : M) : O ((miuraLine a ε' lam).kinetic (Finsupp.single (i, s) 1)) v =
    (a * (((i : R) + 1) * ((i : R) + 2))) • O (Finsupp.single (i + 2, s) 1) v +
      (2 * ((i : R) + 1)) • O (Finsupp.single (i + 1, s + 1) 1) v := by
  simp only [miuraLine, miuraKinetic, Finsupp.linearCombination_single, one_smul, map_add, LinearMap.add_apply,
    apply_single O _ (_ * _)]

end Conditions

/-- **An insertion with the data of a Miura operator is determined by its leading coefficient.** The exponent `λ` is the
one that belongs to the level: `λ = -σ₃ψ/ε`. -/
theorem IsInsertion.eq_zero_of_leading {a ε' lam : R} (ha : ε' * a = -1) (hl : lam = -(sigma₃ ε₁ ε₂ * ψ * ε'))
    {O : (ℤ × ℕ →₀ R) →ₗ[R] M →ₗ[R] N} (h : IsInsertion ε₁ ε₂ ψ (miuraLine a ε' lam) O)
    (h0 : ∀ i, O (Finsupp.single (i, 0) 1) = 0) : O = 0 := by
  let c : ℤ → ℕ → M →ₗ[R] N := fun i s => O (Finsupp.single (i, s) 1)
  have cancel : ∀ {n : ℤ} {x : N}, n ≠ 0 → (n : R) • x = 0 → x = 0 := fun {n x} hn hx => by
    have h1 : ((n.natAbs : ℕ) : R) • x = 0 := by
      rcases Int.natAbs_eq n with e | e
      · rw [e, Int.cast_natCast] at hx; exact hx
      · rw [e, Int.cast_neg, Int.cast_natCast, neg_smul, neg_eq_zero] at hx; exact hx
    exact (isUnit_natCast_of_pos (R := R) (Int.natAbs_pos.mpr hn)).smul_eq_zero.mp h1
  suffices H : ∀ s i, c i s = 0 from Finsupp.lhom_ext' fun x => LinearMap.ext_ring (H x.2 x.1)
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  rcases s with _ | s
  · exact h0
  -- the coefficients of lower order vanish
  have low : ∀ i (r : ℕ), r < s + 1 → ∀ v, O (Finsupp.single (i, r) 1) v = 0 := fun i r hr v =>
    LinearMap.congr_fun (ih r hr i) v
  have right_low : ∀ (n i : ℤ) v, O ((miuraLine a ε' lam).right n (Finsupp.single (i, s) 1)) v = 0 := fun n i v => by
    rw [miuraLine_right, Finset.sum_eq_zero fun k _ => ?_, smul_zero]
    rw [low _ _ (by omega), smul_zero]
  have right_eq : ∀ (n i : ℤ) v, O ((miuraLine a ε' lam).right n (Finsupp.single (i, s + 1) 1)) v =
      ε' • O (Finsupp.single (i - n, s + 1) 1) v := fun n i v => by
    rw [miuraLine_right, Finset.sum_range_succ', Finset.sum_eq_zero fun k _ => ?_, zero_add]
    · simp [genChoose_zero_right]
    · rw [low _ _ (by omega), smul_zero]
  -- `∂A = 0`
  have const : ∀ i : ℤ, i ≠ 0 → c i (s + 1) = 0 := fun i hi => LinearMap.ext fun v => by
    obtain ⟨k, hk⟩ := (h.energy (Finsupp.single (i - 1, s) 1) v).exists
    simp only [miuraLine_left, right_low, miuraLine_kinetic, low _ s (Nat.lt_succ_self s), map_zero, smul_zero,
      zero_add, sub_self, show (miuraLine a ε' lam).potential = 0 from rfl, Pi.zero_apply, LinearMap.zero_apply,
      Finset.sum_const_zero, add_zero, sub_add_cancel] at hk
    refine cancel (n := 2 * i) (by omega) ?_
    rw [show ((2 * i : ℤ) : R) = 2 * (((i - 1 : ℤ) : R) + 1) by push_cast; ring]
    exact hk.symm
  -- the coefficient of `x²` in the next field
  have next : ∀ v, O (Finsupp.single (2, s + 2) 1) v =
      (sigma₃ ε₁ ε₂ * ε') • modeJ ε₁ ε₂ ψ N (-3) (O (Finsupp.single (0, s + 1) 1) v) := fun v => by
    obtain ⟨k, hk, hk2⟩ := ((h.energy (Finsupp.single (1, s + 1) 1) v).and (eventually_ge_atTop 2)).exists
    have z : ∀ i : ℤ, i ≠ 0 → ∀ v, O (Finsupp.single (i, s + 1) 1) v = 0 := fun i hi v =>
      LinearMap.congr_fun (const i hi) v
    have e : ∀ m ∈ range k, m ≠ 1 → ((m : R) + 1) •
        (O ((miuraLine a ε' lam).potential m (Finsupp.single (1, s + 1) 1)) v - (2 * sigma₃ ε₁ ε₂) •
          (modeJ ε₁ ε₂ ψ N (-(m : ℤ) - 2) (O ((miuraLine a ε' lam).left m (Finsupp.single (1, s + 1) 1)) v) -
            O ((miuraLine a ε' lam).right (-(m : ℤ) - 2) (Finsupp.single (1, s + 1) 1))
              (modeJ ε₁ ε₂ ψ M m v))) = 0 := by
      intro m _ hm
      rw [miuraLine_left, right_eq, z _ (by omega), z _ (by omega), show (miuraLine a ε' lam).potential = 0 from rfl]
      simp
    rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr hk2) e, miuraLine_left, right_eq, miuraLine_kinetic,
      show (miuraLine a ε' lam).potential = 0 from rfl] at hk
    simp only [Nat.cast_one, Int.cast_one, sub_self, show (-1 : ℤ) - 2 = -3 by norm_num,
      show (1 : ℤ) - -3 = 4 by norm_num, show (1 : ℤ) + 2 = 3 by norm_num, show (1 : ℤ) + 1 = 2 by norm_num,
      z 1 (by norm_num), z 3 (by norm_num), z 4 (by norm_num), map_zero, map_smul, smul_zero, sub_zero, zero_add,
      Pi.zero_apply, LinearMap.zero_apply, zero_sub] at hk
    refine sub_eq_zero.mp (cancel (n := 4) (by norm_num) ?_)
    push_cast
    linear_combination (norm := module) -hk
  -- the condition for `J₃`
  have hA : c 0 (s + 1) = 0 := LinearMap.ext fun v => by
    have h1 := h.current 3 (Finsupp.single (2, s + 2) 1) v
    have h2 := h.current 3 (Finsupp.single (0, s + 1) 1) v
    rw [miuraLine_left, right_eq, sub_self, sub_zero] at h2
    have r : O ((miuraLine a ε' lam).right 3 (Finsupp.single (2, s + 2) 1)) v = ε' • ((3 * a * (lam - (s + 1))) •
        O (Finsupp.single (0, s + 1) 1) v + O (Finsupp.single (-1, s + 2) 1) v) := by
      rw [miuraLine_right, Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_eq_zero fun k _ => ?_, zero_add]
      · have e1 : (2 : ℤ) - 3 + ((0 + 1 : ℕ) : ℤ) = 0 := by norm_num
        have e2 : (2 : ℤ) - 3 + ((0 : ℕ) : ℤ) = -1 := by norm_num
        have e3 : s + 2 - (0 + 1) = s + 1 := by omega
        rw [e1, e2, e3, Nat.sub_zero, genChoose_zero_right, zero_add, genChoose_one_right]
        simp only [pow_one, pow_zero, Nat.cast_one, descPoch_one, descPoch_zero, mul_one, one_smul]
        push_cast
        module
      · rw [low _ _ (by omega), smul_zero]
    rw [miuraLine_left, r, show (2 : ℤ) - 3 = -1 by norm_num, next, next, map_smul, modeJ_comm, h2,
      ite_eq_left (by norm_num)] at h1
    refine cancel (n := 3 * (s + 1)) (by omega) ?_
    push_cast at h1 ⊢
    have h3 : (sigma₃ ε₁ ε₂ * ε' * ψ + (lam - (s + 1))) = -((s : R) + 1) := by rw [hl]; ring
    linear_combination (norm := module) (-1 : R) • h1 - (3 * (lam - (s + 1)) * ha) • O (Finsupp.single (0, s + 1) 1) v +
      (3 * h3) • O (Finsupp.single (0, s + 1) 1) v
  intro i
  by_cases hi : i = 0
  · rw [hi]; exact hA
  · exact const i hi

/-- **The Miura operator is the only normalized insertion with its data**, on every module of `W_{1+∞}`. If the
leading coefficient of `O = ∑ₛ Oₛ(x) (-εₖ∂)^(λₖ-s)` is the identity, then `O` is an insertion if and only if `Oₛ(x)`
is the field `t⁽ᵏ⁾ₛ(x)` for every `s`. -/
theorem eq_miuraOp_iff (ε : Fin 3 → R) (hε : ∑ i, ε i = 0) (ψ : R) (k : Fin 3) {ε' : R} (h : ε' * ε k = 1)
    {M : Type*} [AddCommGroup M] [Module R M] [VertexModule R (W1Inf R (ε 0) (ε 1) ψ) M]
    {O : (ℤ × ℕ →₀ R) →ₗ[R] M →ₗ[R] M}
    (h0 : ∀ i, O (Finsupp.single (i, 0) 1) = if i = 0 then LinearMap.id else 0) :
    IsInsertion (ε 0) (ε 1) ψ (miuraLine (-ε k) ε' (exponent ε ψ k)) O ↔ O = miuraOp M (miuraField ε hε ψ k) := by
  refine ⟨fun hO => ?_, fun hO => hO ▸ isInsertion_miuraField ε hε ψ k h M⟩
  have e : sigma₃ (ε 0) (ε 1) = ∏ i, ε i := by
    rw [Fin.sum_univ_three] at hε
    rw [Fin.prod_univ_three, sigma₃, eps₃]
    linear_combination (-(ε 0 * ε 1)) * hε
  refine sub_eq_zero.mp ((hO.sub (isInsertion_miuraField ε hε ψ k h M)).eq_zero_of_leading
    (by linear_combination -h) ?_ fun i => ?_)
  · rw [e]
    linear_combination ε' * mul_exponent ε ψ k - exponent ε ψ k * h
  · rw [LinearMap.sub_apply, h0, miuraOp, fieldOp_single, one_smul, miuraField_zero, VertexModule.act_vac]
    split_ifs <;> first | omega | exact sub_self _

end W1Infinity.Degenerate
