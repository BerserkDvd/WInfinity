module

public import W1Infinity.BRST.Lines

import VertexAlgebraTools.LeadingTerms.CreationOperators
import W1Infinity.BRST.LineSystems
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.Ring

/-!
# From the derivatives `∂^k c_k` to currents

Let `y_a`, `x_a` be free pairs. The limits of the generators of `W_{1+∞}` for large level contain the fields `∂^k c_k`,
`0 ≤ k < n`, where `c_0, …, c_{n-1}` are commuting currents of the level zero. The invariants that have to be counted
(`heisPairInv κ p n`) contain currents `c_j`, `j ∈ J`, of levels `κ_j` instead. This file compares the two situations.
Let `e` be a bijection from `J` to `{0, …, n-1}`. There is a linear map `S` between the two algebras with `S|0⟩ = |0⟩`
and, for all `m < 0`,

    `S (∂^k c_k)₍ₘ₎ = c_j₍ₘ₎ S`  for `k = e(j)`,   `S y_a₍ₘ₎ = y_a₍ₘ₎ S`,   `S x_a₍ₘ₎ = x_a₍ₘ₎ S`

(`exists_unshift`). It preserves the conformal weights if the currents `c_k` in the domain have the weight one and the
`c_j` have the weight `e(j) + 1`.

*Proof.* The vectors in the first algebra are polynomials in the creation operators, because the operator products are
multiples of the vacuum. So a linear map with prescribed values on the creation operators exists if these values
supercommute (`exists_creationLift`). The modes of `∂^k c_k` are the operators
`(-1)^k k! C(m,k) c_k₍ₘ₋ₖ₎`, and for `m < 0` the binomial coefficient is not zero. Hence one prescribes that `c_k₍ₘ₎`,
`k = e(j)`, corresponds to a multiple of `c_j₍ₘ₊ₖ₎` if `m + k < 0`, and to zero if `m + k ≥ 0`. The multiples are chosen
such that `(∂^k c_k)₍ₘ₎` corresponds to `c_j₍ₘ₎`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open VertexAlgebraTools VertexSuperAlgebra LinearOPE

variable {K : Type*} [Field K] [Algebra ℚ K] {J I : Type*} [DecidableEq J] [DecidableEq I] {κ : J → K}
  {p : I → Parity} {n : ℕ}

/-- **From `∂^k c_k` to currents.** Let `e` be a bijection from `J` to `{0, …, n-1}`. There is a linear map `S` from the
algebra of `n` currents `c_k` of the level zero and the pairs to the algebra of the currents `c_j`, `j ∈ J`, of the
levels `κ_j` and the pairs that preserves the vacuum, replaces the creation operators of the fields `∂^k c_k` by those
of the currents `c_j` with `e(j) = k`, and commutes with the creation operators of the pairs. It preserves the conformal
weights if the currents in the domain have the weight one and `c_j` has the weight `e(j) + 1`. The weights of the pairs
are the same in both algebras. -/
theorem exists_unshift (e : J ≃ Fin n) {w₁ : Weight (heisOPE κ)} {w₂ : Weight (pairOPE K p)} (h₁ : w₁.scale = 2)
    (h₂ : w₂.scale = 2) (hw : ∀ j, w₁.wt j = 2 * (e j + 1)) :
    ∃ S : (heisPairOPE (fun _ : Fin n => (0 : K)) p).Voa →ₗ[K] (heisPairOPE κ p).Voa,
      S (vac (𝕜 := K)) = vac (𝕜 := K) ∧
      (∀ j (m : ℤ), m < 0 → ∀ v, S (prod (𝕜 := K) m
        ((T (𝕜 := K))^[(e j : ℕ)] (Voa.gen (heisPairOPE (fun _ => 0) p) (.inl (e j)))) v) = Voa.op _ (.inl j) m (S v)) ∧
      (∀ a (m : ℤ), m < 0 → ∀ v, S (Voa.op _ (.inr a) m v) = Voa.op _ (.inr a) m (S v)) ∧
      ∀ v, (w₁.sum w₂ (h₁.trans h₂.symm)).energy (S v) = S (((heisWeight fun _ => 0).sum w₂ h₂.symm).energy v) := by
  have _ : CharZero K := algebraRat.charZero K
  let D := heisPairOPE (fun _ : Fin n => (0 : K)) p
  -- the modes of `∂^k c_k` are `c m k` times the modes of `c_k`, and `b m k` is the inverse
  let c : ℤ → ℕ → K := fun m k => (-1 : K) ^ k * (k.factorial : K) * genChoose (m : K) k
  let b : ℤ → ℕ → K := fun m k => if m < 0 then (c m k)⁻¹ else 0
  have hc : ∀ {m : ℤ} (k : ℕ), m < 0 → c m k ≠ 0 := fun {m} k hm => by
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, m = -1 - j := ⟨(-1 - m).toNat, by omega⟩
    have h1 := genChoose_neg ((-1 - j : ℤ) : K) k
    rw [show (k : K) - ((-1 - j : ℤ) : K) - 1 = ((k + j : ℕ) : K) by push_cast; ring, genChoose_natCast] at h1
    change (-1 : K) ^ k * (k.factorial : K) * genChoose ((-1 - j : ℤ) : K) k ≠ 0
    rw [mul_right_comm, h1]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right k j)).ne')
      (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
  -- the operators in the second algebra that correspond to the creation operators in the first one
  let A : Fin n ⊕ (I ⊕ I) → ℤ → Module.End K (heisPairOPE κ p).Voa
    | .inl k, m => b (m + k) k • Voa.op (heisPairOPE κ p) (.inl (e.symm k)) (m + k)
    | .inr a, m => Voa.op (heisPairOPE κ p) (.inr a) m
  have hb : ∀ {m : ℤ} (k : ℕ), ¬m < 0 → b m k = 0 := fun _ hm => ite_eq_right hm
  obtain ⟨S, h0, hS⟩ := exists_creationLift (heisPairOPE_isLie (fun _ => 0) p) (heisPairOPE_lin _ p) A
    (fun x y m l hm hl v => by
      rcases x with x | x <;> rcases y with y | y <;> simp only [A, LinearMap.smul_apply, map_smul]
      · by_cases h1 : m + (x : ℕ) < 0
        · by_cases h2 : l + (y : ℕ) < 0
          · rw [heisPairOPE_op_op _ _ _ _ h1 h2, smul_comm (b _ y), smul_comm (b _ y)]
            exact smul_comm _ _ _
          · simp only [hb y h2, zero_smul, smul_zero]
        · simp only [hb x h1, zero_smul, smul_zero]
      · by_cases h1 : m + (x : ℕ) < 0
        · rw [heisPairOPE_op_op _ _ _ _ h1 hl]
          exact smul_comm _ _ _
        · simp only [hb x h1, zero_smul, smul_zero]
      · by_cases h2 : l + (y : ℕ) < 0
        · rw [heisPairOPE_op_op _ _ _ _ hm h2]
          exact smul_comm _ _ _
        · simp only [hb y h2, zero_smul, smul_zero]
      · exact heisPairOPE_op_op _ _ _ _ hm hl v) (vac (𝕜 := K))
  refine ⟨S, h0, fun j m hm v => ?_, fun a m hm v => hS (.inr a) m v hm, fun v => ?_⟩
  · rw [prod_iter_T_left, map_smul, Voa.prod_gen, hS _ _ _ (by omega)]
    change c m (e j) • b (m - (e j : ℕ) + (e j : ℕ)) (e j) •
      Voa.op _ (.inl (e.symm (e j))) (m - (e j : ℕ) + (e j : ℕ)) (S v) = _
    rw [sub_add_cancel, e.symm_apply_apply, smul_smul, show b m (e j) = (c m (e j))⁻¹ from ite_eq_left hm,
      mul_inv_cancel₀ (hc _ hm), one_smul]
  · -- both sides satisfy the same recursion for the creation operators
    set w := w₁.sum w₂ (h₁.trans h₂.symm)
    set w' := (heisWeight fun _ : Fin n => (0 : K)).sum w₂ h₂.symm
    refine Voa.linearMap_ext (f := w.energy ∘ₗ S) (g := S ∘ₗ w'.energy) ?_ (fun a m u hm hu => ?_) v
    · change w.energy (S (Voa.vac _)) = S (w'.energy (Voa.vac _))
      rw [Weight.energy_vac, map_zero]
      exact (congrArg _ h0).trans (Weight.energy_vac _)
    · change w.energy (S u) = S (w'.energy u) at hu
      change w.energy (S (Voa.op _ a m u)) = S (w'.energy (Voa.op _ a m u))
      rw [Weight.energy_op, map_add, map_smul, hS _ _ _ hm, hS _ _ _ hm, ← hu]
      rcases a with k | a
      · have h3 : w.deg (.inl (e.symm k)) (m + (k : ℕ)) = w'.deg (.inl k) m := by
          simp only [Weight.deg, w, w', Weight.sum, Sum.elim_inl, hw, e.apply_symm_apply, h₁, heisWeight]
          push_cast
          ring
        simp only [A, LinearMap.smul_apply, map_smul, Weight.energy_op]
        rw [h3, smul_add, smul_comm (b _ _)]
      · have h3 : w.deg (.inr a) m = w'.deg (.inr a) m := by
          simp only [Weight.deg, w, w', Weight.sum, Sum.elim_inr, h₁, heisWeight]
        rw [← h3]
        exact Weight.energy_op _ _ _ _

end W1Infinity.BRST
