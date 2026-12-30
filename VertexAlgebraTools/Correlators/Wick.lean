module

public import VertexAlgebraTools.Correlators.Definition
public import VertexAlgebraTools.Correlators.Hafnians
public import VertexAlgebraTools.FreeBosons.CurrentModes

import Mathlib.Tactic.Ring

/-!
# Wick's theorem for one current

Let `a` be a current of level `κ`, and let `ε` be a functional that is `1` on the vacuum and vanishes on the image of
the creation modes of `a`. The correlator of `a(xᵢ)` for `i` in a set `S` of points is the hafnian of `κ/(xᵢ - xⱼ)²`
over `S`, the sum over all pairings of the points of `S` (`cor_current`). Hafnians are defined in
`VertexAlgebraTools.Correlators.Hafnians`.

*Source.* This is a form of the theorem of G. C. Wick, Phys. Rev. 80 (1950) 268. For the Heisenberg vertex operator
algebra see G. Mason and M. P. Tuite, *Vertex operators and modular forms*, arXiv:0909.4460, Theorem 10.5.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra
open Ser

/-! ### Correlators of a current -/

section Current

universe u v

variable {R : Type u} [CommRing R] [Algebra ℚ R] {V : Type v} [AddCommGroup V] [Module R V]
  [VertexAlgebra R V]

variable (R) in
/-- The insertion of `a` at the points with `χ i = true`, and of the vacuum at the others. -/
def insertCurrent (a : V) {n : ℕ} (χ : Fin n → Bool) (i : Fin n) : V := if χ i then a else vac (𝕜 := R)

theorem tail_insertCurrent (a : V) {n : ℕ} (χ : Fin (n + 1) → Bool) :
    Fin.tail (insertCurrent R a χ) = insertCurrent R a (Fin.tail χ) := rfl

variable {a : V} {κ : R} (h : IsCurrent (R := R) a κ) {ε : V →ₗ[R] R}
  (hε : ∀ (r : ℕ) (v : V), ε (prod (𝕜 := R) (-1 - (r : ℤ)) a v) = 0)

omit [Algebra ℚ R] in
/-- The coefficients of `x₀^(-k) g`, where `g` does not depend on `x₀`. -/
theorem head_xinv_pow_mul {n : ℕ} (k : ℕ) (g : Ser R n) (e : ℤ) :
    head (xinv 0 ^ k * lift n g : Ser R (n + 1)) e = if e = -(k : ℤ) then g else 0 := by
  rw [head_xinv_zero_pow_mul, head_lift]
  exact if_congr ⟨fun h => by omega, fun h => by omega⟩ rfl rfl

include h hε in
/-- A creation mode of `a` on the right moves to the other points. -/
theorem cor_create {n : ℕ} (χ : Fin n → Bool) (r : ℕ) (v : V) :
    cor ε (insertCurrent R a χ) (prod (𝕜 := R) (-1 - (r : ℤ)) a v) =
      ∑ j : Fin n, if χ j then const R n (((r : R) + 1) * κ) * xinv j ^ (r + 2) *
        cor ε (insertCurrent R a (Function.update χ j false)) v else 0 := by
  -- only the double pole contributes
  have hins (j : Fin n) (q : ℕ) : prod (𝕜 := R) (q : ℤ) a (insertCurrent R a χ j) =
      if χ j = true ∧ q = 1 then κ • vac (𝕜 := R) else 0 := by
    unfold insertCurrent
    by_cases hj : χ j = true
    · rcases q with _ | _ | q
      · simpa [hj] using h.zero
      · simpa [hj] using h.one
      · simpa [hj] using h.ge_two (q + 1 + 1) (by omega)
    · simp [hj, prod_vac_nonneg (𝕜 := R) (q : ℤ) a (Int.natCast_nonneg q)]
  rw [cor_creation_mode hε (insertCurrent R a χ) (Q := 2) fun j q hq => by rw [hins, ite_eq_right (by omega)],
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_range_succ, Finset.sum_range_one, hins, hins, ite_eq_right (by simp),
    cor_eq_zero ε _ j (Function.update_self _ _ _), mul_zero, mul_zero, zero_add]
  by_cases hj : χ j = true
  · have hv : Function.update (insertCurrent R a χ) j (vac (𝕜 := R)) = insertCurrent R a (Function.update χ j false) :=
      funext fun i => by
      by_cases hi : i = j
      · subst hi; simp [insertCurrent]
      · simp [insertCurrent, hi]
    rw [ite_eq_left ⟨hj, rfl⟩, ite_eq_left hj, cor_update_smul, hv, Nat.choose_one_right]
    simp only [map_mul, map_add, map_natCast, map_one]
    push_cast
    ring
  · rw [ite_eq_right fun h' => hj h'.1, ite_eq_right hj, cor_eq_zero ε _ j (Function.update_self _ _ _), mul_zero,
      mul_zero, neg_zero]

omit [Algebra ℚ R] in
theorem haf_lift {n : ℕ} (κ : R) (χ : Fin n → Bool) :
    haf (fun i k => const R (n + 1) κ * (invSq i.succ k.succ : Ser R (n + 1))) χ =
      lift n (haf (fun i k => const R n κ * invSq i k) χ) := by
  rw [map_haf]
  congr 1
  funext i k
  rw [map_mul, const_succ, invSq_succ_succ]

include h hε in
/-- **Wick's theorem for one current.** Let `ε` vanish on the image of the creation modes of `a`, and let `ε(|0⟩) = 1`.
The correlator of `a(xᵢ)`, `i ∈ S`, is the sum over all pairings of `S` of the products of `κ/(xᵢ - xⱼ)²`. -/
theorem cor_current (h1 : ε (vac (𝕜 := R)) = 1) : ∀ {n : ℕ} (χ : Fin n → Bool),
    cor ε (insertCurrent R a χ) (vac (𝕜 := R)) = haf (fun i j => const R n κ * invSq i j) χ
  | 0, _ => h1
  | n + 1, χ => by
    cases h0 : χ 0 with
    | false =>
      have hv : insertCurrent R a χ 0 = vac (𝕜 := R) := by
        unfold insertCurrent; rw [h0, ite_eq_right Bool.false_ne_true]
      rw [cor_vac_zero ε _ hv, tail_insertCurrent, cor_current h1, haf_succ_false _ h0, haf_lift]
    | true =>
      have ha : insertCurrent R a χ 0 = a := by unfold insertCurrent; rw [h0, ite_eq_left rfl]
      rw [haf_succ_true _ h0]
      refine ext_head fun e => ?_
      rw [head_cor, tail_insertCurrent, ha, head_sum]
      have hterm : ∀ j : Fin n, head (if χ j.succ = true then
          const R (n + 1) κ * invSq 0 j.succ * haf (fun i k => const R (n + 1) κ *
            (invSq i.succ k.succ : Ser R (n + 1))) (Function.update (Fin.tail χ) j false) else 0) e =
          if χ j.succ = true then (if 0 ≤ e then
            const R n κ * (((e + 1 : ℤ) : Ser R n) * xinv j ^ (e.toNat + 2)) *
              cor ε (insertCurrent R a (Function.update (Fin.tail χ) j false)) (vac (𝕜 := R)) else 0) else 0 := by
        intro j
        split
        · rw [haf_lift, ← cor_current h1, mul_comm _ (lift n _), const_succ, ← mul_assoc, ← map_mul,
            head_lift_mul, head_invSq]
          split
          · ring
          · rw [mul_zero]
        · exact head_zero e
      rw [Finset.sum_congr rfl fun j _ => hterm j]
      by_cases he : 0 ≤ e
      · obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le he
        rw [cor_create h hε]
        refine Finset.sum_congr rfl fun j _ => ?_
        change (if χ j.succ = true then _ else _) = _
        split
        · rw [Int.toNat_natCast, map_mul, map_add, map_natCast, map_one]
          push_cast
          ring
        · rfl
      · rw [prod_vac_nonneg _ _ (by omega), map_zero]
        refine (Finset.sum_eq_zero fun j _ => ?_).symm
        rw [ite_eq_right he, ite_self]

end Current

end VertexAlgebraTools
