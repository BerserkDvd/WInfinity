module

public import W1Infinity.Correlators.Correlator
public import W1Infinity.VertexAlgebra.Current

import Mathlib.Tactic.Ring

/-!
# Wick's theorem for one current

Let `a` be a current of level `κ`, and let `ε` be a functional that is `1` on the vacuum and vanishes on the image of
the creation modes of `a`. The correlator of `a(xᵢ)` for `i` in a set `S` of points is the hafnian of `κ/(xᵢ - xⱼ)²`
over `S`, the sum over all pairings of the points of `S` (`cor_current`).

The hafnian `haf c χ` over the points with `χ i = true` is defined here by expansion along the first point.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.VOA VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact
open Ser

/-! ### Hafnians -/

section Hafnian

variable {A : Type*} [CommRing A]

/-- The hafnian of `c` over the points with `χ i = true`: the sum over all pairings of these points of the
products of `c i j` over the pairs `i < j`. It is expanded along the first point. -/
def haf : ∀ {n : ℕ}, (Fin n → Fin n → A) → (Fin n → Bool) → A
  | 0, _, _ => 1
  | n + 1, c, χ =>
    if χ 0 then ∑ j : Fin n, if χ j.succ then
        c 0 j.succ * haf (fun i k => c i.succ k.succ) (Function.update (Fin.tail χ) j false) else 0
    else haf (fun i k => c i.succ k.succ) (Fin.tail χ)

theorem haf_succ_true {n : ℕ} (c : Fin (n + 1) → Fin (n + 1) → A) {χ : Fin (n + 1) → Bool}
    (h : χ 0 = true) : haf c χ = ∑ j : Fin n, if χ j.succ then
      c 0 j.succ * haf (fun i k => c i.succ k.succ) (Function.update (Fin.tail χ) j false) else 0 := by
  rw [haf, ite_eq_left h]

theorem haf_succ_false {n : ℕ} (c : Fin (n + 1) → Fin (n + 1) → A) {χ : Fin (n + 1) → Bool}
    (h : χ 0 = false) : haf c χ = haf (fun i k => c i.succ k.succ) (Fin.tail χ) := by
  rw [haf, ite_eq_right (by rw [h]; exact Bool.false_ne_true)]

/-- Hafnians are compatible with ring homomorphisms. -/
theorem map_haf {B : Type*} [CommRing B] (f : A →+* B) : ∀ {n : ℕ} (c : Fin n → Fin n → A)
    (χ : Fin n → Bool), f (haf c χ) = haf (fun i j => f (c i j)) χ
  | 0, _, _ => map_one f
  | n + 1, c, χ => by
    cases h : χ 0 with
    | true =>
      rw [haf_succ_true c h, haf_succ_true _ h, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split
      · rw [map_mul, map_haf f]
      · exact map_zero f
    | false => rw [haf_succ_false c h, haf_succ_false _ h, map_haf f]

end Hafnian

/-! ### Correlators of a current -/

section Current

universe u v

variable {R : Type u} [CommRing R] [Algebra ℚ R] {V : Type v} [AddCommGroup V] [Module R V]
  [VertexAlgebra R V]

variable (R) in
/-- The insertion of `a` at the points with `χ i = true`, and of the vacuum at the others. -/
def ins (a : V) {n : ℕ} (χ : Fin n → Bool) (i : Fin n) : V := if χ i then a else vac (𝕜 := R)

theorem tail_ins (a : V) {n : ℕ} (χ : Fin (n + 1) → Bool) :
    Fin.tail (ins R a χ) = ins R a (Fin.tail χ) := rfl

variable {a : V} {κ : R} (h : IsCurrent (R := R) a κ) {ε : V →ₗ[R] R}
  (hε : ∀ (r : ℕ) (v : V), ε (prod (𝕜 := R) (-1 - (r : ℤ)) a v) = 0)

omit [Algebra ℚ R] in
theorem head_xinv_pow_mul {n : ℕ} (k : ℕ) (g : Ser R n) (e : ℤ) :
    head (xinv 0 ^ k * lift n g : Ser R (n + 1)) e = if e = -(k : ℤ) then g else 0 := by
  unfold head
  have e1 : out n (xinv 0 ^ k : Ser R (n + 1)) = HahnSeries.single (-(k : ℤ)) 1 := by
    rw [map_pow]
    change (HahnSeries.single (-1 : ℤ) (1 : Ser R n)) ^ k = _
    rw [HahnSeries.single_pow, one_pow]
    congr 1
    simp
  rw [map_mul, e1, out_lift, HahnSeries.coeff_single_mul, one_mul, HahnSeries.C_apply]
  by_cases hk : e = -(k : ℤ)
  · rw [ite_eq_left hk, hk, sub_self, HahnSeries.coeff_single_same]
  · rw [ite_eq_right hk, HahnSeries.coeff_single_of_ne (by omega)]

include h hε in
/-- A creation mode of `a` on the right moves to the other points. -/
theorem cor_create : ∀ {n : ℕ} (χ : Fin n → Bool) (r : ℕ) (v : V),
    cor ε (ins R a χ) (prod (𝕜 := R) (-1 - (r : ℤ)) a v) =
      ∑ j : Fin n, if χ j then const R n (((r : R) + 1) * κ) * xinv j ^ (r + 2) *
        cor ε (ins R a (Function.update χ j false)) v else 0
  | 0, _, r, v => (hε r v).trans (Finset.sum_empty (ι := Fin 0)).symm
  | n + 1, χ, r, v => ext_head fun e => by
    -- move the creation mode past the first insertion
    have hcomm : prod (𝕜 := R) (-1 - e) (ins R a χ 0) (prod (𝕜 := R) (-1 - (r : ℤ)) a v) =
        prod (𝕜 := R) (-1 - (r : ℤ)) a (prod (𝕜 := R) (-1 - e) (ins R a χ 0) v) +
          if χ 0 = true ∧ e = -((r + 2 : ℕ) : ℤ) then (((r : R) + 1) * κ) • v else 0 := by
      unfold ins
      cases h0 : χ 0 with
      | true =>
        rw [ite_eq_left rfl, h.comm_int]
        congr 1
        by_cases he : e = -((r + 2 : ℕ) : ℤ)
        · have e1 : ((-1 - e : ℤ) : R) = (r : R) + 1 := by
            have : (-1 - e : ℤ) = r + 1 := by rw [he]; push_cast; ring
            rw [this]; push_cast; rfl
          rw [ite_eq_left (by push_cast at he; omega), ite_eq_left ⟨rfl, he⟩, e1]
        · rw [ite_eq_right (by push_cast at he; omega), ite_eq_right fun h' => he h'.2]
      | false =>
        rw [ite_eq_right Bool.false_ne_true, ite_eq_right fun h' => Bool.false_ne_true h'.1, add_zero]
        by_cases he : -1 - e = -1
        · rw [he, vac_neg_one, vac_neg_one]
        · rw [vac_prod_ne _ _ he, vac_prod_ne _ _ he, map_zero]
    rw [head_cor, hcomm, map_add, tail_ins, cor_create, head_sum, Fin.sum_univ_succ, add_comm]
    congr 1
    · -- the contraction with the first point
      cases h0 : χ 0 with
      | true =>
        have hv : ins R a (Function.update χ 0 false) 0 = vac (𝕜 := R) := by
          unfold ins; rw [Function.update_self, ite_eq_right Bool.false_ne_true]
        have ht : Fin.tail (Function.update χ 0 false) = Fin.tail χ := Fin.tail_update_zero _ _
        rw [ite_eq_left rfl, cor_vac_zero ε _ hv, tail_ins, ht, mul_assoc, const_succ, head_lift_mul,
          head_xinv_pow_mul]
        by_cases he : e = -((r + 2 : ℕ) : ℤ)
        · rw [ite_eq_left ⟨rfl, he⟩, ite_eq_left he, cor_smul]
        · rw [ite_eq_right fun h' => he h'.2, ite_eq_right he, map_zero, mul_zero]
      | false =>
        rw [ite_eq_right fun h' => Bool.false_ne_true h'.1, ite_eq_right Bool.false_ne_true, map_zero,
          head_zero]
    · refine Finset.sum_congr rfl fun j _ => ?_
      change (if χ j.succ = true then _ else _) = _
      split
      · have hx : (xinv j.succ : Ser R (n + 1)) = lift n (xinv j) := rfl
        have ht : Fin.tail (Function.update χ j.succ false) = Function.update (Fin.tail χ) j false :=
          Fin.tail_update_succ _ _ _
        have h0 : ins R a (Function.update χ j.succ false) 0 = ins R a χ 0 := by
          unfold ins; rw [Function.update_of_ne (Fin.succ_ne_zero j).symm]
        rw [hx, const_succ, ← map_pow, ← map_mul, head_lift_mul, head_cor, tail_ins, ht, h0]
      · rw [head_zero]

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
    cor ε (ins R a χ) (vac (𝕜 := R)) = haf (fun i j => const R n κ * invSq i j) χ
  | 0, _ => h1
  | n + 1, χ => by
    cases h0 : χ 0 with
    | false =>
      have hv : ins R a χ 0 = vac (𝕜 := R) := by
        unfold ins; rw [h0, ite_eq_right Bool.false_ne_true]
      rw [cor_vac_zero ε _ hv, tail_ins, cor_current h1, haf_succ_false _ h0, haf_lift]
    | true =>
      have ha : ins R a χ 0 = a := by unfold ins; rw [h0, ite_eq_left rfl]
      rw [haf_succ_true _ h0]
      refine ext_head fun e => ?_
      rw [head_cor, tail_ins, ha, head_sum]
      have hterm : ∀ j : Fin n, head (if χ j.succ = true then
          const R (n + 1) κ * invSq 0 j.succ * haf (fun i k => const R (n + 1) κ *
            (invSq i.succ k.succ : Ser R (n + 1))) (Function.update (Fin.tail χ) j false) else 0) e =
          if χ j.succ = true then (if 0 ≤ e then
            const R n κ * (((e + 1 : ℤ) : Ser R n) * xinv j ^ (e.toNat + 2)) *
              cor ε (ins R a (Function.update (Fin.tail χ) j false)) (vac (𝕜 := R)) else 0) else 0 := by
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

end W1Infinity
