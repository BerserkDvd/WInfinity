module

public import W1Infinity.Yangian.Commutator
public import W1Infinity.Yangian.Shifted.Presentation

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Actions of the algebra of M2 branes from finitely many relations

An action of the algebra of M2 branes is determined by the images `E` of `t₂,₀` and `v_n` of `t₀,ₙ`. All other
generators are iterated commutators `u_{n,m} = raise R E v n m`. The structure `IsM2Action σ₂ σ₃ E v` says that the
`E` and `v_n` satisfy the relations. It is the same as a homomorphism from the algebra (`IsM2Action.hom`,
`IsM2Action.of_hom`).

**Theorem** (`IsM2Action.of_low`). Let `E` and `v₀, v₁, …` satisfy the relations of the seed (`M2Seed`), except for
`[E, u_{d,0}] = 0`, which is known for `d ≤ 3` only. If the cubic relations hold, then `[E, u_{d,0}] = 0` for all `d`,
and the algebra acts. So for a new action one has to check finitely many commutators with `E`, and the cubic
relations.

*Proof.* The operators `ad E` and `ad v₂` generate `𝔰𝔩₂`, and `v_d` is a lowest weight vector of weight `-d`. If
`(ad E)^K v_d = 0` for some `K`, then `(ad E)^{d+1} v_d = 0` (`adIter_eq_zero_of_adIter`). The elements that are
annihilated by a power of `ad E` form a subalgebra. By the cubic relation it contains `u_{2,d-2}` if it contains
`v₀, …, v_{d-1}`, and then it contains `v_d`, which is a multiple of `(ad v₂)² u_{2,d-2}`.

`M2.generator_induction` is the induction on the generators `t₂,₀` and `t₀,ₙ`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.Shifted

open Finset (range)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type*} [CommRing R] [Algebra ℚ R] {B : Type*} [Ring B] [Algebra R B] {E : B} {v : ℕ → B}

/-- An element is `E`-nilpotent if a power of `ad E` annihilates it. -/
def IsAdNilpotent (E x : B) : Prop := ∃ k : ℕ, adIter E k x = 0

namespace IsAdNilpotent

/-- All higher powers of `ad E` annihilate the element as well. -/
theorem of_le {x : B} {k l : ℕ} (h : adIter E k x = 0) (hkl : k ≤ l) : adIter E l x = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hkl
  rw [← adIter_adIter, h, adIter_zero_right]

/-- Sums of `E`-nilpotent elements are `E`-nilpotent. -/
theorem add {x y : B} : IsAdNilpotent E x → IsAdNilpotent E y → IsAdNilpotent E (x + y) := by
  rintro ⟨k, hk⟩ ⟨l, hl⟩
  exact ⟨max k l, by rw [adIter_add, of_le hk (le_max_left _ _), of_le hl (le_max_right _ _), add_zero]⟩

omit [Algebra ℚ R] in
/-- Multiples of `E`-nilpotent elements are `E`-nilpotent. -/
theorem smul {x : B} (c : R) : IsAdNilpotent E x → IsAdNilpotent E (c • x) := by
  rintro ⟨k, hk⟩
  exact ⟨k, by rw [adIter_smul, hk, smul_zero]⟩

/-- Products of `E`-nilpotent elements are `E`-nilpotent. -/
theorem mul {x y : B} : IsAdNilpotent E x → IsAdNilpotent E y → IsAdNilpotent E (x * y) := by
  rintro ⟨k, hk⟩ ⟨l, hl⟩
  refine ⟨k + l, ?_⟩
  rw [adIter_mul]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases h : k ≤ i
  · rw [of_le hk h, zero_mul, smul_zero]
  · rw [of_le hl (l := k + l - i) (by omega), mul_zero, smul_zero]

/-- Finite sums of `E`-nilpotent elements are `E`-nilpotent. -/
theorem sum {ι : Type*} (s : Finset ι) {f : ι → B} (h : ∀ i ∈ s, IsAdNilpotent E (f i)) :
    IsAdNilpotent E (∑ i ∈ s, f i) :=
  Finset.sum_induction f _ (fun _ _ => add) ⟨0, rfl⟩ h

/-- Commutators of `E`-nilpotent elements are `E`-nilpotent. -/
theorem lie {x y : B} (hx : IsAdNilpotent E x) (hy : IsAdNilpotent E y) : IsAdNilpotent E ⁅x, y⁆ := by
  obtain ⟨k, hk⟩ := hx.mul hy
  obtain ⟨l, hl⟩ := hy.mul hx
  exact ⟨max k l, by rw [Ring.lie_def, adIter_sub, of_le hk (le_max_left _ _), of_le hl (le_max_right _ _), sub_zero]⟩

end IsAdNilpotent

/-- Up to a nonzero natural number, `u_{n,m}` is `(ad E)ⁿ v_{m+n}`. -/
theorem exists_smul_raise (E : B) (v : ℕ → B) (n m : ℕ) :
    ∃ c : ℕ, c ≠ 0 ∧ (c : R) • raise R E v n m = adIter E n (v (m + n)) := by
  induction n generalizing m with
  | zero => exact ⟨1, one_ne_zero, by rw [Nat.cast_one, one_smul]; rfl⟩
  | succ n ih =>
    obtain ⟨c, hc, h⟩ := ih (m + 1)
    refine ⟨2 * (m + 1) * c, by positivity, ?_⟩
    rw [Nat.cast_mul, mul_comm, mul_smul, nat_smul_raise, ← lie_smul, h, show m + 1 + n = m + (n + 1) by ring]
    rfl

section Lowest

variable (comm : ∀ n, ⁅v 2, v n⁆ = 0) (weight_E : ⁅⁅E, v 2⁆, E⁆ = -((8 : R) • E))
  (weight : ∀ d, ⁅⁅E, v 2⁆, v d⁆ = (4 * (d : R)) • v d)
include weight_E weight

omit [Algebra ℚ R] in
/-- The weights: `[[E, v₂], (ad E)ᵏ v_d] = (4d - 8k) (ad E)ᵏ v_d`. -/
theorem lie_adIter_weight (d k : ℕ) :
    ⁅⁅E, v 2⁆, adIter E k (v d)⁆ = (4 * (d : R) - 8 * k) • adIter E k (v d) := by
  induction k with
  | zero => rw [Nat.cast_zero, mul_zero, sub_zero]; exact weight d
  | succ k ih =>
    rw [adIter, leibniz_lie, weight_E, ih, neg_lie, smul_lie, lie_smul]
    push_cast
    module

include comm

omit [Algebra ℚ R] in
/-- The lowering operator: `[v₂, (ad E)ᵏ v_d] = 4k(k-1-d) (ad E)ᵏ⁻¹ v_d`. -/
theorem lie_adIter_lower (d k : ℕ) : ⁅v 2, adIter E k (v d)⁆ =
    (4 * (k : R) * (k - 1 - d)) • adIter E (k - 1) (v d) := by
  induction k with
  | zero => rw [Nat.cast_zero, mul_zero, zero_mul, zero_smul]; exact comm d
  | succ k ih =>
    rw [adIter, leibniz_lie, ← lie_skew (v 2) E, neg_lie, lie_adIter_weight weight_E weight, ih, lie_smul,
      Nat.add_sub_cancel]
    rcases k with _ | k
    · push_cast
      module
    · rw [Nat.add_sub_cancel, show ⁅E, adIter E k (v d)⁆ = adIter E (k + 1) (v d) from rfl]
      push_cast
      module

/-- **Lowest weight vectors of `𝔰𝔩₂`**: if some power of `ad E` annihilates `v_d`, then the power `d + 1` does. -/
theorem adIter_eq_zero_of_adIter {d : ℕ} (h : IsAdNilpotent E (v d)) : adIter E (d + 1) (v d) = 0 := by
  obtain ⟨K, hK⟩ := h
  induction K with
  | zero => exact IsAdNilpotent.of_le hK (Nat.zero_le _)
  | succ K ih =>
    by_cases hd : K + 1 ≤ d + 1
    · exact IsAdNilpotent.of_le hK hd
    · refine ih ?_
      have h1 := lie_adIter_lower comm weight_E weight d (K + 1)
      rw [hK, lie_zero, Nat.add_sub_cancel] at h1
      refine eq_zero_of_natCast_smul (R := R) (n := 4 * (K + 1) * (K - d)) (by
        have : 0 < K - d := by omega
        positivity) ?_
      rw [h1]
      congr 1
      push_cast [show d ≤ K by omega]
      ring

end Lowest

/-- A homomorphism of algebras maps the family `raise R E v` to the family of the images. -/
theorem map_raise {A : Type*} [Ring A] [Algebra R A] (φ : B →ₐ[R] A) (E : B) (v : ℕ → B) (n m : ℕ) :
    φ (raise R E v n m) = raise R (φ E) (fun k => φ (v k)) n m := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih => rw [raise, raise, ← ih, map_smul, Ring.lie_def, Ring.lie_def, map_sub, map_mul, map_mul]

/-- **An action of the algebra of M2 branes**, given by the images `E` of `t₂,₀` and `v_n` of `t₀,ₙ`: the relations of
the seed and the cubic relations. All other generators act by the family `raise R E v`. -/
structure IsM2Action (σ₂ σ₃ : R) (E : B) (v : ℕ → B) : Prop where
  /-- The relations between `E` and the `v_n`. -/
  seed : M2Seed R E v
  /-- The cubic relations. -/
  cubic : ∀ d : ℕ, ⁅raise R E v 3 0, v (d + 3)⁆ = (3 * ((d : R) + 3)) • raise R E v 2 (d + 2) +
    (-(((d : R) + 3) * (d + 2) * (d + 1) * algebraMap ℚ R (1 / 4) * σ₂) • v d +
      (algebraMap ℚ R (3 / 2) * σ₃) • ∑ m ∈ range (d + 1),
        (((m : R) + 1) * ((d : R) + 1 - m)) • (v m * v (d - m)))

/-- **The reduction to finitely many commutators.** Let `E` and the `v_n` satisfy the relations of `M2Seed`, except that
`[E, u_{d,0}] = 0` is known for `d ≤ 3` only, and let the cubic relations hold. Then `[E, u_{d,0}] = 0` for all `d`, so
the algebra of M2 branes acts. -/
theorem IsM2Action.of_low {σ₂ σ₃ : R} (comm : ∀ q, q ≤ 2 → ∀ n, ⁅v q, v n⁆ = 0)
    (top : ∀ d, d ≤ 3 → ⁅E, raise R E v d 0⁆ = 0) (weight_E : ⁅⁅E, v 2⁆, E⁆ = -((8 : R) • E))
    (shift : ∀ d, ⁅⁅E, v 1⁆, v (d + 1)⁆ = (2 * ((d : R) + 1)) • v d)
    (weight : ∀ d, ⁅⁅E, v 2⁆, v d⁆ = (4 * (d : R)) • v d)
    (cubic : ∀ d : ℕ, ⁅raise R E v 3 0, v (d + 3)⁆ = (3 * ((d : R) + 3)) • raise R E v 2 (d + 2) +
      (-(((d : R) + 3) * (d + 2) * (d + 1) * algebraMap ℚ R (1 / 4) * σ₂) • v d +
        (algebraMap ℚ R (3 / 2) * σ₃) • ∑ m ∈ range (d + 1),
          (((m : R) + 1) * ((d : R) + 1 - m)) • (v m * v (d - m)))) : IsM2Action σ₂ σ₃ E v := by
  have comm2 := comm 2 le_rfl
  -- `(ad E)³ v₂ = 0`
  have h2 : IsAdNilpotent E (v 2) := ⟨3, by
    have e : adIter E 2 (v 2) = (8 : R) • E := by
      rw [show adIter E 2 (v 2) = ⁅E, ⁅E, v 2⁆⁆ from rfl, ← lie_skew, weight_E, neg_neg]
    rw [show adIter E 3 (v 2) = ⁅E, adIter E 2 (v 2)⁆ from rfl, e, lie_smul, lie_self, smul_zero]⟩
  have nil : ∀ d, IsAdNilpotent E (v d) := fun d => by
    induction d using Nat.strong_induction_on with
    | _ d ih =>
    by_cases hd : d ≤ 3
    · obtain ⟨c, -, hc⟩ := exists_smul_raise (R := R) E v d 0
      refine ⟨d + 1, ?_⟩
      rw [zero_add] at hc
      rw [adIter, ← hc, lie_smul, top d hd, smul_zero]
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' (show 4 ≤ d by omega)
    -- `u_{2,e+2}` is `E`-nilpotent by the cubic relation
    have h3 : IsAdNilpotent E (raise R E v 3 0) := ⟨1, top 3 le_rfl⟩
    have h4 : IsAdNilpotent E (raise R E v 2 (e + 2)) := by
      have h5 := cubic e
      have h6 : IsAdNilpotent E ((3 * ((e : R) + 3)) • raise R E v 2 (e + 2)) := by
        have h7 : (3 * ((e : R) + 3)) • raise R E v 2 (e + 2) = ⁅raise R E v 3 0, v (e + 3)⁆ +
            ((((e : R) + 3) * (e + 2) * (e + 1) * algebraMap ℚ R (1 / 4) * σ₂) • v e +
              (-(algebraMap ℚ R (3 / 2) * σ₃)) • ∑ m ∈ range (e + 1),
                (((m : R) + 1) * ((e : R) + 1 - m)) • (v m * v (e - m))) := by
          rw [h5]
          module
        rw [h7]
        exact (h3.lie (ih _ (by omega))).add (((ih e (by omega)).smul _).add ((IsAdNilpotent.sum _ fun m hm =>
          ((ih m (by have := Finset.mem_range.mp hm; omega)).mul (ih (e - m) (by omega))).smul _).smul _))
      obtain ⟨k, hk⟩ := h6
      refine ⟨k, eq_zero_of_natCast_smul (R := R) (n := 3 * (e + 3)) (by positivity) ?_⟩
      rw [adIter_smul] at hk
      push_cast
      exact hk
    obtain ⟨c, hc0, hc⟩ := exists_smul_raise (R := R) E v 2 (e + 2)
    -- lower twice
    have h8 : IsAdNilpotent E (adIter E 2 (v (e + 4))) := by
      rw [show e + 4 = e + 2 + 2 by ring, ← hc]
      exact h4.smul _
    have h9 := h2.lie (h2.lie h8)
    rw [lie_adIter_lower comm2 weight_E weight, lie_smul, lie_adIter_lower comm2 weight_E weight, smul_smul] at h9
    obtain ⟨k, hk⟩ := h9
    refine ⟨k, eq_zero_of_natCast_smul (R := R) (n := 32 * (e + 3) * (e + 4)) (by positivity) ?_⟩
    rw [adIter_smul] at hk
    refine Eq.trans ?_ hk
    congr 1
    push_cast
    ring
  refine ⟨⟨comm, fun d => ?_, weight_E, shift, weight⟩, cubic⟩
  obtain ⟨c, hc0, hc⟩ := exists_smul_raise (R := R) E v d 0
  refine eq_zero_of_natCast_smul (R := R) hc0 ?_
  rw [← lie_smul, hc, zero_add]
  exact adIter_eq_zero_of_adIter comm2 weight_E weight (nil d)

/-- **Induction on the generators** `t₀,ₙ` and `t₂,₀` of the algebra of M2 branes. -/
theorem M2.generator_induction {σ₂ σ₃ : R} {p : M2 σ₂ σ₃ → Prop} (energy : p (M2.t σ₂ σ₃ 2 0))
    (vertical : ∀ n, p (M2.t σ₂ σ₃ 0 n)) (algebraMap : ∀ r : R, p (algebraMap R (M2 σ₂ σ₃) r))
    (add : ∀ x y, p x → p y → p (x + y)) (mul : ∀ x y, p x → p y → p (x * y)) (x : M2 σ₂ σ₃) : p x := by
  have hx : x ∈ Algebra.adjoin R (insert (M2.t σ₂ σ₃ 2 0) (Set.range (M2.t σ₂ σ₃ 0))) := by
    rw [M2.adjoin_eq_top]
    exact Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with rfl | ⟨n, rfl⟩
    · exact energy
    · exact vertical n
  | algebraMap r => exact algebraMap r
  | add y z _ _ hy hz => exact add y z hy hz
  | mul y z _ _ hy hz => exact mul y z hy hz

namespace IsM2Action

variable {σ₂ σ₃ : R} (h : IsM2Action σ₂ σ₃ E v)

include h in
/-- The family `raise R E v` satisfies all relations. -/
theorem relations : M2Relations σ₂ σ₃ (raise R E v) := h.seed.relations h.cubic

/-- The homomorphism from the algebra of M2 branes. -/
def hom : M2 σ₂ σ₃ →ₐ[R] B := M2.lift h.relations

/-- The value on the generator `t₀,ₙ`. -/
@[simp] theorem hom_vertical (n : ℕ) : h.hom (M2.t σ₂ σ₃ 0 n) = v n := M2.lift_t _ 0 n

/-- The value on the generator `t₂,₀`. -/
@[simp] theorem hom_energy : h.hom (M2.t σ₂ σ₃ 2 0) = E := (M2.lift_t _ 2 0).trans h.seed.raise_two_zero

/-- The value on the generator `t_{n,m}`. -/
theorem hom_t (n m : ℕ) : h.hom (M2.t σ₂ σ₃ n m) = raise R E v n m := M2.lift_t _ n m

omit h in
/-- The images of the generators under a homomorphism are obtained by raising. -/
theorem raise_hom (φ : M2 σ₂ σ₃ →ₐ[R] B) (n m : ℕ) :
    raise R (φ (M2.t σ₂ σ₃ 2 0)) (fun n => φ (M2.t σ₂ σ₃ 0 n)) n m = φ (M2.t σ₂ σ₃ n m) := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih => rw [raise, ih, M2.t_succ n m, map_smul, Ring.lie_def, Ring.lie_def, map_sub, map_mul, map_mul]

omit h in
/-- Every homomorphism from the algebra of M2 branes gives an action. -/
theorem of_hom (φ : M2 σ₂ σ₃ →ₐ[R] B) : IsM2Action σ₂ σ₃ (φ (M2.t σ₂ σ₃ 2 0)) fun n => φ (M2.t σ₂ σ₃ 0 n) := by
  have hr := raise_hom φ
  have low : ∀ p q, p + q ≤ 2 → ∀ n m, ⁅φ (M2.t σ₂ σ₃ p q), φ (M2.t σ₂ σ₃ n m)⁆ =
      ((m : R) * p - (n : R) * q) • φ (M2.t σ₂ σ₃ (p + n - 1) (q + m - 1)) := fun p q hpq n m => by
    rw [← map_smul, ← (M2.relations σ₂ σ₃).low p q hpq n m, Ring.lie_def, Ring.lie_def, map_sub, map_mul, map_mul]
  have h2 : ⁅φ (M2.t σ₂ σ₃ 2 0), φ (M2.t σ₂ σ₃ 0 2)⁆ = (4 : R) • φ (M2.t σ₂ σ₃ 1 1) := by
    rw [low 2 0 le_rfl 0 2]
    norm_num
  have h1 : ⁅φ (M2.t σ₂ σ₃ 2 0), φ (M2.t σ₂ σ₃ 0 1)⁆ = (2 : R) • φ (M2.t σ₂ σ₃ 1 0) := by
    rw [low 2 0 le_rfl 0 1]
    norm_num
  refine ⟨⟨fun q hq n => ?_, fun d => ?_, ?_, fun d => ?_, fun d => ?_⟩, fun d => ?_⟩
  · rw [low 0 q (by omega) 0 n]
    simp
  · rw [hr, low 2 0 le_rfl d 0]
    simp
  · rw [h2, smul_lie, low 1 1 le_rfl 2 0]
    norm_num
    module
  · rw [h1, smul_lie, low 1 0 (by norm_num) 0 (d + 1), smul_smul, show 1 + 0 - 1 = 0 from rfl,
      show 0 + (d + 1) - 1 = d by omega]
    push_cast
    ring_nf
  · rw [h2, smul_lie, low 1 1 le_rfl 0 d, smul_smul, show 1 + 0 - 1 = 0 from rfl, show 1 + d - 1 = d by omega]
    push_cast
    ring_nf
  · have e := congrArg φ ((M2.relations σ₂ σ₃).cubic d)
    rw [hr, hr]
    simpa only [Ring.lie_def, map_sub, map_mul, map_add, map_smul, map_sum] using e

/-- An element that commutes with `E` and all `v_n` commutes with the whole algebra. -/
theorem commute_hom {a : B} (hE : Commute a E) (hv : ∀ n, Commute a (v n)) (x : M2 σ₂ σ₃) : Commute a (h.hom x) := by
  induction x using M2.generator_induction with
  | energy => rwa [hom_energy]
  | vertical n => rw [hom_vertical]; exact hv n
  | algebraMap r => rw [AlgHom.commutes]; exact Algebra.commutes' r a |>.symm
  | add x y hx hy => rw [map_add]; exact hx.add_right hy
  | mul x y hx hy => rw [map_mul]; exact hx.mul_right hy

include h in
/-- The composition of an action with a homomorphism of algebras. -/
theorem map {A : Type*} [Ring A] [Algebra R A] (φ : B →ₐ[R] A) : IsM2Action σ₂ σ₃ (φ E) fun n => φ (v n) := by
  have e := of_hom (φ.comp h.hom)
  simpa only [AlgHom.comp_apply, hom_energy, hom_vertical] using e

end IsM2Action

end W1Infinity.Yangian.Shifted
