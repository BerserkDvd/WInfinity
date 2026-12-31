module

public import W1Infinity.Correlators.Family

import Mathlib.Algebra.Module.Rat
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# The top part of the powers of the Miura operator

The vacuum expectation value of `n` composite Miura fields is computed by the families of `Correlators/Family`:
`D^λ = ∑ₖ C(λ, k) (wickOp - 1)^k`, and `nilPow k` is the family of `(wickOp - 1)^k` applied to the unit. There the
derivations `∂ᵢ`, the pair functions `c i j` (which stand for `1/(xᵢ - xⱼ)²`) and the constants `p`, `q` are
abstract. This file computes the part of `nilPow k s` with the largest possible `k`, under `WickAxioms`: the Leibniz
rule, commuting derivations, `∂ᵢ c j k = 0` for `i ∉ {j, k}`, and `∂ᵢ p = ∂ᵢ q = 0`.

Let `μ(s) = ∑_{sᵢ ≠ 0} (2sᵢ - 1)` (`topWeight`).

* `nilPow_topBelow`, `nilPow_eq_zero_of_lt`: **the degree bound.** `nilPow k s = 0` if `μ(s) < 2k`, and
  `nilPow k s` does not depend on the points where `s` vanishes.
* `nilPow_succ_top`: **the top recursion.** If `μ(s) = 2k + 2`, only single pairs of points with index one and single
  derivatives at points with index at least two contribute to one step of `wickOp - 1`.
* `euler_topFam`: **the Euler identity.** If `c i j = c j i` and `μ(s) = 2k`, the right side of the top recursion,
  applied to `topFam`, is `k · topFam s`.
* `nilPow_eq_topFam`: **the closed form.** If `c i j = c j i` and `μ(s) = 2k`, then `nilPow k s = k! · topFam s`: the
  hafnian, over the points with `sᵢ ≠ 0`, of the pair functions
  `(-p)(-q)^{a+b-2}/((a-1)!(b-1)!(a+b-1)) · ∂ᵢ^{a-1}∂ⱼ^{b-1} c i j` with `a = sᵢ`, `b = sⱼ` (`topPair`).

*Proof.* A family `G` vanishes below `m` if `G s = 0` whenever `μ(s) < m` (`TopBelow`); call `m` a bound of
vanishing. Lowering an index `sᵢ ≥ 1` by one lowers `μ` by at least one, and by two if `sᵢ ≥ 2`. So the derivative
part of a step raises the bound of vanishing by two, by the independence at a point whose index drops to zero. The
steps raise the bound of vanishing by the number of paired points, and a hafnian over a single point vanishes: one
step of `wickOp - 1` raises the bound of vanishing by two. On the top weight `μ(s) = 2k` only pairs of points of index
one and single derivatives remain (`wickOp_sub_top`).

The closed form follows by induction on `k` from the Euler identity. For the Euler identity, `topFam s` is written as
the sum over the matchings `σ` of the points with `sᵢ ≠ 0` of the products of the pair functions (`haf_eq_sum`).
The pair term of two points `i < j` of index one is the sum over the matchings that pair `i` with `j`. The derivative
`∂ᵢ` at a point of index `a ≥ 2` acts only on the factor of a matching that contains `i`, and `-q ∂ᵢ` turns the pair
function of the indices `(a - 1, b)` into `(a - 1)(a + b - 1)/(a + b - 2)` times the pair function of `(a, b)`,
`b = s_{σ i}`. For a pair of indices `(a, b)` the contributions of its two points add up to `a + b - 1` (Pascal's
rule), and the numbers `a + b - 1` of the pairs of a matching add up to `μ(s)/2`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools

variable {A : Type*} [CommRing A] {n : ℕ}

/-! ### The degree bound -/

/-- The top weight `μ(s) = ∑_{sᵢ ≠ 0} (2sᵢ - 1)`. For the spins of the letters of two monomials `m`, `m'` it is
`δ_m + δ_{m'}`, twice the bound of the degree in `ψ` of their entry of the Gram matrix. -/
def topWeight (s : Fin n → ℕ) : ℕ := ∑ i, (2 * s i - min (s i) 1)

/-- The axioms used: Leibniz rule, commuting derivations, constants, and pair functions that do not depend on the
other points. -/
structure WickAxioms (der : Fin n → A →+ A) (c : Fin n → Fin n → A) (p q : A) : Prop where
  mul : ∀ i a b, der i (a * b) = der i a * b + a * der i b
  comm : ∀ i j a, der i (der j a) = der j (der i a)
  pair : ∀ i j k, i ≠ j → i ≠ k → der i (c j k) = 0
  const_p : ∀ i, der i p = 0
  const_q : ∀ i, der i q = 0

/-- A family whose value at `s` does not depend on the points where `s` vanishes. -/
def IndepFam (der : Fin n → A →+ A) (G : (Fin n → ℕ) → A) : Prop :=
  ∀ s i, s i = 0 → der i (G s) = 0

/-- A family that vanishes when `μ(s) < m`: `m` is a bound of vanishing. -/
def TopBelow (m : ℕ) (G : (Fin n → ℕ) → A) : Prop := ∀ s, topWeight s < m → G s = 0

variable {der : Fin n → A →+ A} {c : Fin n → Fin n → A} {p q : A}

/-- Lowering a nonzero index `sᵢ` by one lowers `μ(s)` by at least one. -/
theorem topWeight_update_lt (s : Fin n → ℕ) (i : Fin n) (h : s i ≠ 0) :
    topWeight (Function.update s i (s i - 1)) + 1 ≤ topWeight s := by
  unfold topWeight
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  rw [Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
  rw [Function.update_self]
  have : 2 * (s i - 1) - min (s i - 1) 1 + 1 ≤ 2 * s i - min (s i) 1 := by
    rcases Nat.lt_or_ge (s i) 2 with h2 | h2
    · have : s i = 1 := by omega
      simp [this]
    · have h3 : min (s i - 1) 1 = 1 := by omega
      have h4 : min (s i) 1 = 1 := by omega
      omega
  omega

/-- Lowering an index `sᵢ ≥ 2` by one lowers `μ(s)` by two. -/
theorem topWeight_update_two (s : Fin n → ℕ) (i : Fin n) (h : 2 ≤ s i) :
    topWeight (Function.update s i (s i - 1)) + 2 = topWeight s := by
  unfold topWeight
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  rw [Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
  rw [Function.update_self]
  have h3 : min (s i - 1) 1 = 1 := by omega
  have h4 : min (s i) 1 = 1 := by omega
  omega

/-- Setting an index one to zero lowers `μ(s)` by one. -/
theorem topWeight_update_one (s : Fin n → ℕ) (i : Fin n) (h : s i = 1) :
    topWeight (Function.update s i 0) + 1 = topWeight s := by
  unfold topWeight
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  rw [Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
  rw [Function.update_self, h]
  omega

/-- Lowering an index raises the bound of vanishing by one. -/
theorem TopBelow.lowerAt {m : ℕ} {G : (Fin n → ℕ) → A} (hG : TopBelow m G) (i : Fin n) :
    TopBelow (m + 1) (lowerAt i G) := by
  intro s hs
  rw [lowerAt_apply]
  split_ifs with h
  · rfl
  · exact hG _ (by have := topWeight_update_lt s i h; omega)

/-- Lowering an index keeps the independence of the points where `s` vanishes. -/
theorem IndepFam.lowerAt {G : (Fin n → ℕ) → A} (hG : IndepFam der G) (i : Fin n) :
    IndepFam der (lowerAt i G) := by
  intro s j hj
  rw [lowerAt_apply]
  split_ifs with h
  · exact map_zero _
  · refine hG _ j ?_
    by_cases hji : j = i
    · subst hji; exact absurd hj h
    · rw [Function.update_of_ne hji]; exact hj

/-- The derivative part of `derivAt` raises the bound of vanishing by two. -/
theorem TopBelow.derivAt_sub {m : ℕ} {G : (Fin n → ℕ) → A} (hG : TopBelow m G) (hI : IndepFam der G)
    (i : Fin n) : TopBelow (m + 2) (derivAt der q i G - G) := by
  intro s hs
  simp only [Pi.sub_apply, derivAt_apply, sub_sub_cancel_left, neg_eq_zero]
  rw [lowerAt_apply]
  split_ifs with h
  · rw [map_zero, mul_zero]
  · rcases Nat.lt_or_ge (s i) 2 with h2 | h2
    · rw [hI _ i (by rw [Function.update_self]; omega), mul_zero]
    · rw [hG _ (by have := topWeight_update_two s i h2; omega), map_zero, mul_zero]

/-- `derivAt` keeps the bound of vanishing. -/
theorem TopBelow.derivAt {m : ℕ} {G : (Fin n → ℕ) → A} (hG : TopBelow m G) (hI : IndepFam der G)
    (i : Fin n) : TopBelow m (derivAt der q i G) := by
  intro s hs
  have h1 := hG.derivAt_sub hI (q := q) i s (by omega)
  rw [Pi.sub_apply, hG s hs, sub_zero] at h1
  exact h1

/-- `derivAt` keeps the independence of the points where `s` vanishes. -/
theorem IndepFam.derivAt (h : WickAxioms der c p q) {G : (Fin n → ℕ) → A} (hG : IndepFam der G) (i : Fin n) :
    IndepFam der (VertexAlgebraTools.derivAt der q i G) := by
  intro s j hj
  rw [derivAt_apply, map_sub, h.mul, h.const_q, zero_mul, zero_add, h.comm, (hG.lowerAt i) s j hj, map_zero,
    mul_zero, sub_zero]
  exact hG s j hj

/-- Differences of independent families are independent. -/
theorem IndepFam.sub {G H : (Fin n → ℕ) → A} (hG : IndepFam der G) (hH : IndepFam der H) :
    IndepFam der (G - H) := fun s i hi => by rw [Pi.sub_apply, map_sub, hG s i hi, hH s i hi, sub_zero]

/-- Differences of families that vanish below `m` vanish below `m`. -/
theorem TopBelow.sub {m : ℕ} {G H : (Fin n → ℕ) → A} (hG : TopBelow m G) (hH : TopBelow m H) :
    TopBelow m (G - H) := fun s hs => by rw [Pi.sub_apply, hG s hs, hH s hs, sub_zero]

/-- A paired point with index zero kills the steps. -/
theorem steps_eq_zero_of_true {χ : Fin n → Bool} {i : Fin n} (hχ : χ i = true) (G : (Fin n → ℕ) → A) :
    ∀ (l : List (Fin n)), i ∈ l → ∀ s : Fin n → ℕ, s i = 0 → firstOrderSteps der q χ l G s = 0
  | [], hl, _, _ => absurd hl List.not_mem_nil
  | j :: l, hl, s, hs => by
    rw [firstOrderSteps_cons]
    unfold firstOrderStepAt
    by_cases hji : j = i
    · subst hji
      rw [ite_eq_left hχ, lowerAt_apply, ite_eq_left hs]
    · have hl' : i ∈ l := by
        rcases List.mem_cons.mp hl with h | h
        · exact absurd h.symm hji
        · exact h
      have key : ∀ t : Fin n → ℕ, t i = 0 → firstOrderSteps der q χ l G t = 0 := steps_eq_zero_of_true hχ G l hl'
      have hupd : (Function.update s j (s j - 1)) i = 0 := by
        rw [Function.update_of_ne (Ne.symm hji)]; exact hs
      split_ifs
      · rw [lowerAt_apply]; split_ifs
        · rfl
        · exact key _ hupd
      · rw [derivAt_apply, key s hs, lowerAt_apply]; split_ifs
        · rw [map_zero, mul_zero, sub_zero]
        · rw [key _ hupd, map_zero, mul_zero, sub_zero]

/-- The steps raise the bound of vanishing by the number of paired points and keep the independence. -/
theorem TopBelow.steps (h : WickAxioms der c p q) {m : ℕ} {G : (Fin n → ℕ) → A} (hG : TopBelow m G)
    (hI : IndepFam der G) (χ : Fin n → Bool) :
    ∀ l : List (Fin n), TopBelow (m + l.countP (fun i => χ i)) (VertexAlgebraTools.firstOrderSteps der q χ l G) ∧
      IndepFam der (VertexAlgebraTools.firstOrderSteps der q χ l G)
  | [] => by simpa [VertexAlgebraTools.firstOrderSteps] using ⟨hG, hI⟩
  | i :: l => by
    obtain ⟨h1, h2⟩ := TopBelow.steps h hG hI χ l
    have e : VertexAlgebraTools.firstOrderSteps der q χ (i :: l) G =
      firstOrderStepAt der q χ i (VertexAlgebraTools.firstOrderSteps der q χ l G) := rfl
    rw [e]
    unfold firstOrderStepAt
    by_cases hi : χ i = true
    · rw [ite_eq_left hi, List.countP_cons_of_pos (by simpa using hi)]
      exact ⟨by simpa [Nat.add_assoc] using h1.lowerAt i, h2.lowerAt i⟩
    · rw [ite_eq_right hi, List.countP_cons_of_neg (by simpa using hi)]
      exact ⟨h1.derivAt h2 i, h2.derivAt h i⟩

/-- Without paired points, the steps differ from the identity by a family that vanishes below `m + 2`. -/
theorem TopBelow.steps_false_sub (h : WickAxioms der c p q) {m : ℕ} {G : (Fin n → ℕ) → A} (hG : TopBelow m G)
    (hI : IndepFam der G) :
    ∀ l : List (Fin n), TopBelow (m + 2) (VertexAlgebraTools.firstOrderSteps der q (fun _ => false) l G - G)
  | [] => fun s _ => by simp [VertexAlgebraTools.firstOrderSteps]
  | i :: l => by
    have e : VertexAlgebraTools.firstOrderSteps der q (fun _ => false) (i :: l) G =
        VertexAlgebraTools.derivAt der q i (VertexAlgebraTools.firstOrderSteps der q (fun _ => false) l G) := rfl
    obtain ⟨h1, h2⟩ := TopBelow.steps h hG hI (fun _ => false) l
    rw [show l.countP (fun i => (fun _ => false : Fin n → Bool) i) = 0 from List.countP_eq_zero.mpr (by simp),
      add_zero] at h1
    have h3 := h1.derivAt_sub (q := q) h2 i
    have h4 := TopBelow.steps_false_sub h hG hI l
    rw [e, show VertexAlgebraTools.derivAt der q i (VertexAlgebraTools.firstOrderSteps der q (fun _ => false) l G) - G =
      (VertexAlgebraTools.derivAt der q i (VertexAlgebraTools.firstOrderSteps der q (fun _ => false) l G) -
        VertexAlgebraTools.firstOrderSteps der q (fun _ => false) l G) +
          (VertexAlgebraTools.firstOrderSteps der q (fun _ => false) l G - G) by abel]
    exact fun s hs => by rw [Pi.add_apply, h3 s hs, h4 s hs, add_zero]

/-- A hafnian over a single point vanishes. -/
theorem haf_eq_zero_of_single : ∀ {n : ℕ} (c : Fin n → Fin n → A) (χ : Fin n → Bool) (i : Fin n),
    χ i = true → (∀ j, χ j = true → j = i) → haf c χ = 0
  | 0, _, _, i, _, _ => i.elim0
  | n + 1, c, χ, i, hi, h => by
    by_cases h0 : χ 0 = true
    · rw [haf_succ_true c h0]
      refine Finset.sum_eq_zero fun j _ => ?_
      have : χ j.succ = false := by
        by_contra hj
        have h1 := h _ (by simpa using hj)
        have h2 := h 0 h0
        exact Fin.succ_ne_zero j (h1.trans h2.symm)
      rw [ite_eq_right (by simp [this])]
    · rw [haf_succ_false c (by simpa using h0)]
      have hi0 : i ≠ 0 := fun h' => h0 (h' ▸ hi)
      obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.mpr hi0
      exact haf_eq_zero_of_single _ (Fin.tail χ) i' hi fun j hj => Fin.succ_injective _ (h _ hj)

/-- A derivation that kills the pair functions of the occupied points kills the hafnian. -/
theorem der_haf_eq_zero (δ : A →+ A) (hδ : ∀ a b, δ (a * b) = δ a * b + a * δ b) :
    ∀ {n : ℕ} (c : Fin n → Fin n → A) (χ : Fin n → Bool),
      (∀ j k, χ j = true → χ k = true → δ (c j k) = 0) → δ (haf c χ) = 0
  | 0, _, _, _ => by
    change δ 1 = 0
    have h1 := hδ 1 1
    rw [mul_one, mul_one, one_mul] at h1
    linear_combination -h1
  | n + 1, c, χ, hc => by
    by_cases h0 : χ 0 = true
    · rw [haf_succ_true c h0, map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs with hj
      · rw [hδ, hc _ _ h0 hj, zero_mul, zero_add, der_haf_eq_zero δ hδ _ _ fun a b ha hb => ?_, mul_zero]
        refine hc _ _ ?_ ?_
        · by_cases haj : a = j
          · subst haj; simp at ha
          · rw [Function.update_of_ne haj] at ha; exact ha
        · by_cases hbj : b = j
          · subst hbj; simp at hb
          · rw [Function.update_of_ne hbj] at hb; exact hb
      · exact map_zero _
    · rw [haf_succ_false c (by simpa using h0)]
      exact der_haf_eq_zero δ hδ _ _ fun a b ha hb => hc _ _ ha hb

/-- A list that contains two distinct points of `χ` counts at least two points of `χ`. -/
private theorem two_le_countP {l : List (Fin n)} {χ : Fin n → Bool} {i j : Fin n} (hij : i ≠ j)
    (hi : i ∈ l) (hj : j ∈ l) (hχi : χ i = true) (hχj : χ j = true) : 2 ≤ l.countP (fun k => χ k) := by
  classical
  rw [List.countP_eq_length_filter]
  have h1 : ({i, j} : Finset (Fin n)) ⊆ (l.filter (fun k => χ k)).toFinset := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · simp [hi, hχi]
    · rw [Finset.mem_singleton] at hx; subst hx; simp [hj, hχj]
  have h2 := Finset.card_le_card h1
  rw [Finset.card_pair hij] at h2
  exact h2.trans (List.toFinset_card_le _)

/-- One step of `wickOp - 1` raises the bound of vanishing by two. -/
theorem TopBelow.wickOp_sub (h : WickAxioms der c p q) {m : ℕ} {G : (Fin n → ℕ) → A} (hG : TopBelow m G)
    (hI : IndepFam der G) : TopBelow (m + 2) (wickOp der c p q G - G) := by
  intro s hs
  rw [Pi.sub_apply, wickOp_apply, ← Finset.sum_erase_add _ _ (Finset.mem_univ (fun _ => false)), haf_false,
    one_mul]
  have h0 := TopBelow.steps_false_sub h hG hI (List.finRange n) s hs
  rw [Pi.sub_apply] at h0
  rw [Finset.sum_eq_zero, zero_add, h0]
  intro χ hχ
  have hχ' : χ ≠ fun _ => false := Finset.ne_of_mem_erase hχ
  obtain ⟨i, hi⟩ : ∃ i, χ i = true := by
    by_contra hne
    push Not at hne
    exact hχ' (funext fun k => by simpa using hne k)
  by_cases hone : ∀ j, χ j = true → j = i
  · rw [haf_eq_zero_of_single _ χ i hi hone, zero_mul]
  · push Not at hone
    obtain ⟨j, hj, hji⟩ := hone
    have h2 := two_le_countP (Ne.symm hji) (List.mem_finRange i) (List.mem_finRange j)
      hi hj
    rw [(TopBelow.steps h hG hI χ (List.finRange n)).1 s (by omega), mul_zero]

/-- `wickOp` keeps the independence of the points where `s` vanishes. -/
theorem IndepFam.wickOp (h : WickAxioms der c p q) {G : (Fin n → ℕ) → A} (hI : IndepFam der G) (hG : TopBelow 0 G) :
    IndepFam der (W1Infinity.wickOp der c p q G) := by
  intro s i hi
  rw [wickOp_apply, map_sum]
  refine Finset.sum_eq_zero fun χ _ => ?_
  have hS := (TopBelow.steps h hG hI χ (List.finRange n)).2 s i hi
  rw [h.mul, hS, mul_zero, add_zero]
  by_cases hχ : χ i = true
  · rw [steps_eq_zero_of_true hχ G _ (List.mem_finRange i) s hi, mul_zero]
  · rw [der_haf_eq_zero (der i) (h.mul i) _ χ (fun j k hj hk => ?_), zero_mul]
    rw [h.mul, map_neg, h.const_p, h.pair i j k (fun e => hχ (e ▸ hj)) (fun e => hχ (e ▸ hk)), neg_zero, zero_mul,
      mul_zero, add_zero]

/-- **The degree bound**: `nilPow k` vanishes where `μ(s) < 2k`, and it does not depend on the points where `s`
vanishes. -/
theorem nilPow_topBelow (h : WickAxioms der c p q) :
    ∀ k : ℕ, TopBelow (2 * k) (nilPow der c p q k) ∧ IndepFam der (nilPow der c p q k)
  | 0 => by
    refine ⟨fun s hs => absurd hs (Nat.not_lt_zero _), fun s i _ => ?_⟩
    change der i (unitFam s) = 0
    unfold unitFam
    split_ifs
    · have h1 := h.mul i 1 1
      rw [mul_one, mul_one, one_mul] at h1
      linear_combination -h1
    · exact map_zero _
  | k + 1 => by
    obtain ⟨h1, h2⟩ := nilPow_topBelow h k
    have h0 : TopBelow 0 (nilPow der c p q k) := fun s hs => absurd hs (Nat.not_lt_zero _)
    refine ⟨?_, (h2.wickOp h h0).sub h2⟩
    have := h1.wickOp_sub h h2
    rw [show 2 * (k + 1) = 2 * k + 2 by ring]
    exact this

/-- **The degree bound**: `nilPow k s = 0` if `μ(s) < 2k`. -/
theorem nilPow_eq_zero_of_lt (h : WickAxioms der c p q) {k : ℕ} {s : Fin n → ℕ} (hs : topWeight s < 2 * k) :
    nilPow der c p q k s = 0 :=
  (nilPow_topBelow h k).1 s hs

/-! ### The top recursion -/

/-- Lowering at the paired points of a list, without derivatives. -/
private def lowers (χ : Fin n → Bool) : List (Fin n) → ((Fin n → ℕ) → A) →+ ((Fin n → ℕ) → A)
  | [] => AddMonoidHom.id _
  | i :: l => (if χ i then lowerAt i else AddMonoidHom.id _).comp (lowers χ l)

/-- The steps differ from the pure lowerings by a family that vanishes below `m + 2` plus the number of paired
points. -/
private theorem TopBelow.steps_sub_lowers (h : WickAxioms der c p q) {m : ℕ} {G : (Fin n → ℕ) → A} (hG : TopBelow m G)
    (hI : IndepFam der G) (χ : Fin n → Bool) :
    ∀ l : List (Fin n), TopBelow (m + l.countP (fun i => χ i) + 2)
      (VertexAlgebraTools.firstOrderSteps der q χ l G - lowers χ l G)
  | [] => fun s _ => by simp [VertexAlgebraTools.firstOrderSteps, lowers]
  | i :: l => by
    have hS := TopBelow.steps h hG hI χ l
    have ih := TopBelow.steps_sub_lowers h hG hI χ l
    have e1 : VertexAlgebraTools.firstOrderSteps der q χ (i :: l) G =
      firstOrderStepAt der q χ i (VertexAlgebraTools.firstOrderSteps der q χ l G) := rfl
    have e2 : lowers χ (i :: l) G = (if χ i then VertexAlgebraTools.lowerAt i else AddMonoidHom.id _) (lowers χ l G) :=
      rfl
    rw [e1, e2]
    unfold firstOrderStepAt
    by_cases hi : χ i = true
    · rw [ite_eq_left hi, ite_eq_left hi, List.countP_cons_of_pos (by simpa using hi), ← map_sub]
      have := ih.lowerAt i
      intro s hs
      exact this s (by omega)
    · rw [ite_eq_right hi, ite_eq_right hi, List.countP_cons_of_neg (by simpa using hi), AddMonoidHom.id_apply,
        show VertexAlgebraTools.derivAt der q i (VertexAlgebraTools.firstOrderSteps der q χ l G) - lowers χ l G =
          (VertexAlgebraTools.derivAt der q i (VertexAlgebraTools.firstOrderSteps der q χ l G) -
            VertexAlgebraTools.firstOrderSteps der q χ l G) +
            (VertexAlgebraTools.firstOrderSteps der q χ l G - lowers χ l G) by abel]
      have h1 := hS.1.derivAt_sub (q := q) hS.2 i
      exact fun s hs => by rw [Pi.add_apply, h1 s hs, ih s hs, add_zero]

/-- Without paired points, the steps are the identity plus single derivatives, up to a family that vanishes below
`m + 4`. -/
theorem TopBelow.steps_false_sub_sum (h : WickAxioms der c p q) {m : ℕ} {G : (Fin n → ℕ) → A}
    (hG : TopBelow m G) (hI : IndepFam der G) :
    ∀ l : List (Fin n), TopBelow (m + 4) (VertexAlgebraTools.firstOrderSteps der q (fun _ => false) l G - G -
      (l.map fun i => VertexAlgebraTools.derivAt der q i G - G).sum)
  | [] => fun s _ => by simp [VertexAlgebraTools.firstOrderSteps]
  | i :: l => by
    have e : VertexAlgebraTools.firstOrderSteps der q (fun _ => false) (i :: l) G =
        VertexAlgebraTools.derivAt der q i (VertexAlgebraTools.firstOrderSteps der q (fun _ => false) l G) := rfl
    obtain ⟨_, h2⟩ := TopBelow.steps h hG hI (fun _ => false) l
    have h3 := TopBelow.steps_false_sub h hG hI l
    have h4 := h3.derivAt_sub (q := q) (h2.sub hI) i
    have ih := TopBelow.steps_false_sub_sum h hG hI l
    rw [e, List.map_cons, List.sum_cons]
    have key : VertexAlgebraTools.derivAt der q i (VertexAlgebraTools.firstOrderSteps der q (fun _ => false) l G) - G -
        ((VertexAlgebraTools.derivAt der q i G - G) + (l.map fun i => VertexAlgebraTools.derivAt der q i G - G).sum) =
        (VertexAlgebraTools.derivAt der q i (VertexAlgebraTools.firstOrderSteps der q (fun _ => false) l G - G) -
          (VertexAlgebraTools.firstOrderSteps der q (fun _ => false) l G - G)) +
        (VertexAlgebraTools.firstOrderSteps der q (fun _ => false) l G - G -
          (l.map fun i => VertexAlgebraTools.derivAt der q i G - G).sum) := by
      rw [map_sub]; abel
    rw [key]
    exact fun s hs => by rw [Pi.add_apply, h4 s (by omega), ih s hs, add_zero]

/-- The pure lowerings, evaluated. -/
private theorem lowers_apply (χ : Fin n → Bool) (G : (Fin n → ℕ) → A) :
    ∀ l : List (Fin n), l.Nodup → ∀ s : Fin n → ℕ, lowers χ l G s =
      if ∀ k ∈ l, χ k = true → s k ≠ 0 then G (fun k => if k ∈ l ∧ χ k = true then s k - 1 else s k) else 0
  | [], _, s => by simp [lowers]
  | i :: l, hl, s => by
    have hil : i ∉ l := (List.nodup_cons.mp hl).1
    have ih := lowers_apply χ G l (List.nodup_cons.mp hl).2
    have e2 : lowers χ (i :: l) G = (if χ i then lowerAt i else AddMonoidHom.id _) (lowers χ l G) := rfl
    rw [e2]
    by_cases hi : χ i = true
    · rw [ite_eq_left hi, lowerAt_apply]
      by_cases h0 : s i = 0
      · rw [ite_eq_left h0, ite_eq_right]
        intro hall
        exact hall i (List.mem_cons_self) hi h0
      · rw [ite_eq_right h0, ih]
        have hupd : ∀ k ∈ l, Function.update s i (s i - 1) k = s k := fun k hk =>
          Function.update_of_ne (fun (h : k = i) => hil (h ▸ hk)) _ _
        by_cases hall : ∀ k ∈ l, χ k = true → s k ≠ 0
        · rw [ite_eq_left (fun k hk hχ => by rw [hupd k hk]; exact hall k hk hχ), ite_eq_left ?_]
          · congr 1
            funext k
            by_cases hk : k = i
            · subst hk
              simp [hil, hi]
            · rw [Function.update_of_ne hk]
              by_cases hkl : k ∈ l
              · simp [hkl, hk]
              · simp [hkl, hk]
          · intro k hk hχ
            rcases List.mem_cons.mp hk with rfl | hk
            · exact h0
            · exact hall k hk hχ
        · rw [ite_eq_right (fun h' => hall fun k hk hχ => by have := h' k hk hχ; rwa [hupd k hk] at this),
            ite_eq_right]
          exact fun h' => hall fun k hk hχ => h' k (List.mem_cons_of_mem _ hk) hχ
    · rw [ite_eq_right hi, AddMonoidHom.id_apply, ih]
      have hcond : (∀ k ∈ i :: l, χ k = true → s k ≠ 0) ↔ ∀ k ∈ l, χ k = true → s k ≠ 0 := by
        constructor
        · exact fun h' k hk hχ => h' k (List.mem_cons_of_mem _ hk) hχ
        · intro h' k hk hχ
          rcases List.mem_cons.mp hk with rfl | hk
          · exact absurd hχ hi
          · exact h' k hk hχ
      by_cases hall : ∀ k ∈ l, χ k = true → s k ≠ 0
      · rw [ite_eq_left hall, ite_eq_left (hcond.mpr hall)]
        congr 1
        funext k
        by_cases hk : k = i
        · subst hk; simp [hil, hi]
        · simp [hk]
      · rw [ite_eq_right hall, ite_eq_right (fun h' => hall (hcond.mp h'))]

/-- The two-point set `{i, j}`. -/
private def pairSet (i j : Fin n) : Fin n → Bool := fun k => decide (k = i ∨ k = j)

/-- The hafnian over two points. -/
private theorem haf_pairSet : ∀ {n : ℕ} (c : Fin n → Fin n → A) {i j : Fin n}, i < j → haf c (pairSet i j) = c i j
  | 0, _, i, _, _ => i.elim0
  | n + 1, c, i, j, hij => by
    cases i using Fin.cases with
    | zero =>
      rw [haf_succ_true c (by simp [pairSet])]
      have hj0 : j ≠ 0 := (Fin.pos_iff_ne_zero.mp hij)
      obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj0
      rw [Finset.sum_eq_single j']
      · rw [ite_eq_left (by simp [pairSet])]
        have : Function.update (Fin.tail (pairSet (0 : Fin (n + 1)) j'.succ)) j' false = fun _ => false := by
          funext k
          by_cases hk : k = j'
          · subst hk; simp
          · rw [Function.update_of_ne hk]
            simp [Fin.tail, pairSet, Fin.succ_ne_zero, hk]
        rw [this, haf_false, mul_one]
      · intro k _ hk
        rw [ite_eq_right]
        simp [pairSet, Fin.succ_ne_zero, hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    | succ i =>
      have hj0 : j ≠ 0 := fun h => by subst h; exact absurd hij (Fin.not_lt_zero _)
      obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj0
      rw [haf_succ_false c (by simp [pairSet, (Fin.succ_ne_zero _).symm])]
      have : Fin.tail (pairSet i.succ j'.succ) = pairSet i j' := by
        funext k; simp [Fin.tail, pairSet]
      rw [this, haf_pairSet _ (Fin.succ_lt_succ_iff.mp hij)]

/-- A two-point set determines its two points. -/
private theorem pairSet_inj {i j i' j' : Fin n} (hij : i < j) (hij' : i' < j') (h : pairSet i j = pairSet i' j') :
    i = i' ∧ j = j' := by
  have h_iff : ∀ k, (k = i ∨ k = j) ↔ (k = i' ∨ k = j') := fun k => by
    have := congrFun h k
    simp only [pairSet] at this
    exact decide_eq_decide.mp this
  have hi := (h_iff i).mp (Or.inl rfl)
  have hj := (h_iff j).mp (Or.inr rfl)
  have hi' := (h_iff i').mpr (Or.inl rfl)
  have hj' := (h_iff j').mpr (Or.inr rfl)
  rw [Fin.lt_def] at hij hij'
  simp only [Fin.ext_iff] at hi hj hi' hj' ⊢
  omega

/-- A sum over sets of points that vanishes except on two-point sets is a sum over pairs. -/
private theorem sum_eq_sum_pairSet (F : (Fin n → Bool) → A)
    (hF : ∀ χ, F χ ≠ 0 → ∃ i j, i < j ∧ χ = pairSet i j) :
    ∑ χ, F χ = ∑ i, ∑ j, if i < j then F (pairSet i j) else 0 := by
  have key : ∀ χ, F χ = ∑ i, ∑ j, if i < j ∧ χ = pairSet i j then F (pairSet i j) else 0 := by
    intro χ
    by_cases h0 : F χ = 0
    · rw [h0]
      refine (Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_).symm
      split_ifs with h
      · rw [← h.2, h0]
      · rfl
    · obtain ⟨i, j, hij, rfl⟩ := hF χ h0
      rw [Finset.sum_eq_single i, Finset.sum_eq_single j, ite_eq_left ⟨hij, rfl⟩]
      · intro j' _ hj'
        rw [ite_eq_right]
        rintro ⟨h1, h2⟩
        exact hj' (pairSet_inj hij h1 h2).2.symm
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro i' _ hi'
        refine Finset.sum_eq_zero fun j' _ => ?_
        rw [ite_eq_right]
        rintro ⟨h1, h2⟩
        exact hi' (pairSet_inj hij h1 h2).1.symm
      · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl fun χ _ => key χ, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i < j
  · rw [ite_eq_left hij, Finset.sum_eq_single (pairSet i j), ite_eq_left ⟨hij, rfl⟩]
    · intro χ _ hχ; rw [ite_eq_right]; exact fun h => hχ h.2
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hij]
    exact Finset.sum_eq_zero fun χ _ => ite_eq_right fun h => hij h.1

/-- Lowering the occupied points: each costs one, and two more if its index is at least two. -/
private theorem topWeight_lowerSet (χ : Fin n → Bool) (s : Fin n → ℕ) (hχ : ∀ k, χ k = true → s k ≠ 0) :
    topWeight (fun k => if χ k = true then s k - 1 else s k) +
      (Finset.univ.filter fun k => χ k = true).card +
        (Finset.univ.filter fun k => χ k = true ∧ 2 ≤ s k).card = topWeight s := by
  unfold topWeight
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only
  by_cases hk : χ k = true
  · have := hχ k hk
    simp only [hk, ite_true, true_and]
    rcases Nat.lt_or_ge (s k) 2 with h2 | h2
    · have h1 : s k = 1 := by omega
      simp [h1]
    · rw [ite_eq_left h2]
      have h3 : min (s k - 1) 1 = 1 := by omega
      have h4 : min (s k) 1 = 1 := by omega
      omega
  · simp [hk]

/-- The occupied points, lowered by one. -/
private def lowerSet (χ : Fin n → Bool) (s : Fin n → ℕ) : Fin n → ℕ := fun k => if χ k = true then s k - 1 else s k

/-- The pure lowerings over all points. -/
private theorem lowers_finRange (χ : Fin n → Bool) (G : (Fin n → ℕ) → A) (s : Fin n → ℕ) :
    lowers χ (List.finRange n) G s = if ∀ k, χ k = true → s k ≠ 0 then G (lowerSet χ s) else 0 := by
  rw [lowers_apply χ G _ (List.nodup_finRange n)]
  simp only [List.mem_finRange, true_and, forall_const]
  rfl

/-- On the top weight, the term of a nonempty set of paired points has no derivatives: the steps act as the pure
lowerings. -/
private theorem top_term (h : WickAxioms der c p q) {m : ℕ} {G : (Fin n → ℕ) → A} (hG : TopBelow m G)
    (hI : IndepFam der G) {s : Fin n → ℕ} (hs : topWeight s = m + 2) (χ : Fin n → Bool)
    (hχ : χ ≠ fun _ => false) :
    haf (fun i j => -p * c i j) χ * VertexAlgebraTools.firstOrderSteps der q χ (List.finRange n) G s =
      haf (fun i j => -p * c i j) χ * lowers χ (List.finRange n) G s := by
  obtain ⟨i, hi⟩ : ∃ i, χ i = true := by
    by_contra hne
    push Not at hne
    exact hχ (funext fun k => by simpa using hne k)
  have hc : 1 ≤ (List.finRange n).countP (fun k => χ k) :=
    List.countP_pos_iff.mpr ⟨i, List.mem_finRange i, by simpa using hi⟩
  have := TopBelow.steps_sub_lowers h hG hI χ (List.finRange n) s (by omega)
  rw [Pi.sub_apply, sub_eq_zero] at this
  rw [this]

/-- On the top weight, a set of paired points with a nonzero contribution is a two-point set. -/
private theorem exists_pairSet_of_ne_zero {m : ℕ} {G : (Fin n → ℕ) → A} (hG : TopBelow m G) {s : Fin n → ℕ}
    (hs : topWeight s = m + 2) (χ : Fin n → Bool) (hχ : χ ≠ fun _ => false)
    (h0 : haf (fun i j => -p * c i j) χ * lowers χ (List.finRange n) G s ≠ 0) :
    ∃ i j, i < j ∧ χ = pairSet i j := by
  classical
  rw [lowers_finRange] at h0
  split_ifs at h0 with hall
  swap
  · exact absurd (mul_zero _) h0
  have hw := topWeight_lowerSet χ s hall
  have hGne : G (lowerSet χ s) ≠ 0 := fun h' => h0 (by rw [h', mul_zero])
  have hm : m ≤ topWeight (lowerSet χ s) := by
    by_contra hlt
    exact hGne (hG _ (by omega))
  set T := Finset.univ.filter fun k => χ k = true with hT
  have hmem : ∀ k, k ∈ T ↔ χ k = true := fun k => by simp [hT]
  have hcard : T.card ≤ 2 := by unfold lowerSet at hm; omega
  rcases Nat.lt_or_ge T.card 2 with hlt | hge
  · exfalso
    rcases Nat.lt_or_ge T.card 1 with h0' | h1
    · have hTe : T = ∅ := Finset.card_eq_zero.mp (by omega)
      exact hχ (funext fun k => by
        have := (hmem k).not.mp (by simp [hTe])
        simpa using this)
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (by omega : T.card = 1)
      have hsingle : ∀ j, χ j = true → j = a := fun j hj => by
        have := (hmem j).mpr hj; rw [ha] at this; simpa using this
      have hχa : χ a = true := (hmem a).mp (by rw [ha]; simp)
      exact h0 (by rw [haf_eq_zero_of_single _ χ a hχa hsingle, zero_mul])
  · obtain ⟨a, b, hab, hTab⟩ := Finset.card_eq_two.mp (by omega : T.card = 2)
    have hχk : ∀ k, χ k = true ↔ k = a ∨ k = b := fun k => by rw [← hmem, hTab]; simp
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · refine ⟨a, b, hlt, funext fun k => ?_⟩
      have := hχk k
      cases hk : χ k <;> simp_all [pairSet]
    · refine ⟨b, a, hgt, funext fun k => ?_⟩
      have := hχk k
      cases hk : χ k <;> simp_all [pairSet, or_comm]

/-- The contribution of a pair of points: it is zero unless both points have index one. -/
private theorem pair_term {m : ℕ} {G : (Fin n → ℕ) → A} (hG : TopBelow m G) {s : Fin n → ℕ}
    (hs : topWeight s = m + 2) {i j : Fin n} (hij : i < j) :
    haf (fun i j => -p * c i j) (pairSet i j) * lowers (pairSet i j) (List.finRange n) G s =
      if s i = 1 ∧ s j = 1 then -p * c i j * G (Function.update (Function.update s i 0) j 0) else 0 := by
  classical
  rw [haf_pairSet _ hij, lowers_finRange]
  have hne : i ≠ j := ne_of_lt hij
  have hχ : ∀ k, pairSet i j k = true ↔ k = i ∨ k = j := fun k => by simp [pairSet]
  by_cases h1 : s i = 1 ∧ s j = 1
  · rw [ite_eq_left h1, ite_eq_left (fun k hk => by rcases (hχ k).mp hk with rfl | rfl <;> omega)]
    congr 2
    funext k
    unfold lowerSet
    by_cases hki : k = i
    · subst hki; simp [pairSet, Function.update_of_ne hne, h1.1]
    · by_cases hkj : k = j
      · subst hkj; simp [pairSet, h1.2]
      · simp [pairSet, hki, hkj]
  · rw [ite_eq_right h1]
    split_ifs with hall
    · have hw := topWeight_lowerSet (pairSet i j) s hall
      have hT : (Finset.univ.filter fun k => pairSet i j k = true) = {i, j} := by
        ext k; simp [hχ]
      have h2 : 1 ≤ (Finset.univ.filter fun k => pairSet i j k = true ∧ 2 ≤ s k).card := by
        have hi0 := hall i ((hχ i).mpr (Or.inl rfl))
        have hj0 := hall j ((hχ j).mpr (Or.inr rfl))
        rcases Nat.lt_or_ge (s i) 2 with hi2 | hi2
        · have hj2 : 2 ≤ s j := by omega
          exact Finset.card_pos.mpr ⟨j, by simp [hχ, hj2]⟩
        · exact Finset.card_pos.mpr ⟨i, by simp [hχ, hi2]⟩
      rw [hT, Finset.card_pair hne] at hw
      rw [hG _ (by unfold lowerSet; omega), mul_zero]
    · rw [mul_zero]

/-- **The top recursion** for one step of `wickOp - 1`. -/
theorem wickOp_sub_top (h : WickAxioms der c p q) {m : ℕ} {G : (Fin n → ℕ) → A} (hG : TopBelow m G)
    (hI : IndepFam der G) {s : Fin n → ℕ} (hs : topWeight s = m + 2) :
    (wickOp der c p q G - G) s =
      (∑ i, ∑ j, if i < j ∧ s i = 1 ∧ s j = 1 then
          -p * c i j * G (Function.update (Function.update s i 0) j 0) else 0) +
        ∑ i, if 2 ≤ s i then -q * der i (G (Function.update s i (s i - 1))) else 0 := by
  classical
  rw [Pi.sub_apply, wickOp_apply, ← Finset.sum_erase_add _ _ (Finset.mem_univ (fun _ => false)), haf_false,
    one_mul, add_sub_assoc]
  congr 1
  · -- the sets with paired points
    rw [Finset.sum_congr rfl fun χ hχ => top_term h hG hI hs χ (Finset.ne_of_mem_erase hχ)]
    set F : (Fin n → Bool) → A := fun χ => if χ = (fun _ => false) then 0 else
      haf (fun i j => -p * c i j) χ * lowers χ (List.finRange n) G s with hFdef
    have e1 : ∑ χ ∈ Finset.univ.erase (fun _ => false),
        haf (fun i j => -p * c i j) χ * lowers χ (List.finRange n) G s = ∑ χ, F χ := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (fun _ => false))]
      simp only [hFdef, ite_true, add_zero]
      exact Finset.sum_congr rfl fun χ hχ => (ite_eq_right (Finset.ne_of_mem_erase hχ)).symm
    rw [e1, sum_eq_sum_pairSet F fun χ hχ => ?_]
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i < j
      · have hne : pairSet i j ≠ fun _ => false := fun h' => by
          have := congrFun h' i; simp [pairSet] at this
        rw [ite_eq_left hij, hFdef]
        dsimp only
        rw [ite_eq_right hne, pair_term hG hs hij]
        by_cases h1 : s i = 1 ∧ s j = 1
        · rw [ite_eq_left h1, ite_eq_left ⟨hij, h1⟩]
        · rw [ite_eq_right h1, ite_eq_right fun h' => h1 h'.2]
      · rw [ite_eq_right hij, ite_eq_right fun h' => hij h'.1]
    · by_cases h0 : χ = fun _ => false
      · exact absurd (by rw [hFdef]; simp [h0]) hχ
      · refine exists_pairSet_of_ne_zero (c := c) (p := p) hG hs χ h0 ?_
        intro h'
        exact hχ (by rw [hFdef]; simp only [h0, ite_false]; exact h')
  · -- the derivatives
    have h1 := TopBelow.steps_false_sub_sum h hG hI (List.finRange n) s (by omega)
    rw [Pi.sub_apply, Pi.sub_apply, sub_eq_zero] at h1
    rw [h1, ← Fin.sum_univ_def, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.sub_apply, derivAt_apply, sub_sub_cancel_left, lowerAt_apply]
    by_cases h0 : s i = 0
    · rw [ite_eq_left h0, map_zero, mul_zero, neg_zero, ite_eq_right (by omega)]
    · rw [ite_eq_right h0]
      by_cases h2 : 2 ≤ s i
      · rw [ite_eq_left h2, neg_mul]
      · rw [ite_eq_right h2, hI _ i (by rw [Function.update_self]; omega), mul_zero, neg_zero]

/-- **The top recursion of `nilPow`.** -/
theorem nilPow_succ_top (h : WickAxioms der c p q) {k : ℕ} {s : Fin n → ℕ} (hs : topWeight s = 2 * k + 2) :
    nilPow der c p q (k + 1) s =
      (∑ i, ∑ j, if i < j ∧ s i = 1 ∧ s j = 1 then
          -p * c i j * nilPow der c p q k (Function.update (Function.update s i 0) j 0) else 0) +
        ∑ i, if 2 ≤ s i then -q * der i (nilPow der c p q k (Function.update s i (s i - 1))) else 0 := by
  obtain ⟨h1, h2⟩ := nilPow_topBelow h k
  exact wickOp_sub_top h h1 h2 hs

/-- The derivations kill the unit. -/
private theorem wick_der_one (h : WickAxioms der c p q) (i : Fin n) : der i 1 = 0 := by
  have h1 := h.mul i 1 1
  rw [mul_one, mul_one, one_mul] at h1
  linear_combination -h1

/-- A derivation at a third point kills the derivatives of a pair function. -/
private theorem der_iterate_pair (h : WickAxioms der c p q) {i k l : Fin n} (hk : i ≠ k) (hl : i ≠ l)
    (m m' : ℕ) : der i ((der k)^[m] ((der l)^[m'] (c k l))) = 0 := by
  have hc1 : Function.Commute (der i) (der k) := fun x => h.comm i k x
  have hc2 : Function.Commute (der i) (der l) := fun x => h.comm i l x
  rw [hc1.iterate_right m _, hc2.iterate_right m' _, h.pair i k l hk hl, iterate_map_zero, iterate_map_zero]

/-- A derivation that kills every factor kills the product. -/
private theorem der_prod_eq_zero (h : WickAxioms der c p q) (i : Fin n) {ι : Type*} (S : Finset ι)
    (f : ι → A) (hf : ∀ x ∈ S, der i (f x) = 0) : der i (∏ x ∈ S, f x) = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact wick_der_one h i
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, h.mul, hf a (Finset.mem_insert_self a S),
      ih fun x hx => hf x (Finset.mem_insert_of_mem hx), zero_mul, mul_zero, add_zero]

/-! ### The closed form of the top part -/

section ClosedForm

variable [Algebra ℚ A]

/-- The pair function of the top part, `(-p)(-q)^{a+b-2}/((a-1)!(b-1)!(a+b-1)) · ∂ᵢ^{a-1} ∂ⱼ^{b-1} c i j` for the
indices `a = sᵢ`, `b = sⱼ`. -/
def topPair (der : Fin n → A →+ A) (c : Fin n → Fin n → A) (p q : A) (s : Fin n → ℕ) (i j : Fin n) : A :=
  algebraMap ℚ A (((s i - 1).factorial * (s j - 1).factorial * (s i + s j - 1) : ℕ) : ℚ)⁻¹ * -p *
    (-q) ^ (s i + s j - 2) * (der i)^[s i - 1] ((der j)^[s j - 1] (c i j))

/-- The top part: the hafnian of the pair functions `topPair` over the points with `sᵢ ≠ 0`. -/
def topFam (der : Fin n → A →+ A) (c : Fin n → Fin n → A) (p q : A) (s : Fin n → ℕ) : A :=
  haf (topPair der c p q s) fun i => decide (s i ≠ 0)

/-- The scalar factors of the top pair functions are constants. -/
private theorem der_topScalar (h : WickAxioms der c p q) (i : Fin n) (r : ℚ) (m : ℕ) :
    der i (algebraMap ℚ A r * -p * (-q) ^ m) = 0 := by
  have hq : ∀ m : ℕ, der i ((-q) ^ m) = 0 := by
    intro m
    induction m with
    | zero => rw [pow_zero]; exact wick_der_one h i
    | succ m ih => rw [pow_succ, h.mul, ih, map_neg, h.const_q]; ring
  rw [h.mul, h.mul, Algebra.algebraMap_eq_smul_one, map_rat_smul, wick_der_one h i, map_neg, h.const_p, hq]
  simp

/-- The pair functions of the top part are symmetric. -/
private theorem topPair_comm (h : WickAxioms der c p q) (hc : ∀ i j, c i j = c j i) (s : Fin n → ℕ)
    (i j : Fin n) : topPair der c p q s i j = topPair der c p q s j i := by
  have hcomm : Function.Commute (der i) (der j) := fun x => h.comm i j x
  unfold topPair
  rw [hc i j, (hcomm.iterate_iterate (s i - 1) (s j - 1)) _, Nat.mul_comm (s i - 1).factorial, Nat.add_comm (s i)]

/-- The top part as a sum over matchings. -/
private theorem topFam_eq_sum (h : WickAxioms der c p q) (hc : ∀ i j, c i j = c j i) (s : Fin n → ℕ) :
    topFam der c p q s = ∑ σ ∈ matchings (fun i => decide (s i ≠ 0)), matchProd (topPair der c p q s) σ :=
  haf_eq_sum (topPair_comm h hc s) _

/-- A top pair function reads the indices only at its two points. -/
private theorem topPair_congr {s t : Fin n → ℕ} {k l : Fin n} (hk : s k = t k) (hl : s l = t l) :
    topPair der c p q s k l = topPair der c p q t k l := by
  unfold topPair; rw [hk, hl]

/-- The product over a matching reads the indices only at the paired points. -/
private theorem matchProd_topPair_congr {s t : Fin n → ℕ} {σ : Equiv.Perm (Fin n)}
    (hst : ∀ k, k < σ k → s k = t k ∧ s (σ k) = t (σ k)) :
    matchProd (topPair der c p q s) σ = matchProd (topPair der c p q t) σ := by
  unfold matchProd
  refine Finset.prod_congr rfl fun k _ => ?_
  split_ifs with hk
  · exact topPair_congr (hst k hk).1 (hst k hk).2
  · rfl

/-- The moved points of a matching after removing the pair `{i, j}` avoid `i` and `j`. -/
private theorem ne_of_mem_matchings_update {χ : Fin n → Bool} {i j : Fin n} {τ : Equiv.Perm (Fin n)}
    (hτ : τ ∈ matchings (Function.update (Function.update χ i false) j false)) {k : Fin n} (hk : τ k ≠ k) :
    k ≠ i ∧ k ≠ j ∧ τ k ≠ i ∧ τ k ≠ j := by
  obtain ⟨h1, h2⟩ := mem_matchings.mp hτ
  have key : ∀ l, τ l ≠ l → l ≠ i ∧ l ≠ j := fun l hl => by
    have e := (h2 l).mp hl
    have hlj : l ≠ j := by rintro rfl; rw [Function.update_self] at e; exact Bool.false_ne_true e
    refine ⟨?_, hlj⟩
    rintro rfl
    rw [Function.update_of_ne hlj, Function.update_self] at e
    exact Bool.false_ne_true e
  have hk' : τ (τ k) ≠ τ k := by rw [h1]; exact hk.symm
  exact ⟨(key k hk).1, (key k hk).2, (key _ hk').1, (key _ hk').2⟩

/-- The set of points with a nonzero index after setting two indices to zero. -/
private theorem decide_update_update (s : Fin n → ℕ) (i j : Fin n) :
    (fun k => decide (Function.update (Function.update s i 0) j 0 k ≠ 0)) =
      Function.update (Function.update (fun k => decide (s k ≠ 0)) i false) j false := by
  funext k
  by_cases hkj : k = j
  · subst hkj; simp
  · by_cases hki : k = i
    · subst hki; simp [Function.update_of_ne hkj]
    · simp [Function.update_of_ne hkj, Function.update_of_ne hki]

/-- The pair terms of the Euler identity are the matchings that pair `i` with `j`. -/
private theorem topFam_pair (h : WickAxioms der c p q) (hc : ∀ i j, c i j = c j i) {s : Fin n → ℕ}
    {i j : Fin n} (hij : i < j) (hi : s i = 1) (hj : s j = 1) :
    -p * c i j * topFam der c p q (Function.update (Function.update s i 0) j 0) =
      ∑ σ ∈ matchings (fun k => decide (s k ≠ 0)),
        if σ i = j then matchProd (topPair der c p q s) σ else 0 := by
  have hji : j ≠ i := ne_of_gt hij
  have hχi : decide (s i ≠ 0) = true := by simp [hi]
  have hχj : decide (s j ≠ 0) = true := by simp [hj]
  have hsym := topPair_comm h hc s
  have hpair : topPair der c p q s i j = -p * c i j := by simp [topPair, hi, hj]
  rw [topFam_eq_sum h hc, decide_update_update, ← Finset.sum_filter, Finset.mul_sum, ← hpair]
  refine Finset.sum_bij' (fun τ _ => Equiv.swap i j * τ) (fun σ _ => Equiv.swap i j * σ)
    (fun τ hτ => ?_) (fun σ hσ => ?_) (fun τ _ => ?_) (fun σ _ => ?_) fun τ hτ => ?_
  · exact Finset.mem_filter.mpr (swap_mul_mem' (χ := fun k => decide (s k ≠ 0)) hji hχi hχj hτ)
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hσ
    exact swap_mul_mem hji h1 h2
  · rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
  · rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
  · obtain ⟨h1, h2⟩ := swap_mul_mem' (χ := fun k => decide (s k ≠ 0)) hji hχi hχj hτ
    rw [matchProd_swap hsym hji (mem_matchings.mp h1).1 h2, ← mul_assoc, Equiv.swap_mul_self, one_mul]
    congr 1
    refine matchProd_topPair_congr fun k hk => ?_
    obtain ⟨hki, hkj, hτi, hτj⟩ := ne_of_mem_matchings_update hτ (ne_of_gt hk)
    exact ⟨by rw [Function.update_of_ne hkj, Function.update_of_ne hki],
      by rw [Function.update_of_ne hτj, Function.update_of_ne hτi]⟩

/-- The ratio of the coefficients of the top pair functions before and after one derivative. -/
private def topRatio (a b : ℕ) : ℚ := ((a - 1 : ℕ) : ℚ) * ((a + b - 1 : ℕ) : ℚ) / ((a + b - 2 : ℕ) : ℚ)

/-- The operator `-q ∂ᵢ` raises a top pair function to the next one, up to the ratio `topRatio`. -/
private theorem topPair_deriv (h : WickAxioms der c p q) {s : Fin n → ℕ} {i j : Fin n} (hij : i ≠ j)
    (hi : 2 ≤ s i) (hj : 1 ≤ s j) :
    -q * der i (topPair der c p q (Function.update s i (s i - 1)) i j) =
      algebraMap ℚ A (topRatio (s i) (s j)) * topPair der c p q s i j := by
  unfold topPair
  rw [Function.update_self, Function.update_of_ne hij.symm, h.mul, der_topScalar h, zero_mul, zero_add]
  obtain ⟨a, ha⟩ : ∃ a, s i = a + 2 := ⟨s i - 2, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, s j = b + 1 := ⟨s j - 1, by omega⟩
  rw [ha, hb]
  simp only [show a + 2 - 1 = a + 1 by omega, show a + 1 - 1 = a by omega, show b + 1 - 1 = b by omega,
    show a + 1 + (b + 1) - 1 = a + b + 1 by omega, show a + 1 + (b + 1) - 2 = a + b by omega,
    show a + 2 + (b + 1) - 1 = a + b + 2 by omega, show a + 2 + (b + 1) - 2 = a + b + 1 by omega]
  rw [← Function.iterate_succ_apply' (der i)]
  -- the rational coefficients
  have hr : (((a.factorial * b.factorial * (a + b + 1) : ℕ) : ℚ))⁻¹ =
      topRatio (a + 2) (b + 1) * (((a + 1).factorial * b.factorial * (a + b + 2) : ℕ) : ℚ)⁻¹ := by
    unfold topRatio
    simp only [show a + 2 - 1 = a + 1 by omega, show a + 2 + (b + 1) - 1 = a + b + 2 by omega,
      show a + 2 + (b + 1) - 2 = a + b + 1 by omega]
    have h1 : (a.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
    have h2 : (b.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b)
    push_cast [Nat.factorial_succ]
    field_simp
  rw [hr, map_mul]
  ring

/-- The derivative terms of the Euler identity: the derivative acts on the factor of each matching that contains
the point. -/
private theorem topFam_deriv (h : WickAxioms der c p q) (hc : ∀ i j, c i j = c j i) {s : Fin n → ℕ}
    {i : Fin n} (hi : 2 ≤ s i) :
    -q * der i (topFam der c p q (Function.update s i (s i - 1))) =
      ∑ σ ∈ matchings (fun k => decide (s k ≠ 0)),
        algebraMap ℚ A (topRatio (s i) (s (σ i))) * matchProd (topPair der c p q s) σ := by
  have hχ : (fun k => decide (Function.update s i (s i - 1) k ≠ 0)) = fun k => decide (s k ≠ 0) := by
    funext k
    by_cases hk : k = i
    · subst hk
      rw [Function.update_self]
      exact decide_eq_decide.mpr (by omega)
    · rw [Function.update_of_ne hk]
  rw [topFam_eq_sum h hc, hχ, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  obtain ⟨h1, h2⟩ := mem_matchings.mp hσ
  have hσi : σ i ≠ i := (h2 i).mpr (by simp; omega)
  have hsj : 1 ≤ s (σ i) := by
    have h3 : σ (σ i) ≠ σ i := by rw [h1]; exact hσi.symm
    have h4 := (h2 (σ i)).mp h3
    simp only [ne_eq, decide_eq_true_eq] at h4
    omega
  have hτ := swap_mul_mem hσi hσ rfl
  have hmov : ∀ k, (Equiv.swap i (σ i) * σ) k ≠ k → k ≠ i ∧ (Equiv.swap i (σ i) * σ) k ≠ i :=
    fun k hk => by
      obtain ⟨h5, -, h6, -⟩ := ne_of_mem_matchings_update hτ hk
      exact ⟨h5, h6⟩
  have hcongr : matchProd (topPair der c p q (Function.update s i (s i - 1))) (Equiv.swap i (σ i) * σ) =
      matchProd (topPair der c p q s) (Equiv.swap i (σ i) * σ) := by
    refine matchProd_topPair_congr fun k hk => ?_
    obtain ⟨h5, h6⟩ := hmov k (ne_of_gt hk)
    exact ⟨Function.update_of_ne h5 _ _, Function.update_of_ne h6 _ _⟩
  have hzero : der i (matchProd (topPair der c p q (Function.update s i (s i - 1)))
      (Equiv.swap i (σ i) * σ)) = 0 := by
    unfold matchProd
    refine der_prod_eq_zero h i _ _ fun k _ => ?_
    split_ifs with hk
    · obtain ⟨h5, h6⟩ := hmov k (ne_of_gt hk)
      unfold topPair
      rw [h.mul, der_topScalar h, der_iterate_pair h (Ne.symm h5) (Ne.symm h6)]
      ring
    · exact wick_der_one h i
  rw [matchProd_swap (topPair_comm h hc _) hσi h1 rfl, matchProd_swap (topPair_comm h hc s) hσi h1 rfl,
    h.mul, hzero, mul_zero, add_zero, hcongr, ← mul_assoc, topPair_deriv h hσi.symm hi hsj, mul_assoc]

/-- The weight of a point in the Euler identity: one for the first point of a pair of points of index one, and
`topRatio` for a point of index at least two. -/
private def eulerWeight (s : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin n) : ℚ :=
  (if i < σ i ∧ s i = 1 ∧ s (σ i) = 1 then 1 else 0) + if 2 ≤ s i then topRatio (s i) (s (σ i)) else 0

/-- `topRatio a 1 = a`. -/
private theorem topRatio_one {a : ℕ} (ha : 2 ≤ a) : topRatio a 1 = a := by
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 2 := ⟨a - 2, by omega⟩
  unfold topRatio
  simp only [show a + 2 - 1 = a + 1 by omega, show a + 2 + 1 - 1 = a + 2 by omega,
    show a + 2 + 1 - 2 = a + 1 by omega]
  push_cast
  field_simp

/-- `topRatio a b + topRatio b a = a + b - 1` (Pascal's rule). -/
private theorem topRatio_add {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    topRatio a b + topRatio b a = a + b - 1 := by
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 2 := ⟨a - 2, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 2 := ⟨b - 2, by omega⟩
  unfold topRatio
  simp only [show a + 2 - 1 = a + 1 by omega, show b + 2 - 1 = b + 1 by omega,
    show a + 2 + (b + 2) - 1 = a + b + 3 by omega, show a + 2 + (b + 2) - 2 = a + b + 2 by omega,
    show b + 2 + (a + 2) - 1 = a + b + 3 by omega, show b + 2 + (a + 2) - 2 = a + b + 2 by omega]
  push_cast
  field_simp
  ring

/-- The weights of the two points of a pair add up to `a + b - 1`. -/
private theorem eulerWeight_add {s : Fin n → ℕ} {σ : Equiv.Perm (Fin n)} (h1 : ∀ i, σ (σ i) = i) {i : Fin n}
    (hi : σ i ≠ i) (ha : s i ≠ 0) (hb : s (σ i) ≠ 0) :
    eulerWeight s σ i + eulerWeight s σ (σ i) = (s i : ℚ) + s (σ i) - 1 := by
  unfold eulerWeight
  rw [h1]
  rcases Nat.lt_or_ge (s i) 2 with ha2 | ha2 <;> rcases Nat.lt_or_ge (s (σ i)) 2 with hb2 | hb2
  · have ha1 : s i = 1 := by omega
    have hb1 : s (σ i) = 1 := by omega
    rw [ite_eq_right (show ¬ 2 ≤ s i by omega), ite_eq_right (show ¬ 2 ≤ s (σ i) by omega), ha1, hb1]
    rcases lt_or_gt_of_ne hi with hlt | hlt
    · rw [ite_eq_right (show ¬ (i < σ i ∧ 1 = 1 ∧ 1 = 1) from fun h' => lt_asymm hlt h'.1),
        ite_eq_left (show σ i < i ∧ 1 = 1 ∧ 1 = 1 from ⟨hlt, rfl, rfl⟩)]
      norm_num
    · rw [ite_eq_left (show i < σ i ∧ 1 = 1 ∧ 1 = 1 from ⟨hlt, rfl, rfl⟩),
        ite_eq_right (show ¬ (σ i < i ∧ 1 = 1 ∧ 1 = 1) from fun h' => lt_asymm hlt h'.1)]
      norm_num
  · have ha1 : s i = 1 := by omega
    rw [ite_eq_right (show ¬ (i < σ i ∧ s i = 1 ∧ s (σ i) = 1) from fun h' => by have := h'.2.2; omega),
      ite_eq_right (show ¬ 2 ≤ s i by omega),
      ite_eq_right (show ¬ (σ i < i ∧ s (σ i) = 1 ∧ s i = 1) from fun h' => by have := h'.2.1; omega),
      ite_eq_left hb2, ha1, topRatio_one hb2]
    ring
  · have hb1 : s (σ i) = 1 := by omega
    rw [ite_eq_right (show ¬ (i < σ i ∧ s i = 1 ∧ s (σ i) = 1) from fun h' => by have := h'.2.1; omega),
      ite_eq_left ha2,
      ite_eq_right (show ¬ (σ i < i ∧ s (σ i) = 1 ∧ s i = 1) from fun h' => by have := h'.2.2; omega),
      ite_eq_right (show ¬ 2 ≤ s (σ i) by omega), hb1, topRatio_one ha2]
    ring
  · rw [ite_eq_right (show ¬ (i < σ i ∧ s i = 1 ∧ s (σ i) = 1) from fun h' => by have := h'.2.1; omega),
      ite_eq_left ha2,
      ite_eq_right (show ¬ (σ i < i ∧ s (σ i) = 1 ∧ s i = 1) from fun h' => by have := h'.2.1; omega),
      ite_eq_left hb2, zero_add, zero_add, topRatio_add ha2 hb2]

/-- **The weights of a matching add up to `μ(s)/2`.** -/
private theorem sum_eulerWeight {s : Fin n → ℕ} {k : ℕ} (hs : topWeight s = 2 * k) {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ matchings (fun i => decide (s i ≠ 0))) : ∑ i, eulerWeight s σ i = k := by
  obtain ⟨h1, h2⟩ := mem_matchings.mp hσ
  have hmov : ∀ i, σ i ≠ i ↔ s i ≠ 0 := fun i => by rw [h2 i]; simp
  have hmov' : ∀ i, s (σ i) ≠ 0 ↔ s i ≠ 0 := fun i => by rw [← hmov, ← hmov, h1, ne_comm]
  -- the pairs
  have hpair : ∀ i, 2 * (eulerWeight s σ i + eulerWeight s σ (σ i)) =
      (if s i ≠ 0 then 2 * (s i : ℚ) - 1 else 0) + (if s (σ i) ≠ 0 then 2 * (s (σ i) : ℚ) - 1 else 0) := by
    intro i
    by_cases hi : s i = 0
    · have hσi : σ i = i := by by_contra h'; exact (hmov i).mp h' hi
      have h0 : eulerWeight s σ i = 0 := by
        unfold eulerWeight
        rw [ite_eq_right (show ¬ (i < σ i ∧ s i = 1 ∧ s (σ i) = 1) from fun h' => by have := h'.2.1; omega),
          ite_eq_right (show ¬ 2 ≤ s i by omega), add_zero]
      rw [hσi, h0, ite_eq_right (show ¬ s i ≠ 0 from fun h' => h' hi)]
      norm_num
    · have hb : s (σ i) ≠ 0 := (hmov' i).mpr hi
      rw [eulerWeight_add h1 ((hmov i).mpr hi) hi hb, ite_eq_left hi, ite_eq_left hb]
      ring
  -- the top weight
  have htop : ((topWeight s : ℕ) : ℚ) = ∑ i, if s i ≠ 0 then 2 * (s i : ℚ) - 1 else 0 := by
    unfold topWeight
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : s i = 0
    · rw [hi, ite_eq_right (show ¬ (0 : ℕ) ≠ 0 from fun h' => h' rfl)]; simp
    · rw [ite_eq_left hi, Nat.cast_sub (by omega), show min (s i) 1 = 1 by omega]
      push_cast
      ring
  have hsum : 4 * ∑ i, eulerWeight s σ i = 4 * k := by
    calc 4 * ∑ i, eulerWeight s σ i = 2 * (∑ i, eulerWeight s σ i + ∑ i, eulerWeight s σ (σ i)) := by
          rw [Equiv.sum_comp σ (eulerWeight s σ)]; ring
      _ = ∑ i, 2 * (eulerWeight s σ i + eulerWeight s σ (σ i)) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
      _ = ∑ i, ((if s i ≠ 0 then 2 * (s i : ℚ) - 1 else 0) +
            (if s (σ i) ≠ 0 then 2 * (s (σ i) : ℚ) - 1 else 0)) := Finset.sum_congr rfl fun i _ => hpair i
      _ = (∑ i, (if s i ≠ 0 then 2 * (s i : ℚ) - 1 else 0)) +
            ∑ i, (if s (σ i) ≠ 0 then 2 * (s (σ i) : ℚ) - 1 else 0) := Finset.sum_add_distrib
      _ = 2 * (topWeight s : ℚ) := by
          rw [Equiv.sum_comp σ (fun i => if s i ≠ 0 then 2 * (s i : ℚ) - 1 else 0), ← htop]; ring
      _ = 4 * k := by rw [hs]; push_cast; ring
  linarith

/-- **The Euler identity** for the top part: if `c i j = c j i` and `μ(s) = 2k`, the right side of the top recursion
(`nilPow_succ_top`), applied to `topFam`, is `k · topFam s`. -/
theorem euler_topFam (h : WickAxioms der c p q) (hc : ∀ i j, c i j = c j i) {k : ℕ} {s : Fin n → ℕ}
    (hs : topWeight s = 2 * k) :
    (∑ i, ∑ j, if i < j ∧ s i = 1 ∧ s j = 1 then
        -p * c i j * topFam der c p q (Function.update (Function.update s i 0) j 0) else 0) +
      (∑ i, if 2 ≤ s i then -q * der i (topFam der c p q (Function.update s i (s i - 1))) else 0) =
      (k : A) * topFam der c p q s := by
  -- both kinds of terms are sums over the matchings of `s`
  have e1 : ∀ i j, (if i < j ∧ s i = 1 ∧ s j = 1 then
      -p * c i j * topFam der c p q (Function.update (Function.update s i 0) j 0) else 0) =
      ∑ σ ∈ matchings (fun k => decide (s k ≠ 0)),
        if i < j ∧ s i = 1 ∧ s j = 1 ∧ σ i = j then matchProd (topPair der c p q s) σ else 0 := by
    intro i j
    by_cases hij : i < j ∧ s i = 1 ∧ s j = 1
    · rw [ite_eq_left hij, topFam_pair h hc hij.1 hij.2.1 hij.2.2]
      refine Finset.sum_congr rfl fun σ _ => ?_
      by_cases hσ : σ i = j
      · rw [ite_eq_left hσ, ite_eq_left ⟨hij.1, hij.2.1, hij.2.2, hσ⟩]
      · rw [ite_eq_right hσ, ite_eq_right fun h' => hσ h'.2.2.2]
    · rw [ite_eq_right hij]
      exact (Finset.sum_eq_zero fun σ _ => ite_eq_right fun h' => hij ⟨h'.1, h'.2.1, h'.2.2.1⟩).symm
  have e2 : ∀ i, (if 2 ≤ s i then -q * der i (topFam der c p q (Function.update s i (s i - 1))) else 0) =
      ∑ σ ∈ matchings (fun k => decide (s k ≠ 0)), if 2 ≤ s i then
        algebraMap ℚ A (topRatio (s i) (s (σ i))) * matchProd (topPair der c p q s) σ else 0 := by
    intro i
    by_cases hi : 2 ≤ s i
    · rw [ite_eq_left hi, topFam_deriv h hc hi]
      exact Finset.sum_congr rfl fun σ _ => (ite_eq_left hi).symm
    · rw [ite_eq_right hi]
      exact (Finset.sum_eq_zero fun σ _ => ite_eq_right hi).symm
  -- for each matching, the weights add up to `k`
  have hper : ∀ σ ∈ matchings (fun k => decide (s k ≠ 0)),
      ((∑ i, ∑ j, if i < j ∧ s i = 1 ∧ s j = 1 ∧ σ i = j then matchProd (topPair der c p q s) σ else 0) +
        ∑ i, if 2 ≤ s i then
          algebraMap ℚ A (topRatio (s i) (s (σ i))) * matchProd (topPair der c p q s) σ else 0) =
        (k : A) * matchProd (topPair der c p q s) σ := by
    intro σ hσ
    have h3 : ∀ i, (∑ j, if i < j ∧ s i = 1 ∧ s j = 1 ∧ σ i = j then matchProd (topPair der c p q s) σ else 0) =
        algebraMap ℚ A (if i < σ i ∧ s i = 1 ∧ s (σ i) = 1 then 1 else 0) * matchProd (topPair der c p q s) σ := by
      intro i
      rw [Finset.sum_eq_single (σ i)]
      · by_cases hi : i < σ i ∧ s i = 1 ∧ s (σ i) = 1
        · rw [ite_eq_left ⟨hi.1, hi.2.1, hi.2.2, rfl⟩, ite_eq_left hi, map_one, one_mul]
        · rw [ite_eq_right fun h' => hi ⟨h'.1, h'.2.1, h'.2.2.1⟩, ite_eq_right hi, map_zero, zero_mul]
      · intro j _ hj
        exact ite_eq_right fun h' => hj h'.2.2.2.symm
      · intro h'
        exact absurd (Finset.mem_univ _) h'
    have h4 : ∀ i, (if 2 ≤ s i then
        algebraMap ℚ A (topRatio (s i) (s (σ i))) * matchProd (topPair der c p q s) σ else 0) =
        algebraMap ℚ A (if 2 ≤ s i then topRatio (s i) (s (σ i)) else 0) * matchProd (topPair der c p q s) σ := by
      intro i
      by_cases hi : 2 ≤ s i
      · rw [ite_eq_left hi, ite_eq_left hi]
      · rw [ite_eq_right hi, ite_eq_right hi, map_zero, zero_mul]
    rw [Finset.sum_congr rfl fun i _ => h3 i, Finset.sum_congr rfl fun i _ => h4 i, ← Finset.sum_mul,
      ← Finset.sum_mul, ← add_mul, ← map_sum, ← map_sum, ← map_add, ← Finset.sum_add_distrib]
    have h5 := sum_eulerWeight hs hσ
    unfold eulerWeight at h5
    rw [h5, map_natCast]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => e1 i j,
    Finset.sum_congr rfl fun i _ => e2 i, topFam_eq_sum h hc s, Finset.mul_sum, ← Finset.sum_congr rfl hper,
    Finset.sum_add_distrib]
  -- exchange the sums over the points and over the matchings
  congr 1
  · calc (∑ i, ∑ j, ∑ σ ∈ matchings (fun k => decide (s k ≠ 0)),
          if i < j ∧ s i = 1 ∧ s j = 1 ∧ σ i = j then matchProd (topPair der c p q s) σ else 0) =
        ∑ i, ∑ σ ∈ matchings (fun k => decide (s k ≠ 0)), ∑ j,
          if i < j ∧ s i = 1 ∧ s j = 1 ∧ σ i = j then matchProd (topPair der c p q s) σ else 0 :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  · exact Finset.sum_comm

/-- **The closed form of the top part**: if `c i j = c j i` and `μ(s) = 2k`, then `nilPow k s = k! · topFam s`. -/
theorem nilPow_eq_topFam (h : WickAxioms der c p q) (hc : ∀ i j, c i j = c j i) {k : ℕ} {s : Fin n → ℕ}
    (hs : topWeight s = 2 * k) : nilPow der c p q k s = (k.factorial : A) * topFam der c p q s := by
  induction k generalizing s with
  | zero =>
    have hs0 : ∀ i, s i = 0 := fun i => by
      have : 2 * s i - min (s i) 1 ≤ topWeight s :=
        Finset.single_le_sum (f := fun j => 2 * s j - min (s j) 1) (fun j _ => Nat.zero_le _)
          (Finset.mem_univ i)
      omega
    rw [Nat.factorial_zero, Nat.cast_one, one_mul, topFam, haf_of_false _ fun i => by simp [hs0 i]]
    change (if s = 0 then 1 else 0) = 1
    rw [ite_eq_left (show s = 0 from funext hs0)]
  | succ k ih =>
    rw [nilPow_succ_top h (by rw [hs]; ring)]
    have e1 : ∀ i j, (if i < j ∧ s i = 1 ∧ s j = 1 then
        -p * c i j * nilPow der c p q k (Function.update (Function.update s i 0) j 0) else 0) =
        (k.factorial : A) * (if i < j ∧ s i = 1 ∧ s j = 1 then
          -p * c i j * topFam der c p q (Function.update (Function.update s i 0) j 0) else 0) := by
      intro i j
      by_cases hij : i < j ∧ s i = 1 ∧ s j = 1
      · have h1 := topWeight_update_one s i hij.2.1
        have h2 := topWeight_update_one (Function.update s i 0) j
          (by rw [Function.update_of_ne (ne_of_gt hij.1)]; exact hij.2.2)
        rw [ite_eq_left hij, ite_eq_left hij, ih (by omega)]
        ring
      · rw [ite_eq_right hij, ite_eq_right hij, mul_zero]
    have e2 : ∀ i, (if 2 ≤ s i then -q * der i (nilPow der c p q k (Function.update s i (s i - 1))) else 0) =
        (k.factorial : A) * (if 2 ≤ s i then
          -q * der i (topFam der c p q (Function.update s i (s i - 1))) else 0) := by
      intro i
      by_cases hi : 2 ≤ s i
      · have h1 := topWeight_update_two s i hi
        rw [ite_eq_left hi, ite_eq_left hi, ih (by omega), ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
        ring
      · rw [ite_eq_right hi, ite_eq_right hi, mul_zero]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => e1 i j,
      Finset.sum_congr rfl fun i _ => e2 i]
    -- the induction hypothesis and the Euler identity
    simp only [← Finset.mul_sum]
    rw [← mul_add, euler_topFam h hc hs, Nat.factorial_succ, Nat.cast_mul]
    push_cast
    ring

end ClosedForm

end W1Infinity
