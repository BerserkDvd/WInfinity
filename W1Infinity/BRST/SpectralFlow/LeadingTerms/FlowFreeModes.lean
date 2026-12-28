module

public import W1Infinity.BRST.SpectralFlow.LeadingTerms.FlowLetters
public import W1Infinity.BRST.SpectralFlow.Reduction.FlowRanks

import Mathlib.Tactic.Ring

/-!
# The free letters of the creation operators without a partner

Let `g(0) ≤ g(1) ≤ ⋯ ≤ g(n-1)` be the flow of the Drinfeld–Sokolov reduction, `μ_i = g(i+1) - g(i)`, and
`γ_i = g(i) + i`. Let `i < n - 1` be a row of the block, and let `s` be a row whose column is at most `i`. The
commutator of the differential with the creation operator `Ê_is₍₋ₖ₎` is, up to a sign and up to terms of lower rank, the
ghost `c^{s,i+1}` in the mode `-k + μ_i`. This is a creation operator only for `k > μ_i`. For `Ê_aj₍₋ₖ₎` with `a ∈ I`
and `1 ≤ j ≤ q` it is the ghost `c^{j-1,a}` in the mode `-k` (`FlowRanks`). So the creation operators outside of
`𝔤𝔩(M|L)` that are not paired with a creation operator of a ghost are

* `Ê_is₍₋ₖ₎` for the rows `i` of the block and the rows `s` whose column is at most `i`, with `1 ≤ k ≤ μ_i` for
  `i < n - 1`, and with `k ≥ 1` for `i = n - 1`,
* `Ê_{a,0}₍₋ₖ₎` for `a ∈ I` and `k ≥ 1`.

This file assigns to these operators the letters `t_s₍₋ᵢ₎`, `x_a₍₋ᵢ₎`, `y_a₍₋ᵢ₎` of `FlowLetters`.

* `IsFreeMode g i m`: the modes `m = -k` in the first case.
* `flowFree g x m`: **the free letter** of the operator `Ê_x₍ₘ₎`, if it is not paired. For `Ê_is₍₋ₖ₎` with two rows of
  the block it is `t_s` in the mode `-(γ_i - γ_s + k)`. For `Ê_ia₍₋ₖ₎`, `a ∈ I`, it is `x_a` in the mode
  `-(γ_i + k + 1)`. For `Ê_{a,0}₍₋ₖ₎` it is `y_a` in the mode `-k`.
* `flowFree_inj`, `flowFree_mem`, `exists_flowFree`: **this is a bijection onto the set `flowModes`** of the letters for
  the line spaces with a flow. It preserves the parities and the weights (`flowFree_spec`, `flowFree_deg`).
* `flowFree_eq_none_iff`: the operators without a free letter are the paired ones.
* `linComb_flowFree`: the bijection is compatible with the action of `𝔤𝔩(M|L)`. The hatted currents `Ê_ia` transform
  like the letters `x_a`, the `Ê_{a,0}` like the `y_a`, and the `Ê_is` for two rows of the block are invariant.

*Why this is a bijection.* The numbers `w = γ_i + k` for `1 ≤ k ≤ μ_i` are the numbers strictly between `γ_i` and
`γ_{i+1}`, and for `i = n - 1` they are all numbers larger than `γ_{n-1}`. So the pairs `(i, k)` with `i ≥ s` correspond
to the numbers `w > γ_s` that are not one of the numbers `γ_r` (`exists_isFreeMode`). The letter `t_s` has the mode
`-(w - γ_s)`, and the letter `x_a` has the mode `-(w + 1)`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE CosetBound

/-! ### The modes without a partner -/

section Modes

variable {I : Type*} {n : ℕ} {p : I → Parity} {q : Fin n} {g : Fin n → ℕ}

/-- **The creation modes without a partner** for the hatted currents `Ê_is` with a row `i` of the block: the modes
`m < 0` with `m + g(i+1) - g(i) ≥ 0`, and all modes `m < 0` for the last row `i = n - 1`. -/
def IsFreeMode (g : Fin n → ℕ) (i : Fin n) (m : ℤ) : Prop :=
  m < 0 ∧ ∀ h : (i : ℕ) + 1 < n, 0 ≤ m + ((g ⟨i + 1, h⟩ : ℤ) - g i)

/-- For a mode `m` without a partner the number `γ_i - m` lies between `γ_i` and the next of the numbers `γ_r`. -/
private theorem IsFreeMode.lt (hg : Monotone g) {i : Fin n} {m : ℤ} (h : IsFreeMode g i m) {r : Fin n} (hr : i < r) :
    (g i + i : ℤ) - m < g r + r := by
  have h1 : (i : ℕ) + 1 ≤ r := hr
  have h2 := h.2 (h1.trans_lt r.2)
  have h3 : g ⟨i + 1, h1.trans_lt r.2⟩ ≤ g r := hg h1
  omega

/-- For a mode `m` without a partner the number `γ_i - m` is not one of the numbers `γ_r`. -/
private theorem IsFreeMode.ne (hg : Monotone g) {i : Fin n} {m : ℤ} (h : IsFreeMode g i m) (r : Fin n) :
    (g i + i : ℤ) - m ≠ g r + r := by
  rcases lt_or_ge i r with hr | hr
  · exact (h.lt hg hr).ne
  · have h1 : (r : ℕ) ≤ i := hr
    have h2 := hg hr
    have h3 := h.1
    omega

/-- **The numbers `γ_i - m`** for the modes without a partner run through all numbers larger than `γ_s` that are not one
of the numbers `γ_r`. -/
private theorem exists_isFreeMode {s : Fin n} {w : ℤ} (hs : (g s + s : ℤ) < w) (hw : ∀ r : Fin n, w ≠ g r + r) :
    ∃ i, s ≤ i ∧ ∃ m, IsFreeMode g i m ∧ (g i + i : ℤ) - m = w := by
  classical
  -- the largest `i ≥ s` with `γ_i < w`
  obtain ⟨i, hi, hmax⟩ := (Finset.univ.filter fun i : Fin n => (g i + i : ℤ) < w).exists_max_image id
    ⟨s, by simpa using hs⟩
  have hi' : (g i + i : ℤ) < w := by simpa using hi
  refine ⟨i, hmax s (by simpa using hs), (g i + i : ℤ) - w, ⟨by omega, fun h => ?_⟩, by ring⟩
  have h1 : ¬((g ⟨i + 1, h⟩ + (i + 1 : ℕ) : ℤ) < w) := fun h1 => by
    have h2 : (⟨i + 1, h⟩ : Fin n) ≤ i := hmax ⟨i + 1, h⟩ (by simpa using h1)
    exact absurd h2 (not_le.mpr (Nat.lt_succ_self i))
  have h2 := hw ⟨i + 1, h⟩
  push_cast at h1
  dsimp only at h2
  push_cast at h2
  omega

/-- The numbers `γ_i - m` determine the row and the mode. -/
private theorem IsFreeMode.inj (hg : Monotone g) {i i' : Fin n} {m m' : ℤ} (h : IsFreeMode g i m)
    (h' : IsFreeMode g i' m') (e : (g i + i : ℤ) - m = (g i' + i' : ℤ) - m') : i = i' ∧ m = m' := by
  have h1 := h.1
  have h2 := h'.1
  rcases lt_trichotomy i i' with hr | rfl | hr
  · have := h.lt hg hr; omega
  · exact ⟨rfl, by omega⟩
  · have := h'.lt hg hr; omega

open Classical in
/-- **The free letter that belongs to a creation operator** `Ê_x₍ₘ₎` without a partner. Let `γ_i = g(i) + i`. For
`Ê_is₍ₘ₎` with two rows of the block the letter is `t_s` in the mode `m - γ_i + γ_s`. For `Ê_ia₍ₘ₎`, `a ∈ I`, it is
`x_a` in the mode `m - γ_i - 1`, and for `Ê_{a,0}₍ₘ₎` it is `y_a` in the mode `m`. There is no letter for the operators
with a partner and for the currents of `𝔤𝔩(M|L)`. -/
def flowFree (g : Fin n → ℕ) : Row n I × Row n I → ℤ → Option ((Fin n ⊕ (I ⊕ I)) × ℤ)
  | (.inl i, .inl s), m => if IsFreeMode g i m then some (.inl s, m - (g i + i) + (g s + s)) else none
  | (.inl i, .inr a), m => if IsFreeMode g i m then some (.inr (.inl a), m - (g i + i) - 1) else none
  | (.inr a, .inl j), m => if m < 0 ∧ (j : ℕ) = 0 then some (.inr (.inr a), m) else none
  | (.inr _, .inr _), _ => none

/-- The three kinds of operators with a free letter. -/
private theorem of_flowFree {x : Row n I × Row n I} {m : ℤ} {y : (Fin n ⊕ (I ⊕ I)) × ℤ} (h : flowFree g x m = some y) :
    (∃ i s, x = (.inl i, .inl s) ∧ IsFreeMode g i m ∧ y = (.inl s, m - (g i + i) + (g s + s))) ∨
      (∃ i a, x = (.inl i, .inr a) ∧ IsFreeMode g i m ∧ y = (.inr (.inl a), m - (g i + i) - 1)) ∨
        ∃ a j, x = (.inr a, .inl j) ∧ m < 0 ∧ (j : ℕ) = 0 ∧ y = (.inr (.inr a), m) := by
  obtain ⟨i | a, j | b⟩ := x <;> simp only [flowFree] at h
  · split_ifs at h with h1
    exact Or.inl ⟨i, j, rfl, h1, (Option.some_injective _ h).symm⟩
  · split_ifs at h with h1
    exact Or.inr (Or.inl ⟨i, b, rfl, h1, (Option.some_injective _ h).symm⟩)
  · split_ifs at h with h1
    exact Or.inr (Or.inr ⟨a, j, rfl, h1.1, h1.2, (Option.some_injective _ h).symm⟩)
  · exact absurd h (Option.some_ne_none _).symm

/-- The operators with a free letter are creation operators, and the free letter has the parity of the hatted current.
-/
theorem flowFree_spec {x : Row n I × Row n I} {m : ℤ} {y : (Fin n ⊕ (I ⊕ I)) × ℤ} (h : flowFree g x m = some y) :
    m < 0 ∧ linePar n p y.1 = rowParity p x.1 + rowParity p x.2 := by
  obtain ⟨i, s, rfl, h1, rfl⟩ | ⟨i, a, rfl, h1, rfl⟩ | ⟨a, j, rfl, h1, -, rfl⟩ := of_flowFree h
  · exact ⟨h1.1, rfl⟩
  · exact ⟨h1.1, rfl⟩
  · exact ⟨h1, (Parity.add_even _).symm⟩

/-- **The free letters have the weights of the hatted currents.** -/
theorem flowFree_deg (hg : IsFlowShape q g) {x : Row n I × Row n I} {m : ℤ} {y : (Fin n ⊕ (I ⊕ I)) × ℤ}
    (h : flowFree g x m = some y) : flowFreeDeg I g q y.1 y.2 = rowGap I g x.1 - rowGap I g x.2 - m := by
  obtain ⟨i, s, rfl, h1, rfl⟩ | ⟨i, a, rfl, h1, rfl⟩ | ⟨a, j, rfl, h1, h2, rfl⟩ := of_flowFree h
  · simp only [flowFreeDeg, rowGap, Sum.elim_inl]
    ring
  · simp only [flowFreeDeg, rowGap, Sum.elim_inl, Sum.elim_inr]
    ring
  · have h3 := hg.const j (Fin.le_def.mpr (h2.le.trans (Nat.zero_le _)))
    simp only [flowFreeDeg, rowGap, Sum.elim_inl, Sum.elim_inr, h2, h3]
    push_cast
    ring

/-- **Different operators have different free letters.** -/
theorem flowFree_inj (hg : Monotone g) {x x' : Row n I × Row n I} {m m' : ℤ} {y : (Fin n ⊕ (I ⊕ I)) × ℤ}
    (h : flowFree g x m = some y) (h' : flowFree g x' m' = some y) : x = x' ∧ m = m' := by
  obtain ⟨i, s, rfl, h1, rfl⟩ | ⟨i, a, rfl, h1, rfl⟩ | ⟨a, j, rfl, h1, h2, rfl⟩ := of_flowFree h <;>
    obtain ⟨i', s', rfl, h1', e⟩ | ⟨i', a', rfl, h1', e⟩ | ⟨a', j', rfl, h1', h2', e⟩ := of_flowFree h' <;>
      simp only [Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and] at e
  · obtain ⟨rfl, e⟩ := e
    obtain ⟨rfl, rfl⟩ := h1.inj hg h1' (by omega)
    exact ⟨rfl, rfl⟩
  · obtain ⟨rfl, e⟩ := e
    obtain ⟨rfl, rfl⟩ := h1.inj hg h1' (by omega)
    exact ⟨rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := e
    exact ⟨by rw [Fin.ext (h2.trans h2'.symm)], rfl⟩

/-- The free letters that belong to hatted currents of `𝔭` are elements of `flowModes`. -/
theorem flowFree_mem (hg : IsFlowShape q g) {x : Neg I q} {m : ℤ} {y : (Fin n ⊕ (I ⊕ I)) × ℤ}
    (h : flowFree g x.1 m = some y) : y ∈ flowModes I g q := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨i, s, rfl, h1, rfl⟩ | ⟨i, a, rfl, h1, rfl⟩ | ⟨a, j, rfl, h1, -, rfl⟩ := of_flowFree h
  · have h2 : (s : ℕ) ≤ i := by
      change ((s : ℕ) : ℤ) - ((i : ℕ) : ℤ) ≤ 0 at hx
      omega
    have h3 := hg.mono (Fin.le_def.mpr h2)
    have h4 := h1.1
    refine ⟨by dsimp only; omega, fun r => ?_⟩
    have h5 := h1.ne hg.mono r
    dsimp only
    omega
  · have h2 : (q : ℕ) ≤ i := by
      change ((q : ℕ) : ℤ) - ((i : ℕ) : ℤ) ≤ 0 at hx
      omega
    have h3 := hg.mono (Fin.le_def.mpr h2)
    have h4 := h1.1
    refine ⟨by dsimp only; omega, by dsimp only; omega, fun r => ?_⟩
    have h5 := h1.ne hg.mono r
    dsimp only
    omega
  · exact ⟨h1, trivial⟩

/-- **Every element of `flowModes` is the free letter of an operator** `Ê_x₍ₘ₎` with `x ∈ 𝔭`. -/
theorem exists_flowFree {y : (Fin n ⊕ (I ⊕ I)) × ℤ} (hy : y ∈ flowModes I g q) :
    ∃ (x : Neg I q) (m : ℤ), flowFree g x.1 m = some y := by
  obtain ⟨s | a | a, m⟩ := y
  · obtain ⟨hm, h⟩ := hy
    dsimp only at hm
    obtain ⟨i, hi, m', h1, h2⟩ := exists_isFreeMode (g := g) (s := s) (w := (g s + s : ℤ) - m) (by omega)
      fun r => h r
    refine ⟨⟨(.inl i, .inl s), ?_⟩, m', ?_⟩
    · change ((s : ℕ) : ℤ) - ((i : ℕ) : ℤ) ≤ 0
      have : (s : ℕ) ≤ i := hi
      omega
    · refine (ite_eq_left h1).trans (congrArg some (Prod.ext rfl ?_))
      dsimp only
      omega
  · obtain ⟨hm, h, h'⟩ := hy
    dsimp only at hm h h'
    obtain ⟨i, hi, m', h1, h2⟩ := exists_isFreeMode (g := g) h h'
    refine ⟨⟨(.inl i, .inr a), ?_⟩, m', ?_⟩
    · change ((q : ℕ) : ℤ) - ((i : ℕ) : ℤ) ≤ 0
      have : (q : ℕ) ≤ i := hi
      omega
    · refine (ite_eq_left h1).trans (congrArg some (Prod.ext rfl ?_))
      dsimp only
      omega
  · have hn : 0 < n := by have := q.2; omega
    refine ⟨⟨(.inr a, .inl ⟨0, hn⟩), ?_⟩, m, ite_eq_left ⟨hy.1, rfl⟩⟩
    change ((0 : ℕ) : ℤ) - ((q : ℕ) : ℤ) ≤ 0
    omega

/-- **The operators without a free letter** are those with a partner, for the hatted currents outside of `𝔤𝔩(M|L)`: the
hatted current has a ghost `partner x`, and the shifted mode is negative. -/
theorem flowFree_eq_none_iff {x : Neg I q} (hx : negKind q x ≠ 0) {m : ℤ} (hm : m < 0) :
    flowFree g x.1 m = none ↔ ∃ c, partner I q x = some c ∧ m + pairShift I q g x < 0 := by
  obtain ⟨⟨i | a, s⟩, h⟩ := x
  · have h1 : flowFree g ((.inl i : Row n I), s) m = none ↔ ¬IsFreeMode g i m := by
      rcases s with s | a <;> simp only [flowFree] <;> split_ifs with h1 <;> simp [h1]
    rw [h1, IsFreeMode, not_and]
    by_cases hi : (i : ℕ) + 1 < n
    · have h2 : pairShift I q g ⟨(.inl i, s), h⟩ = (g ⟨i + 1, hi⟩ : ℤ) - g i := dite_eq_left hi
      rw [h2]
      refine ⟨fun h3 => ⟨_, dite_eq_left hi, ?_⟩, fun ⟨c, _, h3⟩ _ h4 => absurd (h4 hi) (not_le.mpr h3)⟩
      by_contra h4
      exact h3 hm fun _ => not_lt.mp h4
    · refine ⟨fun h3 => absurd (fun h4 => absurd h4 hi) (h3 hm), fun ⟨c, hc, _⟩ => ?_⟩
      exact absurd (hc.symm.trans (dite_eq_right hi)) (Option.some_ne_none _)
  · rcases s with j | b
    · have h1 : flowFree g ((.inr a : Row n I), .inl j) m = none ↔ 0 < (j : ℕ) := by
        simp only [flowFree]
        split_ifs with h1
        · simp [h1.2]
        · simp only [true_iff]
          omega
      rw [h1]
      refine ⟨fun h3 => ⟨_, dite_eq_left h3, ?_⟩, fun ⟨c, hc, _⟩ => ?_⟩
      · change m + 0 < 0
        rwa [add_zero]
      · by_contra h3
        exact absurd (hc.symm.trans (dite_eq_right h3)) (Option.some_ne_none _)
    · exact absurd ((negKind_eq_zero q).mpr ⟨rfl, rfl⟩) hx

end Modes

/-! ### The action of `𝔤𝔩(M|L)` -/

section Action

variable {K : Type*} [Field K] {I : Type*} [DecidableEq I] {n : ℕ} {p : I → Parity} {g : Fin n → ℕ}

/-- **The action of `𝔤𝔩(M|L)` on the free letters** is given by the bracket with the matrix units `E_ab`, `a, b ∈ I`:
the free letters of the operators `Ê_c₍ₘ₎` in the bracket of `E_ab` with `Ê_y₍ₘ₎` are the letters in the image of the
free letter of `Ê_y₍ₘ₎` under `E_ab`. This is stated for a function `O` on the free letters. -/
theorem linComb_flowFree [Fintype I] {q : Fin n} (Ψ : K) {M : Type*} [AddCommGroup M] [Module K M]
    (O : (Fin n ⊕ (I ⊕ I)) × ℤ → M) {x : I × I} {X : Neg I q} (hX : X.1 = (.inr x.1, .inr x.2)) (y : Neg I q) (m : ℤ) :
    Finsupp.linearCombination K (fun c : Neg I q => (flowFree g c.1 m).elim 0 O) ((negOPE p q Ψ).lin X y) =
      (flowFree g y.1 m).elim 0 fun w =>
        Finsupp.linearCombination K (fun c => O (c, w.2)) (lineAct K n p x w.1) := by
  rw [linComb_negOPE p q Ψ X y fun c => (flowFree g c m).elim 0 O, hX]
  obtain ⟨⟨r, s⟩, hy⟩ := y
  dsimp only
  rcases r with i | c <;> rcases s with j | e
  · -- the letters `t_s` are invariant
    rw [ite_eq_right (by simp), ite_eq_right (by simp), smul_zero, sub_zero]
    simp only [flowFree]
    split_ifs
    · exact (map_zero _).symm
    · rfl
  · -- the letters `x_e`
    rw [ite_eq_right (by simp), zero_sub]
    simp only [flowFree]
    by_cases hm : IsFreeMode g i m
    · rw [ite_eq_left hm, ite_eq_left hm]
      change _ = Finsupp.linearCombination K _ (if x.1 = e then _ else (0 : (Fin n ⊕ (I ⊕ I)) →₀ K))
      by_cases h : x.1 = e
      · subst h
        rw [ite_eq_left rfl, ite_eq_left rfl, map_smul, Finsupp.linearCombination_single, one_smul, neg_smul]
        rfl
      · rw [ite_eq_right h, ite_eq_right (fun h' => h (Sum.inr_injective h').symm), map_zero, smul_zero,
          _root_.neg_zero]
    · rw [ite_eq_right hm, ite_eq_right hm, Option.elim_none, Option.elim_none, ite_self, smul_zero, _root_.neg_zero]
  · -- the letters `y_c`
    rw [ite_eq_right (c := (.inl j : Row n I) = _) (by simp), smul_zero, sub_zero]
    simp only [flowFree]
    by_cases hm : m < 0 ∧ (j : ℕ) = 0
    · rw [ite_eq_left hm, ite_eq_left hm]
      change _ = Finsupp.linearCombination K _ (if x.2 = c then _ else (0 : (Fin n ⊕ (I ⊕ I)) →₀ K))
      by_cases h : x.2 = c
      · subst h
        rw [ite_eq_left rfl, ite_eq_left rfl, Finsupp.linearCombination_single, one_smul]
        rfl
      · rw [ite_eq_right h, ite_eq_right (fun h' => h (Sum.inr_injective h')), map_zero]
    · rw [ite_eq_right hm, ite_eq_right hm, Option.elim_none, Option.elim_none, ite_self]
  · -- the currents of `𝔤𝔩(M|L)`
    change (if _ then (0 : M) else 0) - _ • (if _ then (0 : M) else 0) = 0
    rw [ite_self, ite_self, smul_zero, sub_zero]

end Action

end W1Infinity.BRST.Hook
