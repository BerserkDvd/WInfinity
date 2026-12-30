module

public import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Moving an adjacent pair to the first two positions

Let `k` and `k + 1` be two neighbours among the numbers `0, 1, …, L - 1`, which label `L` free bosons. This file defines
one bijection.

* `adjPairEquiv L k hk` maps `2 + (L - 2)` positions to the `L` labels. It sends the positions `0` and `1` to `k` and
  `k + 1`, and the other positions to the other labels, in increasing order: the position `n` goes to `n - 2` if
  `2 ≤ n < k + 2`, and to `n` if `n ≥ k + 2`. The argument `hk` is the inequality `k + 1 < L`, which implies `L ≥ 2`.

The inverse bijection moves the bosons `k` and `k + 1` to the first two places. So the algebra of `L` bosons can be
written as the tensor product of the algebra of this pair and the algebra of the other `L - 2` bosons
(`W1Infinity.Construction.Pairs`). `W1Infinity.Construction.PairJets` and `W1Infinity.Construction.FixedRank` use the
bijection for polynomials in the modes of the bosons. The file itself contains no statement on bosons.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Fock

/-- The bijection from `2 + (L - 2)` positions to the labels `0, …, L - 1` of the bosons that sends the positions `0`
and `1` to `k` and `k + 1`, and the other positions to the other labels, in increasing order: the position `n` goes
to `n - 2` if `2 ≤ n < k + 2`, and to `n` if `n ≥ k + 2`. The argument `hk` is the inequality `k + 1 < L`. -/
def adjPairEquiv (L k : ℕ) (hk : k + 1 < L) : Fin (2 + (L - 2)) ≃ Fin L where
  toFun n :=
    if h0 : n.1 = 0 then ⟨k, by omega⟩
    else if h1 : n.1 = 1 then ⟨k + 1, hk⟩
    else if h2 : n.1 - 2 < k then ⟨n.1 - 2, by omega⟩
    else ⟨n.1, by have := n.isLt; omega⟩
  invFun i :=
    if h1 : i.1 < k then ⟨i.1 + 2, by omega⟩
    else if h2 : i.1 = k then ⟨0, by omega⟩
    else if h3 : i.1 = k + 1 then ⟨1, by omega⟩
    else ⟨i.1, by have := i.isLt; omega⟩
  left_inv n := by
    apply Fin.ext
    rcases n with ⟨n, hn⟩
    by_cases h0 : n = 0
    · subst h0; simp
    · by_cases h1 : n = 1
      · subst h1; simp
      · by_cases h2 : n - 2 < k
        · simp [h0, h1, h2]; omega
        · have hge1 : ¬(n < k) := by omega
          have hge2 : n ≠ k := by omega
          have hge3 : n ≠ k + 1 := by omega
          simp [h0, h1, h2, hge1, hge2, hge3]
  right_inv i := by
    apply Fin.ext
    rcases i with ⟨i, hi⟩
    by_cases h1 : i < k
    · have hne1 : i + 2 ≠ 1 := by omega
      simp [h1, hne1]
    · by_cases h2 : i = k
      · subst h2; simp
      · by_cases h3 : i = k + 1
        · subst h3; simp [h1]
        · have hne0 : i ≠ 0 := by omega
          have hne1 : i ≠ 1 := by omega
          have hnot : ¬(i - 2 < k) := by omega
          simp [h1, h2, h3, hne0, hne1, hnot]

end W1Infinity.Fock
