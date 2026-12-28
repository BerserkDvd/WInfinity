module

public import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Moving an adjacent pair to the first two positions
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Fock

/-- Explicit bijection `adjPairEquiv L k hk : Fin (2 + (L - 2)) ≃ Fin L` sending
`0 ↦ k`, `1 ↦ k + 1`, and mapping the remaining `L - 2` slots bijectively to `Fin L \ {k, k+1}`. -/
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
