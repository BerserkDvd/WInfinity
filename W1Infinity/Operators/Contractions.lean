module

public import W1Infinity.Foundation.Configuration
public import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Involutions and their Wick contraction weights
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Fock

open W1Infinity.Configuration

variable {n : ℕ} {𝕜 : Type*} [CommRing 𝕜]

/-- The finite set of involutions (matchings) `σ ∈ S_n` supported inside `S : Finset (Fin n)`:
`σ * σ = 1` and `σ i = i` for all `i ∉ S`. -/
def matchingSet (S : Finset (Fin n)) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun σ => σ * σ = 1 ∧ ∀ i : Fin n, i ∉ S → σ i = i

theorem mem_matchingSet {S : Finset (Fin n)} {σ : Equiv.Perm (Fin n)} :
    σ ∈ matchingSet S ↔ σ * σ = 1 ∧ ∀ i : Fin n, i ∉ S → σ i = i := by
  simp [matchingSet]

theorem one_mem_matchingSet (S : Finset (Fin n)) : (1 : Equiv.Perm (Fin n)) ∈ matchingSet S := by
  simp [matchingSet]

/-- Configuration-ring Wick contraction factor of a matching `σ` on `S`:
$$\prod_{\substack{i \in S \\ i < \sigma(i)}} \frac{c}{(z_i - z_{\sigma(i)})^2}.$$ -/
def matchingCoeff (S : Finset (Fin n)) (c : 𝕜) (σ : Equiv.Perm (Fin n)) : ConfigRing n 𝕜 :=
  ∏ i ∈ S.filter (fun i => i < σ i), c • (ConfigRing.invDiff0 (𝕜 := 𝕜) i (σ i) ^ 2)

end W1Infinity.Fock
