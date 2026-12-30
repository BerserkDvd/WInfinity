module

public import VertexAlgebraTools.Series.RationalFunctions
public import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Involutions and their Wick contraction weights

Wick's theorem expands a product `J(z₁) ⋯ J(zₙ)` of free fields with the two-point function `c/(z - w)²` as a sum over
contractions, that is, over the sets of disjoint pairs of the points `z₁, …, zₙ`. This file defines the index set of
such a sum and the product of the factors `c/(zᵢ - zⱼ)²` that belong to the pairs.

A set of disjoint pairs is described by the permutation `σ` that exchanges the two points of every pair and fixes all
other points. So the sets of disjoint pairs of `n` points are the same as the involutions, the permutations `σ` with
`σ² = 1`.

* `matchingSet S` is the set of the involutions of `n` points that fix all points outside the subset `S`. The pairs
  consist of points of `S`, but not every point of `S` must belong to a pair. The identity belongs to `matchingSet S`
  and stands for the empty set of pairs (`one_mem_matchingSet`).
* `matchingCoeff S c σ` is the weight of `σ`, the product of the factors `c/(zᵢ - zⱼ)²` over the pairs `i < j = σ(i)`
  with `i ∈ S`. It is an element of the ring of functions of `n` distinct points over a commutative ring `𝕜`, with
  `c ∈ 𝕜` (`ConfigRing` in `VertexAlgebraTools.Series.RationalFunctions`).

Wick's theorem itself is not proved here. For the correlators of a current it is `cor_current` in
`VertexAlgebraTools.Correlators.Wick`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Fock

open VertexAlgebraTools

variable {n : ℕ} {𝕜 : Type*} [CommRing 𝕜]

/-- The finite set of the permutations `σ` of `n` points with `σ² = 1` that fix all points outside the subset `S`. They
correspond to the sets of disjoint pairs of points of `S`: the permutation exchanges the two points of every pair
and fixes all other points. -/
def matchingSet (S : Finset (Fin n)) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun σ => σ * σ = 1 ∧ ∀ i : Fin n, i ∉ S → σ i = i

theorem mem_matchingSet {S : Finset (Fin n)} {σ : Equiv.Perm (Fin n)} :
    σ ∈ matchingSet S ↔ σ * σ = 1 ∧ ∀ i : Fin n, i ∉ S → σ i = i := by
  simp [matchingSet]

/-- The identity belongs to `matchingSet S` for every set `S` of points. It stands for the empty set of pairs. -/
theorem one_mem_matchingSet (S : Finset (Fin n)) : (1 : Equiv.Perm (Fin n)) ∈ matchingSet S := by
  simp [matchingSet]

/-- The weight of an involution `σ` in Wick's theorem for a field with the two-point function `c/(z - w)²`: the product
of the factors `c/(zᵢ - zⱼ)²` over all pairs `i < j = σ(i)` with `i ∈ S`. It is a function of `n` distinct points
`z₁, …, zₙ` over the commutative ring `𝕜`, with `c ∈ 𝕜`. -/
def matchingCoeff (S : Finset (Fin n)) (c : 𝕜) (σ : Equiv.Perm (Fin n)) : ConfigRing n 𝕜 :=
  ∏ i ∈ S.filter (fun i => i < σ i), c • (ConfigRing.invDiff0 (𝕜 := 𝕜) i (σ i) ^ 2)

end W1Infinity.Fock
