module

public import W1Infinity.Boxes.Flow.BiLegs

/-!
# Counting plane partitions with three legs by chains of horizontal strips

Let `g_0 ≤ ⋯ ≤ g_{n-1}` be natural numbers, and let `ν` be the Young diagram with the columns `g_{n-1}, …, g_0`
(`flowDiagram g`). Let `l` and `m` be Young diagrams. This file compares two sets.

* The finite chains `l = r_D, …, r_0 = s_0 ⊇ ⋯ ⊇ s_E = m` of horizontal strips for the gaps `γ_r = g_r + r`
  (`FlowChain (gaps g) l m D E`). They have the weight `∑_w w (|r_w| - |r_{w+1}|) + ∑_i (i + 1) (|s_i| - |s_{i+1}|)`.
* The plane partitions with the asymptotic Young diagrams `ν`, `l`, `mᵗ` in the directions 1, 2, 3.

The main statements are as follows. Let

    w_Λ = ∑_{(r,s) ∈ l} (r + 1 - n) + ∑_{(r,s) ∈ m} (r + n) - (overlap)

(`flowLegsWeight`), where a box that belongs to `k ≥ 2` of the three legs contributes `k - 1` to the overlap.

* `flowLegsWeight_le`: **the weight of every chain is at least `w_Λ`.**
* `card_flowChain_le`: **the number of the chains of the weight `w_Λ + d` with `(M, L) ∉ r_0` is at most the number of
  the plane partitions** with these asymptotic Young diagrams that do not contain the box `(L, M, M + n)` and have `d`
  boxes outside of the legs.

*Proof.* The chains are the two-sided chains for `G = gaps g` and `G' = ∅` (`FlowChain.toBiChain`). The diagram `ν` has
at most `n` columns. So these two sets describe the steps of `ν` around the slice `n` (`isBiGaps_flowDiagram`), and `ν`
has no cells on the diagonal `n` (`exitRow_flowDiagram`). The statements are the case `p = 0` of the statements in
`W1Infinity.Boxes.Flow.BiLegs`, where the plane partition of a chain is constructed (`BiChain.toSkewPartition`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools

variable {l m : YoungDiagram} {D E n : ℕ} {g : Fin n → ℕ}

/-- **The weight of the legs** `(ν, l, mᵗ)`, where `ν` is the Young diagram of `g_0 ≤ ⋯ ≤ g_{n-1}`: the number
`∑_{(r,s) ∈ l} (r + 1 - n) + ∑_{(r,s) ∈ m} (r + n)`, minus the overlap of the three legs. It can be negative. The weight
of every chain of horizontal strips from `l` to `m` for the gaps of `g` is at least this number
(`flowLegsWeight_le`). -/
def flowLegsWeight (g : Fin n → ℕ) (l m : YoungDiagram) : ℤ :=
  ∑ x ∈ l.cells, ((x.1 : ℤ) + 1 - n) + ∑ x ∈ m.cells, ((x.1 : ℤ) + n) - legsOverlap ![flowDiagram g, l, m.transpose]

/-- The weight of the legs for the diagram of a flow is the weight `biLegsWeight` of these legs around the slice `n`. -/
theorem biLegsWeight_flowDiagram (g : Fin n → ℕ) (l m : YoungDiagram) :
    biLegsWeight (flowDiagram g) n l m = flowLegsWeight g l m := rfl

/-- **The weight of a chain is at least the weight of the legs.** -/
theorem flowLegsWeight_le (hg : Monotone g) (F : FlowChain (gaps g) l m D E) : flowLegsWeight g l m ≤ F.weight :=
  F.toBiChain.biLegsWeight_le (isBiGaps_flowDiagram hg)

/-- **The chains of horizontal strips are not more numerous than the plane partitions with three legs.** Consider the
chains of the weight `w_Λ + d` for the gaps of `g_0 ≤ ⋯ ≤ g_{n-1}`, where `w_Λ` is the weight of the legs, such that the
cell in the row `M` and the column `L` does not belong to `r_0`. The number of the elements of a finite set of such
chains is at most the number of the plane partitions with the asymptotic Young diagrams `ν`, `l`, `mᵗ` that do not
contain the box `(L, M, M + n)` and have `d` boxes outside of the legs. -/
theorem card_flowChain_le (hg : Monotone g) {L M : ℕ} (d : ℕ)
    (s : Finset {F : FlowChain (gaps g) l m D E // F.weight = flowLegsWeight g l m + d ∧ (M, L) ∉ F.right 0}) :
    s.card ≤ Nat.card {T : AvoidStates (legs ![flowDiagram g, l, m.transpose]) ![L, M, M + n] // T.1.size = d} := by
  have h := card_biChain_le (isBiGaps_flowDiagram hg) (exitRow_flowDiagram g) d
    (s.map (flowChainsEquiv _ _).toEmbedding)
  rw [Nat.zero_add] at h
  exact (Finset.card_map _).symm.trans_le h

end W1Infinity
