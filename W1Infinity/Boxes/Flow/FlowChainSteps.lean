module

public import W1Infinity.Boxes.Flow.BiChains

/-!
# Chains of horizontal strips with one more step

A finite chain `l = r_D, …, r_0 = s_0 ⊇ ⋯ ⊇ s_E = m` of horizontal strips with given directions (`FlowChain G l m D E`)
can be continued at both ends. This file contains the comparison of the sets of the chains of a given weight
(`FlowChains`) for `D` and `D + 1`, and for `E` and `E + 1`. This is used in proofs by induction that a dimension is at
most the number of the chains (`RowCount`, `ColumnCount`).

* `exists_snocRight_injective`: let `ν_k` be different Young diagrams such that the chains that begin with `ν_k` can be
  continued by the diagram `l`: for `D ∈ G` it is assumed that `l/ν_k` is a horizontal strip, and for `D ∉ G` that
  `ν_k/l` is a horizontal strip. **Then there is an injective map from the disjoint union of the sets of the chains from
  `ν_k` to `m` with `D` steps on the right side, for all `k`, to the set of the chains from `l` to `m` with `D + 1`
  steps on the right side.** The additional step contributes `D (|ν_k| - |l|)` to the weight. So the numbers of the
  chains satisfy the corresponding inequality.
* `exists_snocLeft_injective`: the analogous statement for the left side, where `ν_k/m` are horizontal strips. The
  additional step contributes `(E + 1)(|ν_k| - |m|)` to the weight.

*Proof.* These chains are the two-sided chains with `G' = ∅` (`flowChainsEquiv`). For two-sided chains the statements
are `BiChain.exists_snocRight_injective` and `BiChain.exists_snocLeft_injective`.
-/

@[expose] public section

namespace W1Infinity

open VertexAlgebraTools

variable {G : Finset ℕ} {l m : YoungDiagram} {D E : ℕ} {κ : Type*} {t : κ → YoungDiagram}
  (ht : Function.Injective t) {w : κ → ℤ} {w' : ℤ} {c : ℕ × ℕ}
include ht

/-- **One more step on the right.** The chains for different diagrams `ν_k` in the place of `l` and with `D` steps give
different chains for `l` with `D + 1` steps. -/
theorem exists_snocRight_injective (h1 : D ∈ G → ∀ k, IsHorizontalStrip (t k) l)
    (h2 : D ∉ G → ∀ k, IsHorizontalStrip l (t k)) (hw : ∀ k, w' = w k + D * (((t k).card : ℤ) - l.card)) :
    ∃ e : (Σ k, FlowChains G (t k) m D E (w k) c) → FlowChains G l m (D + 1) E w' c, Function.Injective e := by
  obtain ⟨e, he⟩ := BiChain.exists_snocRight_injective (G' := ∅) (m := m) (E := E) (c := c) ht h1 h2 hw
  exact ⟨_, (flowChainsEquiv _ _).symm.injective.comp
    (he.comp (Equiv.sigmaCongrRight fun k => flowChainsEquiv (w k) c).injective)⟩

/-- **One more step on the left.** The chains for different diagrams `ν_k` in the place of `m` and with `E` steps on the
left give different chains for `m` with `E + 1` steps. -/
theorem exists_snocLeft_injective (h : ∀ k, IsHorizontalStrip m (t k))
    (hw : ∀ k, w' = w k + (E + 1) * (((t k).card : ℤ) - m.card)) :
    ∃ e : (Σ k, FlowChains G l (t k) D E (w k) c) → FlowChains G l m D (E + 1) w' c, Function.Injective e := by
  obtain ⟨e, he⟩ := BiChain.exists_snocLeft_injective (G := G) (G' := ∅) (l := l) (D := D) (c := c) ht
    (fun h => absurd h (Finset.notMem_empty E)) (fun _ => h) hw
  exact ⟨_, (flowChainsEquiv _ _).symm.injective.comp
    (he.comp (Equiv.sigmaCongrRight fun k => flowChainsEquiv (w k) c).injective)⟩

end W1Infinity
