module

public import VertexAlgebraTools.Algebra.SignsAndSums

/-!
# The order of the inverted letters

The twist and the substitution of dual letters use the same list `evenIndices` of even indices.
The list `rootPairs` groups the modes at each index in one block.
The identity `sum_map_flatMap` adds the degrees block by block.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open VertexAlgebraTools

variable {I : Type*} [Fintype I] (p : I → Parity)

/-- The even indices of `I`, in a fixed order. -/
def evenIndices : List {u : I // p u = Parity.even} := (Finset.univ : Finset {u : I // p u = Parity.even}).toList

/-- The odd indices of `I`, in a fixed order. -/
def oddIndices : List {c : I // p c = Parity.odd} := (Finset.univ : Finset {c : I // p c = Parity.odd}).toList

/-- **The inverted letters** `(u, m)`, `u ∈ I` even, `1 ≤ m ≤ α`, in the order of the twist data (`negTwistData`). -/
def rootPairs (α : ℕ) : List ({u : I // p u = Parity.even} × ℕ) :=
  (evenIndices p).flatMap fun u => (List.range α).map fun i => (u, i + 1)

/-- A sum over a list of lists, list by list. -/
theorem sum_map_flatMap {α β M : Type*} [AddCommMonoid M] (l : List α) (f : α → List β) (h : β → M) :
    ((l.flatMap f).map h).sum = (l.map fun a => ((f a).map h).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]

end W1Infinity.BRST.Hook
