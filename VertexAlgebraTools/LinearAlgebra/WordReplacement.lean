module

public import VertexAlgebraTools.LinearAlgebra.WordFiltration

/-!
# Ordered spanning after a change of generators

If brackets and the corrections to each letter have smaller cost, first
sort the old word and then replace its letters. Both changes have cost
strictly below the cost of the original word.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R I Y : Type*} [CommRing R] [Ring Y] [Algebra R Y]
  (G : Weighted I Y) (v : I → Y)

private theorem change_cost (hv : ∀ i, G.val i - v i ∈ G.piece R (G.deg i - 1)) (l : List I) :
    G.word l - (l.map v).prod ∈ G.piece R (G.cost l - 1) := by
  induction l with
  | nil => simp [Weighted.word]
  | cons i l ih =>
    have hm : v i ∈ G.piece R (G.deg i) :=
      (Submodule.sub_mem_iff_right _ (G.mem R i)).mp (G.mono R (by omega) (hv i))
    have h₁ := G.mul R (hv i) (G.word_mem R l)
    have h₂ := G.mul R hm ih
    rw [sub_mul, sub_add_eq_add_sub] at h₁
    rw [mul_sub, ← add_sub_assoc] at h₂
    rw [Weighted.word_cons, Weighted.cost_cons, List.map_cons, List.prod_cons]
    simpa only [sub_add_sub_cancel] using add_mem h₁ h₂

/-- Ordered products of any lower-cost perturbation still span the original algebra. -/
theorem changed_span (r : I → I → Prop) [Std.Total r] [IsTrans _ r]
    (hp : ∀ i, 0 ≤ G.deg i)
    (hc : ∀ i j, ⁅G.val i, G.val j⁆ ∈ G.piece R (G.deg i + G.deg j - 1))
    (hv : ∀ i, G.val i - v i ∈ G.piece R (G.deg i - 1)) (N : Submodule R Y)
    (hs : ∀ l : List I, l.Pairwise r → (l.map v).prod ∈ N) :
    (Algebra.adjoin R (Set.range G.val)).toSubmodule ≤ N := by
  classical
  have hn (n : ℕ) : G.piece R ((n : ℤ)-1) ≤ N := by
    induction n with
    | zero =>
      rw [Weighted.piece, Submodule.span_le]
      rintro _ ⟨l, hl, rfl⟩
      have h : 0 ≤ G.cost l := List.sum_nonneg fun i hi => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp hi
        exact hp i
      omega
    | succ n ih =>
      rw [Weighted.piece, Submodule.span_le]
      rintro _ ⟨l, hl, rfl⟩
      let t := l.mergeSort fun i j => decide (r i j)
      have ht : t.Perm l := List.mergeSort_perm l _
      have he : G.cost t = G.cost l := (ht.map G.deg).sum_eq
      have h₁ := G.perm_error R hc ht.symm []
      change G.word l - G.word t ∈ G.piece R (0 + G.cost l - 1) at h₁
      have h₂ := change_cost G v hv t
      have hm : G.word t ∈ N :=
        (N.sub_mem_iff_left (hs t (List.pairwise_mergeSort' r l))).mp (ih (G.mono R (by omega) h₂))
      exact (N.sub_mem_iff_left hm).mp (ih (G.mono R (by omega) h₁))
  rw [← G.ordered_span R r hp hc, Weighted.ordered, Submodule.span_le]
  rintro _ ⟨l, -, rfl⟩
  exact hn ((G.cost l).toNat + 1) (G.mono R (by omega) (G.word_mem R l))

end VertexAlgebraTools
