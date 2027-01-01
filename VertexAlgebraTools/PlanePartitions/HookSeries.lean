module

public import VertexAlgebraTools.Algebra.WeightSeries
public import VertexAlgebraTools.PlanePartitions.HookCorrespondence
import VertexAlgebraTools.Algebra.Multisets

/-!
# The hook product for reverse plane partitions

A nonnegative filling is the multiplicity function of a multiset
of cells. Apply the multiset product formula with the hook lengths
as the weights. There are finitely many reverse plane partitions of
every volume (`finite_volume`), and the coefficients of the series are
their numbers.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.ReversePlane

open PowerSeries

variable {D : YoungDiagram}

/-- Extend the positive weights by one off the diagram. -/
def cellWeight (D : YoungDiagram) (p : ℕ × ℕ) := if p ∈ D then hook D p else 1

/-- Each weight used for the multiset count is positive. -/
theorem cellWeight_pos (D : YoungDiagram) (p : ℕ × ℕ) : 0 < cellWeight D p := by
  unfold cellWeight
  split
  · exact hook_pos ‹_›
  exact Nat.one_pos

private def counts (w : Filling D) : (ℕ × ℕ) →₀ ℕ :=
  Finsupp.onFinset D.cells w.val fun p hp => by_contra fun hn => hp (w.property p hn)

private theorem counts_mem (w : Filling D) (p : ℕ × ℕ) (hp : p ∈ (counts w).support) : p ∈ D.cells :=
  by_contra fun hn => (Finsupp.mem_support_iff.mp hp) (w.property p hn)

private theorem weight_counts (w : Filling D) :
    ((Finsupp.toMultiset (counts w)).map (cellWeight D)).sum = hookWeight w := by
  rw [sum_map_toMultiset, Finsupp.sum, Finset.sum_subset (show (counts w).support ⊆ D.cells from
    fun _ hp => counts_mem w _ hp) (fun p _ hn => by rw [Finsupp.notMem_support_iff.mp hn, zero_mul])]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [cellWeight, ite_eq_left (show p ∈ D from hp)]
  rfl

private def weightEquiv (D : YoungDiagram) (n : ℕ) :
    {w : Filling D // hookWeight w = n} ≃ multisetsIn (cellWeight D) D.cells n :=
  Equiv.ofBijective
    (fun w => ⟨Finsupp.toMultiset (counts w.val), fun p hp =>
      counts_mem _ p ((Finsupp.mem_toMultiset _ _).mp hp),
      (weight_counts _).trans w.property⟩) (by
    constructor
    · intro x y e
      have h : counts x.val = counts y.val := Finsupp.orderIsoMultiset.injective (congrArg Subtype.val e)
      exact Subtype.ext (Subtype.ext (funext fun p => DFunLike.congr_fun h p))
    · rintro ⟨m, hm, he⟩
      obtain ⟨f, rfl⟩ := Finsupp.orderIsoMultiset.surjective m
      let w : Filling D := ⟨fun p => f p, fun p hp => by_contra fun hn =>
        hp (hm p ((Finsupp.mem_toMultiset f p).mpr (Finsupp.mem_support_iff.mpr hn)))⟩
      have hf : counts w = f := Finsupp.ext fun _ => rfl
      have hw := weight_counts w
      rw [hf] at hw
      exact ⟨⟨w, hw.symm.trans he⟩, Subtype.ext (congrArg Finsupp.toMultiset hf)⟩)

private theorem fibers (D : YoungDiagram) (n : ℕ) :
    Nonempty ({v : RPP D // volume v = n} ≃ multisetsIn (cellWeight D) D.cells n) := by
  obtain ⟨e, he⟩ := hook_correspondence D
  exact ⟨(e.subtypeEquiv (fun v => (he v).congr_left)).trans (weightEquiv D n)⟩

instance finite_volume (n : ℕ) : Finite {v : RPP D // volume v = n} := by
  obtain ⟨e⟩ := fibers D n
  have h : (multisetsIn (cellWeight D) D.cells n).Finite :=
    finite_multisets (cellWeight_pos D) D.cells.finite_toSet n
  let := h.fintype
  exact Finite.of_injective e e.injective

/-- **The hook formula.** The generating function of the reverse plane partitions of the shape `D` by their volume,
multiplied by the product of the `1 - X^h` over the hook lengths `h` of `D`, is one. -/
theorem hook_product (D : YoungDiagram) :
    weightSeries (volume (D := D)) * ∏ p ∈ D.cells, (1 - (X : PowerSeries ℤ) ^ hook D p) = 1 := by
  have hp : (∏ p ∈ D.cells, (1 - (X : PowerSeries ℤ) ^ hook D p)) =
      ∏ p ∈ D.cells, (1 - (X : PowerSeries ℤ) ^ cellWeight D p) :=
    Finset.prod_congr rfl fun p hp => by rw [cellWeight, ite_eq_left (show p ∈ D from hp)]
  rw [hp, weightSeries]
  have h (n : ℕ) : Nat.card {v : RPP D // volume v = n} = (multisetsIn (cellWeight D) D.cells n).ncard := by
    rw [← Nat.card_coe_set_eq]
    exact Nat.card_congr (fibers D n).some
  simp only [h]
  exact mk_ncard_multisetsIn_mul_prod (cellWeight_pos D) _

end VertexAlgebraTools.ReversePlane
