module

public import Mathlib.Data.Finset.Preimage
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Finite totals of multiplicities

The index type may be infinite. A finite supporting set
records the total without a choice of cutoff. For the discrete topology on `ℕ`
this is Mathlib's `HasSum f n`; the definition here avoids topology.
-/

@[expose] public section

namespace VertexAlgebraTools

variable {I J : Type*}

/-- The multiplicities vanish outside some finite set and add up to n. -/
def FiniteTotal (f : I → ℕ) (n : ℕ) : Prop :=
  ∃ s : Finset I, (∀ i ∉ s, f i = 0) ∧ ∑ i ∈ s, f i = n

namespace FiniteTotal

variable {f g : I → ℕ} {n m : ℕ}

/-- Enlarging a supporting set does not change its sum. -/
theorem sum_eq (h : FiniteTotal f n) (s : Finset I) (hs : ∀ i ∉ s, f i = 0) :
    ∑ i ∈ s, f i = n := by
  obtain ⟨t, ht, rfl⟩ := h
  classical
  exact (Finset.sum_subset (Finset.subset_union_left (s₂ := t)) (fun i _ hi => hs i hi)).trans
    (Finset.sum_subset Finset.subset_union_right (fun i _ hi => ht i hi)).symm

/-- The total is unique. -/
theorem unique (h : FiniteTotal f n) (h' : FiniteTotal f m) : n = m := by
  obtain ⟨s, hs, rfl⟩ := h'
  exact (h.sum_eq s hs).symm

/-- Every partial sum is at most the total. -/
theorem sum_le (h : FiniteTotal f n) (s : Finset I) : ∑ i ∈ s, f i ≤ n := by
  classical
  obtain ⟨t, ht, -⟩ := id h
  rw [← h.sum_eq (s ∪ t) (fun i hi => ht i (fun hit => hi (Finset.mem_union_right s hit)))]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (by intros; omega)

/-- Sum of two finite distributions. -/
theorem add (h : FiniteTotal f n) (k : FiniteTotal g m) : FiniteTotal (fun i => f i + g i) (n+m) := by
  classical
  obtain ⟨s, hs, -⟩ := id h
  obtain ⟨t, ht, -⟩ := id k
  have hs' (i) (hi : i ∉ s ∪ t) := hs i (fun his => hi (Finset.mem_union_left t his))
  have ht' (i) (hi : i ∉ s ∪ t) := ht i (fun hit => hi (Finset.mem_union_right s hit))
  refine ⟨s ∪ t, fun i hi => by dsimp only; rw [hs' i hi, ht' i hi, zero_add], ?_⟩
  rw [Finset.sum_add_distrib, h.sum_eq _ hs', k.sum_eq _ ht']

/-- Push a distribution forward along an injection and extend by zero. -/
theorem extend (h : FiniteTotal f n) {e : I → J} (he : Function.Injective e)
    {b : J → ℕ} (hb : ∀ i, b (e i) = f i) (hz : ∀ j, j ∉ Set.range e → b j = 0) :
    FiniteTotal b n := by
  classical
  obtain ⟨s, hs, rfl⟩ := h
  refine ⟨s.image e, ?_, ?_⟩
  · intro j hj
    by_cases hje : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hje
      exact (hb i).trans (hs i fun hi => hj (Finset.mem_image_of_mem e hi))
    · exact hz j hje
  · rw [Finset.sum_image he.injOn]
    exact Finset.sum_congr rfl fun i _ => hb i

/-- A subdistribution of a finite distribution has a finite total. -/
theorem restrict (h : FiniteTotal f n) {e : J → I} (he : Function.Injective e)
    {b : J → ℕ} (hb : ∀ j, b j ≤ f (e j)) : ∃ m, FiniteTotal b m := by
  classical
  obtain ⟨s, hs, -⟩ := id h
  refine ⟨_, s.preimage e he.injOn, ?_, rfl⟩
  intro j hj
  exact Nat.eq_zero_of_le_zero ((hb j).trans_eq (hs _ (fun he' => hj (Finset.mem_preimage.mpr he'))))

end FiniteTotal

end VertexAlgebraTools
