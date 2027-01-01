module

public import W1Infinity.Boxes.Octants.PointDifferences
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Abel

/-!
# Transporting differences along a function

A sum-zero vector supported on a set is a linear combination
of differences with endpoints in the set. Pushing coefficients
along a function takes each difference to the corresponding
difference of images.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.Points

open Submodule
open scoped Classical

variable (K : Type*) [Field K] {G I : Type*}

/-- Point vector at an index. -/
def unit (i : I) : I → K := Pi.single i 1

/-- Difference of point vectors. -/
def edge (i j : I) : I → K := unit K i - unit K j

/-- Pushing coefficients along a function. -/
def push [Fintype I] (f : I → G) : (I → K) →ₗ[K] (G → K) where
  toFun x := ∑ i, x i • unit K (f i)
  map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
  map_smul' := by intros; simp [Finset.smul_sum, mul_smul]

/-- A point maps to its image. -/
theorem push_unit [Fintype I] (f : I → G) (i : I) : push K f (unit K i) = unit K (f i) := by
  change ∑ j, (Pi.single i 1 : I → K) j • unit K (f j) = _
  simp [Pi.single_apply, ite_smul]

/-- Transport maps a difference to a difference. -/
theorem push_edge [Fintype I] (f : I → G) (i j : I) :
    push K f (edge K i j) = edge K (f i) (f j) := by
  rw [edge, map_sub, push_unit, push_unit, edge]

/-- A difference belongs to the space as soon as both endpoints do. -/
theorem edge_mem [Fintype I] {s : Set I} {i j : I} (hi : i ∈ s) (hj : j ∈ s) :
    edge K i j ∈ differences K s := single_sub_mem K hi hj 1

/-- A difference can be split at an arbitrary intermediate index. -/
theorem edge_add (i j k : I) : edge K i j + edge K j k = edge K i k := by
  unfold edge
  abel

/-- Reversing a difference negates it. -/
theorem edge_reverse (i j : I) : edge K j i = -edge K i j := by
  simp [edge]

variable {K} [Fintype I] {s : Set I}

/-- To contain the whole sum-zero space it suffices to contain the individual differences. -/
theorem differences_le {L : Submodule K (I → K)}
    (h : ∀ i ∈ s, ∀ j ∈ s, edge K i j ∈ L) : differences K s ≤ L := by
  intro x hx
  rcases s.eq_empty_or_nonempty with hs|⟨j, hj⟩
  · rw [hs, differences_empty, Submodule.mem_bot] at hx
    rw [hx]; exact L.zero_mem
  have he : ∑ i, x i • edge K i j = x := by
    simp only [edge, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hx.2, zero_smul, sub_zero]
    funext i
    simp [Finset.sum_apply, unit, Pi.single_apply]
  rw [← he]
  apply L.sum_mem
  intro i _
  by_cases hi : i ∈ s
  · exact L.smul_mem _ (h i hi j hj)
  · rw [hx.1 i hi, zero_smul]; exact L.zero_mem

/-- A map carrying a set into a second set transports its sum-zero space into the second. -/
theorem push_mem [Fintype G] {f : I → G} {t : Set G} (h : ∀ i ∈ s, f i ∈ t)
    {x : I → K} (hx : x ∈ differences K s) : push K f x ∈ differences K t := by
  have he : differences K s ≤ (differences K t).comap (push K f) := by
    apply differences_le
    intro i hi j hj
    rw [Submodule.mem_comap, push_edge]
    exact edge_mem K (h _ hi) (h _ hj)
  exact he hx

/-- Two transports agree modulo a subspace if they do so at each available point. -/
theorem push_sub_mem {f g : I → G} {L : Submodule K (G → K)} (h : ∀ i ∈ s, edge K (f i) (g i) ∈ L)
    {x : I → K} (hx : x ∈ differences K s) : push K f x - push K g x ∈ L := by
  change (∑ i, x i • unit K (f i)) - (∑ i, x i • unit K (g i)) ∈ L
  rw [← Finset.sum_sub_distrib]
  apply L.sum_mem
  intro i _
  rw [← smul_sub]
  by_cases hi : i ∈ s
  · exact L.smul_mem _ (h _ hi)
  · rw [hx.1 i hi, zero_smul]; exact L.zero_mem

/-- Transport along the identity does nothing. -/
theorem push_id (x : I → K) : push K id x = x := by
  funext i
  simp [push, Finset.sum_apply, unit, Pi.single_apply]

/-- Transport along a composite is the composite of transports. -/
theorem push_push [Fintype G] {H : Type*} (f : I → G) (g : G → H) (x : I → K) :
    push K g (push K f x) = push K (g ∘ f) x := by
  change push K g (∑ i, x i • unit K (f i)) = _
  rw [map_sum]
  simp only [map_smul, push_unit]
  rfl

end VertexAlgebraTools.Points
