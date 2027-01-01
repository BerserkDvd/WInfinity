module

public import W1Infinity.Boxes.Octants.OctantMatrix

/-!
# Coordinates in a translated octant

In a fixed degree each column contributes at most one scalar.
Passing to a lower degree retains the coordinates that are
still reachable and sets all others to zero.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.Octant

open Triples

/-- The degree lies in the octant based at the indicated point. -/
def Reaches (r d : Degree) : Prop := ∃ u, r + inc u = d

/-- The offset in the three ordinary coordinates. -/
def offset (r d : Degree) : Exponent := fun i => (d (some i) - r (some i)).toNat

/-- Recover an exponent from a translated degree. -/
theorem offset_add (r : Degree) (u : Exponent) : offset r (r + inc u) = u := by
  funext i
  change (r (some i) + (u i : ℤ) - r (some i)).toNat = u i
  omega

variable {r d : Degree}

/-- The offset identifies the unique exponent of a reachable point. -/
theorem Reaches.add_offset (h : Reaches r d) : r + inc (offset r d) = d := by
  obtain ⟨u, rfl⟩ := h
  rw [offset_add]

/-- The tag must agree and all three ordinary coordinates must increase weakly. -/
theorem reaches_iff : Reaches r d ↔ r none = d none ∧ ∀ i, r (some i) ≤ d (some i) := by
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨(add_zero _).symm, fun i => le_add_of_nonneg_right (Int.natCast_nonneg (u i))⟩
  · rintro ⟨ht, h⟩
    refine ⟨offset r d, ?_⟩
    funext i
    cases i with
    | none => change r none + 0 = _; rwa [add_zero]
    | some i =>
      change r (some i) + ((d (some i) - r (some i)).toNat : ℤ) = d (some i)
      have := h i
      omega

/-- Reachability is transitive. -/
theorem Reaches.trans {e : Degree} (h : Reaches r d) (k : Reaches d e) : Reaches r e := by
  obtain ⟨u, rfl⟩ := h
  obtain ⟨v, rfl⟩ := k
  exact ⟨u+v, by rw [map_add, add_assoc]⟩

/-- Comparison inside the untagged octant. -/
theorem reaches_inc {u v : Exponent} : Reaches (inc u) (inc v) ↔ u ≤ v := by
  rw [reaches_iff]
  exact ⟨fun h i => Int.ofNat_le.mp (h.2 i), fun h => ⟨rfl, fun i => Int.ofNat_le.mpr (h i)⟩⟩

open scoped Classical

variable {K G : Type*} [Field K] (a : G → Degree)

/-- Restrict a tuple to the coordinates present at a specified degree. -/
def mask (d : Degree) : Module.End K (G → K) where
  toFun x j := if Reaches (a j) d then x j else 0
  map_add' := by intros; funext j; simp only [Pi.add_apply]; split <;> simp
  map_smul' := by intros; funext j; simp only [Pi.smul_apply]; split <;> simp

/-- A tuple supported only in reachable columns. -/
def Supported (d : Degree) (x : G → K) : Prop := ∀ j, ¬ Reaches (a j) d → x j = 0

/-- A supported tuple is left unchanged. -/
theorem mask_eq {x : G → K} (hx : Supported a d x) : mask a d x = x := by
  funext j
  by_cases h : Reaches (a j) d
  · exact ite_eq_left h
  · exact (ite_eq_right h).trans (hx j h).symm

/-- Masking twice along a chain retains the smaller support. -/
theorem mask_mask {e : Degree} (h : Reaches d e) (x : G → K) :
    mask a d (mask a e x) = mask a d x := by
  funext j
  change (if Reaches (a j) d then if Reaches (a j) e then x j else 0 else 0) = _
  by_cases hj : Reaches (a j) d
  · simp [mask, hj, hj.trans h]
  · simp [mask, hj]

end VertexAlgebraTools.Octant
