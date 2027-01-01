module

public import W1Infinity.Boxes.Octants.OctantDegrees

/-!
# Homogeneous components of arrays

At degree d read the unique available entry of each column.
Packing the resulting tuple projects onto this degree.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.Octant

open Triples
open scoped Classical

variable {K G : Type*} [Field K] (a : G → Degree) (d : Degree)

/-- Read a tuple of entries from an array at one degree. -/
def extract : (G → Exponent → K) →ₗ[K] (G → K) where
  toFun x j := if Reaches (a j) d then x j (offset (a j) d) else 0
  map_add' := by intros; funext j; simp only [Pi.add_apply]; split <;> simp
  map_smul' := by intros; funext j; simp only [Pi.smul_apply]; split <;> simp

/-- Put a tuple in the specified degree and set every other entry to zero. -/
def pack : (G → K) →ₗ[K] (G → Exponent → K) where
  toFun x j u := if a j + inc u = d then x j else 0
  map_add' := by intros; funext j u; simp only [Pi.add_apply]; split <;> simp
  map_smul' := by intros; funext j u; simp only [Pi.smul_apply]; split <;> simp

/-- The extracted tuple is supported on the columns present. -/
theorem extract_supported (x : G → Exponent → K) : Supported a d (extract a d x) :=
  fun _ h => ite_eq_right h

/-- A specified entry is recovered in its own degree. -/
theorem extract_add (x : G → Exponent → K) (j : G) (u : Exponent) :
    extract a (a j + inc u) x j = x j u := by
  have h : Reaches (a j) (a j + inc u) := ⟨u, rfl⟩
  simp [extract, h, offset_add]

/-- Packing after extraction projects onto one degree. -/
theorem pack_extract (x : G → Exponent → K) (j : G) (u : Exponent) :
    pack a d (extract a d x) j u = if a j + inc u = d then x j u else 0 := by
  by_cases h : a j + inc u = d
  · subst d; simp [pack, extract_add]
  · simp [pack, h]

/-- Extracting after packing recovers all supported tuples. -/
theorem extract_pack {x : G → K} (hx : Supported a d x) :
    extract a d (pack a d x) = x := by
  funext j
  by_cases h : Reaches (a j) d
  · simp [extract, pack, h, h.add_offset]
  · exact (extract_supported a d _ j h).trans (hx j h).symm

/-- A packed tuple contributes nothing at any other degree. -/
theorem extract_pack_ne {e : Degree} (h : d ≠ e) (x : G → K) :
    extract a d (pack a e x) = 0 := by
  funext j
  by_cases hj : Reaches (a j) d
  · simp [extract, pack, hj, hj.add_offset, h]
  · exact extract_supported a d _ j hj

/-- A shift restricts the tuple of the corresponding higher degree. -/
theorem extract_shift (t : Exponent) (x : G → Exponent → K) :
    extract a d (fun j u => x j (t+u)) = mask a d (extract a (d+inc t) x) := by
  funext j
  by_cases hj : Reaches (a j) d
  · obtain ⟨u, rfl⟩ := hj
    have h : Reaches (a j) (a j + inc u) := ⟨u, rfl⟩
    rw [extract_add, add_assoc, ← map_add, add_comm t u]
    exact (extract_add a x j (u+t)).symm.trans (ite_eq_left h).symm
  · exact (extract_supported a d _ j hj).trans (ite_eq_right hj).symm

end VertexAlgebraTools.Octant
