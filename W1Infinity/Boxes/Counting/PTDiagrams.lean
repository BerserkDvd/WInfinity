module

public import W1Infinity.Boxes.Induction.LegPoints
public import W1Infinity.Boxes.Octants.OctantTranspose
public import W1Infinity.Boxes.Faces.PlanePatterns

/-!
# The box configurations of Pandharipande and Thomas

These are the configurations of R. Pandharipande and R. P. Thomas, arXiv:0709.3823, §2.5, for three diagrams `Λ 0`,
`Λ 1`, `Λ 2`. The rules are written here with subspaces of the plane `x₀ + x₁ + x₂ = 0`. Every point `p` of `ℤ³` has a
subspace `L(p)`, which increases with `p`.

* If `pᵢ < 0` (`Negative`), then `L(p)` is contained in the line `xᵢ = 0` of the plane.
* If the other two coordinates of `p` are nonnegative and do not give a cell of `Λ i` (`Missing`), then `L(p)` contains
  this line.

The number of the boxes at `p` is the dimension of `L(p)` minus the dimension that the second rule requires. A
configuration (`Config`) records the dimensions. Where `L(p)` is a line, it is the same line on every connected
component. If the rules do not determine the line of a component, it is an arbitrary point of a projective line (in
the paper such a component is called unrestricted). In the count the component has two colors, and two is the Euler
number of the projective line.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.PT

open VertexAlgebraTools Octant Points Plane LegPoints

/-- A coordinate on the negative half of its axis. -/
def Negative (p : Point) (i : Fin 3) : Prop := p i < 0

/-- The transverse pair is nonnegative and outside the diagram of the given leg. -/
def Missing (Λ : Fin 3 → YoungDiagram) (p : Point) (i : Fin 3) : Prop :=
  0 ≤ p (i+1) ∧ 0 ≤ p (i+2) ∧ ((p (i+1)).toNat, (p (i+2)).toNat) ∉ Λ i

/-- The box configurations of Pandharipande and Thomas with a given number of boxes. Only the components whose line is
not determined have one of two colors. -/
abbrev Config (Λ : Fin 3 → YoungDiagram) := Colored Negative (Missing Λ) Bool

variable {Λ : Fin 3 → YoungDiagram} {m : ℕ}

/-- At the far face of the cube only the cylinder parallel to that coordinate can occur. -/
theorem far_face (h : Encloses Λ m) (i : Fin 3) {b : Box} (hi : b i = m)
    (hb : (b (i+1), b (i+2)) ∉ Λ i) : b ∉ (legs Λ).boxes := by
  intro he
  obtain ⟨_, h₁, h₂, -⟩ := BoxSet.fin_three_add i
  rw [mem_legs, BoxSet.exists_fin_three i] at he
  rcases he with he|he|he
  · exact hb he
  · exact (h _ _ _ he).2.ne ((congrArg b h₁).trans hi)
  · exact (h _ _ _ he).1.ne ((congrArg b h₂).trans hi)

/-- A slab is nonempty exactly when its coordinate is nonnegative. -/
theorem active_iff (h : Encloses Λ m) (p : Point) (i : Fin 3) :
    i ∈ active (slab (pos (Λ := Λ) (m := m)) p) ↔ ¬Negative p i := by
  constructor
  · rintro ⟨x, hx⟩
    change (pos x i : ℤ) ≤ p i at hx
    unfold Negative
    omega
  · intro hi
    let b : Box := Function.update (fun _ => m) i 0
    obtain ⟨h₁, h₂, -⟩ := cyclic i
    have hb : b ∉ (legs Λ).boxes := by
      apply far_face h (i+1) (by simp [b, h₁])
      intro he
      have he' := (h _ _ _ he).1
      rw [(BoxSet.fin_three_add i).1] at he'
      simp [b, h₂] at he'
    obtain ⟨x, hx⟩ := (generated h b).mpr hb
    have he := hx i
    simp [b] at he
    refine ⟨x, ?_⟩
    change (pos x i : ℤ) ≤ p i
    unfold Negative at hi
    omega

/-- Two transverse slabs meet exactly where the remaining index is missing. -/
theorem meet_iff (h : Encloses Λ m) (p : Point) (i : Fin 3) :
    (slab (pos (Λ := Λ) (m := m)) p (i+1) ∩ slab pos p (i+2)).Nonempty ↔ Missing Λ p i := by
  constructor
  · rintro ⟨x, hx, hy⟩
    change (pos x (i+1) : ℤ) ≤ p (i+1) at hx
    change (pos x (i+2) : ℤ) ≤ p (i+2) at hy
    refine ⟨by omega, by omega, fun he => LegPoints.outside x ⟨i, ?_⟩⟩
    exact (Λ i).up_left_mem (by omega) (by omega) he
  · rintro ⟨ha, hb, hc⟩
    let b : Box := Function.update (fun j => (p j).toNat) i m
    obtain ⟨h₁, h₂, -⟩ := cyclic i
    have ho : b ∉ (legs Λ).boxes := by
      apply far_face h i (by simp [b])
      simpa [b, h₁, h₂] using hc
    obtain ⟨x, hx⟩ := (generated h b).mpr ho
    have hx₁ := hx (i+1)
    have hx₂ := hx (i+2)
    simp [b, h₁, h₂] at hx₁ hx₂
    exact ⟨x, show (pos x (i+1) : ℤ) ≤ p (i+1) by omega, show (pos x (i+2) : ℤ) ≤ p (i+2) by omega⟩

end W1Infinity.PT
