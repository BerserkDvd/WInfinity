module

public import W1Infinity.Boxes.Faces.PlaneFaces

/-!
# Occupancy numbers and face colors

Local data use only the number of boxes at each site, three
inequalities with neighbors and the forced directions on each
face component. Adding the prescribed base gives the absolute
dimension pattern.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.Plane

open Octant

variable {N M : Point → Fin 3 → Prop} {n : ℕ} {d w : Point → ℕ}

/-- The simultaneous upper and lower bounds, including distinct forces at a single site. -/
theorem Allowed.bounds (h : Allowed N M n d) (p : Point) :
    base (M p) ≤ d p ∧ base (N p) + d p ≤ 2 := by
  have hh := h.bound p
  have he (hd : d p = 1) (i j : Fin 3) (hi : N p i ∨ M p i) (hj : N p j ∨ M p j) : i = j :=
    h.consistent (component (d := d) ⟨p, hd⟩) i j ⟨⟨p, hd⟩, rfl, hi⟩ ⟨⟨p, hd⟩, rfl, hj⟩
  constructor
  · unfold base
    split
    · rename_i ht
      obtain ⟨i, j, hi, hj, hij⟩ := ht
      have hn : d p ≠ 1 := fun ha => hij (he ha _ _ (.inr hi) (.inr hj))
      have := h.above p i hi
      omega
    · split
      · rename_i ht
        exact h.above p _ ht.choose_spec
      · exact Nat.zero_le _
  · unfold base
    split
    · rename_i ht
      obtain ⟨i, j, hi, hj, hij⟩ := ht
      have hn : d p ≠ 1 := fun ha => hij (he ha _ _ (.inl hi) (.inl hj))
      have := h.below p i hi
      omega
    · split
      · rename_i ht
        have := h.below p _ ht.choose_spec
        omega
      · omega

/-- A nonempty collection requires at least one direction. -/
theorem base_pos {I : Fin 3 → Prop} {i : Fin 3} (hi : I i) : 1 ≤ base I := by
  unfold base
  rw [ite_eq_left (show ∃ i, I i from ⟨i, hi⟩)]
  split <;> decide

variable (N M)

/-- A direction prescribed by some member of the face component. -/
def FaceForces (d : Point → ℕ) (c : FaceComponent d) (i : Fin 3) : Prop :=
  ∃ x : Site d, faceClass x = c ∧ (N x.val i ∨ M x.val i)

/-- Face components with no prescribed direction. -/
abbrev FaceFree (d : Point → ℕ) := {c : FaceComponent d // ¬∃ i, FaceForces N M d c i}

/-- Adding the required base to the local multiplicity gives the absolute height. -/
def height (M : Point → Fin 3 → Prop) (w : Point → ℕ) (p : Point) := base (M p) + w p

/-- Conditions on the weight at each site, checked on individual steps and their components. -/
structure Local (n : ℕ) (w : Point → ℕ) : Prop where
  capacity : ∀ p, base (N p) + (base (M p) + w p) ≤ 2
  rise : ∀ p q, Step p q → height M w p ≤ height M w q
  consistent : ∀ c i j, FaceForces N M (height M w) c i → FaceForces N M (height M w) c j → i = j
  size : FiniteTotal w n

/-- Local patterns with an independent color on each unforced face component. -/
abbrev Occupancy (C : Type*) (n : ℕ) :=
  Σ w : {w // Local N M n w}, FaceFree N M (height M w.val) → C

variable {N M}

/-- Transporting a component preserves precisely its forced directions. -/
theorem faceForces_iff (hd : Monotone d) (c : FaceComponent d) (i : Fin 3) :
    FaceForces N M d c i ↔ Forces N M d (faceEquiv hd c) i := by
  constructor
  · rintro ⟨x, rfl, h⟩
    exact ⟨x, rfl, h⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨x, (faceEquiv hd).injective hx, h⟩

/-- Free components are unchanged under the change of presentation. -/
def freeFaces (N M : Point → Fin 3 → Prop) (hd : Monotone d) : FaceFree N M d ≃ Free N M d :=
  (faceEquiv hd).subtypeEquiv fun c => not_congr (exists_congr (faceForces_iff hd c))

/-- The local multiplicity conditions are equivalent to the absolute dimension conditions. -/
theorem local_iff : Local N M n w ↔ Allowed N M n (height M w) := by
  constructor
  · intro h
    have hm := monotone_iff_step.mpr h.rise
    have hc (p : Point) : base (N p) + height M w p ≤ 2 := h.capacity p
    refine ⟨hm, fun p => by have := hc p; omega, ?_, ?_, ?_, ?_⟩
    · intro p i hi
      have := base_pos hi
      have := hc p
      omega
    · intro p i hi
      exact (base_pos hi).trans (Nat.le_add_right _ _)
    · intro c i j
      obtain ⟨c, rfl⟩ := (faceEquiv hm).surjective c
      exact fun hi hj => h.consistent c _ _ ((faceForces_iff hm c i).mpr hi) ((faceForces_iff hm c j).mpr hj)
    · simpa only [height, Nat.add_sub_cancel_left] using h.size
  · intro h
    refine ⟨fun p => (h.bounds p).2, monotone_iff_step.mp h.mono, ?_, ?_⟩
    · intro c i j hi hj
      exact h.consistent _ _ _ ((faceForces_iff h.mono c i).mp hi) ((faceForces_iff h.mono c j).mp hj)
    · simpa only [height, Nat.add_sub_cancel_left] using h.size

/-- Add or subtract the base at every site. -/
def patternEquiv (N M : Point → Fin 3 → Prop) (n : ℕ) :
    {w // Local N M n w} ≃ Pattern N M n where
  toFun w := ⟨height M w.val, local_iff.mp w.property⟩
  invFun D := ⟨fun p => D.val p - base (M p), by
    apply local_iff.mpr
    have he : height M (fun p => D.val p - base (M p)) = D.val :=
      funext fun p => Nat.add_sub_of_le (D.property.bounds p).1
    rw [he]
    exact D.property⟩
  left_inv w := Subtype.ext (funext fun p => Nat.add_sub_cancel_left _ _)
  right_inv D := Subtype.ext (funext fun p => Nat.add_sub_of_le (D.property.bounds p).1)

/-- The bijection of patterns with arbitrary colors, preserving all local multiplicities. -/
def occupancyEquiv (N M : Point → Fin 3 → Prop) (C : Type*) (n : ℕ) :
    Occupancy N M C n ≃ Colored N M C n :=
  Equiv.sigmaCongr (patternEquiv N M n) fun w =>
    Equiv.arrowCongr (freeFaces N M (local_iff.mp w.property).mono) (Equiv.refl C)

end VertexAlgebraTools.Plane
