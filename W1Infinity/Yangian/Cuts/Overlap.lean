module

public import W1Infinity.Yangian.Shifted.SphereGluing
public import W1Infinity.Yangian.Cuts.Cut

/-!
# The algebra of the two cuts

Omit both zero modes from the raising and lowering families. This algebra
lies in both charts and is preserved by reflection. The strip obtained
using the first lowering mode lies in it. The remaining negative words
belong to the chart at infinity.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.SphereGluing

open VertexAlgebraTools Shifted AffineYangian

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type*} [CommRing R] (s p : R)

local notation "Y" => AffineYangian s p
local notation "A" => shiftedInf s p
local notation "B" => shifted s p

/-- The subalgebra with both cuts imposed. -/
def overlap : Subalgebra R (Y) :=
  Algebra.adjoin R (Set.range (fun j => e s p (j+1)) ∪ Set.range (fun j => f s p (j+1)) ∪ Set.range (psi s p))

local notation "C" => overlap s p

/-- The three generator families of the overlap. -/
theorem overlap_le_iff {S : Subalgebra R (Y)} :
    C ≤ S ↔ (∀ j, e s p (j+1) ∈ S) ∧ (∀ j, f s p (j+1) ∈ S) ∧ (∀ j, psi s p j ∈ S) := by
  rw [overlap, Algebra.adjoin_le_iff, Set.union_subset_iff, Set.union_subset_iff, and_assoc]
  simp only [Set.range_subset_iff, SetLike.mem_coe]

/-- Inclusion into the chart at infinity. -/
theorem overlap_inf : C ≤ A :=
  (overlap_le_iff _ _).mpr ⟨fun i => e_mem₁ _ _ (i+1), f_mem₁ _ _, p_mem₁ _ _⟩

/-- Inclusion into the chart at the origin. -/
theorem overlap_zero : C ≤ B :=
  (overlap_le_iff _ _).mpr ⟨e_mem₀ _ _, fun i => f_mem₀ _ _ (i+1), p_mem₀ _ _⟩

/-- Reflection carries the origin chart to the chart at infinity. -/
theorem flip_zero {x : Y} (h : x ∈ B) : flip s p x ∈ A := by
  have hl : B ≤ (A).comap (flip s p).toAlgHom := by
    apply shifted_le_iff.mpr
    refine ⟨fun j => ?_, fun j => ?_, fun j => ?_⟩
    · change flip s p (e _ _ _) ∈ A
      rw [flip_e]
      exact (A).smul_mem (f_mem₁ _ _ _) _
    · change flip s p (f _ _ _) ∈ A
      rw [flip_f]
      exact (A).smul_mem (e_mem₁ _ _ _) _
    · change flip s p (psi _ _ _) ∈ A
      rw [flip_psi]
      exact (A).smul_mem (p_mem₁ _ _ _) _
  exact hl h

/-- Reflection carries the chart at infinity to the origin chart. -/
theorem flip_inf {x : Y} (h : x ∈ A) : flip s p x ∈ B := by
  have hl : A ≤ (B).comap (flip s p).toAlgHom := by
    rw [shiftedInf, Algebra.adjoin_le_iff]
    rintro x ((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩)
    · change flip s p (e _ _ _) ∈ B
      rw [flip_e]
      exact (B).smul_mem (f_mem₀ _ _ _) _
    · change flip s p (f _ _ _) ∈ B
      rw [flip_f]
      exact (B).smul_mem (e_mem₀ _ _ _) _
    · change flip s p (psi _ _ _) ∈ B
      rw [flip_psi]
      exact (B).smul_mem (p_mem₀ _ _ _) _
  exact hl h

/-- Reflection preserves the overlap. -/
theorem flip_overlap {x : Y} (h : x ∈ C) : flip s p x ∈ C := by
  obtain ⟨he, hf, hp⟩ := (overlap_le_iff s p).mp (le_refl _)
  have hl : C ≤ (C).comap (flip s p).toAlgHom := by
    apply (overlap_le_iff _ _).mpr
    refine ⟨fun j => ?_, fun j => ?_, fun j => ?_⟩
    · change flip s p (e _ _ _) ∈ C
      rw [flip_e]
      exact (C).smul_mem (hf _) _
    · change flip s p (f _ _ _) ∈ C
      rw [flip_f]
      exact (C).smul_mem (he _) _
    · change flip s p (psi _ _ _) ∈ C
      rw [flip_psi]
      exact (C).smul_mem (hp _) _
  exact hl h

variable [Algebra ℚ R]

/-- Beginning at the horizontal row, raise the second index using only f₁. -/
def innerMode (n : ℕ) : ℕ → Y
  | 0 => m2Mode s p n 0
  | j+1 => -(algebraMap ℚ R (((2*n-j : ℕ) : ℚ)⁻¹)) •
      (f s p 1 * innerMode n j - innerMode n j * f s p 1)

/-- The modified strip lies in the subalgebra with both cuts. -/
theorem innerMode_mem (n j : ℕ) : innerMode s p n j ∈ C := by
  obtain ⟨he, hf, hp⟩ := (overlap_le_iff s p).mp (le_refl _)
  induction j with
  | zero =>
    rw [innerMode]
    cases n with
    | zero => exact hp 1
    | succ n =>
      rw [m2Mode_horizontal]
      refine (C).smul_mem ?_ _
      induction n with
      | zero => exact he 0
      | succ n ih =>
        rw [adIter, Ring.lie_def]
        exact sub_mem (mul_mem (he 1) ih) (mul_mem ih (he 1))
  | succ j ih =>
    rw [innerMode]
    exact (C).smul_mem (sub_mem (mul_mem (hf 0) ih) (mul_mem ih (hf 0))) _

/-- The negative words belong to the chart at infinity. -/
theorem lowerWord_mem (m : (ℕ × ℕ) →₀ ℕ) : lowerWord s p m ∈ A := by
  apply (A).list_prod_mem
  intro x hx
  obtain ⟨⟨n, j⟩, -, rfl⟩ := List.mem_map.mp hx
  exact (A).smul_mem (flip_zero s p (range_le_shifted s p (chartMode_mem s p n (2*n+(j+1))))) _

end W1Infinity.Yangian.SphereGluing
