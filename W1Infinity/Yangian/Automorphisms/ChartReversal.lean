module

public import W1Infinity.Yangian.Automorphisms.Reversal
public import W1Infinity.Yangian.Shifted.SphereGluing

/-!
# Reversal exchanges the charts

A restriction through the origin chart pairs with a restriction
through the chart at infinity under the Yangian anti-involution.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.SphereGluing

open VertexAlgebraTools Shifted AffineYangian

variable {R : Type*} [CommRing R] {s p : R} {x : AffineYangian s p}

private theorem reversal_scalar (s p r : R) :
    reversal s p (algebraMap R (AffineYangian s p) r) = algebraMap R (AffineYangian s p) r := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, reversal_one]

/-- The transpose of an origin element belongs to the chart at infinity. -/
theorem reversal_origin (hx : x ∈ shifted s p) : reversal s p x ∈ shiftedInf s p := by
  induction hx using Algebra.adjoin_induction with
  | mem _ hx =>
    rcases hx with ((⟨i, rfl⟩|⟨i, rfl⟩)|⟨i, rfl⟩)
    · rw [reversal_e]; exact f_mem₁ _ _ i
    · rw [reversal_f]; exact e_mem₁ _ _ i
    · rw [reversal_psi]; exact p_mem₁ _ _ i
  | algebraMap r => rw [reversal_scalar]; exact Subalgebra.algebraMap_mem _ _
  | add _ _ _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul _ _ _ _ ha hb => rw [reversal_mul]; exact mul_mem hb ha

/-- The transpose of a chart element at infinity belongs to the origin chart. -/
theorem reversal_infinity (hx : x ∈ shiftedInf s p) : reversal s p x ∈ shifted s p := by
  induction hx using Algebra.adjoin_induction with
  | mem _ hx =>
    rcases hx with ((⟨i, rfl⟩|⟨i, rfl⟩)|⟨i, rfl⟩)
    · rw [reversal_e]; exact f_mem₀ _ _ i
    · rw [reversal_f]; exact e_mem₀ _ _ i
    · rw [reversal_psi]; exact p_mem₀ _ _ i
  | algebraMap r => rw [reversal_scalar]; exact Subalgebra.algebraMap_mem _ _
  | add _ _ _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul _ _ _ _ ha hb => rw [reversal_mul]; exact mul_mem hb ha

/-- The linear identification reversing the order of multiplication between the charts. -/
def transposeChart (s p : R) : shifted s p ≃ₗ[R] shiftedInf s p where
  toFun x := ⟨_, reversal_origin x.property⟩
  invFun x := ⟨_, reversal_infinity x.property⟩
  map_add' x y := Subtype.ext (map_add (reversal s p) x.val y.val)
  map_smul' r x := Subtype.ext (map_smul (reversal s p) r x.val)
  left_inv x := Subtype.ext (reversal_reversal s p x.val)
  right_inv x := Subtype.ext (reversal_reversal s p x.val)

/-- Reversal of multiplication also holds inside the chart subtypes. -/
theorem transposeChart_mul (x y : shifted s p) :
    transposeChart s p (x*y) = transposeChart s p y * transposeChart s p x :=
  Subtype.ext (reversal_mul s p x.val y.val)

end W1Infinity.Yangian.SphereGluing
