module

public import W1Infinity.Boxes.OneLeg.LegArray
public import W1Infinity.Boxes.Counting.ComplementSeries

/-!
# Counting finite extensions of one leg

In weight d take a margin of d around the shape. The correspondence
by column heights and the comparison of hook products give the
coefficient of the desired product in that degree.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools PowerSeries ReversePlane

/-- The one-leg series including the MacMahon factor. -/
theorem one_leg_character (i : Fin 3) (D : YoungDiagram) :
    weightSeries (fun T : LegColumns.Extension i D => T.size) =
      macMahon * weightSeries (volume (D := D)) := by
  ext d
  let n := max (D.rowLen 0) (D.colLen 0) + d
  have h : Fits D (n-d) := by simpa [n] using fits D
  have hd : d ≤ n := Nat.le_add_left _ _
  rw [← complement_series hd h, weightSeries, weightSeries, coeff_mk, coeff_mk]
  exact congrArg Nat.cast (Nat.card_congr (LegColumns.equiv i hd h))

/-- The constant coefficient of the MacMahon series rules out the zero series. -/
theorem macMahon_ne_zero : macMahon ≠ 0 := by
  intro he
  have h := macMahon_mul_prod (N := 0) (d := 0) le_rfl
  simp [he] at h

end W1Infinity
