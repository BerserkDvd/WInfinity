module

public import W1Infinity.Yangian.Diagonal.DiagonalDescent
import W1Infinity.Yangian.Diagonal.DiagonalError
import W1Infinity.Yangian.Restriction.HighestDescent

/-!
# Specializing the diagonal correction

A field extension splitting the cubic is sufficient since
the family of ordered lower terms descends.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.YangianCharts.Diagonal

open VertexAlgebraTools GeneratingFunctions W1Infinity.Yangian W1Infinity.Yangian.AffineYangian
  W1Infinity.Yangian.Shifted
open W1Infinity.Yangian.Shifted.PBW

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

/-- Every correction belongs to the ordered span of strictly smaller first indices. -/
theorem error_mem (K : Type u) [Field K] [Algebra ℚ K] (s p : K) (n : ℕ) :
    errorTerm s p n ∈ Submodule.span K (terms s p n) := by
  obtain ⟨L, _, g, x, y, hs, hp⟩ := field_roots s p
  let _ : Algebra K L := g.toAlgebra
  let _ : Algebra ℚ L := (g.comp (algebraMap ℚ K)).toAlgebra
  let f := (MvPolynomial.aeval (R := ℚ) ![x, y]).toRingHom
  let a := MvPolynomial.X (0 : Fin 2) (R := ℚ)
  let b := MvPolynomial.X (1 : Fin 2) (R := ℚ)
  have h₂ : f (sigma₂ a b) = sigma₂ x y := by simp [f, a, b, sigma₂, eps₃]
  have h₃ : f (sigma₃ a b) = sigma₃ x y := by simp [f, a, b, sigma₃, eps₃]
  exact descend (L := L) hs hp n (ascend f h₂ h₃ n (universal_error n))

end W1Infinity.YangianCharts.Diagonal
