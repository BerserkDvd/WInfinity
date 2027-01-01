module

public import VertexAlgebraTools.Conformal.EnergyOperators
public import VertexAlgebraTools.Algebra.WeightSeries
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Counting a basis of eigenvectors

For a module graded by the natural numbers with a homogeneous basis the character is
the generating function of the numbers of basis vectors (`eigenCharacter_eq`).
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open PowerSeries

variable {I : Type*} (u : I → ℕ)

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The ranks of the eigenspaces for the natural number eigenvalues. -/
def eigenCharacter (E : Module.End R M) : PowerSeries ℤ :=
  PowerSeries.mk fun n => (Module.finrank R (E.eigenspace (n : R)) : ℤ)

/-- If a basis consists of eigenvectors of `E` with the natural numbers `u i` as eigenvalues, the ranks of the
eigenspaces are the numbers of basis vectors with these eigenvalues. -/
theorem eigenCharacter_eq [Nontrivial R] [Algebra ℚ R] (b : Module.Basis I R M)
    (E : Module.End R M) (h : ∀ i, E (b i) = (u i : R) • b i) :
    eigenCharacter E = weightSeries u := by
  ext n
  have e : E.eigenspace (n : R) = basisWt b u (n : ℤ) := by
    ext x
    rw [Module.End.mem_eigenspace_iff, mem_basisWt_iff_eigen h, Int.cast_natCast]
  rw [eigenCharacter, weightSeries, coeff_mk, coeff_mk, e, Module.finrank_eq_nat_card_basis (basisWtBasis b u n)]

end VertexAlgebraTools
