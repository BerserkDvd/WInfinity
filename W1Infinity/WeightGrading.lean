module

public import W1Infinity.Character
public import VertexAlgebraTools.Conformal.Gradings
public import W1Infinity.LowSpin

import VertexAlgebraTools.Conformal.EnergyOperators

/-!
# The grading of `W_{1+∞}` by conformal weight

The spaces `W1Inf.wt R ε₁ ε₂ ψ n` of vectors of conformal weight `n` form a grading of `W_{1+∞}` in the sense of
`WeightGrading`, over every base ring and for all parameters (`W1Inf.weightGrading`). It has all the properties that
a vertex operator algebra of CFT type asks of its grading, and it is compatible with the conformal vector:

* `W1Inf.weightGrading_free`: the space of weight `n` is free, with a basis of the monomials of weight `n`;
* `W1Inf.weightGrading_finiteType`: it is finitely generated. Its rank is the number of monomials of weight `n`
  (`W1Inf.finrank_wt`), whose generating function is MacMahon's function `∏ₖ (1 - qᵏ)^(-k)` (`macMahon_mul_prod`);
* `W1Inf.weightGrading_cftType`: there are no vectors of negative weight, and the space of weight `0` is spanned by
  the vacuum;
* `W1Inf.weightGrading_isCompatible`: the conformal vector `T = W1Inf.stress` has weight `2`, and `L₀ = T₍₁₎` acts on
  the space of weight `n` as multiplication by `n`.

So for all `ε₁, ε₂, ψ ∈ ℂ` the algebra `W_{1+∞}` satisfies the axioms on the grading in the definition of a vertex
operator algebra in the library Lean_VOA of F. K. Popov and L. Rastelli (arXiv:2611.06616).

## Proofs

The operator `L₀` is an energy operator, and the monomials are a basis of eigenvectors (`W1Inf.stress_one`). So this is
the grading of `VertexAlgebraTools.Conformal.EnergyOperators` for a basis with weights. There are finitely many
monomials of weight `n`, and the only one of weight `0` is the vacuum.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools W1Infinity.Fock VertexSuperAlgebra

namespace W1Inf

variable (R : Type*) [CommRing R] [Algebra ℚ R] (ε₁ ε₂ ψ : R)

/-- The space of weight `n` is the span of the monomials of weight `n`. -/
private theorem wt_eq_basisWt : wt R ε₁ ε₂ ψ = basisWt basis wMonWeight :=
  funext fun _ => Submodule.ext fun _ => mem_wt.trans (mem_basisWt (b := basis) (w := wMonWeight)).symm

/-- `W_{1+∞}` is the direct sum of its spaces of fixed conformal weight. -/
theorem isInternal_wt : DirectSum.IsInternal (wt R ε₁ ε₂ ψ) :=
  wt_eq_basisWt R ε₁ ε₂ ψ ▸ isInternal_basisWt basis wMonWeight

/-- **The grading of `W_{1+∞}` by conformal weight**, over every base ring and for all parameters. The space of
weight `n` is `wt R ε₁ ε₂ ψ n`, spanned by the basis vectors of the monomials of weight `n`. -/
def weightGrading : WeightGrading R (W1Inf R ε₁ ε₂ ψ) where
  wt := wt R ε₁ ε₂ ψ
  isInternal := isInternal_wt R ε₁ ε₂ ψ
  vac_mem := vac_mem_wt
  prod_mem hx hy n := prod_mem_wt hx hy n

/-- The space of weight `n` of the grading is `wt R ε₁ ε₂ ψ n`. -/
@[simp] theorem weightGrading_wt : (weightGrading R ε₁ ε₂ ψ).wt = wt R ε₁ ε₂ ψ := rfl

/-- There are no nonzero vectors of negative weight. -/
theorem wt_eq_bot {n : ℤ} (hn : n < 0) : wt R ε₁ ε₂ ψ n = ⊥ :=
  (Submodule.eq_bot_iff _).mpr fun _ hx => eq_zero_of_wt_neg hn hx

/-- The grading is the one that is defined by the eigenvalues of `L₀` on the monomials. -/
private theorem weightGrading_eq : weightGrading R ε₁ ε₂ ψ =
    eigenGrading (isEnergyOperator_prod_one (stress_zero ε₁ ε₂ ψ)) basis wMonWeight
      fun m => stress_one ε₁ ε₂ ψ (basis_mem_wt m) := by
  simp only [weightGrading, eigenGrading, wt_eq_basisWt]

/-- The spaces of fixed weight are free: the monomials of weight `n` are a basis. -/
theorem weightGrading_free : (weightGrading R ε₁ ε₂ ψ).Free :=
  weightGrading_eq R ε₁ ε₂ ψ ▸ eigenGrading_free _ _ _ _

/-- The spaces of fixed weight are finitely generated: there are finitely many monomials of weight `n`. -/
theorem weightGrading_finiteType : (weightGrading R ε₁ ε₂ ψ).FiniteType :=
  weightGrading_eq R ε₁ ε₂ ψ ▸ eigenGrading_finiteType _ _ _ _ fun d => Set.finite_coe_iff.mp (finite_ofWeight d)

/-- The grading is of CFT type: the space of weight `0` is spanned by the vacuum, and there are no vectors of
negative weight. -/
theorem weightGrading_cftType : (weightGrading R ε₁ ε₂ ψ).CFTType :=
  weightGrading_eq R ε₁ ε₂ ψ ▸ eigenGrading_cftType _ _ _ _ vac_eq_basis.symm fun _ =>
    ⟨wMonWeight_eq_zero, fun h => h ▸ wMonWeight_zero⟩

/-- The conformal vector `W1Inf.stress` of `W1Inf.virasoro` is compatible with the grading: it has weight `2`, and
`L₀` acts on the space of weight `n` as multiplication by `n`. -/
theorem weightGrading_isCompatible : (weightGrading R ε₁ ε₂ ψ).IsCompatible (virasoro ε₁ ε₂ ψ) :=
  weightGrading_eq R ε₁ ε₂ ψ ▸ eigenGrading_isCompatible _ _ _ _ rfl

end W1Inf

end W1Infinity
