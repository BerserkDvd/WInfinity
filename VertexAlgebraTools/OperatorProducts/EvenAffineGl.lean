module

public import VertexAlgebraTools.OperatorProducts.AffineGlAndPairs
public import VertexAlgebraTools.Algebra.ConstantMatrices
public import VertexAlgebraTools.OperatorProducts.EvenGenerators

/-!
# The currents of `𝔤𝔩(I)` for even indices

The list `glOPE p α β` contains the operator products of the currents `J^{ab}`, `a, b ∈ I`, of `𝔤𝔩(I)` with the form
`α str(xy) + β str(x) str(y)`, where `p` gives the parities of the indices
(`VertexAlgebraTools.OperatorProducts.AffineGlAndPairs`). This file is about the case in which all indices are even
(`evenGlOPE I α β`). Then all generators are even, and there are no signs. With the Kronecker symbols `δ` (`dl`) the
operator products are

`J^{ab}(z) J^{cd}(w) ~ (α δ_ad δ_cb + β δ_ab δ_cd)/(z-w)² + (δ_cb J^{ad}(w) - δ_ad J^{cb}(w))/(z-w)`.

The first term is `evenGlOPE_double`, and the second one is `linComb_evenGlOPE`. If the set `I` is finite, these are
the currents of the Lie algebra of matrices with the form `α tr(xy) + β tr(x) tr(y)` (`glOPE_eq_lieOPE` in
`VertexAlgebraTools.AffineAlgebras.LieAlgebras`).
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra LinearOPE

/-- **The currents of `𝔤𝔩(I)` with the form `α tr(xy) + β tr(x) tr(y)`**: the list of their operator products, for a set
`I` of even indices. -/
abbrev evenGlOPE {R : Type*} [CommRing R] (I : Type*) [DecidableEq I] (α β : R) : LinearOPE R (I × I) :=
  glOPE (fun _ => Parity.even) α β

variable {R : Type*} [CommRing R] {I : Type*} [DecidableEq I]

/-- All currents of `𝔤𝔩(I)` are even if all indices are even. -/
instance (α β : R) : IsEven (evenGlOPE I α β) := ⟨fun _ => rfl⟩

/-- **The simple pole of two currents of `𝔤𝔩(I)`**, for even indices: linear combinations with the coefficients of
`δ_cb J^{ad} - δ_ad J^{cb}`. -/
theorem linComb_evenGlOPE (α β : R) {M : Type*} [AddCommGroup M] [Module R M] (v : I × I → M) (a b c d : I) :
    Finsupp.linearCombination R v ((evenGlOPE I α β).lin (a, b) (c, d)) =
      dl R c b • v (a, d) - dl R a d • v (c, b) := by
  refine (linComb_glBracket (fun _ => Parity.even) (a, b) (c, d) v).trans ?_
  rw [Parity.add_self, Parity.koszulSign_even_left, one_smul, dl_comm c b, dl_comm a d, dl, dl, ite_smul, ite_smul,
    one_smul, one_smul, zero_smul, zero_smul]

/-- **The double pole of two currents of `𝔤𝔩(I)`**, for even indices. -/
theorem evenGlOPE_double (α β : R) (a b c d : I) : (evenGlOPE I α β).double (a, b) (c, d) =
    α * (dl R c b * dl R a d) + β * (dl R a b * dl R c d) := by
  change α * (if b = c ∧ a = d then sgn R Parity.even else 0) +
    β * ((if a = b then sgn R Parity.even else 0) * if c = d then sgn R Parity.even else 0) = _
  rw [sgn_even, dl_comm c b, dl, dl, dl, dl]
  by_cases h : b = c <;> by_cases h' : a = d <;> simp [h, h']

end VertexAlgebraTools
