module


public import VertexAlgebraTools.OperatorProducts.TensorProducts
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# The total currents for `N = M`, and the coset

Let `p` be the parities of a finite set `I` of indices, `M` of them even and `L` odd. For `N = M` the matter algebra is
the tensor product of the affine algebra `V^Ψ(𝔤𝔩(M|L))` with the algebra `Sb` of the free pairs `x_a`, `y_a`, `a ∈ I`
(`Matter`). The sum of the currents of the first factor and of the bilinears `y_a x_b` of the second one are currents of
`𝔤𝔩(M|L)` (`totalCurrent`). Their level is `Ψ - 1`, because the bilinears have the level `-1` (`totalCurrent_hasOPE`).
The coset is the commutant of the total currents (`cornerCoset`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open VertexAlgebraTools VertexSuperAlgebra LinearOPE
open scoped TensorProduct

variable {R : Type*} [CommRing R] [Algebra ℚ R]

section Gl

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- `V^Ψ(gl(I)) ⊗ Sb(I)`. -/
abbrev Matter (p : I → Parity) (Ψ : R) : Type _ := VGl p Ψ ⊗[R] FreePairs R p

/-- The total currents of `gl(I)` in `V^Ψ(gl(I)) ⊗ Sb(I)`. -/
def totalCurrent (p : I → Parity) (Ψ : R) (x : I × I) : Matter p Ψ :=
  curr p (Ψ - sdim R p) 1 x ⊗ₜ[R] vac (𝕜 := R) +
    vac (𝕜 := R) ⊗ₜ[R] bilinear R (Voa.gen (pairOPE R p)) x

/-- The total currents have level `Ψ - 1`. -/
theorem totalCurrent_hasOPE (p : I → Parity) (Ψ : R) :
    HasOPE (glOPE p (Ψ - 1 - sdim R p) 1) (totalCurrent p Ψ) := by
  have h := glOPE_total (gen_hasOPE (glOPE p (Ψ - sdim R p) 1)) (bilinear_hasOPE (gen_hasOPE (pairOPE R p)))
  rwa [show Ψ - sdim R p + -1 = Ψ - 1 - sdim R p by ring, add_zero] at h

/-- **The coset** `Com(V^{Ψ-1}(gl(I)), V^Ψ(gl(I)) ⊗ Sb(I))`. -/
def cornerCoset (p : I → Parity) (Ψ : R) : VertexSubalgebra R (Matter p Ψ) :=
  commutant R (totalCurrent_hasOPE p Ψ).homog

end Gl

end W1Infinity.BRST
