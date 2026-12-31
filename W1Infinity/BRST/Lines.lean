module

public import VertexAlgebraTools.OperatorProducts.CommutingCurrents
public import W1Infinity.BRST.TotalCurrents

import VertexAlgebraTools.OperatorProducts.ProductWeights

/-!
# Free fields for the limit of large level

The upper bound for the size of the cosets comes from the limit `Ψ → ∞`. The algebras that occur in it are formed with
commuting currents and free pairs, as in `VertexAlgebraTools.FreePairs.WithBosons`. Let `p` be the parities of a finite
set `I` of indices, `N` of them even and `L` odd.

* `linesOPE p κ`: for every index `a` one current `h_a` of the level `±κ` (`+` for even indices) and the pair `y_a`,
  `x_a`. The fields of one index `a` are called a *line*. There is a homomorphism from `W_{1+∞}` to this algebra
  (`LevelLimit.isRealization_lines`).
* `matterWeight`, `matterWt`: the conformal weights in the algebra `V^Ψ(𝔤𝔩(N|L)) ⊗ Sb` of the case `N = M`. Weights are
  counted in units of `1/2`, so the vectors of `matterWt p Ψ n` have the conformal weight `n/2`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open VertexAlgebraTools VertexSuperAlgebra LinearOPE
open scoped TensorProduct

variable {R : Type*} [CommRing R]

/-! ### Currents and pairs -/

section Data

variable {J I : Type*} [DecidableEq J] [DecidableEq I]

/-- For every index `a` a current `h_a` of the level `±κ` (`+` for even indices) and the pair `y_a`, `x_a`. -/
def linesOPE (p : I → Parity) (κ : R) : LinearOPE R (I ⊕ (I ⊕ I)) :=
  (heisOPE fun a => sgn R (p a) * κ).sum (pairOPE R p)

end Data

/-! ### Conformal weights in the algebra of the case `N = M` -/

section Weights

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I]

/-- The weights of the generators of `V^Ψ(𝔤𝔩(N|L)) ⊗ Sb`: the currents of `𝔤𝔩(N|L)` have the weight one, and the
pairs the weight `1/2`. -/
def matterWeight (p : I → Parity) (Ψ : K) : Weight ((glOPE p (Ψ - sdim K p) 1).sum (pairOPE K p)) :=
  (glWeight p _ _).sum (pairWeight p) rfl

/-- The vectors of the conformal weight `n/2` in `V^Ψ(𝔤𝔩(N|L)) ⊗ Sb`. -/
def matterWt (p : I → Parity) (Ψ : K) (n : ℕ) : Submodule K (Matter p Ψ) :=
  ((matterWeight p Ψ).wtSpace n).map (tensorEquiv (glOPE p (Ψ - sdim K p) 1) (pairOPE K p)).toLinearMap

/-- The weight of a product `x₍ₙ₎y` in `V^Ψ(𝔤𝔩(N|L)) ⊗ Sb`. -/
theorem prod_mem_matterWt {p : I → Parity} {Ψ : K} {a b c : ℕ} {n : ℤ} {x y : Matter p Ψ} (hx : x ∈ matterWt p Ψ a)
    (hy : y ∈ matterWt p Ψ b) (hc : (c : ℤ) = a + b - 2 * (n + 1)) :
    prod (𝕜 := K) n x y ∈ matterWt p Ψ c := by
  obtain ⟨x, hx, rfl⟩ := hx
  obtain ⟨y, hy, rfl⟩ := hy
  refine ⟨prod (𝕜 := K) n x y, (matterWeight p Ψ).prod_mem_wtSpace hx hy hc, ?_⟩
  exact (toTensor _ _).map_prod n x y

/-- A product in `V^Ψ(𝔤𝔩(N|L)) ⊗ Sb` whose weight would be negative vanishes. -/
theorem prod_eq_zero_of_matterWt {p : I → Parity} {Ψ : K} {a b : ℕ} {n : ℤ} {x y : Matter p Ψ}
    (hx : x ∈ matterWt p Ψ a) (hy : y ∈ matterWt p Ψ b) (hc : (a : ℤ) + b < 2 * (n + 1)) :
    prod (𝕜 := K) n x y = 0 := by
  obtain ⟨x, hx, rfl⟩ := hx
  obtain ⟨y, hy, rfl⟩ := hy
  have h := (matterWeight p Ψ).prod_eq_zero_of_lt (n := n) hx hy hc
  have e := (toTensor (glOPE p (Ψ - sdim K p) 1) (pairOPE K p)).map_prod n x y
  rw [h, map_zero] at e
  exact e.symm

end Weights

end W1Infinity.BRST
