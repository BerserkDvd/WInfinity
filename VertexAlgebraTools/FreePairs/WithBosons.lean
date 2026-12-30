module

public import VertexAlgebraTools.OperatorProducts.CommutingCurrents
public import VertexAlgebraTools.OperatorProducts.TensorProducts

import VertexAlgebraTools.OperatorProducts.AffineGlAndPairsBasis
import VertexAlgebraTools.OperatorProducts.Unions

/-!
# Commuting currents and free pairs, and the invariants of `𝔤𝔩(M|L)`

Let `p` be the parities of a set `I` of indices, `M` of them even and `L` odd. The fields `y_a = inr a` and
`x_a = inl a` are pairs of symplectic bosons, for even `a`, or fermions, for odd `a`, with `x_a(z)y_b(w) ~ δ_ab/(z-w)`.
The zero modes of the bilinears `y_a x_b` are the action of `𝔤𝔩(M|L)`. A vector is called invariant if they annihilate
it. The invariants in the algebra of the pairs alone are in `VertexAlgebraTools.FreePairs.FockSpace`.

* `heisPairOPE κ p`: commuting currents `c_j` of the levels `κ_j` and the pairs `y_a`, `x_a`. The list satisfies
  skew-symmetry and the Jacobi identity (`heisPairOPE_isLie`), so the ordered words are a basis. The creation operators
  supercommute (`heisPairOPE_op_op`).
* `heisPairInv κ p n`: the invariant vectors in the algebra of `heisPairOPE κ p` that are formed with the `c_j`, the
  `y_a` and the `n`-th derivatives of the `x_a`.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra LinearOPE

variable {R : Type*} [CommRing R]

/-! ### Currents and pairs -/

section Data

variable {J I : Type*} [DecidableEq J] [DecidableEq I]

/-- Commuting currents `c_j` of the levels `κ_j`, and the pairs `y_a`, `x_a`. -/
abbrev heisPairOPE (κ : J → R) (p : I → Parity) : LinearOPE R (J ⊕ (I ⊕ I)) := (heisOPE κ).sum (pairOPE R p)

/-- Commuting currents together with free pairs satisfy skew-symmetry and the Jacobi identity. -/
theorem heisPairOPE_isLie (κ : J → R) (p : I → Parity) : IsLie (heisPairOPE κ p) :=
  (heisOPE_isLie κ).sum (pairOPE_isLie p)

/-- The products `a₍₀₎b` of the free fields are multiples of the vacuum. -/
theorem heisPairOPE_lin (κ : J → R) (p : I → Parity) (a b : J ⊕ (I ⊕ I)) : (heisPairOPE κ p).lin a b = 0 := by
  rcases a with a | a <;> rcases b with b | b <;> simp [LinearOPE.sum, heisOPE, pairOPE]

/-- The creation operators of the free fields supercommute. -/
theorem heisPairOPE_op_op (κ : J → R) (p : I → Parity) (a b : J ⊕ (I ⊕ I)) {l m : ℤ} (hl : l < 0) (hm : m < 0)
    (v : (heisPairOPE κ p).Voa) : Voa.op (heisPairOPE κ p) a l (Voa.op (heisPairOPE κ p) b m v) =
      (heisPairOPE κ p).sg a b • Voa.op (heisPairOPE κ p) b m (Voa.op (heisPairOPE κ p) a l v) := by
  rw [Voa.op_op, heisPairOPE_lin, map_zero, add_zero, const_eq_zero_of_neg _ _ _ hl hm, zero_smul, add_zero]
  rfl

end Data

variable [Algebra ℚ R]

/-! ### Invariants -/

section Invariants

variable {J I : Type*} [DecidableEq J] [DecidableEq I]

/-- **Invariants with derivatives.** The vectors that are formed with the letters `c_j₍₋ₘ₎`, `y_a₍₋ₘ₎`, `m ≥ 1`, and
`x_a₍₋ₘ₎`, `m ≥ n + 1`, and that are annihilated by the zero modes of all bilinears `y_a x_b`. The letters `x_a₍₋ₘ₎`,
`m ≥ n + 1`, are the creation operators of the field `∂ⁿx_a`. -/
def heisPairInv (κ : J → R) (p : I → Parity) (n : ℕ) : Submodule R (heisPairOPE κ p).Voa :=
  Submodule.span R {v | ∃ l : List ((J ⊕ (I ⊕ I)) × ℤ),
      (∀ c ∈ l, c.2 < 0 ∧ ∀ a, c.1 = .inr (.inl a) → c.2 < -n) ∧ v = Voa.word (heisPairOPE κ p) l} ⊓
    ⨅ x : I × I, LinearMap.ker (prod (𝕜 := R) 0 (bilinear R (fun a => Voa.gen (heisPairOPE κ p) (.inr a)) x))

end Invariants

end VertexAlgebraTools
