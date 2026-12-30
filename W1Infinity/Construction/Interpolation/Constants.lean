module

public import W1Infinity.Construction.Interpolation.Coordinates
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Polynomial structure constants and their uniqueness

For large `L` the product `(U_{m₁})₍ₙ₎U_{m₂}` of two Miura monomials of `L` free bosons of level `α + 1` has unique
coefficients `wLProdCoord L n m₁ m₂ m₃ ∈ ℚ[α]` in the Miura monomials `U_{m₃}`
(`W1Infinity.Construction.Interpolation.Products`). By the theorem `structure_constants_polynomial` in
`W1Infinity.Construction.Interpolation.Coordinates` they are the values at `λ = L` of a polynomial in `α` and `λ`. This
polynomial is the structure constant of `W_{1+∞}` for the monomials `m₁, m₂, m₃` and the integer `n`.

* `wInfStructConst n m₁ m₂ m₃ ∈ ℚ[α, λ]` is the structure constant.
* `wLProdCoord_eq_evalL_wInfStructConst`: its value at `λ = L` is `wLProdCoord L n m₁ m₂ m₃`, for every `L` that is at
  least the weight of `m₁`, the weight of `m₂` and the weight of the product.
* `wInfStructConst_unique`: every polynomial with these values for all sufficiently large `L` is equal to it.
* `wInfStructConst_eq_zero_of_lt`, `wInfStructConst_eq_zero_of_weight_ne`: let `|m|` be the weight of `m`. The structure
  constant is zero if `|m₁| + |m₂| < n + 1`, or if `|m₃|` is not the weight `|m₁| + |m₂| - n - 1` of the product.

The definition takes the polynomial from the existence theorem by the axiom of choice, so it gives no formula for the
coefficients. The uniqueness shows that nothing depends on the choice.

Nothing is stated here about small `L`. That the same polynomials describe the products for every number of bosons is
proved in `W1Infinity.Construction.Interpolation.Continuation`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Fock

open VertexAlgebraTools

open scoped TensorProduct

/-- **The structure constants of `W_{1+∞}`.** The coefficient of `m₃` in the product `(m₁)₍ₙ₎m₂` of two monomials, a
polynomial in `α` and `λ` with rational coefficients (see Gaiotto, Rapčák and Zhou, arXiv:2309.16929,
Proposition 4.4.3). It is the unique polynomial whose value at `λ = L` is the coefficient of the Miura monomial of
`m₃` in the product of those of `m₁` and `m₂` for `L` free bosons, for all large natural numbers `L`
(`wLProdCoord_eq_evalL_wInfStructConst`, `wInfStructConst_unique`). In Lean `α` is the variable `X 0`, and `λ` is
the variable `X 1`. -/
noncomputable def wInfStructConst (n : ℤ) (m₁ m₂ m₃ : WMonomial) : MvPolynomial (Fin 2) ℚ :=
  Classical.choose (W1Infinity.Construction.structure_constants_polynomial n m₁ m₂ m₃)

/-- The value of the structure constant at `λ = L`, a polynomial in `α`, is the coefficient `wLProdCoord L n m₁ m₂ m₃`
for `L` free bosons, for every `L` that is at least the weight of `m₁`, the weight of `m₂` and the weight
`prodWeight n m₁ m₂` of the product. -/
theorem wLProdCoord_eq_evalL_wInfStructConst (L : ℕ) (n : ℤ) (m₁ m₂ m₃ : WMonomial)
    (hL : max (max (wMonWeight m₁) (wMonWeight m₂)) (prodWeight n m₁ m₂) ≤ L) :
    wLProdCoord L n m₁ m₂ m₃ = evalL L (wInfStructConst n m₁ m₂ m₃) :=
  Classical.choose_spec (W1Infinity.Construction.structure_constants_polynomial n m₁ m₂ m₃) L hL

/-- The structure constant is zero if `|m₁| + |m₂| < n + 1`, where `|m|` is the weight of `m`. In this case the weight
of the product would be negative. -/
theorem wInfStructConst_eq_zero_of_lt {n : ℤ} {m₁ m₂ m₃ : WMonomial}
    (hgt : (wMonWeight m₁ : ℤ) + (wMonWeight m₂ : ℤ) < n + 1) :
    wInfStructConst n m₁ m₂ m₃ = 0 := by
  refine mvPoly2_eq_zero_of_evalL_eventually
    (N₀ := max (max (wMonWeight m₁) (wMonWeight m₂)) (prodWeight n m₁ m₂)) fun L hL => ?_
  rw [← wLProdCoord_eq_evalL_wInfStructConst L n m₁ m₂ m₃ hL]
  exact wLProdCoord_eq_zero_of_lt L n m₁ m₂ m₃ hgt

/-- The structure constant is zero if the weight of `m₃` is not the weight of the product `(m₁)₍ₙ₎m₂`
(`prodWeight n m₁ m₂`). -/
theorem wInfStructConst_eq_zero_of_weight_ne {n : ℤ} {m₁ m₂ m₃ : WMonomial}
    (hne : wMonWeight m₃ ≠ prodWeight n m₁ m₂) :
    wInfStructConst n m₁ m₂ m₃ = 0 := by
  refine mvPoly2_eq_zero_of_evalL_eventually
    (N₀ := max (max (wMonWeight m₁) (wMonWeight m₂)) (prodWeight n m₁ m₂)) fun L hL => ?_
  rw [← wLProdCoord_eq_evalL_wInfStructConst L n m₁ m₂ m₃ hL]
  exact wLProdCoord_eq_zero_of_weight_ne L n m₁ m₂ m₃ hne

/-- The coefficients for a large number of bosons determine the structure constant: if a polynomial `P` in `α` and `λ`
over `ℚ` has the value `wLProdCoord L n m₁ m₂ m₃` at `λ = L` for all natural numbers `L ≥ N₀`, for some `N₀`, then
`P` is equal to `wInfStructConst n m₁ m₂ m₃`. -/
theorem wInfStructConst_unique {n : ℤ} {m₁ m₂ m₃ : WMonomial} {P : MvPolynomial (Fin 2) ℚ} {N₀ : ℕ}
    (h : ∀ L : ℕ, N₀ ≤ L → wLProdCoord L n m₁ m₂ m₃ = evalL L P) :
    wInfStructConst n m₁ m₂ m₃ = P := by
  suffices h0 : wInfStructConst n m₁ m₂ m₃ - P = 0 from sub_eq_zero.mp h0
  refine mvPoly2_eq_zero_of_evalL_eventually
    (N₀ := max N₀ (max (max (wMonWeight m₁) (wMonWeight m₂)) (prodWeight n m₁ m₂))) fun L hL => ?_
  rw [map_sub, ← wLProdCoord_eq_evalL_wInfStructConst L n m₁ m₂ m₃ (le_trans (le_max_right _ _) hL),
    ← h L (le_trans (le_max_left _ _) hL), sub_self]

end W1Infinity.Fock
