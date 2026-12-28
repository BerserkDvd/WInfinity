module

public import W1Infinity.Construction.Interpolation.Coordinates
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Polynomial structure constants and their uniqueness
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Fock

open scoped TensorProduct
open W1Infinity.Algebra W1Infinity.VOA

/-- **Structure Constant** $c_{m_1, m_2; n}^{m_3} \in \mathbb{Q}[\alpha, \lambda]$ of $\mathcal{W}_{1+\infty}$: the
coefficient of $m_3$ in $(m_1)_{(n)} m_2$ (see Gaiotto, Rapčák and Zhou, arXiv:2309.16929, Proposition 4.4.3). -/
noncomputable def wInfStructConst (n : ℤ) (m₁ m₂ m₃ : WMonomial) : MvPolynomial (Fin 2) ℚ :=
  Classical.choose (W1Infinity.Construction.structure_constants_polynomial n m₁ m₂ m₃)

/-- Exact specialization of `wInfStructConst` at every `L ≥ max (max w₁ w₂) (prodWeight n m₁ m₂)`. -/
theorem wLProdCoord_eq_evalL_wInfStructConst (L : ℕ) (n : ℤ) (m₁ m₂ m₃ : WMonomial)
    (hL : max (max (wMonWeight m₁) (wMonWeight m₂)) (prodWeight n m₁ m₂) ≤ L) :
    wLProdCoord L n m₁ m₂ m₃ = evalL L (wInfStructConst n m₁ m₂ m₃) :=
  Classical.choose_spec (W1Infinity.Construction.structure_constants_polynomial n m₁ m₂ m₃) L hL

theorem wInfStructConst_eq_zero_of_lt {n : ℤ} {m₁ m₂ m₃ : WMonomial}
    (hgt : (wMonWeight m₁ : ℤ) + (wMonWeight m₂ : ℤ) < n + 1) :
    wInfStructConst n m₁ m₂ m₃ = 0 := by
  refine mvPoly2_eq_zero_of_evalL_eventually
    (N₀ := max (max (wMonWeight m₁) (wMonWeight m₂)) (prodWeight n m₁ m₂)) fun L hL => ?_
  rw [← wLProdCoord_eq_evalL_wInfStructConst L n m₁ m₂ m₃ hL]
  exact wLProdCoord_eq_zero_of_lt L n m₁ m₂ m₃ hgt

theorem wInfStructConst_eq_zero_of_weight_ne {n : ℤ} {m₁ m₂ m₃ : WMonomial}
    (hne : wMonWeight m₃ ≠ prodWeight n m₁ m₂) :
    wInfStructConst n m₁ m₂ m₃ = 0 := by
  refine mvPoly2_eq_zero_of_evalL_eventually
    (N₀ := max (max (wMonWeight m₁) (wMonWeight m₂)) (prodWeight n m₁ m₂)) fun L hL => ?_
  rw [← wLProdCoord_eq_evalL_wInfStructConst L n m₁ m₂ m₃ hL]
  exact wLProdCoord_eq_zero_of_weight_ne L n m₁ m₂ m₃ hne

/-- Uniqueness: any `P : MvPolynomial (Fin 2) ℚ` matching `wLProdCoord` for sufficiently large `L`
equals `wInfStructConst` identically. -/
theorem wInfStructConst_unique {n : ℤ} {m₁ m₂ m₃ : WMonomial} {P : MvPolynomial (Fin 2) ℚ} {N₀ : ℕ}
    (h : ∀ L : ℕ, N₀ ≤ L → wLProdCoord L n m₁ m₂ m₃ = evalL L P) :
    wInfStructConst n m₁ m₂ m₃ = P := by
  suffices h0 : wInfStructConst n m₁ m₂ m₃ - P = 0 from sub_eq_zero.mp h0
  refine mvPoly2_eq_zero_of_evalL_eventually
    (N₀ := max N₀ (max (max (wMonWeight m₁) (wMonWeight m₂)) (prodWeight n m₁ m₂))) fun L hL => ?_
  rw [map_sub, ← wLProdCoord_eq_evalL_wInfStructConst L n m₁ m₂ m₃ (le_trans (le_max_right _ _) hL),
    ← h L (le_trans (le_max_left _ _) hL), sub_self]

end W1Infinity.Fock
