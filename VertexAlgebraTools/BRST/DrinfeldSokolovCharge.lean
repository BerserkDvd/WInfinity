module

public import VertexAlgebraTools.BRST.Charge
public import VertexAlgebraTools.BRST.DrinfeldSokolovCurrents

import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The BRST operator on the hatted currents of a graded Lie superalgebra

The setting is that of `BRST.DrinfeldSokolovCurrents`: `𝔤 = 𝔪 ⊕ 𝔭`, where `𝔪` is the span of the basis vectors of
positive degree. Let `Q` be the BRST operator of `𝔪` for the currents `Y_a + χ_a`, where the `χ_a` are numbers. The main
statement is `Q_hat`: for `x ∈ 𝔭`, and with the supertrace `posTrace(a,x)` of `ad a ad x` on `𝔪` without intermediate
vectors in `𝔭`,

    Q Ŷ_x = ∑_{a, l} f_ax^l c^a₍₋₁₎Ŷ_l + ∑_a (κ(a,x) + posTrace(a,x)) ∂c^a - ∑_{a, j} f_ax^j χ_j c^a,

where `a` and `j` run over the basis of `𝔪` and `l` over the basis of `𝔭`. The right side is `chargeHat`. It is assumed
that the scalars are a field and that the energy of the ghosts is diagonalizable with the eigenvalues `0, 1, 2, …`
(`GhostFields.Positive`).

*Proof.* Both sides have the ghost number one. So by `GhostFields.detect` it is enough to compare their images under the
modes `b_e₍ₘ₎`, `m ≥ 0`. On the left use the Cartan relation `b_e₍ₘ₎Q + (-1)^{|e|} Q b_e₍ₘ₎ = (-1)^{|e|} J^tot_e₍ₘ₎`
with `J^tot_e = Ŷ_e + χ_e` (`tot_eq`) and the products of the hatted currents, on the right those with the ghosts.

*Source.* For simple `𝔤` and without neutral ghosts this is formula (2.6) of V. Kac and M. Wakimoto,
arXiv:math-ph/0304011.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.DrinfeldSokolov

open VertexSuperAlgebra LinearOPE

variable {X 𝕜 W : Type*} [Fintype X] {deg : X → ℤ} [Fintype {x // 0 < deg x}] [DecidableEq {x // 0 < deg x}]

namespace HatData

section Ring

variable [CommRing 𝕜] [Algebra ℚ 𝕜] [AddCommGroup W] [Module 𝕜 W] [VertexSuperAlgebra 𝕜 W] {g : SuperLie X 𝕜}
  {κ : InvariantForm g} {hdeg : ∀ a b c, g.f a b c ≠ 0 → deg c = deg a + deg b} (S : HatData κ deg hdeg W)

/-- The hatted current `Ŷ_x` for `x` of degree `≤ 0`, and zero otherwise. -/
def low (x : X) : W := if deg x ≤ 0 then S.hat x else 0

/-- **The value of the BRST operator on the hatted current** `Ŷ_x`, for the currents `Y_a + χ_a` (`Q_hat`). -/
def chargeHat (χ : X → 𝕜) (x : X) : W :=
  ∑ a, ∑ l, g.f a.1 x l • prod (𝕜 := 𝕜) (-1) (S.F.c a) (S.low l) +
      ∑ a, (κ.B a.1 x + posTrace g deg a.1 x) • T (𝕜 := 𝕜) (S.F.c a) -
    ∑ a, (∑ l : {x // 0 < deg x}, g.f a.1 x l.1 * χ l.1) • S.F.c a

/-- The vector `chargeHat χ x` has the ghost number one. -/
private theorem num_chargeHat (χ : X → 𝕜) (x : X) : S.F.num (S.chargeHat χ x) = S.chargeHat χ x := by
  have h1 : ∀ l, S.F.num (S.low l) = 0 := fun l => by
    rw [low]; split_ifs
    · exact S.num_hat l
    · exact map_zero _
  simp only [chargeHat, map_sub, map_add, map_sum, map_smul, S.F.num_prod, S.F.num_c, S.F.num_T_c, h1, map_zero,
    add_zero]

/-- The products of a mode `b_e₍ₘ₎`, `m ≥ 0`, with the hatted currents of degree `≤ 0`. -/
private theorem b_low (e : {x // 0 < deg x}) (l : X) (m : ℕ) : prod (𝕜 := 𝕜) (m : ℤ) (S.F.b e) (S.low l) =
    if m = 0 then (if deg l ≤ 0 then ∑ j : {x // 0 < deg x}, g.f e.1 l j.1 • S.F.b j else 0) else 0 := by
  rw [low]
  by_cases hl : deg l ≤ 0
  · rw [ite_eq_left hl, ite_eq_left hl, S.b_hat]
  · rw [ite_eq_right hl, ite_eq_right hl, map_zero, ite_self]

/-- The parity of a ghost. -/
local notation "γ" => SuperLie.ghostPar (posPart g deg hdeg)

/-- The terms with a product of three ghosts on the two sides of the equation agree. -/
private theorem cubic (e : {x // 0 < deg x}) (x : X) :
    ∑ a, ∑ l, g.f a.1 x l • Parity.koszulSign 𝕜 (γ e) (γ a) • prod (𝕜 := 𝕜) (-1) (S.F.c a)
        (if deg l ≤ 0 then ∑ j : {x // 0 < deg x}, g.f e.1 l j.1 • S.F.b j else 0) =
      -(g.s e.1 • S.F.matrixCurrent (g.par e.1 + g.par x) (lowerMatrix g deg e.1 x)) := by
  have h1 : ∀ a l, g.f a.1 x l • Parity.koszulSign 𝕜 (γ e) (γ a) • prod (𝕜 := 𝕜) (-1) (S.F.c a)
        (if deg l ≤ 0 then ∑ j : {x // 0 < deg x}, g.f e.1 l j.1 • S.F.b j else 0) =
      ∑ j : {x // 0 < deg x}, (if deg l ≤ 0 then g.f a.1 x l * (Parity.koszulSign 𝕜 (γ e) (γ a) *
        (g.f e.1 l j.1 * Parity.koszulSign 𝕜 (γ a) (γ j))) else 0) • S.F.E j a := fun a l => by
    split_ifs
    · simp only [map_sum, map_smul, S.F.c_b_normal, Finset.smul_sum, smul_smul]
    · simp
  simp only [h1, GhostFields.matrixCurrent, Finset.smul_sum, ← Finset.sum_neg_distrib, smul_smul, ← neg_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  rw [lowerMatrix, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs
  · rw [g.skew x a.1 l]
    by_cases h2 : g.f a.1 x l = 0
    · rw [h2]; ring
    · by_cases h3 : g.f e.1 l j.1 = 0
      · rw [h3]; ring
      · have h4 : Parity.koszulSign 𝕜 (γ e) (γ a) *
            Parity.koszulSign 𝕜 (γ a) (γ j) = g.s e.1 *
              Parity.koszulSign 𝕜 (g.par e.1 + g.par x) (g.par e.1 + g.par x) *
                Parity.koszulSign 𝕜 (g.par x) (g.par a.1) := by
          unfold SuperLie.ghostPar SuperLie.s posPart
          rw [g.hom _ _ _ h3, g.hom _ _ _ h2]
          cases g.par e.1 <;> cases g.par a.1 <;> cases g.par x <;> simp
        linear_combination (g.f a.1 x l * g.f e.1 l j.1) * h4
  · ring

/-- The images of `chargeHat χ x` under the modes `b_e₍ₘ₎`, `m ≥ 0`. -/
private theorem b_chargeHat (χ : X → 𝕜) (e : {x // 0 < deg x}) (x : X) (m : ℕ) :
    prod (𝕜 := 𝕜) (m : ℤ) (S.F.b e) (S.chargeHat χ x) =
      if m = 0 then g.s e.1 • (∑ l, g.f e.1 x l • S.low l -
          (∑ l : {x // 0 < deg x}, g.f e.1 x l.1 * χ l.1) • vac (𝕜 := 𝕜) -
          S.F.matrixCurrent (g.par e.1 + g.par x) (lowerMatrix g deg e.1 x))
      else if m = 1 then (g.s e.1 * (κ.B e.1 x + posTrace g deg e.1 x)) • vac (𝕜 := 𝕜) else 0 := by
  have hs : (posPart g deg hdeg).s e = g.s e.1 := rfl
  have h3 : prod (𝕜 := 𝕜) (m : ℤ) (S.F.b e) (∑ a, (∑ l : {x // 0 < deg x}, g.f a.1 x l.1 * χ l.1) • S.F.c a) =
      if m = 0 then (g.s e.1 * ∑ l : {x // 0 < deg x}, g.f e.1 x l.1 * χ l.1) • vac (𝕜 := 𝕜) else 0 := by
    simp only [map_sum, map_smul, S.F.bc]
    by_cases hm : m = 0
    · simp only [hm, and_true, ite_true, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, smul_smul, hs]
      rw [mul_comm]
    · simp [hm]
  have h2 : prod (𝕜 := 𝕜) (m : ℤ) (S.F.b e) (∑ a, (κ.B a.1 x + posTrace g deg a.1 x) • T (𝕜 := 𝕜) (S.F.c a)) =
      if m = 1 then (g.s e.1 * (κ.B e.1 x + posTrace g deg e.1 x)) • vac (𝕜 := 𝕜) else 0 := by
    simp only [map_sum, map_smul, S.F.b_T_c]
    by_cases hm : m = 1
    · simp only [hm, and_true, ite_true, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, smul_smul, hs]
      rw [mul_comm]
    · simp [hm]
  have h1 : prod (𝕜 := 𝕜) (m : ℤ) (S.F.b e) (∑ a, ∑ l, g.f a.1 x l • prod (𝕜 := 𝕜) (-1) (S.F.c a) (S.low l)) =
      if m = 0 then g.s e.1 • ∑ l, g.f e.1 x l • S.low l -
        g.s e.1 • S.F.matrixCurrent (g.par e.1 + g.par x) (lowerMatrix g deg e.1 x) else 0 := by
    simp only [map_sum, map_smul, S.F.b_c_normal, S.b_low]
    by_cases hm : m = 0
    · simp only [hm, and_true, ite_true, smul_add, Finset.sum_add_distrib]
      rw [S.cubic, neg_add_eq_sub, Finset.smul_sum]
      congr 1
      simp only [smul_ite, smul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true, hs]
      exact Finset.sum_congr rfl fun l _ => smul_comm _ _ _
    · simp [hm]
  rw [chargeHat, map_sub, map_add, h1, h2, h3]
  by_cases hm : m = 0
  · subst hm
    simp only [ite_true, zero_ne_one, ite_false, add_zero, smul_sub, smul_smul]
    abel
  · simp [hm]

/-! ### The left side -/

variable (M : MatterCurrents S.F) {χ : X → 𝕜} (hM : ∀ a, M.K a = S.Y.X a.1 + χ a.1 • vac (𝕜 := 𝕜))

include hM

/-- The total currents of `𝔪` are the hatted currents, up to the constants `χ_a`. -/
theorem tot_eq (a : {x // 0 < deg x}) : M.tot a = S.hat a.1 + χ a.1 • vac (𝕜 := 𝕜) := by
  rw [MatterCurrents.tot, hM, hat, show S.F.J a = S.F.matrixCurrent (g.par a.1) (posMatrix g deg a.1) from rfl]
  abel

/-- The images of `Q Ŷ_x` under the modes `b_e₍ₘ₎`, `m ≥ 0`, for `x` of degree `≤ 0`. -/
private theorem b_Q_hat (e : {x // 0 < deg x}) {x : X} (hx : deg x ≤ 0) (m : ℕ) :
    prod (𝕜 := 𝕜) (m : ℤ) (S.F.b e) (M.Q (S.hat x)) =
      if m = 0 then g.s e.1 • (∑ l, g.f e.1 x l • S.low l -
          (∑ l : {x // 0 < deg x}, g.f e.1 x l.1 * χ l.1) • vac (𝕜 := 𝕜) -
          S.F.matrixCurrent (g.par e.1 + g.par x) (lowerMatrix g deg e.1 x))
      else if m = 1 then (g.s e.1 * (κ.B e.1 x + posTrace g deg e.1 x)) • vac (𝕜 := 𝕜) else 0 := by
  have hs : (posPart g deg hdeg).s e = g.s e.1 := rfl
  rw [M.cartan, S.b_hat, S.tot_eq M hM, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
    vac_prod_ne _ _ (by omega), smul_zero, add_zero, hs]
  by_cases h0 : m = 0
  · subst h0
    rw [ite_eq_left rfl, ite_eq_left rfl, Nat.cast_zero, S.hat_zero_general e.1 hx, map_sum, ← smul_neg, ← smul_add]
    congr 1
    have h1 : ∑ l, g.f e.1 x l • S.low l = ∑ l, if deg l ≤ 0 then g.f e.1 x l • S.hat l else 0 :=
      Finset.sum_congr rfl fun l _ => by rw [low, smul_ite, smul_zero]
    simp only [map_smul, M.Q_b, S.tot_eq M hM, smul_add, smul_smul, Finset.sum_add_distrib, ← Finset.sum_smul]
    rw [sum_split (deg := deg) fun c => g.f e.1 x c • S.hat c, h1]
    abel
  · rw [ite_eq_right h0, ite_eq_right h0, map_zero, smul_zero, neg_zero, zero_add, S.hat_pos e.1 x m (by omega)]
    split_ifs
    · rw [smul_smul]
    · rw [smul_zero]

end Ring

section Field

variable [Field 𝕜] [Algebra ℚ 𝕜] [AddCommGroup W] [Module 𝕜 W] [VertexSuperAlgebra 𝕜 W] {g : SuperLie X 𝕜}
  {κ : InvariantForm g} {hdeg : ∀ a b c, g.f a b c ≠ 0 → deg c = deg a + deg b} (S : HatData κ deg hdeg W)
  (M : MatterCurrents S.F) {χ : X → 𝕜}

/-- **The BRST operator on the hatted currents** of degree `≤ 0`, if the ghosts satisfy `GhostFields.Positive`:
`Q Ŷ_x = ∑ f_ax^l c^a₍₋₁₎Ŷ_l + ∑ (κ(a,x) + posTrace(a,x)) ∂c^a - ∑ f_ax^j χ_j c^a`. -/
theorem Q_hat (hF : S.F.Positive) (hM : ∀ a, M.K a = S.Y.X a.1 + χ a.1 • vac (𝕜 := 𝕜)) {x : X} (hx : deg x ≤ 0) :
    M.Q (S.hat x) = S.chargeHat χ x := by
  refine sub_eq_zero.mp (S.F.detect hF (d := 0) ?_ fun e m => ?_)
  · rw [map_sub, M.num_Q, S.num_hat, map_zero, zero_add, S.num_chargeHat]; simp
  · rw [map_sub, S.b_Q_hat M hM e hx, S.b_chargeHat, sub_self]

end Field

end HatData

end VertexAlgebraTools.DrinfeldSokolov
