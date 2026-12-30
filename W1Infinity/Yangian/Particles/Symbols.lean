module

public import W1Infinity.Yangian.Particles.Functions
public import VertexAlgebraTools.DifferentialOperators.ModuleSymbols

import VertexAlgebraTools.Algebra.SumsAndBinomials
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The two actions on the symbol of a line that crosses the surface

A Miura operator is a symbol `∑ c_{i,s} xⁱ (-ε∂)^(λ-s)`, on which `x` and `∂` act from the left and from the right.
Let the coefficients take values in a space on which two commuting actions of the algebra of M2 branes are given, by
`E, J_n` and by `E', J'_n`, each with creation operators (`IsCurrentAction`). Then there are two such actions on the
symbols:

* `crossLeftEnergy` and `crossLeftCurrent`: `E + ε∂² + 2σ₃ε⁻¹ ∑ₘ (m+1) xᵐ J₋ₘ₋₂` and `J_n + ε⁻¹xⁿ`, multiplied from
  the left;
* `crossRightEnergy` and `crossRightCurrent`: the same expressions in `E', J'_n`, multiplied from the right.

`IsCurrentAction.crossLeft` and `IsCurrentAction.crossRight` say that these are actions with creation operators.
`commute_left_right` says that they commute with each other.

*Proof.* The left action is the one of `IsCurrentAction.particle`, with the additional term `-ε⁻¹(-ε∂)` in the
derivative, which commutes with everything else. For the right action, the multiplication from the right is a
homomorphism of algebras (`symbolHom`). It maps the relations for a particle to the relations for the multiplications
from the right, and the derivative can be replaced by the multiplication by `-∂` from the right, which has the same
commutators.

`coeff_symbolHom_creation` expresses the series of creation operators, multiplied from the right, by the multiplications
by `xᵐ` from the right.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.Particles

open VertexAlgebraTools FormalCalculus Shifted
open Filter
open Finset (range)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Y : Type*} [AddCommGroup Y] [Module R Y]

/-! ### Iterated derivatives -/

section Derivatives

omit [Algebra ℚ R] in
/-- `(ad ∂)ᵏ` of the series of creation operators is its `k`-th derivative. -/
theorem adIter_derivX_creation (s : R) (J : ℤ → Module.End R Y) (r k : ℕ) :
    adIter (derivX s) k (seriesOp (creation J r)) = seriesOp (creation J (r + k)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [adIter, ih, Ring.lie_def, derivX_mul_seriesOp, add_sub_cancel_left]
    rfl

omit [Algebra ℚ R] in
/-- The derivative commutes with operators on the coefficients. -/
theorem lie_derivX_mapCoeff (s : R) (f : Module.End R Y) :
    ⁅(derivX s : Module.End R (HahnSeries ℤ Y)), mapCoeff f⁆ = 0 := by
  rw [Ring.lie_def, sub_eq_zero]
  exact LinearMap.ext fun Ψ => (mapCoeff_derivX f s Ψ).symm

end Derivatives

/-! ### The two actions -/

section Actions

/-- The energy operator of a line that crosses the surface, acting from the left on symbols `∑ c_{i,s} xⁱ (a∂)^(λ-s)`,
`a = -ε`: the operator `E + ε∂² + 2τ ∑ₘ (m+1) xᵐ J₋ₘ₋₂`, where `∂` and `x` are multiplied from the left. -/
def crossLeftEnergy (ε ε' τ : R) (E : Module.End R Y) (J : ℤ → Module.End R Y) :
    Module.End R (HahnSeries ℤ (HahnSeries ℤ Y)) :=
  addE ε τ (mapCoeff (mapCoeff E)) (mapCoeff (derivX 0) + (-ε') • mulX (-1)) fun r => mapCoeff (seriesOp (creation J r))

/-- The current `J_n + xⁿ/ε`, acting from the left on symbols. -/
def crossLeftCurrent (ε' : R) (J : ℤ → Module.End R Y) (n : ℤ) : Module.End R (HahnSeries ℤ (HahnSeries ℤ Y)) :=
  mapCoeff (mapCoeff (J n)) + ε' • mapCoeff (mulX n)

/-- The energy operator of a line that crosses the surface, acting from the right on symbols. -/
def crossRightEnergy (ε ε' τ lam : R) (E : Module.End R Y) (J : ℤ → Module.End R Y) :
    Module.End R (HahnSeries ℤ (HahnSeries ℤ Y)) :=
  addE ε τ (mapCoeff (mapCoeff E)) (ε' • mulX (-1)) fun r => symbolHom (-ε) lam (derivX 0) (seriesOp (creation J r))

/-- The current `J_n + xⁿ/ε`, acting from the right on symbols. -/
def crossRightCurrent (ε ε' lam : R) (J : ℤ → Module.End R Y) (n : ℤ) :
    Module.End R (HahnSeries ℤ (HahnSeries ℤ Y)) :=
  mapCoeff (mapCoeff (J n)) + ε' • symbolHom (-ε) lam (derivX 0) (mulX n)

variable {σ₂ σ₃ ψ : R} {E : Module.End R Y} {J : ℤ → Module.End R Y} (h : IsCurrentAction σ₂ σ₃ ψ E J) {ε ε' : R}
  (hε : ε' * ε = 1) (hc : ε ^ 3 + σ₂ * ε = σ₃)
include h hε hc

/-- **The left action on symbols.** -/
theorem IsCurrentAction.crossLeft :
    IsCurrentAction σ₂ σ₃ ψ (crossLeftEnergy ε ε' (σ₃ * ε') E J) (crossLeftCurrent ε' J) := by
  obtain ⟨τ, hτ, h2, h3⟩ : ∃ τ, τ = σ₃ * ε' ∧ σ₂ = τ - ε ^ 2 ∧ σ₃ = ε * τ :=
    ⟨σ₃ * ε', rfl, by linear_combination ε' * hc - (σ₂ + ε ^ 2) * hε, by linear_combination (-σ₃) * hε⟩
  rw [← hτ]
  subst h2 h3
  let φ := mapCoeffHom R (HahnSeries ℤ Y)
  have hu : ∀ Z : Module.End R (HahnSeries ℤ Y), ⁅(-ε') • (mulX (-1) : Module.End R (HahnSeries ℤ (HahnSeries ℤ Y))),
      mapCoeff Z⁆ = 0 := fun Z => by
    rw [laurent_smul_lie, Ring.lie_def, show (mulX (-1) : Module.End R (HahnSeries ℤ (HahnSeries ℤ Y))) * mapCoeff Z =
      mapCoeff Z * mulX (-1) from rfl, sub_self, smul_zero]
  have hp := ((h.isParticle 0).map φ).changeDeriv (d' := mapCoeff (derivX 0) + (-ε') • mulX (-1))
    (by
      rw [add_lie, mapCoeffHom_apply, hu, lie_mapCoeff_mapCoeff, lie_derivX_mapCoeff, add_zero]
      exact map_zero φ)
    (fun n => by
      rw [add_lie, mapCoeffHom_apply, hu, lie_mapCoeff_mapCoeff, lie_derivX_mapCoeff, add_zero]
      exact map_zero φ)
    (fun n => by
      rw [add_lie, mapCoeffHom_apply, mapCoeffHom_apply, hu, lie_mapCoeff_mapCoeff, Ring.lie_def, derivX_mul_mulX,
        add_sub_cancel_left, add_zero]
      exact map_smul φ _ _)
    (fun r => by
      rw [add_lie, mapCoeffHom_apply, mapCoeffHom_apply, hu, lie_mapCoeff_mapCoeff, Ring.lie_def, derivX_mul_seriesOp,
        add_sub_cancel_left, add_zero]
      rfl)
  exact hp.isCurrentAction ((h.map (mapCoeffHom R Y)).map φ) hε

/-- **The right action on symbols.** -/
theorem IsCurrentAction.crossRight (lam : R) : IsCurrentAction σ₂ σ₃ ψ (crossRightEnergy ε ε' (σ₃ * ε') lam E J)
    (crossRightCurrent ε ε' lam J) := by
  obtain ⟨τ, hτ, h2, h3⟩ : ∃ τ, τ = σ₃ * ε' ∧ σ₂ = τ - ε ^ 2 ∧ σ₃ = ε * τ :=
    ⟨σ₃ * ε', rfl, by linear_combination ε' * hc - (σ₂ + ε ^ 2) * hε, by linear_combination (-σ₃) * hε⟩
  rw [← hτ]
  subst h2 h3
  let φ := symbolHom (-ε) lam (derivX (0 : R) : Module.End R (HahnSeries ℤ Y))
  have hu : ∀ Z : Module.End R (HahnSeries ℤ Y), ⁅ε' • (mulX (-1) : Module.End R (HahnSeries ℤ (HahnSeries ℤ Y))),
      φ Z⁆ = φ ⁅(derivX (0 : R) : Module.End R (HahnSeries ℤ Y)), Z⁆ := fun Z => by
    have e := lie_mulX_symbolHom (-ε) lam (derivX (0 : R)) Z
    rw [laurent_smul_lie, e]
    linear_combination (norm := module) hε • φ ⁅(derivX (0 : R) : Module.End R (HahnSeries ℤ Y)), Z⁆
  have hp := ((h.isParticle 0).map φ).changeDeriv (d' := ε' • mulX (-1))
    (by rw [hu, lie_derivX_mapCoeff, map_zero])
    (fun n => by rw [hu, lie_derivX_mapCoeff, map_zero])
    (fun n => by rw [hu, Ring.lie_def, derivX_mul_mulX, add_sub_cancel_left, map_smul])
    (fun r => by
      rw [hu, Ring.lie_def, derivX_mul_seriesOp, add_sub_cancel_left]
      rfl)
  have hm : ∀ f : Module.End R Y, φ (mapCoeff f) = mapCoeff (mapCoeff f) := fun f =>
    symbolHom_of_commute _ _ (lie_derivX_mapCoeff 0 f)
  have e := hp.isCurrentAction ((h.map (mapCoeffHom R Y)).map φ) hε
  simp only [hm] at e
  exact e

end Actions

/-! ### The two actions commute -/

section Commute

omit [Algebra ℚ R] in
/-- Power series of operators commute if their coefficients do. -/
theorem commute_seriesOp_seriesOp {a b : ℕ → Module.End R Y} (h : ∀ m n, Commute (a m) (b n)) :
    Commute (seriesOp a) (seriesOp b) := by
  rw [commute_iff_lie_eq, lie_seriesOp_seriesOp]
  have e : (fun n => ∑ m ∈ range (n + 1), ⁅a m, b (n - m)⁆) = 0 := funext fun n =>
    Finset.sum_eq_zero fun m _ => (commute_iff_lie_eq).mp (h _ _)
  rw [e, map_zero]

omit [Algebra ℚ R] in
/-- An operator on the coefficients commutes with a power series of operators if it commutes with the coefficients. -/
theorem commute_mapCoeff_seriesOp {f : Module.End R Y} {a : ℕ → Module.End R Y} (h : ∀ m, Commute f (a m)) :
    Commute (mapCoeff f) (seriesOp a) := by
  rw [commute_iff_lie_eq, lie_mapCoeff_seriesOp]
  have e : (fun m => ⁅f, a m⁆) = 0 := funext fun m => (commute_iff_lie_eq).mp (h _)
  rw [e, map_zero]

omit [Algebra ℚ R] in
/-- An operator that commutes with a current commutes with the coefficients of the series of creation operators. -/
theorem commute_creation {f : Module.End R Y} {J : ℤ → Module.End R Y} (h : ∀ n, Commute f (J n)) (r m : ℕ) :
    Commute f (creation J r m) := by
  induction r generalizing m with
  | zero => exact h _
  | succ r ih => exact (ih _).smul_right _

variable {ε ε' τ lam : R} {E E' : Module.End R Y} {J J' : ℤ → Module.End R Y}

/-- The operators from which the right action on symbols is built: if an operator commutes with them, it commutes with
the energy operator. -/
theorem commute_crossRightEnergy {W : Module.End R (HahnSeries ℤ (HahnSeries ℤ Y))}
    (h1 : Commute W (mapCoeff (mapCoeff E))) (h2 : Commute W (mulX (-1)))
    (h3 : Commute W (symbolHom (-ε) lam (derivX 0) (seriesOp (creation J 1)))) :
    Commute W (crossRightEnergy ε ε' τ lam E J) :=
  (h1.add_right (((h2.smul_right _).mul_right (h2.smul_right _)).smul_right _)).add_right (h3.smul_right _)

/-- The same statement for the current. -/
theorem commute_crossRightCurrent {W : Module.End R (HahnSeries ℤ (HahnSeries ℤ Y))} {n : ℤ}
    (h1 : Commute W (mapCoeff (mapCoeff (J n)))) (h2 : Commute W (symbolHom (-ε) lam (derivX 0) (mulX n))) :
    Commute W (crossRightCurrent ε ε' lam J n) := h1.add_right (h2.smul_right _)

omit [Algebra ℚ R] in
/-- The operators from which the left action on symbols is built: if an operator commutes with them, it commutes with
the energy operator. -/
theorem commute_crossLeftEnergy {W : Module.End R (HahnSeries ℤ (HahnSeries ℤ Y))}
    (h1 : Commute (mapCoeff (mapCoeff E)) W) (h2 : Commute (mapCoeff (derivX 0) + (-ε') • mulX (-1)) W)
    (h3 : Commute (mapCoeff (seriesOp (creation J 1))) W) : Commute (crossLeftEnergy ε ε' τ E J) W :=
  (h1.add_left ((h2.mul_left h2).smul_left _)).add_left (h3.smul_left _)

omit [Algebra ℚ R] in
/-- The same statement for the current. -/
theorem commute_crossLeftCurrent {W : Module.End R (HahnSeries ℤ (HahnSeries ℤ Y))} {n : ℤ}
    (h1 : Commute (mapCoeff (mapCoeff (J n))) W) (h2 : Commute (mapCoeff (mulX n)) W) :
    Commute (crossLeftCurrent ε' J n) W := h1.add_left (h2.smul_left _)

/-- The left derivative commutes with all multiplications from the right. -/
theorem commute_leftDeriv_symbolHom (hε : ε' * ε = 1) (Z : Module.End R (HahnSeries ℤ Y)) :
    Commute (mapCoeff (derivX 0) + (-ε') • mulX (-1)) (symbolHom (-ε) lam (derivX 0) Z) := by
  have e1 : mapCoeff (derivX (0 : R)) = symbolHom (-ε) lam (derivX 0) (derivX 0 : Module.End R (HahnSeries ℤ Y)) :=
    (symbolHom_of_commute _ _ (lie_self _)).symm
  have e2 := lie_mulX_symbolHom (-ε) lam (derivX (0 : R)) Z
  rw [commute_iff_lie_eq, laurent_add_lie, laurent_smul_lie, e2, e1]
  have e3 : ⁅symbolHom (-ε) lam (derivX 0) (derivX 0 : Module.End R (HahnSeries ℤ Y)),
      symbolHom (-ε) lam (derivX 0) Z⁆ =
        symbolHom (-ε) lam (derivX 0) ⁅(derivX (0 : R) : Module.End R (HahnSeries ℤ Y)), Z⁆ := by
    rw [Ring.lie_def, Ring.lie_def, map_sub, map_mul, map_mul]
  rw [e3]
  linear_combination (norm := module) (-hε) • symbolHom (-ε) lam (derivX 0)
    ⁅(derivX (0 : R) : Module.End R (HahnSeries ℤ Y)), Z⁆

/-- The operators on `Y`, the powers of `x` and the series of creation operators of the left action commute with those
of the right action, if the two actions on `Y` commute. -/
theorem commute_left_right (hε : ε' * ε = 1) (hEE : Commute E E') (hEJ : ∀ n, Commute E (J' n))
    (hJE : ∀ n, Commute (J n) E') (hJJ : ∀ m n, Commute (J m) (J' n)) :
    Commute (crossLeftEnergy ε ε' τ E J) (crossRightEnergy ε ε' τ lam E' J') ∧
      (∀ n, Commute (crossLeftEnergy ε ε' τ E J) (crossRightCurrent ε ε' lam J' n)) ∧
      (∀ n, Commute (crossLeftCurrent ε' J n) (crossRightEnergy ε ε' τ lam E' J')) ∧
      ∀ m n, Commute (crossLeftCurrent ε' J m) (crossRightCurrent ε ε' lam J' n) := by
  -- the building blocks on the right as multiplications from the right
  have hm : ∀ f : Module.End R Y, symbolHom (-ε) lam (derivX 0) (mapCoeff f) = mapCoeff (mapCoeff f) := fun f =>
    symbolHom_of_commute _ _ (lie_derivX_mapCoeff 0 f)
  have hd : ∀ f : Module.End R Y, Commute (mapCoeff (derivX 0) + (-ε') • mulX (-1)) (mapCoeff (mapCoeff f)) := by
    intro f
    rw [← hm f]
    exact commute_leftDeriv_symbolHom hε _
  have hp : Commute (mapCoeff (derivX 0) + (-ε') • mulX (-1) : Module.End R (HahnSeries ℤ (HahnSeries ℤ Y)))
      (mulX (-1)) := Commute.add_left rfl ((Commute.refl _).smul_left _)
  -- multiplications by powers of `x` from the right
  have hx : ∀ {F : Module.End R (HahnSeries ℤ Y)}, (∀ n, Commute F (mulX n)) → ∀ n,
      Commute (mapCoeff F) (symbolHom (-ε) lam (derivX 0) (mulX n)) := fun {F} hF n =>
    commute_mapCoeff_symbolHom _ _ fun k => by
      rw [adIter_derivX_mulX]
      exact (hF _).smul_right _
  -- multiplications by the series of creation operators from the right
  have hs : ∀ {F : Module.End R (HahnSeries ℤ Y)}, (∀ r, Commute F (seriesOp (creation J' r))) →
      Commute (mapCoeff F) (symbolHom (-ε) lam (derivX 0) (seriesOp (creation J' 1))) := fun {F} hF =>
    commute_mapCoeff_symbolHom _ _ fun k => by
      rw [adIter_derivX_creation]
      exact hF _
  have x1 : ∀ (f : Module.End R Y) n, Commute (mapCoeff f) (mulX n) := fun f n => rfl
  have x2 : ∀ (a : ℕ → Module.End R Y) n, Commute (seriesOp a) (mulX n) := fun a n =>
    LinearMap.ext fun Ψ => seriesOp_mulX a n Ψ
  have x3 : ∀ m n, Commute (mulX m : Module.End R (HahnSeries ℤ Y)) (mulX n) := fun m n => by
    rw [Commute, SemiconjBy, mulX_mul, mulX_mul, add_comm]
  have mm : ∀ {F : Module.End R (HahnSeries ℤ Y)} {G : Module.End R (HahnSeries ℤ Y)}, Commute F G →
      Commute (mapCoeff F) (mapCoeff G) := fun hFG => hFG.map (mapCoeffHom R (HahnSeries ℤ Y))
  have mm1 : ∀ {F G : Module.End R Y}, Commute F G → Commute (mapCoeff F) (mapCoeff G) := fun hFG =>
    hFG.map (mapCoeffHom R Y)
  refine ⟨commute_crossLeftEnergy ?_ ?_ ?_, fun n => commute_crossLeftEnergy ?_ ?_ ?_,
    fun n => commute_crossLeftCurrent ?_ ?_, fun m n => commute_crossLeftCurrent ?_ ?_⟩
  · exact commute_crossRightEnergy (mm (mm1 hEE)) rfl (hs fun r => commute_mapCoeff_seriesOp (commute_creation hEJ r))
  · exact commute_crossRightEnergy (hd _) hp (commute_leftDeriv_symbolHom hε _)
  · exact commute_crossRightEnergy (mm (commute_mapCoeff_seriesOp fun m => (commute_creation (fun n =>
      (hJE n).symm) 1 m)).symm) rfl (hs fun r => commute_seriesOp_seriesOp fun m n =>
        commute_creation (fun k => (commute_creation (fun l => (hJJ l k).symm) 1 m).symm) r n)
  · exact commute_crossRightCurrent (mm (mm1 (hEJ n))) (hx (x1 E) n)
  · exact commute_crossRightCurrent (hd _) (commute_leftDeriv_symbolHom hε _)
  · exact commute_crossRightCurrent (mm (commute_mapCoeff_seriesOp fun m => (commute_creation (fun l =>
      (hJJ l n).symm) 1 m)).symm) (hx (x2 _) n)
  · exact commute_crossRightEnergy (mm (mm1 (hJE n))) rfl
      (hs fun r => commute_mapCoeff_seriesOp (commute_creation (hJJ n) r))
  · exact commute_crossRightEnergy (mm (x1 E' n).symm) rfl (hs fun r => (x2 _ n).symm)
  · exact commute_crossRightCurrent (mm (mm1 (hJJ m n))) (hx (x1 (J m)) n)
  · exact commute_crossRightCurrent (mm (x1 (J' n) m).symm) (hx (x3 m) n)

end Commute

/-! ### The coefficients of the two actions -/

section Coefficients

omit [Algebra ℚ R] in
/-- The coefficients of the derivatives of the series of creation operators:
`(m+1)⋯(m+k+1) J₋ₘ₋ₖ₋₂ = (m+k+1) (m+k)(m+k-1)⋯(m+1) J₋ₘ₋ₖ₋₂`. -/
theorem creation_succ_eq (J : ℤ → Module.End R Y) (k m : ℕ) : creation J (k + 1) m =
    ((((m + k : ℕ) : R) + 1) * descPoch ((m + k : ℕ) : R) k) • J (-((m + k : ℕ) : ℤ) - 2) := by
  induction k generalizing m with
  | zero => rw [creation_one, descPoch_zero, mul_one, Nat.add_zero]
  | succ k ih =>
    rw [creation, ih, smul_smul, show m + 1 + k = m + (k + 1) by ring, descPoch_succ]
    push_cast
    congr 1
    ring

/-- The series of creation operators, multiplied from the right, is the sum of the products of its coefficients with the
powers of `x`. In every coefficient of a symbol the sum is finite. -/
theorem coeff_symbolHom_creation (a lam : R) (J : ℤ → Module.End R Y) (Φ : HahnSeries ℤ (HahnSeries ℤ Y)) (s i : ℤ) :
    ∀ᶠ k : ℕ in atTop, ((symbolHom a lam (derivX 0) (seriesOp (creation J 1)) Φ).coeff s).coeff i =
      ∑ m ∈ range k, ((m : R) + 1) • J (-(m : ℤ) - 2)
        (((symbolHom a lam (derivX 0) (mulX m) Φ).coeff s).coeff i) := by
  obtain ⟨S, hS⟩ := exists_coeff_eq_zero Φ
  obtain ⟨n, hn⟩ : ∃ n : ℕ, s < S + n := ⟨(s - S + 1).toNat, by omega⟩
  -- the terms with a fixed number of derivatives
  have key : ∀ l ∈ range n, ∀ᶠ k : ℕ in atTop, (seriesOp (creation J (1 + l)) (Φ.coeff (s - l))).coeff i =
      ∑ m ∈ range k, (((m : R) + 1) * descPoch (m : R) l) •
        J (-(m : ℤ) - 2) ((Φ.coeff (s - l)).coeff (i - (m - l))) := by
    intro l _
    obtain ⟨K, hK⟩ := exists_coeff_eq_zero (Φ.coeff (s - l))
    filter_upwards [eventually_ge_atTop (l + (i - K + 1).toNat)] with k hk
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le (show l ≤ k by omega)
    rw [coeff_seriesOp _ hK (k := c) (by omega), Finset.sum_range_add, Finset.sum_eq_zero (s := range l) fun m hm => by
      rw [descPoch_natCast, Nat.descFactorial_of_lt (Finset.mem_range.mp hm), Nat.cast_zero, mul_zero, zero_smul],
      zero_add]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [add_comm 1 l, creation_succ_eq, add_comm m l, LinearMap.smul_apply,
      show i - (((l + m : ℕ) : ℤ) - l) = i - m by push_cast; ring]
  filter_upwards [(eventually_all_finset (range n)).mpr key] with k hk
  rw [symbolHom_apply, coeff_triangularOp _ hS hn, HahnSeries.coeff_sum]
  have e : ∀ m : ℕ, ((symbolHom a lam (derivX 0) (mulX m) Φ).coeff s).coeff i = ∑ l ∈ range n,
      (a ^ l * genChoose (lam - s + l) l) • (descPoch (m : R) l) • (Φ.coeff (s - l)).coeff (i - (m - l)) := fun m => by
    rw [symbolHom_apply, coeff_triangularOp _ hS hn, HahnSeries.coeff_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [symbolCoeff, adIter_derivX_mulX, LinearMap.smul_apply, LinearMap.smul_apply, HahnSeries.coeff_smul,
      HahnSeries.coeff_smul, coeff_mulX, Int.cast_natCast]
  simp only [e, map_sum, map_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [symbolCoeff, adIter_derivX_creation, LinearMap.smul_apply, HahnSeries.coeff_smul, hk l hl, Finset.smul_sum]
  exact Finset.sum_congr rfl fun m _ => by module

variable (ε ε' τ lam : R) (E : Module.End R Y) (J : ℤ → Module.End R Y) (Φ : HahnSeries ℤ (HahnSeries ℤ Y)) (s i : ℤ)

omit [Algebra ℚ R] in
/-- The coefficients of `crossLeftCurrent ε' J n Φ`. -/
theorem coeff_crossLeftCurrent (n : ℤ) : ((crossLeftCurrent ε' J n Φ).coeff s).coeff i =
    J n ((Φ.coeff s).coeff i) + ε' • (Φ.coeff s).coeff (i - n) := rfl

/-- The coefficients of `crossRightCurrent ε ε' lam J n Φ`. -/
theorem coeff_crossRightCurrent (n : ℤ) : ((crossRightCurrent ε ε' lam J n Φ).coeff s).coeff i =
    J n ((Φ.coeff s).coeff i) + ε' • ((symbolHom (-ε) lam (derivX 0) (mulX n) Φ).coeff s).coeff i := rfl

omit [Algebra ℚ R] in
/-- The coefficients of `crossLeftEnergy ε ε' τ E J Φ`. The sum can be cut off at any large `k`. -/
theorem coeff_crossLeftEnergy : ∀ᶠ k : ℕ in atTop, ((crossLeftEnergy ε ε' τ E J Φ).coeff s).coeff i =
    E ((Φ.coeff s).coeff i) + ε • ((((i : R) + 1) * (i + 2)) • (Φ.coeff s).coeff (i + 2) -
      (2 * ε' * ((i : R) + 1)) • (Φ.coeff (s + 1)).coeff (i + 1) + ε' ^ 2 • (Φ.coeff (s + 2)).coeff i) +
        (2 * τ) • ∑ m ∈ range k, ((m : R) + 1) • J (-(m : ℤ) - 2) ((Φ.coeff s).coeff (i - m)) := by
  obtain ⟨K, hK⟩ := exists_coeff_eq_zero (Φ.coeff s)
  filter_upwards [eventually_ge_atTop (i - K + 1).toNat] with k hk
  have e1 : ((seriesOp (creation J 1)) (Φ.coeff s)).coeff i =
      ∑ m ∈ range k, ((m : R) + 1) • J (-(m : ℤ) - 2) ((Φ.coeff s).coeff (i - m)) := by
    rw [coeff_seriesOp _ hK (k := k) (by omega)]
    exact Finset.sum_congr rfl fun m _ => by rw [creation_one, LinearMap.smul_apply]
  rw [← e1]
  change E ((Φ.coeff s).coeff i) + ε • (((i : R) + 1 + 0) • ((((i + 1 : ℤ) : R) + 1 + 0) •
    (Φ.coeff s).coeff (i + 1 + 1) + (-ε') • (Φ.coeff (s - -1)).coeff (i + 1)) +
      (-ε') • (((i : R) + 1 + 0) • (Φ.coeff (s - -1)).coeff (i + 1) +
      (-ε') • (Φ.coeff (s - -1 - -1)).coeff i)) + (2 * τ) • ((seriesOp (creation J 1)) (Φ.coeff s)).coeff i = _
  rw [show i + 1 + 1 = i + 2 by ring, show s - -1 - -1 = s + 2 by ring, show s - -1 = s + 1 by ring]
  push_cast
  module

/-- The coefficients of `crossRightEnergy ε ε' τ lam E J Φ`. The sum can be cut off at any large `k`. -/
theorem coeff_crossRightEnergy : ∀ᶠ k : ℕ in atTop, ((crossRightEnergy ε ε' τ lam E J Φ).coeff s).coeff i =
    E ((Φ.coeff s).coeff i) + (ε * ε' ^ 2) • (Φ.coeff (s + 2)).coeff i +
        (2 * τ) • ∑ m ∈ range k, ((m : R) + 1) • J (-(m : ℤ) - 2)
          (((symbolHom (-ε) lam (derivX 0) (mulX m) Φ).coeff s).coeff i) := by
  filter_upwards [coeff_symbolHom_creation (-ε) lam J Φ s i] with k hk
  rw [← hk]
  change E ((Φ.coeff s).coeff i) + ε • (ε' • ε' • (Φ.coeff (s - -1 - -1)).coeff i) + (2 * τ) •
    ((symbolHom (-ε) lam (derivX 0) (seriesOp (creation J 1)) Φ).coeff s).coeff i = _
  rw [show s - -1 - -1 = s + 2 by ring]
  module

end Coefficients

end W1Infinity.Yangian.Particles
