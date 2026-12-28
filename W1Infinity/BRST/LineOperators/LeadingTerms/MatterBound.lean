module

public import W1Infinity.BRST.LineOperators.LeadingTerms.MatterLeading
public import W1Infinity.BRST.LineOperators.Weights.MatterWeights

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The upper bound for the line spaces, `N = M`

Let `Ψ` be irrational, and let `ρ` and `σ` be representations of `𝔤𝔩(M|L)` with finite bases. The line space
`Hom_{𝔤[t]}(σ, V^Ψ_ρ ⊗ Sb)` (`matterLine Ψ ρ σ`) is the direct sum of the spaces `matterLineWeight Ψ ρ σ w` of the
elements of the line weight `w = 0, 1, 2, …`. For the line weight the currents and the letters `x_a` have the weight
one, `y_a` and the letters of `ρ` have the weight zero.

* `matterLine_upperBound`: **the space of the elements of the line weight `w` has at most the dimension of the space of
  the equivariant maps of the weight `w` from `σ` to `ρ ⊗ F`**, where `F` is the free supercommutative algebra of the
  letters `x_a₍₋ᵢ₎`, `y_a₍₋ᵢ₎`, and this dimension is finite.
* `matterLineLeading`: the injective linear map of these spaces.
* `mem_matterLineWeight_iff`: the relation to the conformal weight, for which the currents and `y_a` have the weight
  one, `x_a` and the letters of `ρ` the weight zero. Let the sums `∑_a w_a` for the weights of `ρ` and of `σ` be the
  numbers `r` and `s`. An element of the line space has the line weight `w` if and only if it has the conformal weight
  `h = w + s - r`. For representations of the contravariant types `l` and `m` one has `r = -|l|`, `s = -|m|`, so
  `w = h + |m| - |l|`.

*Proof of the last statement.* The difference `h - w` of the two weights is the number of the letters `y` minus the
number of the letters `x`. This is the charge of the free pairs for the zero mode of `∑_a E_aa`. The total charge of a
homomorphism is `s`, and the charge of the Weyl module is `r`. This is `matterEnergy_ghostWeight` in `MatterWeights`,
where the conformal weight `h` is compared with the one for which `y_a` and `x_a` have the weight `1/2`. The latter is
the mean value of `h` and `w`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE
open scoped TensorProduct

variable {K : Type*} [Field K] [Algebra ℚ K] {I J J' : Type*} [DecidableEq I]

/-! ### The conformal weight -/

section Conformal

variable {p : I → Parity} [Fintype I] {Ψ : K} {ρ : GlRep K p J}

omit [Algebra ℚ K] [DecidableEq I] [Fintype I] in
/-- A linear relation between three systems of weights gives the same relation between the energy operators. -/
private theorem two_energy_eq {G : Type*} {D : LinearOPE K G} (w₁ w₂ w₃ : Weight D)
    (h : ∀ a m, 2 * w₁.deg a m = 2 * w₂.deg a m + w₃.deg a m) (v : D.Voa) :
    (2 : K) • w₁.energy v = (2 : K) • w₂.energy v + w₃.energy v := by
  refine Voa.linearMap_ext (f := (2 : K) • w₁.energy) (g := (2 : K) • w₂.energy + w₃.energy) ?_
    (fun a m v _ hv => ?_) v
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, Weight.energy_vac, smul_zero, add_zero]
  · simp only [LinearMap.add_apply, LinearMap.smul_apply] at hv ⊢
    have h1 := congrArg (Int.cast : ℤ → K) (h a m)
    have h2 := congrArg (Voa.op D a m) hv
    push_cast at h1
    simp only [map_add, map_smul] at h2
    rw [w₁.energy_op, w₂.energy_op, w₃.energy_op]
    linear_combination (norm := module) h1 • Voa.op D a m v + h2

/-- The energy for the weights `1/2` of `y_a` and `x_a` is the mean value of the energy for the weights one of `y_a` and
zero of `x_a`, and of twice the line weight. -/
private theorem two_matterEnergy_pairWeight (v : MatterExt Ψ ρ) : (2 : K) • matterEnergy Ψ ρ (pairWeight p) v =
    (2 : K) • matterLineEnergy Ψ ρ v + matterEnergy Ψ ρ (ghostWeight p) v := by
  induction v using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add, smul_add, hx, hy]
    module
  | tmul u w =>
    have h1 := two_energy_eq (ρ.weightAbove (Ψ - sdim K p) 1) (ρ.lineWeight Ψ) (ρ.weightAbove (Ψ - sdim K p) 1) (by
      rintro (a | j) m
      · change 2 * (((2 : ℕ) : ℤ) - (2 : ℕ) * (m + 1)) =
          2 * (((1 : ℕ) : ℤ) - (1 : ℕ) * (m + 1)) + (((2 : ℕ) : ℤ) - (2 : ℕ) * (m + 1))
        push_cast; ring
      · change 2 * (((0 : ℕ) : ℤ) - (2 : ℕ) * (m + 1)) =
          2 * (((0 : ℕ) : ℤ) - (1 : ℕ) * (m + 1)) + (((0 : ℕ) : ℤ) - (2 : ℕ) * (m + 1))
        push_cast; ring) u
    have h2 := two_energy_eq (pairWeight p) (pairLineWeight K p) (ghostWeight p) (by
      rintro (a | a) m
      · change 2 * (((1 : ℕ) : ℤ) - (2 : ℕ) * (m + 1)) =
          2 * (((1 : ℕ) : ℤ) - (1 : ℕ) * (m + 1)) + (((0 : ℕ) : ℤ) - (2 : ℕ) * (m + 1))
        push_cast; ring
      · change 2 * (((1 : ℕ) : ℤ) - (2 : ℕ) * (m + 1)) =
          2 * (((0 : ℕ) : ℤ) - (1 : ℕ) * (m + 1)) + (((2 : ℕ) : ℤ) - (2 : ℕ) * (m + 1))
        push_cast; ring) w
    rw [matterEnergy, matterEnergy, tensorEnergy_tmul, tensorEnergy_tmul, matterLineEnergy_tmul, smul_add,
      TensorProduct.smul_tmul', ← TensorProduct.tmul_smul, h1, h2, TensorProduct.add_tmul, TensorProduct.tmul_add,
      TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']
    module

end Conformal

/-! ### The upper bound -/

section Bound

variable {p : I → Parity} [Fintype I]

/-- **The elements of the line weight `w` of the line space for `N = M`.** For the line weight the currents and the
letters `x_a` have the weight one, the letters `y_a` and the letters of the representation `ρ` have the weight zero. -/
abbrev matterLineWeight (Ψ : K) (ρ : GlRep K p J) (σ : GlRep K p J') (w : ℤ) : Submodule K (matterLine Ψ ρ σ) :=
  homWeight (matterExtCurrents Ψ ρ) (matterModule Ψ ρ) σ (matterLineEnergy Ψ ρ) w

variable {Ψ : K} {ρ : GlRep K p J} {σ : GlRep K p J'}

/-- **The line weight and the conformal weight.** Let the sums `∑_a w_a` for the weights of `ρ` and of `σ` be the
numbers `r` and `s`. An element `Φ` of the line space has the line weight `w` if and only if the vectors `Φ_j` have the
conformal weight `w + s - r`, where the currents and the letters `y_a` have the conformal weight one, and the letters
`x_a` and the letters of `ρ` the conformal weight zero. The energy operator `matterEnergy` is twice the conformal
weight. -/
theorem mem_matterLineWeight_iff {r s : ℤ} (hr : ∀ j, ∑ a, ρ.wt j a = r) (hs : ∀ j, ∑ a, σ.wt j a = s) {w : ℤ}
    {Φ : matterLine Ψ ρ σ} : Φ ∈ matterLineWeight Ψ ρ σ w ↔
      ∀ j, matterEnergy Ψ ρ (ghostWeight p) (Φ.1 j) = ((2 * (w + s - r) : ℤ) : K) • Φ.1 j := by
  have : CharZero K := algebraRat.charZero K
  refine forall_congr' fun j => ?_
  -- the energy for the conformal weight is `2(E + s - r)`, where `E` is the energy for the line weight
  have h1 : matterEnergy Ψ ρ (ghostWeight p) (Φ.1 j) =
      (2 : K) • (matterLineEnergy Ψ ρ (Φ.1 j) + ((s - r : ℤ) : K) • Φ.1 j) := by
    linear_combination (norm := module) (2 : K) • matterEnergy_ghostWeight Φ.2 hr hs j +
      two_matterEnergy_pairWeight (Φ.1 j)
  rw [h1]
  constructor
  · intro h
    rw [h]
    push_cast
    module
  · intro h
    refine smul_right_injective _ (two_ne_zero (α := K)) ?_
    change (2 : K) • matterLineEnergy Ψ ρ (Φ.1 j) = (2 : K) • ((w : K) • Φ.1 j)
    push_cast at h
    linear_combination (norm := module) h

variable (ρ σ) (hΨ : ∀ q : ℚ, algebraMap ℚ K q ≠ Ψ) [Finite J]
include hΨ

/-- **The leading part of the elements of the line space**: the map from the elements of the line weight `w` to the
equivariant maps of the weight `w` from `σ` to `ρ ⊗ F`. The components of the image of `Φ` are the vectors `θ(Φ_j)`,
where `θ` is the map `matterLeading Ψ ρ`. -/
def matterLineLeading (w : ℤ) : matterLineWeight Ψ ρ σ w →ₗ[K] lineInv 0 ρ (fun _ => 0) σ w :=
  (isLeadingMap_matterLeading Ψ ρ hΨ).homLeading σ w

/-- **The leading part determines the elements of the line space.** -/
theorem matterLineLeading_injective (w : ℤ) : Function.Injective (matterLineLeading ρ σ hΨ w) :=
  (isLeadingMap_matterLeading Ψ ρ hΨ).homLeading_injective σ w

variable [Finite J']

/-- **The upper bound for the line spaces, `N = M`.** Let `Ψ` be irrational, and let the bases of `ρ` and `σ` be finite.
The line space is the direct sum of the spaces of the elements of the line weights `w = 0, 1, 2, …`. The dimension of
each of these spaces is finite and at most the dimension of the space of the equivariant maps of the weight `w` from `σ`
to `ρ ⊗ F`, where `F` is the free supercommutative algebra of the letters `x_a₍₋ᵢ₎` of the weight `i` and `y_a₍₋ᵢ₎` of
the weight `i - 1`. -/
theorem matterLine_upperBound :
    iSupIndep (fun w : ℕ => matterLineWeight Ψ ρ σ w) ∧ ⨆ w : ℕ, matterLineWeight Ψ ρ σ w = ⊤ ∧
      ∀ w : ℕ, Module.Finite K (matterLineWeight Ψ ρ σ w) ∧
        Module.finrank K (matterLineWeight Ψ ρ σ w) ≤ Module.finrank K (lineInv 0 ρ (fun _ => 0) σ w) := by
  have h1 := isWeightOperator_matterLineEnergy Ψ ρ
  have h2 := isLeadingMap_matterLeading Ψ ρ hΨ
  exact ⟨(iSupIndep_homWeight h1).comp Nat.cast_injective, h2.iSup_homWeight_nat σ h1 fun _ => le_rfl,
    fun w => ⟨h2.finite_homWeight σ w, h2.finrank_homWeight_le σ w⟩⟩

end Bound

end W1Infinity.BRST
