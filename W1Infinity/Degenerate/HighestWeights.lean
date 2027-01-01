module

public import W1Infinity.Degenerate.EndVectors
public import W1Infinity.Yangian.HighestWeight.HighestModule

import W1Infinity.Yangian.HighestWeight.Classification
import W1Infinity.Yangian.EnergyModes
import W1Infinity.Yangian.JointEigenvectors
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The highest weight vectors that degenerate fields create

A degenerate field `φ⁻` or `φ⁺` of a line with the parameter `ε` creates from the vacuum a vector `w = φ^∓(0)|0⟩`. This
file shows that `w` is a highest weight vector of `W_{1+∞}`, and it computes the function `ψ(u)` of `w`, that is the
eigenvalues of the generators `ψ_n` of the affine Yangian of `gl₁`.

* `isEndVector_fieldLeft`, `isEndVector_fieldRight`: `w` satisfies the equations of `IsEndVector`. They contain only the
  fields of spin one, two and three. Conversely, every vector of a module that satisfies these equations, with the
  charge `∓1/ε`, is the vector `φ^∓(0)|0⟩` of a degenerate field (`W1Infinity.Degenerate.VacuumFields`).
* `IsEndVector.exists_isHighestWeight`: **a vector with these equations is a highest weight vector.** The positive modes
  of the generators of all spins annihilate it, and it is an eigenvector of all zero modes.
* `IsEndVector.psiSeries_left`, `IsEndVector.psiSeries_right`: the function is
  `ψ(u) = (u + σ₃ψ)(u + ε)/(u² + εu + σ₃/ε)` for `φ⁻` and
  `ψ(u) = (u² + (2σ₃ψ - ε)u + σ₃ψ(σ₃ψ - ε) + σ₃/ε)/(u(u + σ₃ψ - ε))` for `φ⁺`. Let `ε = εₖ`, and let `εᵢ`, `εⱼ` be the
  two other parameters. Then `u² + εu + σ₃/ε = (u - εᵢ)(u - εⱼ)`, and the second numerator is
  `(u + σ₃ψ + εᵢ)(u + σ₃ψ + εⱼ)`.
* `IsEndVector.exists_linearEquiv`: irreducible modules of the same level that contain such vectors `w ≠ 0`, for the
  same `ε` and the same sort of the field, are isomorphic.

In the products `σ₃ψ` the letter `ψ` is the level. The function for `φ⁻` is the one of the irreducible module with one
box at infinity in the direction `k` (`W1Infinity.Degenerate.PlanePartitions`), see (4.12) of Gaiotto and Rapčák,
arXiv:2012.04118, and (3.13) of Gaberdiel, Li, Peng and Zhang, arXiv:1711.07449. The second paper proposes the function
of the conjugate module, (3.16)–(3.18), with the charges (3.24) and (3.25), and this is the function for `φ⁺`.

*Proof.* For the first statement one applies the commutators of `φ` with `J₁` and with `E = V₋₂ + σ₃∑(m+1)J₋ₘ₋₂J_m` to
the vacuum. They give `L₋₁φ_i|0⟩ = (i+1)φ_{i+1}|0⟩` and two expressions for `Ew`, and these are the equation for
`V₋₂w`. The mode `J₂` of this equation is the equation for `L₀w`.

For the second statement let `t` be the operator with `e_{n+1} = [t, e_n]`, where `e₀ = J₋₁` and `e₁ = L₋₁`. One
applies `L₁` to the equation for `V₋₂w` once and twice. This expresses `V₋₁w` and `V₀w` by `L₋₁w`, `J₋₁w` and `w`. So
`tw = τw`, and `e₂w = [t, L₋₁]w` is a combination of `e₁w` and `e₀w`. Hence `e_{n+2}w = a e_{n+1}w + b e_n w` for all
`n`, and `ψ_n w = J₁e_n w` satisfies the same recursion. So `w` is a joint eigenvector of the `ψ_n`, and it is a
highest weight vector (`W1Inf.exists_isHighestWeight`). The recursion gives the function `ψ(u)`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Degenerate

open VertexAlgebraTools GeneratingFunctions W1Infinity.W1Inf Filter
open Finset (range)

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### The commutators of the currents on vectors -/

section Commutators

variable {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₂ ψ : R} {M : Type*} [AddCommGroup M] [Module R M]
  [VertexModule R (W1Inf R ε₁ ε₂ ψ) M]

omit [Algebra ℚ R] in
/-- A commutator, applied to a vector. -/
private theorem apply_comm {A B C : Module.End R M} (h : A * B - B * A = C) (x : M) : A (B x) = B (A x) + C x := by
  rw [← h, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, add_sub_cancel]

private theorem modeJ_modeL (m n : ℤ) (x : M) : modeJ ε₁ ε₂ ψ M m (modeL ε₁ ε₂ ψ M n x) =
    modeL ε₁ ε₂ ψ M n (modeJ ε₁ ε₂ ψ M m x) + (m : R) • modeJ ε₁ ε₂ ψ M (m + n) x :=
  apply_comm ((currentModes ε₁ ε₂ ψ M).JL m n) x

private theorem modeJ_modeV (m n : ℤ) (x : M) : modeJ ε₁ ε₂ ψ M m (modeV ε₁ ε₂ ψ M n x) =
    modeV ε₁ ε₂ ψ M n (modeJ ε₁ ε₂ ψ M m x) + (2 * (m : R)) • modeL ε₁ ε₂ ψ M (m + n) x :=
  apply_comm (lie_modeJ_modeV ε₁ ε₂ ψ M m n) x

private theorem modeL_one_modeJ (n : ℤ) (x : M) : modeL ε₁ ε₂ ψ M 1 (modeJ ε₁ ε₂ ψ M n x) =
    modeJ ε₁ ε₂ ψ M n (modeL ε₁ ε₂ ψ M 1 x) + (-(n : R)) • modeJ ε₁ ε₂ ψ M (1 + n) x :=
  apply_comm (lie_modeL_modeJ ε₁ ε₂ ψ M 1 n) x

private theorem modeL_modeL (m : ℤ) (hm : m ^ 3 = m) (n : ℤ) (x : M) :
    modeL ε₁ ε₂ ψ M m (modeL ε₁ ε₂ ψ M n x) =
      modeL ε₁ ε₂ ψ M n (modeL ε₁ ε₂ ψ M m x) + ((m : R) - n) • modeL ε₁ ε₂ ψ M (m + n) x :=
  apply_comm ((currentModes ε₁ ε₂ ψ M).LL m n hm) x

private theorem modeL_one_modeV (n : ℤ) (x : M) : modeL ε₁ ε₂ ψ M 1 (modeV ε₁ ε₂ ψ M n x) =
    modeV ε₁ ε₂ ψ M n (modeL ε₁ ε₂ ψ M 1 x) + (2 - (n : R)) • modeV ε₁ ε₂ ψ M (1 + n) x := by
  have h := apply_comm (lie_modeL_modeV ε₁ ε₂ ψ M 1 n) x
  rw [h]
  congr 1
  simp

end Commutators

/-- Sequences with given values at `0` and `1` and with a recursion with two terms exist. -/
private theorem exists_recursion {R : Type*} [CommRing R] (x y a b : R) :
    ∃ p : ℕ → R, p 0 = x ∧ p 1 = y ∧ ∀ n, p (n + 2) = a * p (n + 1) + b * p n :=
  let p : ℕ → R × R := fun n => Nat.rec (x, y) (fun _ z => (z.2, a * z.2 + b * z.1)) n
  ⟨fun n => (p n).1, rfl, rfl, fun _ => rfl⟩

/-- The generating series of a sequence with a recursion with two terms is a rational function. -/
private theorem mk_recursion {R : Type*} [CommRing R] {p : ℕ → R} {a b : R}
    (h : ∀ n, p (n + 2) = a * p (n + 1) + b * p n) :
    (1 - PowerSeries.C a * PowerSeries.X - PowerSeries.C b * PowerSeries.X ^ 2) * PowerSeries.mk p =
      PowerSeries.C (p 0) + PowerSeries.C (p 1 - a * p 0) * PowerSeries.X := by
  have e : (1 - PowerSeries.C a * PowerSeries.X - PowerSeries.C b * PowerSeries.X ^ 2) * PowerSeries.mk p =
      PowerSeries.mk p - PowerSeries.C a * (PowerSeries.X * PowerSeries.mk p) -
        PowerSeries.C b * (PowerSeries.X * (PowerSeries.X * PowerSeries.mk p)) := by ring
  rw [e]
  ext n
  rcases n with _ | _ | n
  · simp
  · simp [PowerSeries.coeff_succ_X_mul]
  · simp [PowerSeries.coeff_succ_X_mul, h]

/-! ### End vectors are highest weight vectors -/

section EndVectors

variable {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₂ ψ : R} {M : Type*} [AddCommGroup M] [Module R M]
  [VertexModule R (W1Inf R ε₁ ε₂ ψ) M] {ε ε' q : R} {w : M}

namespace IsEndVector

variable (h : IsEndVector ε₁ ε₂ ψ ε ε' q w)
include h

/-- The modes `J₁, J₂, …` annihilate the vector. -/
theorem modeJ_of_pos {m : ℤ} (hm : 0 < m) : modeJ ε₁ ε₂ ψ M m w = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = (k : ℤ) + 1 := ⟨(m - 1).toNat, by omega⟩
  exact h.positive k

/-- The modes `L₁, L₂, …` annihilate the vector. -/
theorem modeL_of_pos {n : ℤ} (hn : 0 < n) : modeL ε₁ ε₂ ψ M n w = 0 := by
  have h1 : ∀ m : ℤ, 2 ≤ m → modeJ ε₁ ε₂ ψ M m (modeL ε₁ ε₂ ψ M (-1) w) = 0 := fun m hm => by
    rw [modeJ_modeL, h.modeJ_of_pos (by omega), h.modeJ_of_pos (by omega), map_zero, smul_zero, add_zero]
  have h2 : modeJ ε₁ ε₂ ψ M (n + 2) (modeV ε₁ ε₂ ψ M (-2) w) = 0 := by
    rw [h.null, map_sub, map_smul, map_smul, modeJ_modeL, h1 _ (by omega), h1 _ (by omega), modeJ_comm,
      h.modeJ_of_pos (by omega), ite_eq_right (by omega)]
    simp only [map_zero, smul_zero, add_zero, sub_zero]
  rw [modeJ_modeV, h.modeJ_of_pos (by omega), map_zero, zero_add, show n + 2 + -2 = n by ring] at h2
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k := ⟨n.toNat, by omega⟩
  have u : IsUnit (2 * (((k : ℤ) + 2 : ℤ) : R)) := by
    convert isUnit_natCast_of_pos (R := R) (show 1 ≤ 2 * (k + 2) by omega) using 1
    push_cast
    ring
  exact u.smul_eq_zero.mp h2

/-- `V₋₁` maps the vector to a combination of `L₋₁w` and `J₋₁w`. -/
theorem modeV_neg_one : modeV ε₁ ε₂ ψ M (-1) w =
    (q * ε ^ 2 * (1 - ratHalf R * (sigma₃ ε₁ ε₂ * ψ * ε'))) • modeL ε₁ ε₂ ψ M (-1) w -
      (ratHalf R * (sigma₃ ε₁ ε₂ * ε')) • modeJ ε₁ ε₂ ψ M (-1) w := by
  have h2 := two_mul_ratHalf (R := R)
  have e0 : modeL ε₁ ε₂ ψ M 1 (modeL ε₁ ε₂ ψ M (-1) w) = (2 : R) • modeL ε₁ ε₂ ψ M 0 w := by
    rw [modeL_modeL 1 (by norm_num), h.modeL_of_pos one_pos, map_zero, zero_add]
    norm_num
  have e1 : modeL ε₁ ε₂ ψ M 0 (modeL ε₁ ε₂ ψ M (-1) w) =
      modeL ε₁ ε₂ ψ M (-1) (modeL ε₁ ε₂ ψ M 0 w) + modeL ε₁ ε₂ ψ M (-1) w := by
    rw [modeL_modeL 0 (by norm_num)]
    norm_num
  have h3 := congrArg (modeL ε₁ ε₂ ψ M 1) h.null
  rw [modeL_one_modeV, h.modeL_of_pos one_pos, map_zero, zero_add, map_sub, map_smul, map_smul,
    modeL_modeL 1 (by norm_num), e0, modeL_one_modeJ, h.modeL_of_pos one_pos, map_zero, zero_add,
    show (1 : ℤ) + -1 = 0 by norm_num, e1, h.weight, show (1 : ℤ) + -2 = -1 by norm_num, map_smul, map_smul] at h3
  push_cast at h3
  linear_combination (norm := module) (ratHalf R * ratHalf R) • h3 - ((2 * ratHalf R + 1) * h2) •
    modeV ε₁ ε₂ ψ M (-1) w -
    ((q * ε ^ 2 * (-2 * (1 - sigma₃ ε₁ ε₂ * ψ * ε') * ratHalf R ^ 2 + (sigma₃ ε₁ ε₂ * ψ * ε' - 2) * ratHalf R - 1)) *
      h2) •
      modeL ε₁ ε₂ ψ M (-1) w - ((ratHalf R * (sigma₃ ε₁ ε₂ * ε')) * h2) • modeJ ε₁ ε₂ ψ M (-1) w

/-- The vector is an eigenvector of `V₀`. -/
theorem exists_modeV_zero : ∃ c : R, modeV ε₁ ε₂ ψ M 0 w = c • w := by
  have h3 := three_mul_ratThird R
  have e := congrArg (modeL ε₁ ε₂ ψ M 1) h.modeV_neg_one
  rw [modeL_one_modeV, h.modeL_of_pos one_pos, map_zero, zero_add, map_sub, map_smul, map_smul,
    modeL_modeL 1 (by norm_num), modeL_one_modeJ, h.modeL_of_pos one_pos, map_zero, map_zero, zero_add, zero_add,
    show (1 : ℤ) + -1 = 0 by norm_num, h.weight, h.charge] at e
  push_cast at e
  refine ⟨ratThird R *
    (q * ε ^ 2 * (1 - ratHalf R * (sigma₃ ε₁ ε₂ * ψ * ε')) * (2 * (ratHalf R * (1 - sigma₃ ε₁ ε₂ * ψ * ε'))) -
    ratHalf R * (sigma₃ ε₁ ε₂ * ε') * q), ?_⟩
  linear_combination (norm := module) ratThird R • e - h3 • modeV ε₁ ε₂ ψ M 0 w

/-- The vector is an eigenvector of the operator `t` of the affine Yangian. -/
theorem exists_yangianT : ∃ τ : R, yangianT ε₁ ε₂ ψ M w = τ • w := by
  obtain ⟨c, hc⟩ := h.exists_modeV_zero
  have hB : Yangian.bilocal (modeJ ε₁ ε₂ ψ M) (smooth_modeJ ε₁ ε₂ ψ M) w = 0 := by
    rw [Yangian.bilocal, VertexAlgebraTools.locSum_apply]
    refine finiteSum_eq_zero fun m => ?_
    rw [LinearMap.smul_apply, mul_apply_eq_comp, h.modeJ_of_pos (by omega), map_zero, smul_zero]
  refine ⟨ratHalf R * (c - sigma₃ ε₁ ε₂ * ψ * (ratHalf R * (1 - sigma₃ ε₁ ε₂ * ψ * ε')) +
    ratInv R 6 * sigma₃ ε₁ ε₂ * (q * q)), ?_⟩
  rw [yangianT, Yangian.hamiltonian]
  simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, mul_apply_eq_comp, h.weight, hc, hB,
    h.charge, map_smul]
  module

/-- `[t, L₋₁]w` is a combination of `L₋₁w` and `J₋₁w`. -/
theorem yangianT_modeL_neg_one {τ : R} (hτ : yangianT ε₁ ε₂ ψ M w = τ • w) :
    yangianT ε₁ ε₂ ψ M (modeL ε₁ ε₂ ψ M (-1) w) = τ • modeL ε₁ ε₂ ψ M (-1) w +
      (q * ε ^ 2 * (1 - ratHalf R * (sigma₃ ε₁ ε₂ * ψ * ε')) - ratHalf R * (sigma₃ ε₁ ε₂ * ψ)) •
        modeL ε₁ ε₂ ψ M (-1) w +
        (ratHalf R * sigma₃ ε₁ ε₂ * (q - ε')) • modeJ ε₁ ε₂ ψ M (-1) w := by
  have H := currentModes ε₁ ε₂ ψ M
  have h2 := two_mul_ratHalf (R := R)
  have hX : ⁅modeJ ε₁ ε₂ ψ M 0, modeL ε₁ ε₂ ψ M (-1)⁆ = 0 := by rw [H.JL, Int.cast_zero, zero_smul]
  have e1 : ⁅modeV ε₁ ε₂ ψ M 0, modeL ε₁ ε₂ ψ M (-1)⁆ = (2 : R) • modeV ε₁ ε₂ ψ M (-1) := by
    rw [← lie_skew, H.LV]
    norm_num
  have e2 : ⁅modeL ε₁ ε₂ ψ M 0, modeL ε₁ ε₂ ψ M (-1)⁆ = modeL ε₁ ε₂ ψ M (-1) := by
    rw [H.LL 0 (-1) (by norm_num)]
    norm_num
  have e3 : ⁅Yangian.bilocal (modeJ ε₁ ε₂ ψ M) (smooth_modeJ ε₁ ε₂ ψ M), modeL ε₁ ε₂ ψ M (-1)⁆ w =
      q • modeJ ε₁ ε₂ ψ M (-1) w := by
    rw [H.bilocal_lie_L_neg_one, Yangian.quadSum, VertexAlgebraTools.locSum_apply]
    refine (finiteSum_eq_single 0 fun m hm => ?_).trans ?_
    · rw [LinearMap.smul_apply, mul_apply_eq_comp, h.modeJ_of_pos (by omega), map_zero, smul_zero]
    · rw [LinearMap.smul_apply, mul_apply_eq_comp]
      norm_num [h.charge]
  have e := LinearMap.congr_fun (Yangian.hamiltonian_lie (σ₃ := sigma₃ ε₁ ε₂) (ψ := ψ) (L := modeL ε₁ ε₂ ψ M)
    (V := modeV ε₁ ε₂ ψ M) (smooth_modeJ ε₁ ε₂ ψ M) hX) w
  rw [e1, e2, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, e3, h.modeV_neg_one] at e
  have e4 := apply_comm rfl w (A := yangianT ε₁ ε₂ ψ M) (B := modeL ε₁ ε₂ ψ M (-1))
  rw [hτ, map_smul] at e4
  rw [e4]
  refine (congrArg _ e).trans ?_
  linear_combination (norm := module) (h2 * (q * ε ^ 2 * (1 - ratHalf R * (sigma₃ ε₁ ε₂ * ψ * ε')))) •
    modeL ε₁ ε₂ ψ M (-1) w - (h2 * (ratHalf R * (sigma₃ ε₁ ε₂ * ε'))) • modeJ ε₁ ε₂ ψ M (-1) w

/-- The coefficients in the recursion for the eigenvalues of the `ψ_n`: `p_{n+2} = a p_{n+1} + b p_n`. -/
private theorem yangianE_recursion : ∃ τ : R, yangianT ε₁ ε₂ ψ M w = τ • w ∧
    (∀ n, yangianE ε₁ ε₂ ψ M (n + 1) w = yangianT ε₁ ε₂ ψ M (yangianE ε₁ ε₂ ψ M n w) - τ • yangianE ε₁ ε₂ ψ M n w) ∧
      ∀ n, yangianE ε₁ ε₂ ψ M (n + 2) w =
        (q * ε ^ 2 * (1 - ratHalf R * (sigma₃ ε₁ ε₂ * ψ * ε')) - ratHalf R * (sigma₃ ε₁ ε₂ * ψ)) •
          yangianE ε₁ ε₂ ψ M (n + 1) w + (ratHalf R * sigma₃ ε₁ ε₂ * (q - ε')) • yangianE ε₁ ε₂ ψ M n w := by
  obtain ⟨τ, hτ⟩ := h.exists_yangianT
  have h1 : ∀ n, yangianE ε₁ ε₂ ψ M (n + 1) w =
      yangianT ε₁ ε₂ ψ M (yangianE ε₁ ε₂ ψ M n w) - τ • yangianE ε₁ ε₂ ψ M n w := fun n => by
    change (yangianT ε₁ ε₂ ψ M * yangianE ε₁ ε₂ ψ M n - yangianE ε₁ ε₂ ψ M n * yangianT ε₁ ε₂ ψ M) w = _
    rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, hτ, map_smul]
  have h0 : yangianE ε₁ ε₂ ψ M 0 w = modeJ ε₁ ε₂ ψ M (-1) w := rfl
  have h2 : yangianE ε₁ ε₂ ψ M 1 w = modeL ε₁ ε₂ ψ M (-1) w := by
    have e := (currentModes ε₁ ε₂ ψ M).hamiltonian_lie_J (-1)
    have e' : yangianE ε₁ ε₂ ψ M 1 = modeL ε₁ ε₂ ψ M (-1) := e.trans (by norm_num)
    rw [e']
  refine ⟨τ, hτ, h1, fun n => ?_⟩
  induction n with
  | zero =>
    rw [h1 1, h2, h0, h.yangianT_modeL_neg_one hτ]
    module
  | succ n ih =>
    refine (h1 (n + 2)).trans ?_
    rw [ih, map_add, map_smul, map_smul]
    linear_combination (norm := module)
      -(q * ε ^ 2 * (1 - ratHalf R * (sigma₃ ε₁ ε₂ * ψ * ε')) - ratHalf R * (sigma₃ ε₁ ε₂ * ψ)) •
        ih.symm.trans (h1 (n + 1)) -
        (ratHalf R * sigma₃ ε₁ ε₂ * (q - ε')) • h1 n

/-- The eigenvalues of the `ψ_n` on the vector satisfy a recursion with two terms. -/
private theorem yangianPsi_apply : ∀ {p : ℕ → R}, p 0 = ψ → p 1 = q → (∀ n, p (n + 2) =
    (q * ε ^ 2 * (1 - ratHalf R * (sigma₃ ε₁ ε₂ * ψ * ε')) - ratHalf R * (sigma₃ ε₁ ε₂ * ψ)) * p (n + 1) +
      (ratHalf R * sigma₃ ε₁ ε₂ * (q - ε')) * p n) → ∀ n, yangianPsi ε₁ ε₂ ψ M n w = p n • w := by
  intro p h0 h1 h2
  obtain ⟨τ, -, -, hE⟩ := h.yangianE_recursion
  have hψ : ∀ n, yangianPsi ε₁ ε₂ ψ M n w = modeJ ε₁ ε₂ ψ M 1 (yangianE ε₁ ε₂ ψ M n w) := fun n => by
    change (yangianE ε₁ ε₂ ψ M n * -modeJ ε₁ ε₂ ψ M 1 - -modeJ ε₁ ε₂ ψ M 1 * yangianE ε₁ ε₂ ψ M n) w = _
    rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.neg_apply, LinearMap.neg_apply,
      h.modeJ_of_pos one_pos, neg_zero, map_zero, zero_sub, neg_neg]
  intro n
  induction n using Nat.twoStepInduction with
  | zero => rw [yangianPsi_zero, LinearMap.smul_apply, h0]; rfl
  | one => rw [yangianPsi_one, h.charge, h1]
  | more n ih ih' =>
    rw [hψ, hE, map_add, map_smul, map_smul, ← hψ, ← hψ, ih, ih', h2, smul_smul, smul_smul, ← add_smul]

/-- **End vectors are highest weight vectors**: the modes `(u_{s+1})_n`, `n > 0`, of the generators of all spins
annihilate them, and they are eigenvectors of the zero modes. -/
theorem exists_isHighestWeight : ∃ ω, IsHighestWeight ε₁ ε₂ ψ M ω w := by
  obtain ⟨p, h0, h1, h2⟩ := exists_recursion ψ q
    (q * ε ^ 2 * (1 - ratHalf R * (sigma₃ ε₁ ε₂ * ψ * ε')) - ratHalf R * (sigma₃ ε₁ ε₂ * ψ))
    (ratHalf R * sigma₃ ε₁ ε₂ * (q - ε'))
  exact W1Inf.exists_isHighestWeight (h.modeJ_of_pos one_pos) (h.yangianPsi_apply h0 h1 h2)

omit h in
/-- **The eigenvalues of the `ψ_n` on the vector of a field `φ⁻`**: `p₀ = ψ`, `p₁ = -1/ε` and
`p_{n+2} = -ε p_{n+1} - (σ₃/ε) p_n`. -/
theorem yangianPsi_left (h : IsEndVector ε₁ ε₂ ψ ε ε' (-ε') w) (hε : ε' * ε = 1) {p : ℕ → R} (h0 : p 0 = ψ)
    (h1 : p 1 = -ε') (h2 : ∀ n, p (n + 2) = -ε * p (n + 1) - sigma₃ ε₁ ε₂ * ε' * p n) (n : ℕ) :
    yangianPsi ε₁ ε₂ ψ M n w = p n • w :=
  h.yangianPsi_apply h0 h1 (fun n => by
    rw [h2]
    linear_combination (ε * (1 - ratHalf R * (sigma₃ ε₁ ε₂ * ψ * ε')) - ratHalf R * (sigma₃ ε₁ ε₂ * ψ)) * p (n + 1) *
      hε +
      sigma₃ ε₁ ε₂ * ε' * p n * two_mul_ratHalf (R := R)) n

omit h in
/-- **The eigenvalues of the `ψ_n` on the vector of a field `φ⁺`**: `p₀ = ψ`, `p₁ = 1/ε` and
`p_{n+2} = (ε - σ₃ψ) p_{n+1}`. -/
theorem yangianPsi_right (h : IsEndVector ε₁ ε₂ ψ ε ε' ε' w) (hε : ε' * ε = 1) {p : ℕ → R} (h0 : p 0 = ψ)
    (h1 : p 1 = ε') (h2 : ∀ n, p (n + 2) = (ε - sigma₃ ε₁ ε₂ * ψ) * p (n + 1)) (n : ℕ) :
    yangianPsi ε₁ ε₂ ψ M n w = p n • w :=
  h.yangianPsi_apply h0 h1 (fun n => by
    rw [h2]
    linear_combination -(ε * (1 - ratHalf R * (sigma₃ ε₁ ε₂ * ψ * ε')) - ratHalf R * (sigma₃ ε₁ ε₂ * ψ)) * p (n + 1) *
      hε +
      sigma₃ ε₁ ε₂ * ψ * p (n + 1) * two_mul_ratHalf (R := R)) n

end IsEndVector

end EndVectors

/-! ### The functions `ψ(u)` and the irreducible modules -/

section Irreducible

variable {K : Type*} [Field K] [Algebra ℚ K] {ε₁ ε₂ ψ : K} {M M' : Type*} [AddCommGroup M] [Module K M]
  [VertexModule K (W1Inf K ε₁ ε₂ ψ) M] [AddCommGroup M'] [Module K M'] [VertexModule K (W1Inf K ε₁ ε₂ ψ) M']
  {ε ε' q : K} {w : M} {w' : M'} {ω : ℕ → K}

namespace IsEndVector

/-- The sequences of eigenvalues exist, and the vector determines them. -/
private theorem highestPsi_eq (hv : IsHighestWeight ε₁ ε₂ ψ M ω w) (hw : w ≠ 0) {p : ℕ → K}
    (hp : ∀ n, yangianPsi ε₁ ε₂ ψ M n w = p n • w) : highestPsi ε₁ ε₂ ψ ω = p :=
  funext fun n => smul_left_injective K hw ((hv.yangianPsi_apply n).symm.trans (hp n))

/-- **The function of the module that a field `φ⁻` generates**:
`(1 + εy + (σ₃/ε)y²) ψ(1/y) = (1 + σ₃ψy)(1 + εy)`. -/
theorem psiSeries_left (h : IsEndVector ε₁ ε₂ ψ ε ε' (-ε') w) (hε : ε' * ε = 1) (hw : w ≠ 0)
    (hv : IsHighestWeight ε₁ ε₂ ψ M ω w) :
    (1 + PowerSeries.C ε * PowerSeries.X + PowerSeries.C (sigma₃ ε₁ ε₂ * ε') * PowerSeries.X ^ 2) *
        GeneratingFunctions.psiSeries (sigma₃ ε₁ ε₂) (highestPsi ε₁ ε₂ ψ ω) =
      (1 + PowerSeries.C (sigma₃ ε₁ ε₂ * ψ) * PowerSeries.X) * (1 + PowerSeries.C ε * PowerSeries.X) := by
  obtain ⟨p, h0, h1, h2⟩ := exists_recursion ψ (-ε') (-ε) (-(sigma₃ ε₁ ε₂ * ε'))
  rw [highestPsi_eq hv hw (h.yangianPsi_left hε h0 h1 fun n => (h2 n).trans (by ring)), GeneratingFunctions.psiSeries]
  have e := mk_recursion h2
  rw [h0, h1] at e
  simp only [map_neg, map_sub, map_mul] at e ⊢
  linear_combination (PowerSeries.C (sigma₃ ε₁ ε₂) * PowerSeries.X) * e

/-- **The function of the module that a field `φ⁺` generates**:
`(1 - (ε - σ₃ψ)y) ψ(1/y) = 1 + (2σ₃ψ - ε)y + (σ₃ψ(σ₃ψ - ε) + σ₃/ε)y²`. -/
theorem psiSeries_right (h : IsEndVector ε₁ ε₂ ψ ε ε' ε' w) (hε : ε' * ε = 1) (hw : w ≠ 0)
    (hv : IsHighestWeight ε₁ ε₂ ψ M ω w) :
    (1 - PowerSeries.C (ε - sigma₃ ε₁ ε₂ * ψ) * PowerSeries.X) *
        GeneratingFunctions.psiSeries (sigma₃ ε₁ ε₂) (highestPsi ε₁ ε₂ ψ ω) =
      1 + PowerSeries.C (2 * (sigma₃ ε₁ ε₂ * ψ) - ε) * PowerSeries.X +
        PowerSeries.C (sigma₃ ε₁ ε₂ * ψ * (sigma₃ ε₁ ε₂ * ψ - ε) + sigma₃ ε₁ ε₂ * ε') * PowerSeries.X ^ 2 := by
  obtain ⟨p, h0, h1, h2⟩ := exists_recursion ψ ε' (ε - sigma₃ ε₁ ε₂ * ψ) 0
  rw [highestPsi_eq hv hw (h.yangianPsi_right hε h0 h1 fun n => (h2 n).trans (by ring)), GeneratingFunctions.psiSeries]
  have e := mk_recursion h2
  rw [h0, h1] at e
  simp only [map_zero, map_add, map_sub, map_mul, map_ofNat] at e ⊢
  linear_combination (PowerSeries.C (sigma₃ ε₁ ε₂) * PowerSeries.X) * e

end IsEndVector

/-- **Uniqueness.** Two irreducible modules of the same level that contain vectors `w ≠ 0` and `w' ≠ 0` of degenerate
fields of the same kind and sort are isomorphic. -/
theorem IsEndVector.exists_linearEquiv (h : IsEndVector ε₁ ε₂ ψ ε ε' q w) (hw : w ≠ 0)
    (hM : VertexModule.IsIrreducible K (W1Inf K ε₁ ε₂ ψ) M) (h' : IsEndVector ε₁ ε₂ ψ ε ε' q w') (hw' : w' ≠ 0)
    (hM' : VertexModule.IsIrreducible K (W1Inf K ε₁ ε₂ ψ) M') :
    ∃ e : M ≃ₗ[K] M', VertexModule.IsHom K (W1Inf K ε₁ ε₂ ψ) (e : M →ₗ[K] M') := by
  obtain ⟨p, h0, h1, h2⟩ := exists_recursion ψ q
    (q * ε ^ 2 * (1 - ratHalf K * (sigma₃ ε₁ ε₂ * ψ * ε')) - ratHalf K * (sigma₃ ε₁ ε₂ * ψ))
    (ratHalf K * sigma₃ ε₁ ε₂ * (q - ε'))
  obtain ⟨ω, hv⟩ := h.exists_isHighestWeight
  obtain ⟨ω', hv'⟩ := h'.exists_isHighestWeight
  refine (hv.exists_linearEquiv_iff_highestPsi hw hM hv' hw' hM').mpr ?_
  rw [highestPsi_eq hv hw (h.yangianPsi_apply h0 h1 h2), highestPsi_eq hv' hw' (h'.yangianPsi_apply h0 h1 h2)]

end Irreducible

/-! ### Fields that are applied to a vacuum vector -/

section Fields

variable {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₂ ψ : R} {M N : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [VertexModule R (W1Inf R ε₁ ε₂ ψ) M] [VertexModule R (W1Inf R ε₁ ε₂ ψ) N]
  {ε ε' : R} {φ : ℤ → M →ₗ[R] N} {v : M}

/-- The operator `E = V₋₂ + σ₃ ∑ (m+1) J₋ₘ₋₂J_m` on a vector that is annihilated by `J₁, J₂, …`. -/
private theorem energyOp_of_positive {x : M} (hx : ∀ m : ℤ, 0 < m → modeJ ε₁ ε₂ ψ M m x = 0) :
    energyOp ε₁ ε₂ ψ M x = modeV ε₁ ε₂ ψ M (-2) x +
      sigma₃ ε₁ ε₂ • modeJ ε₁ ε₂ ψ M (-2) (modeJ ε₁ ε₂ ψ M 0 x) := by
  rw [energyOp, LinearMap.add_apply, LinearMap.smul_apply, Yangian.quadSum, VertexAlgebraTools.locSum_apply]
  congr 2
  refine (finiteSum_eq_single 0 fun m hm => ?_).trans ?_
  · rw [LinearMap.smul_apply, mul_apply_eq_comp, hx _ (by omega), map_zero, smul_zero]
  · rw [LinearMap.smul_apply, mul_apply_eq_comp]
    norm_num

/-- `[J₁, E] = 2L₋₁`. -/
private theorem modeJ_one_energyOp (x : M) : modeJ ε₁ ε₂ ψ M 1 (energyOp ε₁ ε₂ ψ M x) =
    energyOp ε₁ ε₂ ψ M (modeJ ε₁ ε₂ ψ M 1 x) + (2 : R) • modeL ε₁ ε₂ ψ M (-1) x := by
  have h := apply_comm ((Ring.lie_def _ _).symm.trans ((currentModes ε₁ ε₂ ψ M).energy_lie_J_pos 0)) x
  have e : (currentModes ε₁ ε₂ ψ M).energy = energyOp ε₁ ε₂ ψ M := rfl
  rw [e] at h
  simp only [Nat.cast_zero, zero_add, zero_sub, mul_one, mul_zero, zero_mul, zero_smul, add_zero, LinearMap.neg_apply,
    LinearMap.smul_apply] at h
  rw [h]
  module

/-- The equation for `V₋₂w` determines the conformal weight, if the charge is `±1/ε`. -/
private theorem isEndVector_of_null {q : R} {w : M} (hq : (q * ε) ^ 2 = 1)
    (hJ : ∀ m : ℕ, modeJ ε₁ ε₂ ψ M (m + 1) w = 0) (hc : modeJ ε₁ ε₂ ψ M 0 w = q • w)
    (hV : modeV ε₁ ε₂ ψ M (-2) w = (q * ε ^ 2) • modeL ε₁ ε₂ ψ M (-1) (modeL ε₁ ε₂ ψ M (-1) w) -
      (sigma₃ ε₁ ε₂ * ε') • modeJ ε₁ ε₂ ψ M (-2) w) : IsEndVector ε₁ ε₂ ψ ε ε' q w := by
  refine ⟨hJ, hc, hV, ?_⟩
  have h1 : modeJ ε₁ ε₂ ψ M 1 w = 0 := by simpa using hJ 0
  have h2 : modeJ ε₁ ε₂ ψ M 2 w = 0 := by simpa using hJ 1
  have h := congrArg (modeJ ε₁ ε₂ ψ M 2) hV
  rw [modeJ_modeV, h2, map_zero, zero_add, map_sub, map_smul, map_smul, modeJ_modeL, modeJ_modeL, modeJ_comm, h2,
    show (2 : ℤ) + -1 = 1 by norm_num, show (2 : ℤ) + -2 = 0 by norm_num, h1, modeJ_modeL, h1,
    show (1 : ℤ) + -1 = 0 by norm_num, hc, ite_eq_left rfl] at h
  simp only [map_zero, smul_zero, zero_add] at h
  push_cast at h
  have e := two_mul_ratHalf (R := R)
  linear_combination (norm := module) (ratHalf R ^ 2) • h - ((2 * ratHalf R + 1) * e) • modeL ε₁ ε₂ ψ M 0 w +
    (2 * ratHalf R ^ 2 * hq) • w + (ratHalf R * (1 - sigma₃ ε₁ ε₂ * ψ * ε') * e) • w

/-- The operator `E` annihilates vacuum vectors. -/
private theorem IsVacuumVector.energyOp_eq_zero (hv : IsVacuumVector ε₁ ε₂ ψ v) : energyOp ε₁ ε₂ ψ M v = 0 := by
  have h0 : modeJ ε₁ ε₂ ψ M 0 v = 0 := by exact_mod_cast hv.current 0
  rw [energyOp_of_positive fun m hm => ?_, hv.spin3, h0, map_zero, smul_zero, add_zero]
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hm.le
  exact hv.current m

/-- **The vector that a field `φ⁻` creates from the vacuum.** Let `φ⁻(x) = ∑ φᵢ xⁱ` be a degenerate field, and let `v`
be a vacuum vector. If `φ⁻(x)v` has no pole at `x = 0`, then `w = φ⁻(0)v` satisfies the equations of `IsEndVector` with
the charge `-1/ε`. -/
theorem isEndVector_fieldLeft (hε : ε' * ε = 1) (hφ : IsInsertion ε₁ ε₂ ψ (leftEnd ε ε' 0) (fieldOp φ))
    (hv : IsVacuumVector ε₁ ε₂ ψ v) (h0 : ∀ i < 0, φ i v = 0) : IsEndVector ε₁ ε₂ ψ ε ε' (-ε') (φ 0 v) := by
  have hJ := hv.current
  have hE := hv.energyOp_eq_zero
  obtain ⟨h1, h2⟩ := isInsertion_leftEnd_iff.mp hφ
  have j1 : ∀ (m : ℕ) (i : ℤ), modeJ ε₁ ε₂ ψ N m (φ i v) = -(ε' • φ (i - m) v) := fun m i => by
    rw [h1, hJ, map_zero, zero_sub]
  have jpos : ∀ m : ℤ, 0 < m → modeJ ε₁ ε₂ ψ N m (φ 0 v) = 0 := fun m hm => by
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hm.le
    rw [j1, h0 _ (by omega), smul_zero, neg_zero]
  have j0 : modeJ ε₁ ε₂ ψ N 0 (φ 0 v) = -ε' • φ 0 v := by simpa using j1 0 0
  have j11 : modeJ ε₁ ε₂ ψ N 1 (φ 1 v) = -ε' • φ 0 v := by simpa using j1 1 1
  have j12 : modeJ ε₁ ε₂ ψ N 1 (φ 2 v) = -ε' • φ 1 v := by simpa using j1 1 2
  have j13 : modeJ ε₁ ε₂ ψ N 1 (φ 3 v) = -ε' • φ 2 v := by simpa using j1 1 3
  -- `E φ₀v` and `E φ₁v`
  have E0 : energyOp ε₁ ε₂ ψ N (φ 0 v) = -(2 * ε) • φ 2 v - (2 * sigma₃ ε₁ ε₂ * ε') • modeJ ε₁ ε₂ ψ N (-2) (φ 0 v) := by
    obtain ⟨k, hk, hk'⟩ := ((h2 0 v).and (eventually_ge_atTop 1)).exists
    rw [hk, hE, map_zero, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hk') fun m _ hm => by
      rw [h0 _ (by omega), map_zero, smul_zero]]
    simp only [Nat.cast_zero, neg_zero, zero_sub, sub_zero, zero_add, one_smul, Int.cast_zero, add_zero]
    module
  have E1 : energyOp ε₁ ε₂ ψ N (φ 1 v) = -(6 * ε) • φ 3 v - (2 * sigma₃ ε₁ ε₂ * ε') •
      (modeJ ε₁ ε₂ ψ N (-2) (φ 1 v) + (2 : R) • modeJ ε₁ ε₂ ψ N (-3) (φ 0 v)) := by
    obtain ⟨k, hk, hk'⟩ := ((h2 1 v).and (eventually_ge_atTop 2)).exists
    rw [hk, hE, map_zero, ← Finset.sum_subset (Finset.range_mono hk') fun m _ hm => by
      rw [Finset.mem_range, not_lt] at hm
      rw [h0 _ (by omega), map_zero, smul_zero], Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
    module
  have e := two_mul_ratHalf (R := R)
  have L0 : modeL ε₁ ε₂ ψ N (-1) (φ 0 v) = φ 1 v := by
    have h := modeJ_one_energyOp (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ) (φ 0 v)
    rw [E0, jpos 1 one_pos, map_zero, zero_add, map_sub, map_smul, map_smul, j12, modeJ_comm, jpos 1 one_pos, map_zero,
      ite_eq_right (by norm_num), add_zero, smul_zero, sub_zero] at h
    linear_combination (norm := module) -ratHalf R • h - e • modeL ε₁ ε₂ ψ N (-1) (φ 0 v) + (e * (ε' * ε)) • φ 1 v +
      hε • φ 1 v
  have L1 : modeL ε₁ ε₂ ψ N (-1) (φ 1 v) = (2 : R) • φ 2 v := by
    have h := modeJ_one_energyOp (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ) (φ 1 v)
    have c2 : modeJ ε₁ ε₂ ψ N 1 (modeJ ε₁ ε₂ ψ N (-2) (φ 1 v)) = -ε' • modeJ ε₁ ε₂ ψ N (-2) (φ 0 v) := by
      rw [modeJ_comm, ite_eq_right (by norm_num), add_zero, j11, map_smul]
    have c3 : modeJ ε₁ ε₂ ψ N 1 (modeJ ε₁ ε₂ ψ N (-3) (φ 0 v)) = 0 := by
      rw [modeJ_comm, ite_eq_right (by norm_num), add_zero, jpos 1 one_pos, map_zero]
    rw [E1, j11, map_smul (energyOp ε₁ ε₂ ψ N), E0, map_sub, map_smul, map_smul, j13, map_add, map_smul, c2, c3] at h
    linear_combination (norm := module) -ratHalf R • h - e • modeL ε₁ ε₂ ψ N (-1) (φ 1 v) +
      (2 * e * (ε' * ε)) • φ 2 v + (2 * hε) • φ 2 v
  refine isEndVector_of_null (by linear_combination (ε' * ε + 1) * hε) (fun m => jpos _ (by omega)) j0 ?_
  have h := energyOp_of_positive jpos
  rw [E0, j0, map_smul] at h
  rw [L0, L1]
  linear_combination (norm := module) -h + (2 * ε * hε) • φ 2 v

/-- **The vector that a field `φ⁺` creates from the vacuum.** Let `φ⁺(x) = ∑ φᵢ xⁱ` be a degenerate field, and let `v`
be a vacuum vector. If `φ⁺(x)v` has no pole at `x = 0`, then `w = φ⁺(0)v` satisfies the equations of `IsEndVector` with
the charge `1/ε`. -/
theorem isEndVector_fieldRight (hε : ε' * ε = 1) (hφ : IsInsertion ε₁ ε₂ ψ (rightEnd ε ε' 0) (fieldOp φ))
    (hv : IsVacuumVector ε₁ ε₂ ψ v) (h0 : ∀ i < 0, φ i v = 0) : IsEndVector ε₁ ε₂ ψ ε ε' ε' (φ 0 v) := by
  have hJ := hv.current
  have hE := hv.energyOp_eq_zero
  obtain ⟨h1, h2⟩ := isInsertion_rightEnd_iff.mp hφ
  have j1 : ∀ (m : ℕ) (i : ℤ), modeJ ε₁ ε₂ ψ N m (φ i v) = ε' • φ (i - m) v := fun m i => by
    rw [h1, hJ, map_zero, zero_add]
  have jpos : ∀ m : ℤ, 0 < m → modeJ ε₁ ε₂ ψ N m (φ 0 v) = 0 := fun m hm => by
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hm.le
    rw [j1, h0 _ (by omega), smul_zero]
  have j0 : modeJ ε₁ ε₂ ψ N 0 (φ 0 v) = ε' • φ 0 v := by simpa using j1 0 0
  have j11 : modeJ ε₁ ε₂ ψ N 1 (φ 1 v) = ε' • φ 0 v := by simpa using j1 1 1
  have j12 : modeJ ε₁ ε₂ ψ N 1 (φ 2 v) = ε' • φ 1 v := by simpa using j1 1 2
  have j13 : modeJ ε₁ ε₂ ψ N 1 (φ 3 v) = ε' • φ 2 v := by simpa using j1 1 3
  have E : ∀ i : ℤ, energyOp ε₁ ε₂ ψ N (φ i v) = (ε * (((i : R) + 1 + 0) * ((i : R) + 2 + 0))) • φ (i + 2) v :=
    fun i => by
      obtain ⟨k, hk⟩ := (h2 i v).exists
      rw [hk, hE, map_zero, zero_add, Finset.sum_eq_zero fun m _ => by rw [hJ, map_zero, smul_zero], smul_zero,
        add_zero]
  have E0 : energyOp ε₁ ε₂ ψ N (φ 0 v) = (2 * ε) • φ 2 v := (E 0).trans (by norm_num [mul_comm])
  have E1 : energyOp ε₁ ε₂ ψ N (φ 1 v) = (6 * ε) • φ 3 v := (E 1).trans (by norm_num [mul_comm])
  have e := two_mul_ratHalf (R := R)
  have L0 : modeL ε₁ ε₂ ψ N (-1) (φ 0 v) = φ 1 v := by
    have h := modeJ_one_energyOp (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ) (φ 0 v)
    rw [E0, jpos 1 one_pos, map_zero, zero_add, map_smul, j12] at h
    linear_combination (norm := module) -ratHalf R • h - e • modeL ε₁ ε₂ ψ N (-1) (φ 0 v) + (e * (ε' * ε)) • φ 1 v +
      hε • φ 1 v
  have L1 : modeL ε₁ ε₂ ψ N (-1) (φ 1 v) = (2 : R) • φ 2 v := by
    have h := modeJ_one_energyOp (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ) (φ 1 v)
    rw [E1, j11, map_smul, map_smul, E0, j13] at h
    linear_combination (norm := module) -ratHalf R • h - e • modeL ε₁ ε₂ ψ N (-1) (φ 1 v) +
      (2 * e * (ε' * ε)) • φ 2 v + (2 * hε) • φ 2 v
  refine isEndVector_of_null (by linear_combination (ε' * ε + 1) * hε) (fun m => jpos _ (by omega)) j0 ?_
  have h := energyOp_of_positive jpos
  rw [E0, j0, map_smul] at h
  rw [L0, L1]
  linear_combination (norm := module) -h - (2 * ε * hε) • φ 2 v

end Fields

end W1Infinity.Degenerate
