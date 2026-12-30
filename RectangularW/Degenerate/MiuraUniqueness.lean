module

public import RectangularW.Degenerate.MiuraInsertions

import RectangularW.Degenerate.IrreducibleSpin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The Miura operator is the only normalized line of its kind that crosses the surface

Let `M` and `N` be modules of `W_{1+∞}` with matrix coefficients and at least two matrix indices, and let
`O = ∑_{r ≥ 0} O_r(x) (-e∂)^{μ-r}` be a line that crosses the surface, a matrix of operators from `M` to `N` with the
data `crossing` of `RectangularW.Degenerate.Lines`: constant matrices `X^{ab}`, a mass `e`, which is a unit, and an
exponent `μ`. For the matrices and the mass of one of the two kinds let `M(x) = ∑_r t_r(x) (-e∂)^{λ-r}` be the Miura
operator of this kind.

* `MatW1Inf.eq_miuraOp_iff`: **an operator on a module with the leading coefficient `1` and the exponent `λ` is a line
  of one of the two kinds if and only if it is the Miura operator of this kind**, that is, `O_r(x)` is the field
  `t_r(x)` for every `r`.
* `MatW1Inf.exists_leading_of_kind`: let the exponent `μ` be arbitrary, and let the leading coefficient `O₀` commute
  with the matrices `X^{ab}`, `a ≠ b`. Then `O₀ = A · 1`, where `A : M → N` is a homomorphism that does not depend on
  `x`, and `(μ - λ) A = 0`. If `μ = λ`, then `O = A M(x)`.
* `MatW1Inf.isInsertion_kind_iff`: if `λ + 1` is a unit, then the lines from `M` to `N` with the exponent `λ` are the
  operators `A M(x)`, where `A` is a homomorphism of modules.
* `MatW1Inf.isMatrixMiura_kindData_iff`: `W_{1+∞}` contains only one Miura family of each kind.

No functional and no product of several operators is needed, and the modules are arbitrary.

**The condition on the leading coefficient.** In the commutator of `𝓔^{ab}` with `O` the power `(-e∂)^{μ+1}` has the
coefficient `[X^{ab}, O₀]`. The data `crossing` contain only the powers `(-e∂)^{μ-r}`, `r ≥ 0`. They do not contain the
condition that this commutator vanishes, and therefore it is a hypothesis in the second statement. It holds if `O₀ = 1`.
For the two kinds it also holds if `μ + 1` is a unit (`MatW1Inf.commute_leading_of_kind`).

**Other matrices.** Two steps of the proof hold for the matrices of every irreducible spin (`IsIrreducibleSpin` in
`VertexAlgebraTools.Algebra.ConstantMatrices`). If the leading coefficient commutes with the `X^{ab}`, `a ≠ b`, then it
is `A · 1` with `(eμ - ε₁ε₃c) A = 0` (`crossing_exists_leading`). For `eμ = ε₁ε₃c` a line is determined by its leading
coefficient (`crossing_eq_zero_of_leading`). The matrices of the two kinds are examples.

*Proof.* Let `O_r` be the first coefficient that is not zero, and let `B = O_{r+1}` be the next one.

1. If `r ≥ 1`, then by the condition for `𝓔^{ab}` at the order before, `O_r` commutes with the matrices `X^{ab}`,
   `a ≠ b`. They generate all matrices, so `O_r = A(x) · 1`.
2. By the condition for `J^{ab}_n` the operator `A(x)` commutes with all `J^{ab}_n`.
3. The condition for `𝓔^{ab}`, `a ≠ b`, at the order `r` is
   `[𝓔^{ab}, A] = [X^{ab}, B] - e X^{ab} ∂A + ε₁ ∑_h (X^{ah} :J^{hb} A: - X^{hb} :J^{ah} A:)`. Its trace says that `A`
   commutes with `𝓔^{ab}`. Multiply it by `X^{ba}` and by `X^{bb}` and take the traces. With the number
   `ζ = tr (X^{ab} X^{ba})`, which is a unit, this gives

   `tr ((X^{aa} - X^{bb}) B) = ζ (e ∂A + ε₁ (:J^{aa} A: - :J^{bb} A:))`   and   `tr (X^{ab} B) = ζ ε₁ :J^{ab} A:`.

   The sum of the first equation and the one with `a` and `b` exchanged is `2ζe ∂A = 0`, so `A` is constant.
4. Multiply the condition for `J^{ab}_1` at the order `r + 1` by `X^{ba}` and take the trace. With the equations for `B`
   and with `[J^{ab}_1, J^{ba}_{-1}] = J^{aa}_0 - J^{bb}_0 + ε₃c` this gives `(e (μ - r) - ε₁ε₃c) A = 0`. The Miura
   operators have `eλ = ε₁ε₃c`. So for `μ = λ` and `r ≥ 1` one has `rA = 0`, a contradiction.

For the condition on the leading coefficient multiply the condition for `𝓔^{ab}` at the order zero by `X^{ba}`, take
the trace, and take the commutator with `J^{ab}_1`. Since `[J^{ab}_1, 𝓔^{ab}] = ε₁ (J^{ab}_0)²`, almost all terms
cancel, and `e (μ + 1) tr (X^{ab} O₀) = 0` remains. So for the two kinds the entries of `O₀` off the diagonal vanish. By
the condition for `J^{ab}_0` the diagonal ones are equal.

For matrices of size one see `W1Infinity.Degenerate.MiuraUniqueness`.
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra Filter
open Finset (range)

/-! ### The conditions at the lowest orders -/

section Coefficients

variable {R : Type*} [CommRing R] [Algebra ℚ R] {F : Type*} [Fintype F] {M N : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {O : (F × F × ℤ × ℕ →₀ R) →ₗ[R] M →ₗ[R] N} {e mu : R} {r : ℕ}

/-- The coefficients of `O Y f(x)` for a constant matrix `Y` at the lowest order. Only the term without derivatives of
the function contributes. -/
private theorem sum_right (low : ∀ r' < r, ∀ i, coeffMat O i r' = 0) (Y : Matrix F F R) (s : R) (j : ℤ) (v : M)
    (f g : F) : ∑ k ∈ range (r + 1), (poleNum e mu r k * genChoose s k) •
      mulConst (coeffMat O (j + k) (r - k) v) Y f g = mulConst (coeffMat O j r v) Y f g := by
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos r)) fun k hk hk0 => ?_]
  · rw [poleNum_zero, genChoose_zero_right, mul_one, one_smul, Nat.cast_zero, add_zero, Nat.sub_zero]
  · rw [Finset.mem_range] at hk
    rw [low (r - k) (by omega)]
    simp [mulConst]

/-- The coefficients of `O Y f(x)` for a constant matrix `Y` at the order after the lowest one. -/
private theorem sum_right_succ (low : ∀ r' < r, ∀ i, coeffMat O i r' = 0) (Y : Matrix F F R) (s : R) (j : ℤ) (v : M)
    (f g : F) : ∑ k ∈ range (r + 1 + 1), (poleNum e mu (r + 1) k * genChoose s k) •
      mulConst (coeffMat O (j + k) (r + 1 - k) v) Y f g =
        mulConst (coeffMat O j (r + 1) v) Y f g - (e * (mu - r) * s) • mulConst (coeffMat O (j + 1) r v) Y f g := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_eq_zero fun k hk => ?_]
  · rw [poleNum_zero, genChoose_zero_right, mul_one, one_smul, Nat.cast_zero, add_zero, Nat.sub_zero, zero_add,
      zero_add, Nat.add_sub_cancel, Nat.cast_one, genChoose_one_right, poleNum, Nat.add_sub_cancel, pow_one,
      descPoch_one]
    module
  · rw [Finset.mem_range] at hk
    rw [low (r + 1 - (k + 1 + 1)) (by omega)]
    simp [mulConst]

variable {I : Type*} [DecidableEq I] [Fintype I] [Nontrivial I] {ε₁ ε₂ ε₃ c : R} {X : I → I → Matrix F F R}
  [VertexModule R (MatW1Inf I R ε₁ ε₃ c) M] [VertexModule R (MatW1Inf I R ε₁ ε₃ c) N]

open MatW1Inf

variable (h : IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ ε₃ c M) (modeOperators ε₁ ε₃ c N)
  (crossing ε₂ e mu X) O)
include h

/-- The commutator of the trace `tr (Z O_r)` at the lowest order `r` with the modes `J^{ab}_n`. -/
theorem modeJ_traceMul (low : ∀ r' < r, ∀ i, coeffMat O i r' = 0) (a b : I) (n i : ℤ) (v : M) (Z : Matrix F F R) :
    modeJ ε₁ ε₃ c N a b n (traceMul Z (coeffMat O i r v)) = traceMul Z (coeffMat O i r (modeJ ε₁ ε₃ c M a b n v)) +
      traceMul (Z * X a b - X a b * Z) (coeffMat O (i - n) r v) := by
  have h1 : (fun f g => modeJ ε₁ ε₃ c N a b n (coeffMat O i r v f g)) = coeffMat O i r (modeJ ε₁ ε₃ c M a b n v) +
      (constMul (X a b) (coeffMat O (i - n) r v) - mulConst (coeffMat O (i - n) r v) (X a b)) := by
    funext f g
    have h1 := ((isInsertion_iff rfl).mp h).1 a b n (f, g, i, r) v
    rwa [crossing_left, crossing_right, sum_right low] at h1
  rw [map_traceMul, h1, map_add, map_sub, traceMul_constMul, traceMul_mulConst, map_sub, LinearMap.sub_apply]

/-- The commutator of the trace `tr (Z O_{r+1})` at the order after the lowest one with the modes `J^{ab}_n`. -/
theorem modeJ_traceMul_succ (low : ∀ r' < r, ∀ i, coeffMat O i r' = 0) (a b : I) (n i : ℤ) (v : M) (Z : Matrix F F R) :
    modeJ ε₁ ε₃ c N a b n (traceMul Z (coeffMat O i (r + 1) v)) =
      traceMul Z (coeffMat O i (r + 1) (modeJ ε₁ ε₃ c M a b n v)) +
        (traceMul (Z * X a b - X a b * Z) (coeffMat O (i - n) (r + 1) v) +
          (e * (mu - r) * n) • traceMul (X a b * Z) (coeffMat O (i - n + 1) r v)) := by
  have h1 : (fun f g => modeJ ε₁ ε₃ c N a b n (coeffMat O i (r + 1) v f g)) =
      coeffMat O i (r + 1) (modeJ ε₁ ε₃ c M a b n v) + (constMul (X a b) (coeffMat O (i - n) (r + 1) v) -
        (mulConst (coeffMat O (i - n) (r + 1) v) (X a b) -
          (e * (mu - r) * n) • mulConst (coeffMat O (i - n + 1) r v) (X a b))) := by
    funext f g
    have h1 := ((isInsertion_iff rfl).mp h).1 a b n (f, g, i, r + 1) v
    rwa [crossing_left, crossing_right, sum_right_succ low] at h1
  rw [map_traceMul, h1, map_add, map_sub, map_sub, map_smul, traceMul_constMul, traceMul_mulConst, traceMul_mulConst,
    map_sub, LinearMap.sub_apply]
  abel

variable (O X) (ε₁ ε₃ c) in
/-- The terms of the potential in the trace of the condition for `𝓔^{ab}`. -/
def traceTerm (a b : I) (r : ℕ) (Z : Matrix F F R) (i : ℤ) (v : M) (m : ℕ) : N :=
  ∑ p, ((modeJ ε₁ ε₃ c N p b (-1 - m) (traceMul (Z * X a p) (coeffMat O (i - m) r v)) -
      traceMul (X p b * Z) (coeffMat O (i + 1 + m) r (modeJ ε₁ ε₃ c M a p m v))) -
    (modeJ ε₁ ε₃ c N a p (-1 - m) (traceMul (Z * X p b) (coeffMat O (i - m) r v)) -
      traceMul (X a p * Z) (coeffMat O (i + 1 + m) r (modeJ ε₁ ε₃ c M p b m v))))

/-- **The trace of the condition for the operators `𝓔^{ab}`**, `a ≠ b`, at the lowest order `r`. -/
theorem chargeOp_traceMul (low : ∀ r' < r, ∀ i, coeffMat O i r' = 0) {a b : I} (hab : a ≠ b) (i : ℤ) (v : M)
    (Z : Matrix F F R) : ∀ᶠ k : ℕ in atTop, chargeOp ε₁ ε₃ c N a b (traceMul Z (coeffMat O i r v)) =
      traceMul Z (coeffMat O i r (chargeOp ε₁ ε₃ c M a b v)) +
        (traceMul (Z * X a b - X a b * Z) (coeffMat O i (r + 1) v) -
          (e * ((i : R) + 1)) • traceMul (Z * X a b) (coeffMat O (i + 1) r v)) +
            ε₁ • ∑ m ∈ range k, traceTerm O ε₁ ε₃ c X a b r Z i v m := by
  have h1 := ((isInsertion_iff rfl).mp h).2.2 a b hab
  filter_upwards [eventually_all.mpr fun f => eventually_all.mpr fun g => h1 (f, g, i, r) v] with k hk
  rw [map_traceMul]
  have h2 : (fun f g => chargeOp ε₁ ε₃ c N a b (coeffMat O i r v f g)) =
      coeffMat O i r (chargeOp ε₁ ε₃ c M a b v) + (constMul (X a b) (coeffMat O i (r + 1) v) -
        mulConst (coeffMat O i (r + 1) v) (X a b) - (e * ((i : R) + 1)) • constMul (X a b) (coeffMat O (i + 1) r v)) +
          ε₁ • ∑ m ∈ range k, ∑ p,
            (((fun f g => modeJ ε₁ ε₃ c N p b (-1 - m) (constMul (X a p) (coeffMat O (i - m) r v) f g)) -
              mulConst (coeffMat O (i + 1 + m) r (modeJ ε₁ ε₃ c M a p m v)) (X p b)) -
            ((fun f g => modeJ ε₁ ε₃ c N a p (-1 - m) (constMul (X p b) (coeffMat O (i - m) r v) f g)) -
              mulConst (coeffMat O (i + 1 + m) r (modeJ ε₁ ε₃ c M p b m v)) (X a p))) := by
    funext f g
    have e1 : ∀ m : ℕ, i - (-1 - (m : ℤ)) = i + 1 + m := fun m => by ring
    have h3 := hk f g
    simp only [crossing_left, crossing_right, crossing_charge, sum_right low, e1] at h3
    simpa only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, coeffMat] using h3
  simp only [h2, map_add, map_sub, map_smul, map_sum, ← map_traceMul, traceMul_constMul, traceMul_mulConst,
    LinearMap.sub_apply, traceTerm]

/-! ### The condition for the leading coefficient -/

variable (O X) (ε₁ ε₃ c) in
/-- The boundary terms in the commutator of `J^{ab}_1` with the potential. -/
def traceBoundary (a b : I) (r : ℕ) (Z : Matrix F F R) (i : ℤ) (v : M) (m : ℕ) : N :=
  modeJ ε₁ ε₃ c N a b (-(m : ℤ)) (traceMul (Z * X a b) (coeffMat O (i - m) r v)) -
    traceMul (X a b * Z) (coeffMat O (i + m) r (modeJ ε₁ ε₃ c M a b m v))

/-- The commutator of `J^{ab}_1` with a product of a mode `J^{pq}_{-1-m}` and a trace. Here `α` is the number in the
commutator of the two modes, and the commutator of the matrix `Y` with `X^{ab}` is `Y' + β Y''`. -/
private theorem modeJ_one_creation (low : ∀ r' < r, ∀ i, coeffMat O i r' = 0) {a b p q : I} {α β : R}
    (hα : ∀ (n : ℤ) (x : N), modeJ ε₁ ε₃ c N a b 1 (modeJ ε₁ ε₃ c N p q n x) =
      modeJ ε₁ ε₃ c N p q n (modeJ ε₁ ε₃ c N a b 1 x) + α • modeJ ε₁ ε₃ c N a b (1 + n) x)
    {Y Y' Y'' : Matrix F F R} (hY : Y * X a b - X a b * Y = Y' + β • Y'') (i : ℤ) (v : M) (m : ℕ) :
    modeJ ε₁ ε₃ c N a b 1 (modeJ ε₁ ε₃ c N p q (-1 - m) (traceMul Y (coeffMat O (i - m) r v))) =
      modeJ ε₁ ε₃ c N p q (-1 - m) (traceMul Y (coeffMat O (i - m) r (modeJ ε₁ ε₃ c M a b 1 v))) +
        modeJ ε₁ ε₃ c N p q (-1 - m) (traceMul Y' (coeffMat O (i - 1 - m) r v)) +
          (α • modeJ ε₁ ε₃ c N a b (-m) (traceMul Y (coeffMat O (i - m) r v)) +
            β • modeJ ε₁ ε₃ c N p q (-((m + 1 : ℕ) : ℤ)) (traceMul Y'' (coeffMat O (i - (m + 1 : ℕ)) r v))) := by
  rw [hα, modeJ_traceMul h low, hY, show i - (m : ℤ) - 1 = i - 1 - m by ring,
    show i - ((m + 1 : ℕ) : ℤ) = i - 1 - m by push_cast; ring, show (1 : ℤ) + (-1 - m) = -m by ring,
    show -((m + 1 : ℕ) : ℤ) = -1 - m by push_cast; ring]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  module

/-- The commutator of `J^{ab}_1` with the product of a trace and a mode `J^{pq}_m`, `m ≥ 0`. The numbers `α`, `β` and
the matrices are those in `modeJ_one_creation`. -/
private theorem modeJ_one_annihilation (low : ∀ r' < r, ∀ i, coeffMat O i r' = 0) {a b p q : I} {α β : R}
    (hα : ∀ (n : ℤ) (x : M), modeJ ε₁ ε₃ c M a b 1 (modeJ ε₁ ε₃ c M p q n x) =
      modeJ ε₁ ε₃ c M p q n (modeJ ε₁ ε₃ c M a b 1 x) + α • modeJ ε₁ ε₃ c M a b (1 + n) x)
    {Y Y' Y'' : Matrix F F R} (hY : Y * X a b - X a b * Y = Y' + β • Y'') (i : ℤ) (v : M) (m : ℕ) :
    modeJ ε₁ ε₃ c N a b 1 (traceMul Y (coeffMat O (i + 1 + m) r (modeJ ε₁ ε₃ c M p q m v))) =
      traceMul Y (coeffMat O (i + 1 + m) r (modeJ ε₁ ε₃ c M p q m (modeJ ε₁ ε₃ c M a b 1 v))) +
        traceMul Y' (coeffMat O (i - 1 + 1 + m) r (modeJ ε₁ ε₃ c M p q m v)) +
          (β • traceMul Y'' (coeffMat O (i + m) r (modeJ ε₁ ε₃ c M p q m v)) +
            α • traceMul Y (coeffMat O (i + (m + 1 : ℕ)) r (modeJ ε₁ ε₃ c M a b (m + 1 : ℕ) v))) := by
  rw [modeJ_traceMul h low, hY, hα, show i + 1 + (m : ℤ) - 1 = i + m by ring, sub_add_cancel,
    show i + ((m + 1 : ℕ) : ℤ) = i + 1 + m by push_cast; ring, show ((m + 1 : ℕ) : ℤ) = 1 + m by push_cast; ring]
  simp only [coeffMat_add, coeffMat_smul, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  module

/-- The commutator of `J^{ab}_1` with one term of the potential. -/
theorem modeJ_traceTerm [DecidableEq F] {ζ η : R} (hX : IsIrreducibleSpin ζ η X)
    (low : ∀ r' < r, ∀ i, coeffMat O i r' = 0) {a b : I} (hab : a ≠ b)
    (Z : Matrix F F R) (i : ℤ) (v : M) (m : ℕ) : modeJ ε₁ ε₃ c N a b 1 (traceTerm O ε₁ ε₃ c X a b r Z i v m) =
      traceTerm O ε₁ ε₃ c X a b r Z i (modeJ ε₁ ε₃ c M a b 1 v) m +
        traceTerm O ε₁ ε₃ c X a b r (Z * X a b - X a b * Z) (i - 1) v m +
          (2 : R) • (traceBoundary O ε₁ ε₃ c X a b r Z i v m - traceBoundary O ε₁ ε₃ c X a b r Z i v (m + 1)) := by
  -- the commutators of the matrices with `X^{ab}`
  have e1 : ∀ p, Z * X a p * X a b - X a b * (Z * X a p) =
      (Z * X a b - X a b * Z) * X a p + (-dl R a p) • (Z * X a b) := fun p => by
    rw [mul_assoc, hX.mul_row hab, mul_sub, mul_smul_comm, sub_mul, mul_assoc, mul_assoc, neg_smul]; abel
  have e2 : ∀ p, X p b * Z * X a b - X a b * (X p b * Z) =
      X p b * (Z * X a b - X a b * Z) + dl R p b • (X a b * Z) := fun p => by
    rw [mul_sub, ← mul_assoc, ← mul_assoc (X p b) (X a b), hX.mul_col hab, add_mul, smul_mul_assoc,
      mul_assoc (X p b), mul_assoc]
    abel
  have e3 : ∀ p, Z * X p b * X a b - X a b * (Z * X p b) =
      (Z * X a b - X a b * Z) * X p b + dl R p b • (Z * X a b) := fun p => by
    rw [mul_assoc, hX.mul_col hab, mul_add, mul_smul_comm, sub_mul, mul_assoc, mul_assoc]; abel
  have e4 : ∀ p, X a p * Z * X a b - X a b * (X a p * Z) =
      X a p * (Z * X a b - X a b * Z) + (-dl R a p) • (X a b * Z) := fun p => by
    rw [mul_sub, ← mul_assoc, ← mul_assoc (X a p) (X a b), hX.mul_row hab, sub_mul, smul_mul_assoc,
      mul_assoc (X a p), mul_assoc, neg_smul]
    abel
  -- the commutators of the four products
  have t1 := fun p => modeJ_one_creation h low (modeJ_modeJ_col hab p 1) (e1 p) i v m
  have t2 := fun p => modeJ_one_annihilation h low (p := a) (q := p) (α := -dl R a p)
    (fun n x => by rw [modeJ_modeJ_row hab, neg_smul, sub_eq_add_neg]) (e2 p) i v m
  have t3 := fun p => modeJ_one_creation h low (p := a) (q := p) (α := -dl R a p)
    (fun n x => by rw [modeJ_modeJ_row hab, neg_smul, sub_eq_add_neg]) (e3 p) i v m
  have t4 := fun p => modeJ_one_annihilation h low (modeJ_modeJ_col hab p 1) (e4 p) i v m
  rw [traceTerm, traceTerm, traceTerm, map_sum]
  simp only [map_sub (modeJ ε₁ ε₃ c N a b 1), t1, t2, t3, t4, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    neg_smul, Finset.sum_neg_distrib, sum_dl_smul, sum_dl_smul', traceBoundary]
  module

/-- **The boundary terms vanish** far out, up to the factor `ε₁`, for matrices of the form of the two kinds. -/
theorem eventually_traceBoundary [DecidableEq F] (low : ∀ r' < r, ∀ i, coeffMat O i r' = 0)
    {a b : I} (hab : a ≠ b) {s : R} (h2 : ∀ p, X a b * X a p = (s * dl R a p) • X a b)
    (h3 : ∀ p, X a b * X p b = ((s - 1) * dl R p b) • X a b) (Z : Matrix F F R) (i : ℤ) (v : M) :
    ∀ᶠ k : ℕ in atTop, ε₁ • traceBoundary O ε₁ ε₃ c X a b r Z i v k = 0 := by
  have hJ : ∀ᶠ k : ℕ in atTop, ∀ p q : I, ∀ l : ℕ, k ≤ l → modeJ ε₁ ε₃ c M p q l v = 0 :=
    eventually_all.mpr fun p => eventually_all.mpr fun q => by
      obtain ⟨K, hK⟩ := smooth_modeJ ε₁ ε₃ c M p q v
      filter_upwards [eventually_ge_atTop K] with k hk l hl
      exact hK l (by omega)
  obtain ⟨K, hK⟩ := eventually_atTop.mp ((chargeOp_traceMul h low hab (i - 1) v (Z * X a b)).and hJ)
  filter_upwards [eventually_ge_atTop (K + 1)] with k hk
  obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  -- the terms of the potential vanish for large indices
  have h4 := (hK k (by omega)).1.symm.trans (hK (k + 1) (by omega)).1
  rw [Finset.sum_range_succ, smul_add, ← add_assoc, left_eq_add] at h4
  have h5 := (hK k (by omega)).2
  have h6 : traceTerm O ε₁ ε₃ c X a b r (Z * X a b) (i - 1) v k = traceBoundary O ε₁ ε₃ c X a b r Z i v (k + 1) := by
    have e : ∀ p, Z * X a b * X a p = (s * dl R a p) • (Z * X a b) := fun p => by rw [mul_assoc, h2, mul_smul_comm]
    have e' : ∀ p, Z * X a b * X p b = ((s - 1) * dl R p b) • (Z * X a b) := fun p => by
      rw [mul_assoc, h3, mul_smul_comm]
    rw [traceTerm, traceBoundary, h5 a b _ (Nat.le_succ k), coeffMat_zero, map_zero, sub_zero]
    simp only [h5 _ _ k le_rfl, coeffMat_zero, map_zero, sub_zero, e, e', map_smul, LinearMap.smul_apply, mul_smul,
      Finset.sum_sub_distrib, ← Finset.smul_sum, sum_dl_smul, sum_dl_smul']
    rw [show -((k + 1 : ℕ) : ℤ) = -1 - k by push_cast; ring, show i - ((k + 1 : ℕ) : ℤ) = i - 1 - k by push_cast; ring]
    module
  rw [← h6]
  exact h4

/-- **The leading coefficient has trace zero with `X^{ab}`**, `a ≠ b`, for matrices of the form of the two kinds, if
`e (λ + 1)` is a unit. -/
theorem traceMul_leading_eq_zero [DecidableEq F] {ζ η : R} (hX : IsIrreducibleSpin ζ η X) {a b : I} (hab : a ≠ b)
    {s : R} (h0 : X a b * X a b = 0) (h1 : X a b * X b a * X a b = X a b)
    (h2 : ∀ p, X a b * X a p = (s * dl R a p) • X a b) (h3 : ∀ p, X a b * X p b = ((s - 1) * dl R p b) • X a b)
    (hmu : IsUnit (e * (mu + 1))) (i : ℤ) (v : M) : traceMul (X a b) (coeffMat O i 0 v) = 0 := by
  have low : ∀ r' < 0, ∀ i, coeffMat O i r' = 0 := fun r' hr' => absurd hr' (Nat.not_lt_zero r')
  -- the products of the matrices, with `D = [X^{ba}, X^{ab}]`
  obtain ⟨Z, hZ⟩ : ∃ Z, X b a = Z := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, Z * X a b - X a b * Z = D := ⟨_, rfl⟩
  rw [hZ] at h1
  have d1 : Z * X a b * X a b - X a b * (Z * X a b) = (-1 : R) • X a b := by
    rw [mul_assoc, h0, mul_zero, zero_sub, ← mul_assoc, h1, neg_one_smul]
  have d2 : X a b * D = X a b := by rw [← hD, mul_sub, ← mul_assoc, h1, ← mul_assoc, h0, zero_mul, sub_zero]
  have d3 : D * X a b = (-1 : R) • X a b := by
    rw [← hD, sub_mul, mul_assoc, h0, mul_zero, zero_sub, h1, neg_one_smul]
  obtain ⟨k, ⟨k1, k2, k3⟩, k4⟩ := (((chargeOp_traceMul h low hab i v Z).and
    ((chargeOp_traceMul h low hab i (modeJ ε₁ ε₃ c M a b 1 v) Z).and (chargeOp_traceMul h low hab (i - 1) v D))).and
      (eventually_traceBoundary h low hab h2 h3 Z i v)).exists
  -- the boundary term at the origin
  have k5 : traceBoundary O ε₁ ε₃ c X a b 0 Z i v 0 =
      traceMul D (coeffMat O i 0 (modeJ ε₁ ε₃ c M a b 0 v)) - traceMul (X a b) (coeffMat O i 0 v) := by
    rw [traceBoundary, Nat.cast_zero, neg_zero, sub_zero, add_zero, modeJ_traceMul h low, d1, sub_zero, ← hD, map_smul,
      map_sub, LinearMap.smul_apply, LinearMap.sub_apply]
    module
  -- the commutator with `J^{ab}_1`
  have k6 := congrArg (modeJ ε₁ ε₃ c N a b 1) k1
  rw [map_add, map_add, map_sub, map_smul, map_smul, map_sum] at k6
  simp only [modeJ_traceTerm h hX low hab, modeJ_one_chargeOp hab, modeJ_traceMul h low, modeJ_traceMul_succ h low,
    coeffMat_add, coeffMat_smul, map_add, map_smul, Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_range_sub',
    hD, d1, d2, d3] at k6
  rw [k2, k3, k5, hD, d2, d3] at k6
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, sub_add_cancel, sub_zero,
    add_sub_cancel_right, Int.cast_sub, Int.cast_one, Nat.cast_zero, mul_one] at k6
  refine hmu.smul_eq_zero.mp ?_
  linear_combination (norm := module) -k6 + (2 : R) • k4

/-! ### Lowest coefficients that are multiples of the identity matrix -/

variable [DecidableEq F] [Nonempty F] {A : ℤ → M →ₗ[R] N}

/-- **A lowest coefficient `A · 1` commutes with the modes `J^{ab}_n`.** -/
theorem modeJ_leading (low : ∀ r' < r, ∀ i, coeffMat O i r' = 0) (hA : ∀ i v, coeffMat O i r v = scalarMat (A i v))
    (a b : I) (n i : ℤ) (v : M) : modeJ ε₁ ε₃ c N a b n (A i v) = A i (modeJ ε₁ ε₃ c M a b n v) := by
  obtain ⟨f₀⟩ := ‹Nonempty F›
  have h1 := modeJ_traceMul h low a b n i v (Matrix.single f₀ f₀ 1)
  rw [hA, hA, hA, traceMul_scalarMat, traceMul_scalarMat, traceMul_scalarMat, Matrix.trace_sub, Matrix.trace_mul_comm,
    sub_self, zero_smul, add_zero, Matrix.trace_single_eq_same, one_smul, one_smul] at h1
  exact h1

omit [DecidableEq F] [Nonempty F] [Fintype F] h in
variable (A) (ε₁ ε₃ c) in
/-- The partial sums of the normally ordered product `:J^{ab} A:`. -/
def normalOrderedSum (a b : I) (i : ℤ) (v : M) (k : ℕ) : N :=
  ∑ m ∈ range k, (modeJ ε₁ ε₃ c N a b (-1 - m) (A (i - m) v) + A (i + 1 + m) (modeJ ε₁ ε₃ c M a b m v))

omit [Nonempty F] h in
/-- The potential for a coefficient `A · 1`. -/
theorem sum_traceTerm (hA : ∀ i v, coeffMat O i r v = scalarMat (A i v)) (a b : I) (Z : Matrix F F R) (i : ℤ) (v : M)
    (k : ℕ) : ∑ m ∈ range k, traceTerm O ε₁ ε₃ c X a b r Z i v m = ∑ p, ((Z * X a p).trace •
      normalOrderedSum ε₁ ε₃ c A p b i v k - (Z * X p b).trace • normalOrderedSum ε₁ ε₃ c A a p i v k) := by
  simp only [traceTerm, normalOrderedSum, hA, traceMul_scalarMat, map_smul, Finset.smul_sum, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun m _ => ?_
  rw [Matrix.trace_mul_comm (X p b), Matrix.trace_mul_comm (X a p) Z]
  module

variable {ζ η : R} (hX : IsIrreducibleSpin ζ η X)
include hX

/-- **The conditions for `𝓔^{ab}`, `a ≠ b`, at a lowest coefficient `A · 1`**: `A` commutes with `𝓔^{ab}`, and there are
two equations for the coefficient `B` of the next order,
`tr ((X^{aa} - X^{bb}) B) = ζ (e ∂A + ε₁ (:J^{aa} A: - :J^{bb} A:))` and `tr (X^{ab} B) = ζ ε₁ :J^{ab} A:`. -/
theorem chargeOp_leading (low : ∀ r' < r, ∀ i, coeffMat O i r' = 0) (hA : ∀ i v, coeffMat O i r v = scalarMat (A i v))
    (i : ℤ) (v : M) : ∀ᶠ k : ℕ in atTop, ∀ a b, a ≠ b →
      chargeOp ε₁ ε₃ c N a b (A i v) = A i (chargeOp ε₁ ε₃ c M a b v) ∧
      traceMul (X a a - X b b) (coeffMat O i (r + 1) v) = ζ • ((e * ((i : R) + 1)) • A (i + 1) v +
        ε₁ • (normalOrderedSum ε₁ ε₃ c A a a i v k - normalOrderedSum ε₁ ε₃ c A b b i v k)) ∧
      traceMul (X a b) (coeffMat O i (r + 1) v) = ζ • ε₁ • normalOrderedSum ε₁ ε₃ c A a b i v k := by
  have h1 : ∀ᶠ k : ℕ in atTop, ∀ a b, a ≠ b → _ ∧ _ ∧ _ := eventually_all.mpr fun a => eventually_all.mpr fun b =>
    eventually_imp_distrib_left.mpr fun hab => (chargeOp_traceMul h low hab i v 1).and
      ((chargeOp_traceMul h low hab i v (X b a)).and (chargeOp_traceMul h low hab i v (X b b)))
  filter_upwards [h1] with k hk a b hab
  obtain ⟨k1, k2, k3⟩ := hk a b hab
  simp only [sum_traceTerm hA, hA, traceMul_scalarMat, map_smul, Finset.sum_sub_distrib, one_mul, mul_one, sub_self,
    map_zero, LinearMap.zero_apply] at k1 k2 k3
  -- the sums over the matrix index
  have hs : ∀ (s : R) (p : I) (f : I → N), ∑ q, (s * dl R p q) • f q = s • f p := fun s p f => by
    simp only [mul_smul, ← Finset.smul_sum, sum_dl_smul]
  have hs' : ∀ (s : R) (p : I) (f : I → N), ∑ q, (s * dl R q p) • f q = s • f p := fun s p f => by
    simp only [mul_smul, ← Finset.smul_sum, sum_dl_smul']
  obtain ⟨τ, hτ⟩ : ∃ τ, ∀ p q, (X p q).trace = τ * dl R p q :=
    ⟨_, fun p q => (hX.trace_eq p q a).trans (mul_comm _ _)⟩
  have e1 : chargeOp ε₁ ε₃ c N a b (A i v) = A i (chargeOp ε₁ ε₃ c M a b v) := by
    simp only [hτ, hs, hs', dl_ne hab, mul_zero, zero_smul, smul_zero, sub_self, add_zero, Matrix.trace_one] at k1
    refine sub_eq_zero.mp ((isUnit_natCast_of_pos (R := R) (Fintype.card_pos (α := F))).smul_eq_zero.mp ?_)
    rw [smul_sub, k1, sub_self]
  refine ⟨e1, ?_, ?_⟩
  · have t1 : ∀ p, (X b a * X a p).trace = ζ * dl R b p := fun p => by
      rw [hX.trace_mul, dl_self, dl_ne hab.symm]; ring
    have t2 : ∀ p, (X b a * X p b).trace = ζ * dl R p a := fun p => by
      rw [hX.trace_mul, dl_self, dl_ne hab.symm]; ring
    simp only [t1, t2, hs, hs', hτ, dl_ne hab.symm, dl_self, mul_zero, zero_smul, hX.comm_swap] at k2
    linear_combination (norm := module) -k2
  · have t1 : ∀ p, (X b b * X a p).trace = η * dl R a p := fun p => by
      rw [hX.trace_mul, dl_self, dl_ne hab]; ring
    have t2 : ∀ p, (X b b * X p b).trace = (ζ + η) * dl R p b := fun p => by
      rw [hX.trace_mul, dl_self]; ring
    simp only [t1, t2, hs, hs', hX.comm_diag hab.symm, dl_ne hab, mul_zero, zero_smul, e1] at k3
    linear_combination (norm := module) -k3

/-- **A lowest coefficient `A(x) · 1` does not depend on `x`**: only the coefficient of `x⁰` is different from zero. -/
theorem leading_eq_zero (he : IsUnit e) (low : ∀ r' < r, ∀ i, coeffMat O i r' = 0)
    (hA : ∀ i v, coeffMat O i r v = scalarMat (A i v)) {i : ℤ} (hi : i ≠ 0) (v : M) : A i v = 0 := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne I
  obtain ⟨k, hk⟩ := (chargeOp_leading h hX low hA (i - 1) v).exists
  have h1 := (hk a b hab).2.1
  have h2 := (hk b a hab.symm).2.1
  rw [map_sub, LinearMap.sub_apply, sub_add_cancel] at h1 h2
  have h3 : ((i : R) * (2 * (ζ * e))) • A i v = 0 := by
    push_cast at h1 h2
    linear_combination (norm := module) -h1 - h2
  have hu : IsUnit ((i : R) * (2 * (ζ * e))) := by
    refine IsUnit.mul ?_ (IsUnit.mul ?_ (hX.isUnit.mul he))
    · have h4 := (IsUnit.mk0 (i : ℚ) (by exact_mod_cast hi)).map (algebraMap ℚ R)
      rwa [map_intCast] at h4
    · exact_mod_cast isUnit_natCast_of_pos (R := R) (n := 2) (by norm_num)
  exact hu.smul_eq_zero.mp h3

/-- **The exponent of a lowest coefficient.** If `A · 1` is the coefficient of `(-e∂)^{λ-r}`, then
`(e(λ - r) - ε₁ε₃c) A = 0`. -/
theorem leading_exponent (he : IsUnit e) (low : ∀ r' < r, ∀ i, coeffMat O i r' = 0)
    (hA : ∀ i v, coeffMat O i r v = scalarMat (A i v)) (v : M) : (e * (mu - r) - ε₁ * ε₃ * c) • A 0 v = 0 := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne I
  have hz : ∀ {i : ℤ}, i ≠ 0 → ∀ v, A i v = 0 := fun hi v => leading_eq_zero h hX he low hA hi v
  -- the traces of the next coefficient
  have h0 : ∀ v, traceMul (X b a) (coeffMat O 0 (r + 1) v) = ζ • ε₁ • modeJ ε₁ ε₃ c N b a (-1) (A 0 v) := fun v => by
    obtain ⟨k, hk, hk1⟩ := ((chargeOp_leading h hX low hA 0 v).and (eventually_ge_atTop 1)).exists
    rw [(hk b a hab.symm).2.2, normalOrderedSum, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hk1)
      fun m _ hm => by rw [hz (by omega), hz (by omega), map_zero, add_zero],
      hz (i := 0 + 1 + ((0 : ℕ) : ℤ)) (by norm_num)]
    simp
  have h1 : traceMul (X a a - X b b) (coeffMat O (-1) (r + 1) v) =
      ζ • ε₁ • (modeJ ε₁ ε₃ c N a a 0 (A 0 v) - modeJ ε₁ ε₃ c N b b 0 (A 0 v)) := by
    obtain ⟨k, hk, hk1⟩ := ((chargeOp_leading h hX low hA (-1) v).and (eventually_ge_atTop 1)).exists
    have hs : ∀ a b : I, normalOrderedSum ε₁ ε₃ c A a b (-1) v k = modeJ ε₁ ε₃ c N a b 0 (A 0 v) := fun a b => by
      rw [normalOrderedSum, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hk1) fun m _ hm => by
        rw [hz (by omega), hz (by omega), map_zero, add_zero], hz (i := -1 - ((0 : ℕ) : ℤ)) (by norm_num),
        modeJ_leading h low hA]
      simp
    rw [(hk a b hab).2.1, hs, hs]
    push_cast
    module
  -- the condition for `J^{ab}_1`
  have h2 := modeJ_traceMul_succ h low a b 1 0 v (X b a)
  have h3 := modeJ_modeJ (ε₁ := ε₁) (ε₃ := ε₃) (c := c) a b b a 1 (-1) (A 0 v)
  rw [h0, h0, hX.comm_swap, zero_sub, h1, neg_add_cancel, hA, traceMul_scalarMat, hX.trace_mul, map_smul, map_smul, h3,
    modeJ_leading h low hA] at h2
  simp only [dl_self, dl_ne hab, add_neg_cancel, ite_true, one_smul, Int.cast_one, mul_one, one_mul] at h2
  refine hX.isUnit.smul_eq_zero.mp ?_
  linear_combination (norm := module) -h2

omit [DecidableEq F] [Nonempty F] hX in
/-- **The coefficient after vanishing ones commutes with the matrices** `X^{ab}`, `a ≠ b`. -/
theorem commute_coeffMat_succ (low : ∀ r' < r + 1, ∀ i, coeffMat O i r' = 0) {a b : I} (hab : a ≠ b) (i : ℤ) (v : M) :
    constMul (X a b) (coeffMat O i (r + 1) v) = mulConst (coeffMat O i (r + 1) v) (X a b) := by
  classical
  funext f g
  obtain ⟨k, hk⟩ := (chargeOp_traceMul h (r := r) (fun r' hr' => low r' (by omega)) hab i v
    (Matrix.single g f 1)).exists
  rw [map_sub, LinearMap.sub_apply, ← traceMul_constMul, ← traceMul_mulConst] at hk
  simp only [traceTerm, low r (Nat.lt_succ_self r), Pi.zero_apply, map_zero, smul_zero, sub_zero,
    Finset.sum_const_zero, add_zero, zero_add, traceMul_single] at hk
  exact sub_eq_zero.mp hk.symm

/-- **A line that crosses the surface is determined by its leading coefficient.** If the coefficient of `(-e∂)^λ`
vanishes, then all coefficients vanish. The condition on the exponent holds for the exponents of the Miura operators. -/
theorem crossing_eq_zero_of_leading (he : IsUnit e) (hmu : ∀ r : ℕ, IsUnit (e * (mu - (r + 1 : ℕ)) - ε₁ * ε₃ * c))
    (h0 : ∀ f g i, O (Finsupp.single (f, g, i, 0) 1) = 0) : O = 0 := by
  obtain ⟨f₀⟩ := ‹Nonempty F›
  suffices H : ∀ r i, coeffMat O i r = 0 from Finsupp.lhom_ext' fun x => LinearMap.ext_ring (LinearMap.ext fun v =>
    congrFun (congrFun (congrFun (H x.2.2.2 x.2.2.1) v) x.1) x.2.1)
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  rcases r with _ | r
  · exact fun i => funext fun v => funext fun f => funext fun g => LinearMap.congr_fun (h0 f g i) v
  let A : ℤ → M →ₗ[R] N := fun i => O (Finsupp.single (f₀, f₀, i, r + 1) 1)
  have hA : ∀ i v, coeffMat O i (r + 1) v = scalarMat (A i v) := fun i v =>
    hX.eq_scalarMat (fun a b hab => commute_coeffMat_succ h ih hab i v) f₀
  refine fun i => funext fun v => (hA i v).trans (funext fun f => funext fun g => ?_)
  have h1 : A i v = 0 := by
    by_cases hi : i = 0
    · subst hi
      exact (hmu r).smul_eq_zero.mp (leading_exponent h hX he ih hA v)
    · exact leading_eq_zero h hX he ih hA hi v
  rw [h1, scalarMat, ite_self]
  rfl

/-- **The leading coefficient of a line that crosses the surface.** Let it commute with the matrices `X^{ab}`, `a ≠ b`.
Then it is `A · 1` with an operator `A` that does not depend on `x`. The operator `A` commutes with `J^{ab}_n`, `P₍₀₎`
and `𝓔^{ab}`, and `(eλ - ε₁ε₃c) A = 0`. -/
theorem crossing_exists_leading (he : IsUnit e) (hO : ∀ a b, a ≠ b → ∀ i (v : M) f g,
      constMul (X a b) (coeffMat O i 0 v) f g = mulConst (coeffMat O i 0 v) (X a b) f g) :
    ∃ A : M →ₗ[R] N, (∀ f g i, O (Finsupp.single (f, g, i, 0) 1) = if f = g ∧ i = 0 then A else 0) ∧
      IsModeHom (modeOperators (I := I) ε₁ ε₃ c M) (modeOperators ε₁ ε₃ c N) A ∧
        (e * mu - ε₁ * ε₃ * c) • A = 0 := by
  obtain ⟨f₀⟩ := ‹Nonempty F›
  have low : ∀ r' < 0, ∀ i, coeffMat O i r' = 0 := fun r' hr' => absurd hr' (Nat.not_lt_zero r')
  let A : ℤ → M →ₗ[R] N := fun i => O (Finsupp.single (f₀, f₀, i, 0) 1)
  have hA : ∀ i v, coeffMat O i 0 v = scalarMat (A i v) := fun i v =>
    hX.eq_scalarMat (fun a b hab => funext fun f => funext fun g => hO a b hab i v f g) f₀
  have hz : ∀ {i : ℤ}, i ≠ 0 → ∀ v, A i v = 0 := fun hi v => leading_eq_zero h hX he low hA hi v
  refine ⟨A 0, fun f g i => LinearMap.ext fun v => ?_, ⟨fun p n v => ?_, fun b v => ?_⟩, LinearMap.ext fun v => ?_⟩
  · refine (congrFun (congrFun (hA i v) f) g).trans ?_
    rw [scalarMat]
    by_cases hi : i = 0
    · subst hi
      split_ifs <;> first | rfl | simp_all
    · rw [hz hi, ite_self, ite_eq_right fun h => hi h.2, LinearMap.zero_apply]
  · exact modeJ_leading h low hA p.1 p.2 n 0 v
  · cases b with
    | translation =>
      have h1 := ((isInsertion_iff rfl).mp h).2.1 (f₀, f₀, 0, 0) v
      rw [crossing_translation, hA, hz (i := 0 + 1) (by norm_num), scalarMat, ite_self, smul_zero, add_zero] at h1
      exact h1
    | charge a b hab =>
      obtain ⟨k, hk⟩ := (chargeOp_leading h hX low hA 0 v).exists
      exact (hk a b hab).1
  · have h1 := leading_exponent h hX he low hA v
    rwa [Nat.cast_zero, sub_zero] at h1

end Coefficients

/-! ### The leading coefficient of a line of one of the two kinds -/

section KindLeading

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I] [Fintype I] [Nontrivial I]
  {ε₁ ε₂ ε₃ c e mu : R} {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [VertexModule R (MatW1Inf I R ε₁ ε₃ c) M] [VertexModule R (MatW1Inf I R ε₁ ε₃ c) N]
  {O : (I × I × ℤ × ℕ →₀ R) →ₗ[R] M →ₗ[R] N}

open MatW1Inf

/-- **The leading coefficient of a line of one of the two kinds is a multiple of the identity matrix**, if `e (λ + 1)`
is a unit. -/
theorem leading_eq_scalarMat {k : Bool} {κ : R}
    (h : IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ ε₃ c M) (modeOperators ε₁ ε₃ c N)
      (crossing ε₂ e mu (kindData k κ)) O) (hmu : IsUnit (e * (mu + 1))) (i : ℤ) (v : M) (f₀ : I) :
    coeffMat O i 0 v = scalarMat (coeffMat O i 0 v f₀ f₀) := by
  have hX := isIrreducibleSpin_kindData (I := I) k κ
  have h0 : ∀ a b, a ≠ b → ∀ i v, traceMul (kindData k κ a b) (coeffMat O i 0 v) = 0 := fun a b hab i v => by
    obtain ⟨h0, h1, h2, h3⟩ := kindData_mul k κ hab
    exact traceMul_leading_eq_zero h hX hab h0 h1 h2 h3 hmu i v
  -- the traces with the diagonal matrices are equal
  have h1 : ∀ a b, a ≠ b → traceMul (kindData k κ a a) (coeffMat O i 0 v) =
      traceMul (kindData k κ b b) (coeffMat O i 0 v) := fun a b hab => by
    have h2 := modeJ_traceMul h (r := 0) (fun r' hr' => absurd hr' (Nat.not_lt_zero r')) a b 0 i v (kindData k κ b a)
    rw [h0 b a hab.symm, h0 b a hab.symm, map_zero, zero_add, hX.comm_swap, map_sub, LinearMap.sub_apply, sub_zero,
      eq_comm, sub_eq_zero] at h2
    exact h2
  -- the entries
  have h2 : ∀ (l : Bool) (a b : I) (B : I → I → N), traceMul (kindMatrix R l a b) B = if l then B b a else -B a b :=
    fun l a b B => by cases l <;> simp [kindMatrix, traceMul_single]
  funext f g
  by_cases hfg : f = g
  · subst hfg
    rw [scalarMat, ite_eq_left rfl]
    by_cases hf : f = f₀
    · rw [hf]
    · have h3 := h1 f f₀ hf
      rw [kindData, kindData, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, dl_self, dl_self,
        add_left_inj, h2, h2] at h3
      cases k with
      | true => exact h3
      | false => exact neg_injective h3
  · rw [scalarMat, ite_eq_right hfg]
    cases k with
    | true =>
      have h3 := h0 f g hfg i v
      rwa [kindData_of_ne _ _ hfg, h2] at h3
    | false =>
      have h3 := h0 g f (Ne.symm hfg) i v
      rw [kindData_of_ne _ _ (Ne.symm hfg), h2] at h3
      exact neg_eq_zero.mp h3

end KindLeading

/-! ### The Miura operator is the only normalized line of its kind -/

namespace MatW1Inf

section Kinds

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I] [Fintype I] [Nontrivial I]
  (ε₁ : R) (ε₂ ε₃ : Rˣ) (hε : (Fintype.card I : R) * ε₁ + ε₂ + ε₃ = 0) (c : R) (k : Bool)
  {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [VertexModule R (MatW1Inf I R ε₁ (ε₃ : R) c) M] [VertexModule R (MatW1Inf I R ε₁ (ε₃ : R) c) N]

omit [Algebra ℚ R] in
/-- The mass and the exponent of the Miura operator of each kind satisfy `eλ = ε₁ε₃c`. -/
theorem kindMass_mul_kindExponent : (kindMass ε₂ ε₃ k : R) * kindExponent ε₁ ε₂ ε₃ c k = ε₁ * ε₃ * c := by
  rw [kindExponent, mul_left_comm, Units.mul_inv_cancel_left, mul_assoc]

variable {ε₁ ε₂ ε₃ c k} in
/-- A line of the kind `k` with the exponent of the Miura operator vanishes if its leading coefficient vanishes. -/
private theorem eq_zero_of_kind {O : (I × I × ℤ × ℕ →₀ R) →ₗ[R] M →ₗ[R] N}
    (h : IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ (ε₃ : R) c M) (modeOperators ε₁ (ε₃ : R) c N)
      (crossing (ε₂ : R) (kindMass ε₂ ε₃ k : R) (kindExponent ε₁ ε₂ ε₃ c k) (kindData k (kindShift ε₁ ε₃ k))) O)
    (h0 : ∀ f g i, O (Finsupp.single (f, g, i, 0) 1) = 0) : O = 0 := by
  have he := (kindMass ε₂ ε₃ k).isUnit
  refine crossing_eq_zero_of_leading h (isIrreducibleSpin_kindData k _) he (fun r => ?_) h0
  rw [mul_sub, kindMass_mul_kindExponent, sub_sub_cancel_left]
  exact (he.mul (isUnit_natCast_of_pos (Nat.succ_pos r))).neg

/-- **The lines of one of the two kinds that cross the surface**, with any exponent `μ`, between two modules. Let the
leading coefficient commute with the matrices `X^{ab}`, `a ≠ b`; this holds if `μ + 1` is a unit
(`commute_leading_of_kind`). Then it is `A · 1` with a homomorphism `A` that does not depend on `x`, and `(μ - λ) A = 0`
for the exponent `λ` of the Miura operator of this kind. For `μ = λ` the line is the Miura operator, followed by `A`. -/
theorem exists_leading_of_kind {mu : R} {O : (I × I × ℤ × ℕ →₀ R) →ₗ[R] M →ₗ[R] N}
    (h : IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ (ε₃ : R) c M) (modeOperators ε₁ (ε₃ : R) c N)
      (crossing (ε₂ : R) (kindMass ε₂ ε₃ k : R) mu (kindData k (kindShift ε₁ ε₃ k))) O)
    (hO : ∀ a b, a ≠ b → ∀ i (v : M) f g, constMul (kindData k (kindShift ε₁ ε₃ k) a b) (coeffMat O i 0 v) f g =
      mulConst (coeffMat O i 0 v) (kindData k (kindShift ε₁ ε₃ k) a b) f g) :
    ∃ A : M →ₗ[R] N, (∀ f g i, O (Finsupp.single (f, g, i, 0) 1) = if f = g ∧ i = 0 then A else 0) ∧
      IsModeHom (modeOperators (I := I) ε₁ (ε₃ : R) c M) (modeOperators ε₁ (ε₃ : R) c N) A ∧
      (mu - kindExponent ε₁ ε₂ ε₃ c k) • A = 0 ∧
      (mu = kindExponent ε₁ ε₂ ε₃ c k → ∀ x v, O x v = A (miuraOp M (miuraField ε₁ ε₂ ε₃ hε c k) x v)) := by
  have he := (kindMass ε₂ ε₃ k).isUnit
  obtain ⟨A, h0, hA, h1⟩ := crossing_exists_leading h (isIrreducibleSpin_kindData k _) he hO
  refine ⟨A, h0, hA, he.smul_eq_zero.mp ?_, ?_⟩
  · rw [smul_smul, mul_sub, kindMass_mul_kindExponent, h1]
  · rintro rfl x v
    have h2 := eq_zero_of_kind (h.sub ((isInsertion_miuraField ε₁ ε₂ ε₃ hε c k M).compRight hA)) fun f g i => by
      rw [LinearMap.sub_apply, h0, LinearMap.comp_apply, miuraOp_zero (isMatrixMiura_miuraField ε₁ ε₂ ε₃ hε c k),
        apply_ite (A.compRight R), map_zero]
      exact sub_self _
    exact LinearMap.congr_fun (LinearMap.congr_fun (sub_eq_zero.mp h2) x) v

/-- The leading coefficient of a line of one of the two kinds commutes with all constant matrices, if `μ + 1` is a unit
for the exponent `μ`. -/
theorem commute_leading_of_kind {mu : R} (hmu : IsUnit (mu + 1)) {O : (I × I × ℤ × ℕ →₀ R) →ₗ[R] M →ₗ[R] N}
    (h : IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ (ε₃ : R) c M) (modeOperators ε₁ (ε₃ : R) c N)
      (crossing (ε₂ : R) (kindMass ε₂ ε₃ k : R) mu (kindData k (kindShift ε₁ ε₃ k))) O) (Y : Matrix I I R) (i : ℤ)
    (v : M) (f g : I) : constMul Y (coeffMat O i 0 v) f g = mulConst (coeffMat O i 0 v) Y f g := by
  rw [leading_eq_scalarMat h ((kindMass ε₂ ε₃ k).isUnit.mul hmu) i v f, constMul_scalarMat]

/-- **All lines of the kind `k` that cross the surface**, between two modules `M` and `N`, if `λ + 1` is a unit for the
exponent `λ` of the Miura operator: they are the Miura operator of this kind on `M`, followed by a homomorphism of
modules from `M` to `N`. -/
theorem isInsertion_kind_iff (hlam : IsUnit (kindExponent ε₁ ε₂ ε₃ c k + 1))
    {O : (I × I × ℤ × ℕ →₀ R) →ₗ[R] M →ₗ[R] N} :
    IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ (ε₃ : R) c M) (modeOperators ε₁ (ε₃ : R) c N)
      (crossing (ε₂ : R) (kindMass ε₂ ε₃ k : R) (kindExponent ε₁ ε₂ ε₃ c k) (kindData k (kindShift ε₁ ε₃ k))) O ↔
        ∃ A : M →ₗ[R] N, VertexModule.IsHom R (MatW1Inf I R ε₁ (ε₃ : R) c) A ∧
          ∀ x v, O x v = A (miuraOp M (miuraField ε₁ ε₂ ε₃ hε c k) x v) := by
  constructor
  · intro h
    obtain ⟨A, -, hA, -, h1⟩ := exists_leading_of_kind ε₁ ε₂ ε₃ hε c k h fun a b _ =>
      commute_leading_of_kind ε₁ ε₂ ε₃ c k hlam h _
    exact ⟨A, isHom_of_isModeHom ε₃.isUnit hA, h1 rfl⟩
  · rintro ⟨A, hA, h⟩
    obtain rfl : O = (A.compRight R).comp (miuraOp M (miuraField ε₁ ε₂ ε₃ hε c k)) :=
      LinearMap.ext fun x => LinearMap.ext (h x)
    exact (isInsertion_miuraField ε₁ ε₂ ε₃ hε c k M).compRight (isModeHom_of_isHom hA)

/-- **The Miura operator is the only normalized line of its kind that crosses the surface**, on every module of
`W_{1+∞}` with matrix coefficients. If the leading coefficient of `O = ∑_r O_r(x) (-e∂)^{λ-r}` is the identity, then `O`
is an insertion of the kind `k` if and only if `O_r(x)` is the field `t_r(x)` of the Miura operator of this kind, for
every `r`. -/
theorem eq_miuraOp_iff {O : (I × I × ℤ × ℕ →₀ R) →ₗ[R] M →ₗ[R] M}
    (h0 : ∀ f g i, O (Finsupp.single (f, g, i, 0) 1) = if f = g ∧ i = 0 then LinearMap.id else 0) :
    IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ (ε₃ : R) c M) (modeOperators ε₁ (ε₃ : R) c M)
      (crossing (ε₂ : R) (kindMass ε₂ ε₃ k : R) (kindExponent ε₁ ε₂ ε₃ c k) (kindData k (kindShift ε₁ ε₃ k))) O ↔
        O = miuraOp M (miuraField ε₁ ε₂ ε₃ hε c k) := by
  have h1 := isInsertion_miuraField ε₁ ε₂ ε₃ hε c k M
  refine ⟨fun h => sub_eq_zero.mp (eq_zero_of_kind (h.sub h1) fun f g i => ?_), fun h => h ▸ h1⟩
  rw [LinearMap.sub_apply, h0, miuraOp_zero (isMatrixMiura_miuraField ε₁ ε₂ ε₃ hε c k), sub_self]

/-- **The Miura families of the two kinds are unique.** For the generators of `W_{1+∞}` with matrix coefficients the
coefficients of the Miura operator of the kind `k` are the only Miura family with the matrices and the mass of this
kind, for all exponents. -/
theorem isMatrixMiura_kindData_iff {lam : R} {t : ℕ → I → I → MatW1Inf I R ε₁ (ε₃ : R) c} :
    IsMatrixMiura ε₁ (gen ε₁ (ε₃ : R) c 0) (gen ε₁ (ε₃ : R) c 1) (kindData k (kindShift ε₁ ε₃ k))
      (kindMass ε₂ ε₃ k : R) lam t ↔ lam = kindExponent ε₁ ε₂ ε₃ c k ∧ t = miuraField ε₁ ε₂ ε₃ hε c k := by
  constructor
  · intro ht
    let := VertexModule.adjoint R (MatW1Inf I R ε₁ (ε₃ : R) c)
    obtain ⟨A, h0, -, h1, h2⟩ := exists_leading_of_kind ε₁ ε₂ ε₃ hε c k (isInsertion_miuraOp
      (M := MatW1Inf I R ε₁ (ε₃ : R) c) hε ht) fun a b _ i v f g => by
        have h3 : coeffMat (miuraOp (MatW1Inf I R ε₁ (ε₃ : R) c) t) i 0 v = scalarMat (if i = 0 then v else 0) :=
          funext fun f => funext fun g => by
            rw [coeffMat, miuraOp_zero ht, scalarMat]
            split_ifs <;> first | rfl | simp_all
        rw [h3, constMul_scalarMat]
    obtain ⟨f₀⟩ : Nonempty I := inferInstance
    obtain rfl : A = LinearMap.id := by simpa [miuraOp_zero ht] using (h0 f₀ f₀ 0).symm
    have h3 := congrArg (vacExp I ε₁ (ε₃ : R) c) (LinearMap.congr_fun h1 (vac (𝕜 := R)))
    rw [LinearMap.smul_apply, LinearMap.id_apply, map_smul, vacExp_vac, smul_eq_mul, mul_one, LinearMap.zero_apply,
      map_zero, sub_eq_zero] at h3
    refine ⟨h3, funext fun r => funext fun f => funext fun g => ?_⟩
    have h4 := h2 h3 (Finsupp.single (f, g, 0, r) 1) (vac (𝕜 := R))
    rw [miuraOp_single, miuraOp_single] at h4
    exact (prod_neg_one_vac _).symm.trans (h4.trans (prod_neg_one_vac _))
  · rintro ⟨rfl, rfl⟩
    exact isMatrixMiura_miuraField ε₁ ε₂ ε₃ hε c k

end Kinds

end MatW1Inf

end RectangularW
