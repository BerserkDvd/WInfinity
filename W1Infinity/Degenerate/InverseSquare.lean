module

public import W1Infinity.Degenerate.InsertionProducts

import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The equation for products of lines, in terms of tuples of test functions

This file writes the equations of `IsInsertion.family` out for a tuple `f = (f₀, …, f_{n-1})` of test functions. Let
`G(f)` be the product `O₀ f₀ ∘ ⋯ ∘ O_{n-1} f_{n-1}`, and let `G(f; i ↦ g)` be the same product with `g` in the place
of `fᵢ`.

* `current_chainOp`: `[J_n, G(f)] = -∑ᵢ (G(f; i ↦ leftᵢ n fᵢ) - G(f; i ↦ rightᵢ n fᵢ))`.
* `energy_chainOp`: the commutator with `energyOp`, with the kinetic terms, the potentials of all pairs `i < j`, and
  the modes of the current on the outer sides.
* `correlator_chainOp`: **the equation `H_L G = G H_R`** for the correlator between a vector that is annihilated by
  `energyOp` and by `J_m`, `m ≥ 0`, and a functional that vanishes on the images of `energyOp` and of `J₋ₘ₋₂`,
  `m ≥ 0`.

**The potential.** The two left actions of a pair enter through the series `∑ₘ (m+1) xᵢ^{-m-2} xⱼ^m`. This is the
expansion of `(xᵢ-xⱼ)⁻²` for `|xᵢ| > |xⱼ|`: the partial sum up to `m < k` times `(x-y)²` is
`1 - (k+1) x^{-k}y^k + k x^{-k-1}y^{k+1}` (`sq_mul_sum_inverse_square`), and on a given vector the last two terms
vanish for large `k`. With the charges `1/εᵢ`, the coefficient of the potential `(xᵢ-xⱼ)⁻²` in `H_L` is `-2σ₃/(εᵢεⱼ)`
for each pair `i < j`, as in `miuraHamiltonian`.

**Sources.** For two types of degenerate fields in `W_N` an equation of this form, with one Calogero–Sutherland operator
for each type, is (45) of Estienne, Bernevig and Santachiara, arXiv:1005.3475, and (6.2) of Estienne, Pasquier,
Santachiara and Serban, arXiv:1110.1101. Gaiotto and Zeng, arXiv:2603.08783, §3.3, use it for the four-point function of
fields of one kind. -/

@[expose] public section

noncomputable section

namespace W1Infinity.Degenerate

open W1Infinity.VOA W1Inf Filter
open Finset (range)

universe u v

/-- **The expansion of `(x-y)⁻²`.** The partial sums of `∑ₘ (m+1) x^{-m-2}y^m`, multiplied by `(x-y)²`, are equal to
one up to two terms with the powers `y^k` and `y^{k+1}`. -/
theorem sq_mul_sum_inverse_square {A : Type*} [CommRing A] (x : Aˣ) (y : A) (k : ℕ) :
    ((x : A) - y) ^ 2 * ∑ m ∈ range k, ((m : A) + 1) * (((x ^ (-(m : ℤ) - 2) : Aˣ) : A) * y ^ m) =
      1 - ((k : A) + 1) * (((x ^ (-(k : ℤ)) : Aˣ) : A) * y ^ k) +
        (k : A) * (((x ^ (-(k : ℤ) - 1) : Aˣ) : A) * y ^ (k + 1)) := by
  have e : ∀ n : ℤ, ((x ^ (n + 1) : Aˣ) : A) = ((x ^ n : Aˣ) : A) * x := fun n => by rw [zpow_add_one, Units.val_mul]
  induction k with
  | zero => simp
  | succ k ih =>
    have e1 := e (-(k : ℤ) - 2)
    have e2 := e (-(k : ℤ) - 1)
    rw [show -(k : ℤ) - 2 + 1 = -k - 1 by ring] at e1
    rw [show -(k : ℤ) - 1 + 1 = -k by ring] at e2
    rw [Finset.sum_range_succ, mul_add, ih, show (-((k + 1 : ℕ) : ℤ)) = -(k : ℤ) - 1 by push_cast; ring,
      show -(k : ℤ) - 1 - 1 = -k - 2 by ring, e2, e1]
    push_cast
    ring

variable {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₂ ψ : R} {n : ℕ} {P : Fin n → Type v} [∀ i, AddCommGroup (P i)]
  [∀ i, Module R (P i)] {M : Fin (n + 1) → Type u} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
  [∀ i, VertexModule R (W1Inf R ε₁ ε₂ ψ) (M i)] {d : ∀ i, LineData R (P i)}
  {O : ∀ i : Fin n, P i →ₗ[R] M i.succ →ₗ[R] M i.castSucc} (h : ∀ i, IsInsertion ε₁ ε₂ ψ (d i) (O i))

omit [Algebra ℚ R] in
/-- A product of operators is zero if one of the test functions is zero. -/
theorem chainOp_eq_zero : {n : ℕ} → {P : Fin n → Type v} → [∀ i, AddCommGroup (P i)] → [∀ i, Module R (P i)] →
    {M : Fin (n + 1) → Type u} → [∀ i, AddCommGroup (M i)] → [∀ i, Module R (M i)] →
    (O : ∀ i : Fin n, P i →ₗ[R] M i.succ →ₗ[R] M i.castSucc) → (f : ∀ i, P i) → (i : Fin n) → f i = 0 →
    chainOp n O f = 0
  | 0, _, _, _, _, _, _, _, _, i, _ => i.elim0
  | n + 1, _, _, _, M, _, _, O, f, i, hi => by
    rw [chainOp]
    refine Fin.cases (fun hi => ?_) (fun i hi => ?_) i hi
    · rw [hi, map_zero, LinearMap.zero_comp]
      rfl
    · rw [chainOp_eq_zero (M := fun i => M i.succ) (fun i => O i.succ) (fun i => f i.succ) i hi, LinearMap.comp_zero]
      rfl

omit [Algebra ℚ R] [∀ i, VertexModule R (W1Inf R ε₁ ε₂ ψ) (M i)] in
/-- The value of the linear extension on a tuple. -/
theorem onTuples_tuple (f : ∀ i, P i) (v : M (Fin.last n)) : onTuples (R := R) (chainOp n O) (tuple f) v =
    chainOp n O f v := by
  rw [Finsupp.linearCombination_single, one_smul]

omit [Algebra ℚ R] [∀ i, VertexModule R (W1Inf R ε₁ ε₂ ψ) (M i)] in
/-- The product of the operators after an action on one test function. -/
theorem onTuples_onePoint (A : ∀ i, Module.End R (P i)) (f : ∀ i, P i) (v : M (Fin.last n)) :
    onTuples (R := R) (chainOp n O) (onePoint A (tuple f)) v = ∑ i,
        chainOp n O (Function.update f i (A i (f i))) v := by
  rw [onePoint_tuple, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => onTuples_tuple _ v

omit [Algebra ℚ R] [∀ i, VertexModule R (W1Inf R ε₁ ε₂ ψ) (M i)] in
/-- The product of the operators after an action on two test functions. -/
theorem onTuples_twoPoint (A B : ∀ i, Module.End R (P i)) (f : ∀ i, P i) (v : M (Fin.last n)) :
    onTuples (R := R) (chainOp n O) (twoPoint A B (tuple f)) v = ∑ i, ∑ j, if i < j then
      chainOp n O (Function.update (Function.update f i (A i (f i))) j (B j (f j))) v else 0 := by
  simp only [twoPoint_tuple, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · exact onTuples_tuple _ v
  · rw [map_zero, LinearMap.zero_apply]

include h

/-- The commutators of a product of lines with the modes of the current. -/
theorem current_chainOp (m : ℤ) (f : ∀ i, P i) (v : M (Fin.last n)) : modeJ ε₁ ε₂ ψ (M 0) m (chainOp n O f v) =
    chainOp n O f (modeJ ε₁ ε₂ ψ (M (Fin.last n)) m v) - (∑ i,
        chainOp n O (Function.update f i ((d i).left m (f i))) v -
      ∑ i, chainOp n O (Function.update f i ((d i).right m (f i))) v) := by
  have h1 := (IsInsertion.family h).current m (tuple f) v
  simp only [LineData.family, onTuples_onePoint] at h1
  rwa [onTuples_tuple, onTuples_tuple] at h1

/-- **The commutator of a product of lines with `energyOp`**, for lines of any kinds that cross the surface or end on
it from either side. -/
theorem energy_chainOp (f : ∀ i, P i) (v : M (Fin.last n)) : ∀ᶠ k : ℕ in atTop,
    energyOp ε₁ ε₂ ψ (M 0) (chainOp n O f v) = chainOp n O f (energyOp ε₁ ε₂ ψ (M (Fin.last n)) v) +
      ∑ i, chainOp n O (Function.update f i ((d i).kinetic (f i))) v + ∑ m ∈ range k, ((m : R) + 1) •
        (∑ i, chainOp n O (Function.update f i ((d i).potential m (f i))) v - (2 * sigma₃ ε₁ ε₂) •
          (∑ i, ∑ j, (if i < j then chainOp n O (Function.update (Function.update f i ((d i).left (-(m : ℤ) - 2) (f
              i))) j
              ((d j).left m (f j))) v else 0) -
            ∑ i, ∑ j, if i < j then chainOp n O (Function.update (Function.update f i ((d i).right (-(m : ℤ) - 2)
                (f i))) j
              ((d j).right m (f j))) v else 0) -
          (2 * sigma₃ ε₁ ε₂) •
            (modeJ ε₁ ε₂ ψ (M 0) (-(m : ℤ) - 2) (∑ i, chainOp n O (Function.update f i ((d i).left m (f i))) v) -
              ∑ i, chainOp n O (Function.update f i ((d i).right (-(m : ℤ) - 2) (f i)))
                (modeJ ε₁ ε₂ ψ (M (Fin.last n)) m v))) := by
  filter_upwards [(IsInsertion.family h).energy (tuple f) v] with k h1
  simp only [LineData.family, LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul, onTuples_onePoint,
    onTuples_twoPoint] at h1
  rw [onTuples_tuple, onTuples_tuple] at h1
  simpa only [map_sub] using h1

/-- **The equation `H_L G = G H_R` for the correlators** of lines of any kinds that cross the surface or end on it
from either side. The first sum is the kinetic term. The second one is the potential: a sum over the pairs of points
with a left action, and with the opposite sign over the pairs of points with a right action. There is no potential
between a left and a right action. -/
theorem correlator_chainOp (hd : ∀ i, (d i).potential = 0) {v : M (Fin.last n)} {w : M 0 →ₗ[R] R}
    (hv : energyOp ε₁ ε₂ ψ (M (Fin.last n)) v = 0) (hJ : ∀ m : ℕ, modeJ ε₁ ε₂ ψ (M (Fin.last n)) m v = 0)
    (hw : ∀ u, w (energyOp ε₁ ε₂ ψ (M 0) u) = 0) (hwJ : ∀ (m : ℕ) u, w (modeJ ε₁ ε₂ ψ (M 0) (-(m : ℤ) - 2) u) = 0)
    (f : ∀ i, P i) : ∀ᶠ k : ℕ in atTop,
      ∑ i, w (chainOp n O (Function.update f i ((d i).kinetic (f i))) v) = (2 * sigma₃ ε₁ ε₂) * ∑ m ∈ range k,
          ((m : R) + 1) *
        (∑ i, ∑ j, (if i < j then w (chainOp n O (Function.update (Function.update f i ((d i).left (-(m : ℤ) - 2)
            (f i))) j
            ((d j).left m (f j))) v) else 0) -
          ∑ i, ∑ j, if i < j then w (chainOp n O (Function.update (Function.update f i
            ((d i).right (-(m : ℤ) - 2) (f i))) j ((d j).right m (f j))) v) else 0) := by
  filter_upwards [energy_chainOp h f v] with k h1
  have h2 := congrArg w h1
  have z : ∀ (m : ℕ) i, chainOp n O (Function.update f i ((d i).potential m (f i))) v = 0 := fun m i => by
    rw [chainOp_eq_zero O _ i (by rw [Function.update_self, hd, Pi.zero_apply, LinearMap.zero_apply]),
        LinearMap.zero_apply]
  simp only [z, hw, hv, hJ, map_add, map_sub, map_smul, map_sum, map_zero, hwJ, Finset.sum_const_zero, sub_zero,
      zero_sub, map_neg, mul_zero,
    zero_add, smul_eq_mul, apply_ite w] at h2
  have e : ∀ X : ℕ → R, ∑ m ∈ range k, ((m : R) + 1) * -(2 * sigma₃ ε₁ ε₂ * X m) =
      -(2 * sigma₃ ε₁ ε₂ * ∑ m ∈ range k, ((m : R) + 1) * X m) := fun X => by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [e] at h2
  linear_combination -h2

end W1Infinity.Degenerate
