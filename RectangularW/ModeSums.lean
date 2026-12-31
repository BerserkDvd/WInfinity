module

public import RectangularW.WordSpans
public import VertexAlgebraTools.Algebra.ConstantMatrices

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The sums of normally ordered products in the operator products of matrices of fields

The products of the coefficients `U₁` and `U₂` of a matrix Miura operator with all its coefficients contain sums

`∑_{k+r=s} fₖ [x - r]ₖ X₍₋₁₋ₖ₎y_r`,   `[x]ₖ = x(x-1)⋯(x-k+1)`,

where `X` is a field of weight one and `y₀, y₁, y₂, …` is a sequence of fields. This file has these sums in the
different normalizations that occur, and the relations between them. No signs are needed for odd vectors, so the
statements are for vertex superalgebras. They are used for matrices without odd indices and in `RectangularW.Super`.

* `modeSum f L m X y s`: the sum for any field `X` and any sequence `y`, with `X₍ₘ₋ₖ₎` in the place of `X₍₋₁₋ₖ₎`. The
  recursion for one more factor of the Miura operator is `modeSum_add_one`. For `m = -1` and coefficients with
  `fₖ₊₁ = -α fₖ`, `k ≥ 1`, it has only one additional term (`modeSum_succ`), for example for `fₖ = (-α)ᵏ` (`powCoeff`)
  and for `f₀ = 0`, `fₖ = (-α)ᵏ⁻¹` (`predCoeff`).
* `rowSum`: the sums for the coefficients `Uₛ` of a Miura operator of any order.
* `tail`: the sums for the normalized fields `uₛ = ε₁ˢ Uₛ₊₁`, where `X` is an entry of `u₀`. Without the term for
  `k = 0` they are words with a derivative of `u₀` (`tail_sub_mem`). A sum `rowSum`, multiplied by a power of `ε₁`, is a
  sum `tail` and one more term, which contains the vacuum in the place of `u_r` (`MiuraRows.smul_rowSum`).
* `miuraSeq`: the coefficients `t₀ = 1`, `tₛ₊₁ = ε₁uₛ` of the matrix of operators `∑ₛ tₛ(z) (-ε₃∂)^{λ-s}`, `λ = ε₁c`.
  They are compatible with homomorphisms (`map_miuraSeq`). In this normalization the numbers in the sums are
  `cₖ(s) = (-ε₃)ᵏ [λ-s+k]ₖ` (`poleNum`) and `ε₁(-ε₃)ᵏ⁻¹[λ-s+k]ₖ` (`traceNum`), and there is no term with the vacuum
  (`sum_poleNum_miuraSeq`, `sum_traceNum_miuraSeq`).
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra
open Finset (range)

export VertexAlgebraTools (descPoch_add_one_succ)

/-! ### Sums over the modes of a field -/

section ModeSum

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V]

/-- The sum `∑_{k+r=s} fₖ [L - r]ₖ X₍ₘ₋ₖ₎y_r` for a field `X` and a sequence of fields `y`. -/
def modeSum (f : ℕ → R) (L : ℕ) (m : ℤ) (X : V) (y : ℕ → V) (s : ℕ) : V :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal s, (f p.1 * descPoch ((L : R) - p.2) p.1) •
    prod (𝕜 := R) (m - (p.1 : ℤ)) X (y p.2)

/-- The sums `modeSum` are additive in the field `X`. -/
theorem modeSum_add_left (f : ℕ → R) (L : ℕ) (m : ℤ) (X X' : V) (y : ℕ → V) (s : ℕ) :
    modeSum f L m (X + X') y s = modeSum f L m X y s + modeSum f L m X' y s := by
  simp only [modeSum, map_add, LinearMap.add_apply, smul_add, Finset.sum_add_distrib]

/-- The sums `modeSum` for `X = 0` vanish. -/
theorem modeSum_zero_left (f : ℕ → R) (L : ℕ) (m : ℤ) (y : ℕ → V) (s : ℕ) : modeSum f L m 0 y s = 0 := by
  simp only [modeSum, map_zero, LinearMap.zero_apply, smul_zero, Finset.sum_const_zero]

/-- The sums `modeSum` are additive in the sequence `y`. -/
theorem modeSum_sum_right {ι : Type*} (t : Finset ι) (f : ℕ → R) (L : ℕ) (m : ℤ) (X : V) (y : ι → ℕ → V) (s : ℕ) :
    modeSum f L m X (fun r => ∑ i ∈ t, y i r) s = ∑ i ∈ t, modeSum f L m X (y i) s := by
  simp only [modeSum, map_sum, Finset.smul_sum]
  exact Finset.sum_comm

/-- The sum `modeSum` for `s = 0` has one term. -/
theorem modeSum_zero (f : ℕ → R) (L : ℕ) (m : ℤ) (X : V) (y : ℕ → V) :
    modeSum f L m X y 0 = f 0 • prod (𝕜 := R) m X (y 0) := by
  rw [modeSum, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, descPoch_zero, mul_one, Nat.cast_zero, sub_zero]

/-- **The recursion of the Miura fields in the sums `modeSum`**, for all coefficients `fₖ` and all numbers `m`. The last
sum has the coefficients `(k + 1) fₖ₊₁ + α (k - m) fₖ`. -/
theorem modeSum_add_one (f : ℕ → R) (α : R) (L : ℕ) (m : ℤ) (X : V) {y y' z : ℕ → V} (h0 : y' 0 = y 0)
    (h1 : ∀ r, y' (r + 1) = y (r + 1) + z r - α • T (𝕜 := R) (y r)) (s : ℕ) :
    modeSum f (L + 1) m X y' (s + 1) = modeSum f L m X y (s + 1) + modeSum f L m X z s -
      α • T (𝕜 := R) (modeSum f L m X y s) +
        modeSum (fun k => (k + 1) * f (k + 1) + α * (k - m) * f k) L (m - 1) X y s := by
  -- the coefficients for `L + 1` factors on the sequence `y`
  have hy : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (s + 1), (f p.1 * descPoch (((L + 1 : ℕ) : R) - p.2) p.1) •
        prod (𝕜 := R) (m - (p.1 : ℤ)) X (y p.2) =
      modeSum f L m X y (s + 1) + ∑ p ∈ Finset.HasAntidiagonal.antidiagonal s,
        (f (p.1 + 1) * ((p.1 + 1) * descPoch ((L : R) - p.2) p.1)) • prod (𝕜 := R) (m - 1 - (p.1 : ℤ)) X (y p.2) := by
    rw [modeSum, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ, add_assoc,
      ← Finset.sum_add_distrib]
    simp only [descPoch_zero]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [show ((L + 1 : ℕ) : R) - p.2 = (L : R) - p.2 + 1 by push_cast; ring, descPoch_add_one_succ,
      show m - ((p.1 + 1 : ℕ) : ℤ) = m - 1 - (p.1 : ℤ) by push_cast; ring]
    module
  -- the terms with `y'ᵣ₊₁ - yᵣ₊₁`
  have hz : modeSum f (L + 1) m X y' (s + 1) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (s + 1), (f p.1 * descPoch (((L + 1 : ℕ) : R) - p.2) p.1) •
        prod (𝕜 := R) (m - (p.1 : ℤ)) X (y p.2) +
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal s, (f p.1 * descPoch ((L : R) - p.2) p.1) •
        prod (𝕜 := R) (m - (p.1 : ℤ)) X (z p.2 - α • T (𝕜 := R) (y p.2)) := by
    rw [modeSum, Finset.Nat.sum_antidiagonal_succ', Finset.Nat.sum_antidiagonal_succ', add_assoc,
      ← Finset.sum_add_distrib]
    simp only [h0]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [h1, show ((L + 1 : ℕ) : R) - ((p.2 + 1 : ℕ) : R) = (L : R) - p.2 by push_cast; ring, add_sub_assoc, map_add,
      smul_add]
  rw [hz, hy, modeSum, modeSum, modeSum, modeSum, map_sum, Finset.smul_sum, add_assoc, add_sub_assoc, add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_sub, map_smul, map_smul, prod_T_right, show m - (p.1 : ℤ) - 1 = m - 1 - (p.1 : ℤ) by ring]
  push_cast
  module

/-- The recursion for `m = -1` and coefficients with `fₖ₊₁ = -α fₖ` for `k ≥ 1` and `f₁ = -α f₀ + ε`. -/
theorem modeSum_succ {α ε : R} {f : ℕ → R} (hf : ∀ k, f (k + 1) = -α * f k + if k = 0 then ε else 0) (L : ℕ)
    (X : V) {y y' z : ℕ → V} (h0 : y' 0 = y 0) (h1 : ∀ r, y' (r + 1) = y (r + 1) + z r - α • T (𝕜 := R) (y r))
    (s : ℕ) :
    modeSum f (L + 1) (-1) X y' (s + 1) = modeSum f L (-1) X y (s + 1) + modeSum f L (-1) X z s -
      α • T (𝕜 := R) (modeSum f L (-1) X y s) + ε • prod (𝕜 := R) (-2) X (y s) := by
  rw [modeSum_add_one f α L (-1) X h0 h1]
  -- only the term with `k = 0` of the last sum does not vanish
  refine congrArg _ ((Finset.sum_congr rfl fun p _ => ?_).trans
    (sum_antidiagonal_first_zero s fun p => ε • prod (𝕜 := R) (-2) X (y p.2)))
  rcases p with ⟨_ | k, r⟩
  · simp [hf]
  · rw [ite_eq_right (Nat.succ_ne_zero k)]
    refine (congrArg (· • _) ?_).trans (zero_smul R _)
    simp only [hf (k + 1), ite_eq_right (Nat.succ_ne_zero k)]
    push_cast; ring

end ModeSum

/-! ### Two sequences of coefficients -/

section Coefficients

variable {R : Type*} [CommRing R] (α : R)

/-- The coefficients `(-α)ᵏ`. -/
abbrev powCoeff (k : ℕ) : R := (-α) ^ k

/-- The coefficients `(-α)ᵏ⁻¹` for `k ≥ 1`, and zero for `k = 0`. -/
abbrev predCoeff (k : ℕ) : R := if k = 0 then 0 else (-α) ^ (k - 1)

/-- The recursion of the coefficients `(-α)ᵏ` that `modeSum_succ` needs, with `ε = 0`. -/
theorem powCoeff_succ (k : ℕ) : powCoeff α (k + 1) = -α * powCoeff α k + if k = 0 then 0 else 0 := by
  rw [powCoeff, powCoeff, pow_succ, ite_self, add_zero, mul_comm]

/-- The recursion of the coefficients `(-α)ᵏ⁻¹` that `modeSum_succ` needs, with `ε = 1`. -/
theorem predCoeff_succ (k : ℕ) : predCoeff α (k + 1) = -α * predCoeff α k + if k = 0 then 1 else 0 := by
  rcases k with _ | k
  · simp [predCoeff]
  · rw [predCoeff, predCoeff, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), add_zero,
      Nat.add_sub_cancel, Nat.add_sub_cancel, pow_succ, mul_comm]

end Coefficients

/-! ### The coefficients of a Miura operator and the normalized fields -/

section Tail

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V] {I : Type*}

/-- The sum `∑_{k+r=s} fₖ [l - r]ₖ X₍₋₁₋ₖ₎U_r^{cd}`. -/
def rowSum (f : ℕ → R) (l : R) (X : V)
    (U : ℕ → I → I → V) (s : ℕ) (c d : I) : V :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal s, (f p.1 * descPoch (l - (p.2 : R)) p.1) •
    prod (𝕜 := R) (-1 - (p.1 : ℤ)) X (U p.2 c d)

/-- The sums `rowSum` are linear in the field `X`. -/
theorem rowSum_add_smul (f : ℕ → R) (l : R) (X X' : V) (κ : R) (U : ℕ → I → I → V) (s : ℕ) (c d : I) :
    rowSum f l (X + κ • X') U s c d = rowSum f l X U s c d + κ • rowSum f l X' U s c d := by
  simp only [rowSum, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_add, Finset.sum_add_distrib,
    Finset.smul_sum]
  simp only [smul_comm κ]

/-- The sums `rowSum` as sums over `k = 0, …, s`. -/
theorem rowSum_eq_sum_range (f : ℕ → R) (l : R) (X : V) (U : ℕ → I → I → V) (s : ℕ) (c d : I) :
    rowSum f l X U s c d = ∑ k ∈ range (s + 1), (f k * descPoch (l - ((s - k : ℕ) : R)) k) •
      prod (𝕜 := R) (-1 - (k : ℤ)) X (U (s - k) c d) :=
  Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk _ s

/-- The sum `∑_{k+r=s} fₖ [x - r - 1]ₖ u₀^{ab}₍₋₁₋ₖ₎u_r^{a'b'}`. -/
def tail (f : ℕ → R) (x : R) (u : ℕ → I → I → V) (s : ℕ) (a b a' b' : I) : V :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal s, (f p.1 * descPoch (x - ((p.2 + 1 : ℕ) : R)) p.1) •
    prod (𝕜 := R) (-1 - (p.1 : ℤ)) (u 0 a b) (u p.2 a' b')

/-- The terms of `tail` with derivatives of `u₀`. -/
theorem tail_sub_mem (f : ℕ → R) (x : R) (u : ℕ → I → I → V) (s : ℕ) (a b a' b' : I) :
    tail f x u s a b a' b' - f 0 • prod (𝕜 := R) (-1) (u 0 a b) (u s a' b') ∈ lowSpan R u s := by
  rcases s with _ | s
  · rw [tail, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    simp
  · rw [tail, Finset.Nat.antidiagonal_succ, Finset.sum_cons, descPoch_zero, mul_one, Nat.cast_zero, sub_zero,
      add_sub_cancel_left, Finset.sum_map]
    refine sum_mem fun p hp => Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨p.1, p.2, a, b, a', b', ?_, rfl⟩))
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    omega

end Tail

/-- A homomorphism maps the sums `tail` for a family to the sums for its image. -/
theorem map_tail {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] {σ : R →+* S} {V W I : Type*}
    [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V] [AddCommGroup W] [Module S W] [VertexSuperAlgebra S W]
    {φ : V →ₛₗ[σ] W} (h : IsVertexHom φ) (f : ℕ → R) (x : R) (u : ℕ → I → I → V) (s : ℕ) (a b a' b' : I) :
    φ (tail f x u s a b a' b') = tail (fun k => σ (f k)) (σ x) (fun s a b => φ (u s a b)) s a b a' b' := by
  simp only [tail, map_sum, map_smulₛₗ, h.map_prod, map_mul, map_descPoch, map_sub, map_natCast]

/-- The normalization of the coefficients: `ε₁ᵏ (-α)ᵏ = (-ε₃)ᵏ`, if `ε₁α = ε₃`. -/
theorem pow_mul_neg_pow {R : Type*} [CommRing R] {ε₁ ε₃ α : R} (hα : ε₁ * α = ε₃) (k : ℕ) :
    ε₁ ^ k * (-α) ^ k = (-ε₃) ^ k := by
  rw [← mul_pow, mul_neg, hα]

/-- `ε₁ˢ⁺¹(-α)ᵏ = ε₁(-ε₃)ᵏε₁ʳ` for `k + r = s`, if `ε₁α = ε₃`. -/
theorem pow_succ_mul_neg_pow {R : Type*} [CommRing R] {ε₁ ε₃ α : R} (hα : ε₁ * α = ε₃) {s k r : ℕ} (h : k + r = s) :
    ε₁ ^ (s + 1) * (-α) ^ k = ε₁ * (-ε₃) ^ k * ε₁ ^ r := by
  rw [← pow_mul_neg_pow hα k, ← h]; ring

/-- `ε₁ˢ⁺¹(-α)ᵏ⁻¹ = ε₁²(-ε₃)ᵏ⁻¹ε₁ʳ` for `k + r = s` and `k ≥ 1`, if `ε₁α = ε₃`. -/
theorem pow_succ_mul_neg_pow_pred {R : Type*} [CommRing R] {ε₁ ε₃ α : R} (hα : ε₁ * α = ε₃) {s k r : ℕ}
    (h : k + r = s) : ε₁ ^ (s + 1) * (if k = 0 then 0 else (-α) ^ (k - 1)) =
      ε₁ ^ 2 * (if k = 0 then 0 else (-ε₃) ^ (k - 1)) * ε₁ ^ r := by
  rcases k with _ | k
  · simp
  · rw [ite_eq_right (Nat.succ_ne_zero k), ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel,
      ← pow_mul_neg_pow hα k, ← h]
    ring

/-- The normalization of the sums over `k + r = s + 1`. The term with `r = 0` is separate. -/
theorem smul_sum_antidiagonal {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {ε₁ : R} (l : R) (s : ℕ)
    (f g : ℕ → R) (x : R) (hfg : ∀ k r, k + r = s → ε₁ ^ (s + 1) * f k = x * g k * ε₁ ^ r) (G : ℕ × ℕ → V) :
    ε₁ ^ (s + 1) • ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (s + 1), (f p.1 * descPoch (l - p.2) p.1) • G p =
      (ε₁ ^ (s + 1) * f (s + 1) * descPoch l (s + 1)) • G (s + 1, 0) +
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal s,
          (g p.1 * descPoch (l - ((p.2 + 1 : ℕ) : R)) p.1) • (x * ε₁ ^ p.2) • G (p.1, p.2 + 1) := by
  rw [Finset.Nat.sum_antidiagonal_succ', smul_add, Finset.smul_sum, Nat.cast_zero, sub_zero, smul_smul, ← mul_assoc]
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [smul_smul, smul_smul]
  congr 1
  linear_combination (descPoch (l - ((p.2 + 1 : ℕ) : R)) p.1) *
    hfg p.1 p.2 (Finset.HasAntidiagonal.mem_antidiagonal.mp hp)

/-- The sums of the terms with derivatives of `U₁`, after normalization. -/
theorem MiuraRows.smul_rowSum {R V I : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V]
    [VertexSuperAlgebra R V] [DecidableEq I] {ε₁ l : R} {U : ℕ → I → I → V}
    (h0 : ∀ a b : I, U 0 a b = dl R a b • vac (𝕜 := R)) (s : ℕ) (a b a' b' : I) (f g : ℕ → R)
    (x : R) (hfg : ∀ k r, k + r = s → ε₁ ^ (s + 1) * f k = x * g k * ε₁ ^ r) :
    ε₁ ^ (s + 1) • rowSum f l (U 1 a b) U (s + 1) a' b' =
      x • tail g l (fun s a b => ε₁ ^ s • U (s + 1) a b) s a b a' b' +
        (ε₁ ^ (s + 1) * f (s + 1) * descPoch l (s + 1) * dl R a' b') •
          prod (𝕜 := R) (-1 - ((s + 1 : ℕ) : ℤ)) (U 1 a b) (vac (𝕜 := R)) := by
  rw [rowSum, smul_sum_antidiagonal l s f g x hfg fun p => prod (𝕜 := R) (-1 - (p.1 : ℤ)) (U 1 a b) (U p.2 a' b'),
    add_comm, tail, Finset.smul_sum, h0, map_smul, smul_smul]
  refine congrArg (· + _) (Finset.sum_congr rfl fun p _ => ?_)
  simp only [map_smul, zero_add, pow_zero, one_smul]
  module

/-! ### The numbers `cₖ(s)`

The numbers `cₖ(s) = (-ε₃)ᵏ [λ-s+k]ₖ` are `poleNum` in `VertexAlgebraTools.Algebra.SumsAndBinomials`. -/

export VertexAlgebraTools (poleNum poleNum_zero poleNum_eq)

section Numbers

variable {R : Type*} [CommRing R]

/-- The number `ε₁ (-ε₃)ᵏ⁻¹ [λ-s+k]ₖ` for `1 ≤ k ≤ s`, and zero for `k = 0`, in the terms with `δ_{ab}` in the operator
products of the currents `u₀^{ab}` with `tₛ`. -/
def traceNum (ε₁ ε₃ lam : R) (s k : ℕ) : R :=
  if k = 0 then 0 else ε₁ * (-ε₃) ^ (k - 1) * descPoch (lam - ((s - k : ℕ) : R)) k

/-- The number for `k = 0` is zero. -/
theorem traceNum_zero (ε₁ ε₃ lam : R) (s : ℕ) : traceNum ε₁ ε₃ lam s 0 = 0 := ite_eq_left rfl

/-- For `κε₃ = ε₁` the numbers `traceNum` are determined by the numbers `poleNum`. -/
theorem traceNum_eq {ε₁ ε₃ κ : R} (hκ : κ * ε₃ = ε₁) (lam : R) (s k : ℕ) :
    traceNum ε₁ ε₃ lam s k = (if k = 0 then κ else 0) - κ * poleNum ε₃ lam s k := by
  rw [traceNum, poleNum]
  split_ifs with h0
  · subst h0; rw [pow_zero, descPoch_zero]; ring
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
    rw [Nat.succ_eq_add_one, Nat.add_sub_cancel, pow_succ, ← hκ]; ring

end Numbers

/-! ### The coefficients `tₛ` -/

section Coefficients

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V] {I : Type*}

/-- `P m a b` is the product `a₍ₘ₎b`. -/
local notation "P" => prod (𝕜 := R) (V := V)

private theorem tail_eq_sum_range (f : ℕ → R) (x : R) (u : ℕ → I → I → V) (s : ℕ) (a b a' b' : I) :
    tail f x u s a b a' b' = ∑ k ∈ range (s + 1),
      (f k * descPoch (x - ((s - k + 1 : ℕ) : R)) k) • P (-1 - (k : ℤ)) (u 0 a b) (u (s - k) a' b') :=
  Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k r => (f k * descPoch (x - ((r + 1 : ℕ) : R)) k) •
    P (-1 - (k : ℤ)) (u 0 a b) (u r a' b')) s

variable [DecidableEq I]

/-- **The coefficients of the Miura operator** `M(z) = ∑ₛ tₛ(z) (-ε₃∂)^{λ-s}`: `t₀^{ab} = δ_{ab}|0⟩` and
`tₛ₊₁^{ab} = ε₁uₛ^{ab}`. -/
def miuraSeq (ε₁ : R) (u : ℕ → I → I → V) : ℕ → I → I → V
  | 0, a, b => dl R a b • vac (𝕜 := R)
  | s + 1, a, b => ε₁ • u s a b

/-- A homomorphism, which may be semilinear over a homomorphism of the base rings, maps the coefficients `tₛ` for a
family to those for its image. -/
theorem map_miuraSeq {S W : Type*} [CommRing S] [Algebra ℚ S] {σ : R →+* S} [AddCommGroup W] [Module S W]
    [VertexSuperAlgebra S W] {φ : V →ₛₗ[σ] W} (h : IsVertexHom φ) (ε₁ : R) (u : ℕ → I → I → V) (s : ℕ) (a b : I) :
    φ (miuraSeq ε₁ u s a b) = miuraSeq (σ ε₁) (fun s a b => φ (u s a b)) s a b := by
  cases s with
  | zero => rw [miuraSeq, miuraSeq, map_smulₛₗ, h.map_vac, map_dl]
  | succ s => exact map_smulₛₗ _ _ _

/-- The sum `∑ₖ cₖ(s+1) u₀^{ab}₍₋₁₋ₖ₎tₛ₊₁₋ₖ^{a'b'}` is equal to
`ε₁ ∑_{k+r=s} (-ε₃)ᵏ [λ-r-1]ₖ u₀^{ab}₍₋₁₋ₖ₎uᵣ^{a'b'} + (-ε₃)ˢ⁺¹ [λ]ₛ₊₁ δ_{a'b'} u₀^{ab}₍₋₂₋ₛ₎|0⟩`. -/
theorem sum_poleNum_miuraSeq (ε₁ ε₃ lam : R) (u : ℕ → I → I → V) (s : ℕ) (a b a' b' : I) :
    ∑ k ∈ range (s + 1 + 1), poleNum ε₃ lam (s + 1) k •
        P (-1 - (k : ℤ)) (u 0 a b) (miuraSeq ε₁ u (s + 1 - k) a' b') =
      ε₁ • tail (fun k => (-ε₃) ^ k) lam u s a b a' b' + ((-ε₃) ^ (s + 1) * descPoch lam (s + 1) * dl R a' b') •
        P (-1 - ((s + 1 : ℕ) : ℤ)) (u 0 a b) (vac (𝕜 := R)) := by
  rw [Finset.sum_range_succ, tail_eq_sum_range, Finset.smul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [poleNum, Nat.sub_add_comm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), miuraSeq, map_smul, smul_comm ε₁]
  · rw [poleNum, Nat.sub_self, Nat.cast_zero, sub_zero, miuraSeq, map_smul, smul_smul]

/-- The sum `ε₁ ∑_{k≥1} (-ε₃)ᵏ⁻¹ [λ-s-1+k]ₖ u₀^{ab}₍₋₁₋ₖ₎tₛ₊₁₋ₖ^{a'b'}` is equal to
`ε₁² ∑_{k+r=s, k≥1} (-ε₃)ᵏ⁻¹ [λ-r-1]ₖ u₀^{ab}₍₋₁₋ₖ₎uᵣ^{a'b'} + ε₁ (-ε₃)ˢ [λ]ₛ₊₁ δ_{a'b'} u₀^{ab}₍₋₂₋ₛ₎|0⟩`. -/
theorem sum_traceNum_miuraSeq (ε₁ ε₃ lam : R) (u : ℕ → I → I → V) (s : ℕ) (a b a' b' : I) :
    ∑ k ∈ range (s + 1 + 1), traceNum ε₁ ε₃ lam (s + 1) k •
        P (-1 - (k : ℤ)) (u 0 a b) (miuraSeq ε₁ u (s + 1 - k) a' b') =
      ε₁ ^ 2 • tail (fun k => if k = 0 then 0 else (-ε₃) ^ (k - 1)) lam u s a b a' b' +
        (ε₁ * (-ε₃) ^ s * descPoch lam (s + 1) * dl R a' b') •
          P (-1 - ((s + 1 : ℕ) : ℤ)) (u 0 a b) (vac (𝕜 := R)) := by
  rw [Finset.sum_range_succ, tail_eq_sum_range, Finset.smul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [traceNum, Nat.sub_add_comm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), miuraSeq, map_smul]
    split_ifs
    · simp
    · module
  · rw [traceNum, ite_eq_right (Nat.succ_ne_zero s), Nat.add_sub_cancel, Nat.sub_self, Nat.cast_zero, sub_zero,
      miuraSeq, map_smul, smul_smul]

end Coefficients

end RectangularW
