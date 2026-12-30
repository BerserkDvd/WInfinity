module

public import VertexAlgebraTools.Constructions.Generators
public import VertexAlgebraTools.Modules.ExponentialFields
public import VertexAlgebraTools.Modules.Submodules

import VertexAlgebraTools.Modules.BorcherdsCriteria
import VertexAlgebraTools.Modules.ModesOfProducts
import VertexAlgebraTools.Modules.ShiftByCurrent
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Fields that create the vectors of a module from the vacuum

Let `V` be an even vertex algebra over a commutative `ℚ`-algebra, let `M` be a module, and let `D` be an operator on `M`
with `[D, a₍ₙ₎] = -n a₍ₙ₋₁₎` for all `a ∈ V`, for example the operator `L₋₁` of a conformal vector
(`act_zero_act_of_translation`). Let `Y(b, x) = ∑ₙ b₍ₙ₎ x^{-n-1}` be the field of `b ∈ V` on `M`. For `w ∈ M` put

`φ_w(x) b = e^{xD} Y(b, -x)w = e^{xD} ∑ₙ (-x)^{-n-1} b₍ₙ₎w`,   `b ∈ V`.

This is a series `∑ᵢ φ_{w,i} xⁱ` whose coefficients are operators `φ_{w,i} : V → M` (`fieldOfVector D i w`). For every
`b` the powers of `x` in `φ_w(x)b` are bounded below (`exists_fieldOfVector_eq_zero`). If `M` is `V` itself and `D` is
the translation operator `T`, then `φ_w(x)` is the field `Y(w, x)`, by skew-symmetry (`fieldOfVector_adjoint`).

**Theorem.** For all `a ∈ V`, `w ∈ M` and all integers `m`, `k`:

* `φ_w(x)|0⟩ = e^{xD}w` (`fieldOfVector_vac`, `fieldOfVector_vac_of_neg`), so `φ_w(0)|0⟩ = w`;
* `φ_{Dw}(x) = ∂φ_w(x)` (`fieldOfVector_translate`), and `D φ_w(x) - φ_w(x) T = ∂φ_w(x)` (`translate_fieldOfVector`);
* `a₍ₘ₎φ_w(x) - φ_w(x)a₍ₘ₎ = ∑_{j ≥ 0} C(m,j) x^{m-j} φ_{a₍ⱼ₎w}(x)` (`act_fieldOfVector`);
* `φ_{a₍ₖ₎w}(x) = ∑_{j ≥ 0} (-1)ʲ C(k,j) (xʲ a₍ₖ₋ⱼ₎φ_w(x) - (-1)ᵏ x^{k-j} φ_w(x)a₍ⱼ₎)` (`fieldOfVector_act`). For
  `k = -1` this is the normally ordered product
  `φ_{a₍₋₁₎w}(x) = ∑_{j ≥ 0} (xʲ a₍₋₁₋ⱼ₎φ_w(x) + x^{-1-j} φ_w(x)a₍ⱼ₎)` (`fieldOfVector_act_neg_one`), and for
  `k = -1 - r` it is the one with the `r`-th derivative of the field of `a` (`fieldOfVector_act_neg_succ`).

The last two formulas are the commutator formula and the iterate formula for the products `w₍ₙ₎b = φ_{w,-1-n}b`. They
imply the full Borcherds identity (`borcherds_fieldOfVector`). So the map `w ↦ φ_w(x)`, which assigns to every vector of
`M` a series of operators from `V` to `M`, is an intertwining operator. The commutators with the modes of vectors that
generate `V` and the values on the vacuum determine the fields `φ_w` (`eq_fieldOfVector`).

*Proof.* The commutator with `D` gives `e^{xD} a₍ₖ₎ = ∑ⱼ (-x)ʲ C(k,j) a₍ₖ₋ⱼ₎ e^{xD}` and
`a₍ₘ₎ e^{xD} = e^{xD} ∑ⱼ xʲ C(m,j) a₍ₘ₋ⱼ₎` (`expSeries_mode`, `mode_expSeries`). By the second formula the statement on
commutators is `e^{xD}`, applied to the iterate formula for `(a₍ₘ₎b)₍ₙ₎w`. By the first formula the statement on
`φ_{a₍ₖ₎w}` is `e^{xD}`, applied to the commutator formula for `b₍ₙ₎a₍ₖ₎w`.

**Exponential fields.** Let `h ∈ V`, and let `h₍₀₎w = qw`, `h₍ₙ₎w = 0` for `n > 0`, and `κDw = q h₍₋₁₎w`. Then
`[h₍ₙ₎, φ_w(x)] = q xⁿ φ_w(x)` and `κ ∂φ_w(x) = q :h(x)φ_w(x):`. So `φ_w` is an exponential field of the charge `q` in
the sense of `VertexAlgebraTools.Modules.ExponentialFields` (`isExponential_fieldOfVector`). The file
`VertexAlgebraTools.Modules.VertexOperators` treats a special case: `h` is a current of level `κ` whose zero mode
vanishes on `V`, and `M` is the space `V` with a shift of this zero mode. There the exponential fields are given by an
explicit formula, with exponentials of the modes of `h`.

**Series on which `D` acts by the derivative.** Let `f(x) = ∑ᵢ fᵢ xⁱ` be a series with coefficients in `M`, in which the
powers of `x` are bounded below, and let `Df(x) = ∂f(x)`. Then `f(x) = e^{xD}f(0)`. So there are no negative powers, and
the vector `f(0)` determines the series (`coeff_eq_zero_of_translation`, `coeff_eq_exp_of_translation`,
`coeff_ext_of_translation`). An example is the series `φ(x)v` for a field `φ` with `[D, φ(x)] = ∂φ(x)` and a vector `v`
with `Dv = 0`. Here `M` can be any module over the base ring.

## Sources

For vertex operator algebras this is the transposed intertwining operator: I. B. Frenkel, Y.-Z. Huang and J. Lepowsky,
*On axiomatic approaches to vertex operator algebras and modules*, Mem. Amer. Math. Soc. 104 (1993), no. 494,
Proposition 5.4.7; C. Dong, H. Li and G. Mason, *Simple currents and extensions of vertex operator algebras*,
arXiv:q-alg/9504008v2, (2.12) and Lemma 2.2; H. Li, arXiv:q-alg/9706012v1, (2.13) and Proposition 2.6. These statements
are for intertwining operators between any three modules. Here the given intertwining operator is the action of `V` on
`M`. For a vertex algebra `V` and a module with an operator `D` the products `w₍ₙ₎b` are a part of the products of the
vertex algebra `V ⊕ M`, see D. Adamović and A. Milas, arXiv:1202.6667v2, Section 3, Lemma 3.1. For vertex superalgebras
over a field this algebra is constructed in `VertexAlgebraTools.Modules.SquareZeroExtension`.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra VertexModule
open Finset (range)
open Finset.HasAntidiagonal (antidiagonal mem_antidiagonal)

/-! ### The exponential of an operator, applied to a series -/

section Exponential

variable {R M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M]

/-- The coefficient of `xⁱ` in `e^{xD} f(x)`, for a series `f(x) = ∑ᵢ fᵢ xⁱ` in which the powers of `x` are bounded
below. It is the finite sum `∑_{k ≥ 0} Dᵏ f_{i-k}/k!`. -/
def expSeries (D : Module.End R M) (f : ℤ → M) (i : ℤ) : M :=
  finiteSum fun k : ℕ => invFact R k • (D ^ k) (f (i - k))

variable {D : Module.End R M} {f g : ℤ → M}

/-- If the powers of `x` in `f(x)` are bounded below, then the sum in the definition of `expSeries` is finite. -/
theorem expSeries_support (D : Module.End R M) (hf : ∃ B : ℤ, ∀ i < B, f i = 0) (i : ℤ) :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → invFact R k • (D ^ k) (f (i - k)) = 0 := by
  obtain ⟨B, hB⟩ := hf
  exact ⟨(i - B).toNat + 1, fun k hk => by rw [hB _ (by omega), map_zero, smul_zero]⟩

/-- A lower bound for the powers of `x` in `f(x)` is one for the powers in `e^{xD} f(x)`. -/
theorem expSeries_eq_zero {B : ℤ} (hf : ∀ i < B, f i = 0) {i : ℤ} (hi : i < B) : expSeries D f i = 0 :=
  finiteSum_eq_zero fun k => by rw [hf _ (by omega), map_zero, smul_zero]

/-- `e^{xD} (f(x) + g(x)) = e^{xD} f(x) + e^{xD} g(x)`. -/
theorem expSeries_add (hf : ∃ B : ℤ, ∀ i < B, f i = 0) (hg : ∃ B : ℤ, ∀ i < B, g i = 0) (i : ℤ) :
    expSeries D (fun i => f i + g i) i = expSeries D f i + expSeries D g i := by
  simp only [expSeries, map_add, smul_add]
  exact finiteSum_add (expSeries_support D hf i) (expSeries_support D hg i)

/-- `e^{xD} (r f(x)) = r e^{xD} f(x)` for numbers `r`. -/
theorem expSeries_smul (r : R) (hf : ∃ B : ℤ, ∀ i < B, f i = 0) (i : ℤ) :
    expSeries D (fun i => r • f i) i = r • expSeries D f i := by
  simp only [expSeries, map_smul, smul_comm _ r]
  exact finiteSum_smul r (expSeries_support D hf i)

/-- `D e^{xD} f(x) = e^{xD} D f(x)`. -/
theorem apply_expSeries (hf : ∃ B : ℤ, ∀ i < B, f i = 0) (i : ℤ) :
    D (expSeries D f i) = expSeries D (fun i => D (f i)) i := by
  rw [expSeries, map_finiteSum D (expSeries_support D hf i)]
  refine finiteSum_congr fun k => ?_
  rw [map_smul, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← pow_succ', pow_succ]

/-- `∂(e^{xD} f(x)) = e^{xD} (D f(x) + ∂f(x))`. -/
theorem succ_smul_expSeries (hf : ∃ B : ℤ, ∀ i < B, f i = 0) (i : ℤ) :
    ((i : R) + 1) • expSeries D f (i + 1) = expSeries D (fun i => D (f i) + ((i : R) + 1) • f (i + 1)) i := by
  obtain ⟨B, hB⟩ := hf
  obtain ⟨N, hN⟩ : ∃ N : ℕ, i + 1 < B + N := ⟨(i + 1 - B).toNat + 1, by omega⟩
  have h0 : ∀ k : ℕ, N ≤ k → f (i + 1 - k) = 0 := fun k hk => hB _ (by omega)
  -- the factor `i + 1` is the sum of `k` and `i + 1 - k`
  have h1 : ((i : R) + 1) • expSeries D f (i + 1) =
      ∑ k ∈ range (N + 1), ((k : R) * invFact R k) • (D ^ k) (f (i + 1 - k)) +
        ∑ k ∈ range N, invFact R k • (D ^ k) ((((i - k : ℤ) : R) + 1) • f (i - k + 1)) := by
    rw [expSeries, finiteSum_eq_sum_range (N := N) fun k hk => by rw [h0 k hk, map_zero, smul_zero],
      Finset.sum_range_succ, h0 N le_rfl, map_zero, smul_zero, add_zero, ← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, show i - k + 1 = i + 1 - (k : ℤ) by ring]
    push_cast
    module
  rw [h1, expSeries, finiteSum_eq_sum_range (N := N) fun k hk => by
    rw [show i - (k : ℤ) + 1 = i + 1 - k by ring, show i - (k : ℤ) = i + 1 - (k + 1 : ℕ) by push_cast; ring,
      h0 _ (by omega), h0 k hk, map_zero, smul_zero, add_zero, map_zero, smul_zero], Finset.sum_range_succ',
    Nat.cast_zero, zero_mul, zero_smul, add_zero, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [invFact_succ_mul, map_add, smul_add, pow_succ, mul_apply_eq_comp,
    show i + 1 - ((k + 1 : ℕ) : ℤ) = i - k by push_cast; ring]

end Exponential

/-! ### Modes and the exponential -/

section Modes

variable {R M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M] {D : Module.End R M}
  {A : ℤ → Module.End R M} (hA : ∀ (n : ℤ) (x : M), D (A n x) = A n (D x) - (n : R) • A (n - 1) x) {f : ℤ → M}

include hA

/-- Divided powers of `D` can be moved to the right of a mode:
`(Dᵏ/k!) Aₘ = ∑_{j+l=k} (-1)ʲ C(m,j) A_{m-j} Dˡ/l!`, if `[D, Aₙ] = -n A_{n-1}`. -/
theorem invFact_smul_pow_mode (k : ℕ) (m : ℤ) (v : M) : invFact R k • (D ^ k) (A m v) = ∑ p ∈ antidiagonal k,
    ((-1 : R) ^ p.1 * genChoose (m : R) p.1) • A (m - p.1) (invFact R p.2 • (D ^ p.2) v) := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine (isUnit_natCast_of_pos (R := R) k.succ_pos).smul_left_cancel.mp ?_
    -- the factor `k + 1` is the sum of `j` and `l`
    have h1 : ∀ p ∈ antidiagonal (k + 1), ((k + 1 : ℕ) : R) • ((-1 : R) ^ p.1 * genChoose (m : R) p.1) •
        A (m - p.1) (invFact R p.2 • (D ^ p.2) v) =
          ((-1 : R) ^ p.1 * ((p.1 : R) * genChoose (m : R) p.1)) • A (m - p.1) (invFact R p.2 • (D ^ p.2) v) +
          ((-1 : R) ^ p.1 * genChoose (m : R) p.1) • A (m - p.1) (((p.2 : R) * invFact R p.2) • (D ^ p.2) v) :=
      fun p hp => by
        rw [← mem_antidiagonal.mp hp, Nat.cast_add, mul_smul (p.2 : R), map_smul _ (p.2 : R)]
        module
    rw [smul_smul, invFact_succ_mul, Finset.smul_sum, Finset.sum_congr rfl h1, Finset.sum_add_distrib,
      Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ', pow_succ', mul_apply_eq_comp, ← map_smul,
      ih, map_sum]
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_smul, map_zero, smul_zero, zero_add]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_smul, hA, genChoose_succ_mul, invFact_succ_mul, map_smul D, pow_succ' D, mul_apply_eq_comp, pow_succ,
      show m - ((p.1 + 1 : ℕ) : ℤ) = m - p.1 - 1 by push_cast; ring, Int.cast_sub, Int.cast_natCast]
    module

/-- Divided powers of `D` can be moved to the left of a mode: `Aₘ Dᵏ/k! = ∑_{l+j=k} (Dˡ/l!) C(m,j) A_{m-j}`, if
`[D, Aₙ] = -n A_{n-1}`. -/
theorem mode_invFact_smul_pow (k : ℕ) (m : ℤ) (v : M) : A m (invFact R k • (D ^ k) v) = ∑ p ∈ antidiagonal k,
    invFact R p.1 • (D ^ p.1) (genChoose (m : R) p.2 • A (m - p.2) v) := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    refine (isUnit_natCast_of_pos (R := R) k.succ_pos).smul_left_cancel.mp ?_
    have h1 : ∀ p ∈ antidiagonal (k + 1), ((k + 1 : ℕ) : R) •
        invFact R p.1 • (D ^ p.1) (genChoose (m : R) p.2 • A (m - p.2) v) =
          ((p.1 : R) * invFact R p.1) • (D ^ p.1) (genChoose (m : R) p.2 • A (m - p.2) v) +
          invFact R p.1 • (D ^ p.1) (((p.2 : R) * genChoose (m : R) p.2) • A (m - p.2) v) := fun p hp => by
      rw [← mem_antidiagonal.mp hp, Nat.cast_add, mul_smul (p.2 : R), map_smul _ (p.2 : R)]
      module
    rw [← map_smul, smul_smul, invFact_succ_mul, Finset.smul_sum, Finset.sum_congr rfl h1, Finset.sum_add_distrib,
      Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ', pow_succ, mul_apply_eq_comp, ih]
    simp only [Nat.cast_zero, zero_mul, zero_smul, map_zero, smul_zero, zero_add]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [genChoose_succ_mul, invFact_succ_mul, pow_succ, mul_apply_eq_comp, map_smul D, hA, ← smul_add, ← map_add,
      show m - ((p.2 + 1 : ℕ) : ℤ) = m - p.2 - 1 by push_cast; ring, Int.cast_sub, Int.cast_natCast]
    congr 2
    module

/-- **The exponential stands to the left of a mode**:
`e^{xD} Aₘ f(x) = ∑_{j ≥ 0} (-x)ʲ C(m,j) A_{m-j} e^{xD} f(x)`, if `[D, Aₙ] = -n A_{n-1}`. For the field
`A(z) = ∑ₙ Aₙ z^{-n-1}` this is the formula `e^{xD} A(z) e^{-xD} = A(z + x)`, expanded in `x`. -/
theorem expSeries_mode (hf : ∃ B : ℤ, ∀ i < B, f i = 0) (m i : ℤ) : expSeries D (fun i => A m (f i)) i =
    finiteSum fun j : ℕ => ((-1 : R) ^ j * genChoose (m : R) j) • A (m - j) (expSeries D f (i - j)) := by
  obtain ⟨B, hB⟩ := id hf
  let g : ℕ → ℕ → M := fun j l => ((-1 : R) ^ j * genChoose (m : R) j) •
    A (m - j) (invFact R l • (D ^ l) (f (i - j - l)))
  have hg : ∃ N, ∀ j l, N ≤ j + l → g j l = 0 := ⟨(i - B).toNat + 1, fun j l h => by
    simp only [g]
    rw [hB _ (by omega), map_zero, smul_zero, map_zero, smul_zero]⟩
  calc expSeries D (fun i => A m (f i)) i = finiteSum fun k => ∑ p ∈ antidiagonal k, g p.1 p.2 := by
        refine finiteSum_congr fun k => (invFact_smul_pow_mode hA k m _).trans (Finset.sum_congr rfl fun p hp => ?_)
        rw [← mem_antidiagonal.mp hp, Nat.cast_add, ← sub_sub]
    _ = finiteSum fun j => finiteSum fun l => g j l := ModuleShift.finiteSum_antidiagonal hg
    _ = _ := finiteSum_congr fun j => by
        obtain ⟨N, hN⟩ := expSeries_support D hf (i - j)
        rw [expSeries, map_finiteSum _ ⟨N, hN⟩, ← finiteSum_smul _ ⟨N, fun l hl => by rw [hN l hl, map_zero]⟩]

/-- **The exponential stands to the right of a mode**:
`Aₘ e^{xD} f(x) = e^{xD} ∑_{j ≥ 0} xʲ C(m,j) A_{m-j} f(x)`, if `[D, Aₙ] = -n A_{n-1}`. -/
theorem mode_expSeries (hf : ∃ B : ℤ, ∀ i < B, f i = 0) (m i : ℤ) : A m (expSeries D f i) =
    expSeries D (fun i => finiteSum fun j : ℕ => genChoose (m : R) j • A (m - j) (f (i - j))) i := by
  obtain ⟨B, hB⟩ := id hf
  let g : ℕ → ℕ → M := fun l j => invFact R l • (D ^ l) (genChoose (m : R) j • A (m - j) (f (i - l - j)))
  have hg : ∃ N, ∀ l j, N ≤ l + j → g l j = 0 := ⟨(i - B).toNat + 1, fun l j h => by
    simp only [g]
    rw [hB _ (by omega), map_zero, smul_zero, map_zero, smul_zero]⟩
  calc A m (expSeries D f i) = finiteSum fun k => ∑ p ∈ antidiagonal k, g p.1 p.2 := by
        rw [expSeries, map_finiteSum _ (expSeries_support D hf i)]
        refine finiteSum_congr fun k => (mode_invFact_smul_pow hA k m _).trans (Finset.sum_congr rfl fun p hp => ?_)
        rw [← mem_antidiagonal.mp hp, Nat.cast_add, ← sub_sub]
    _ = finiteSum fun l => finiteSum fun j => g l j := ModuleShift.finiteSum_antidiagonal hg
    _ = _ := finiteSum_congr fun l => by
        have h : ∀ j : ℕ, (i - B).toNat + 1 ≤ j → genChoose (m : R) j • A (m - j) (f (i - l - j)) = 0 := fun j hj => by
          rw [hB _ (by omega), map_zero, smul_zero]
        rw [map_finiteSum _ ⟨_, h⟩, ← finiteSum_smul _ ⟨_, fun j hj => by rw [h j hj, map_zero]⟩]

end Modes

/-! ### The definition of the field of a vector -/

section Definition

variable {R V M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V]
  [AddCommGroup M] [Module R M] [VertexModule R V M]

/-- The coefficient of `xⁱ` in `Y(b, -x)w = ∑ₙ (-x)^{-n-1} b₍ₙ₎w`. -/
def reflectedField (b : V) (w : M) (i : ℤ) : M := intSign R i • act (R := R) (-1 - i) b w

/-- The powers of `x` in `Y(b, -x)w` are bounded below. -/
theorem reflectedField_support (b : V) (w : M) : ∃ B : ℤ, ∀ i < B, reflectedField (R := R) b w i = 0 := by
  obtain ⟨N, hN⟩ := VertexModule.truncation (R := R) b w
  exact ⟨-N, fun i hi => by rw [reflectedField, hN _ (by omega), smul_zero]⟩

/-- **The field of a vector** `w` of a module: the coefficient `φ_{w,i} : V → M` of `xⁱ` in
`φ_w(x)b = e^{xD} Y(b, -x)w = e^{xD} ∑ₙ (-x)^{-n-1} b₍ₙ₎w`. It is linear in `w` and in `b`. -/
def fieldOfVector (D : Module.End R M) (i : ℤ) : M →ₗ[R] V →ₗ[R] M :=
  LinearMap.mk₂ R (fun w b => expSeries D (reflectedField (R := R) b w) i)
    (fun w w' b => by
      rw [← expSeries_add (reflectedField_support b w) (reflectedField_support b w')]
      exact congrArg (expSeries D · i) (funext fun i => by simp only [reflectedField, map_add, smul_add]))
    (fun c w b => by
      rw [← expSeries_smul c (reflectedField_support b w)]
      exact congrArg (expSeries D · i) (funext fun i => by simp only [reflectedField, map_smul, smul_comm c]))
    (fun w b b' => by
      rw [← expSeries_add (reflectedField_support b w) (reflectedField_support b' w)]
      exact congrArg (expSeries D · i) (funext fun i => by
        simp only [reflectedField, map_add, LinearMap.add_apply, smul_add]))
    fun c w b => by
      rw [← expSeries_smul c (reflectedField_support b w)]
      exact congrArg (expSeries D · i) (funext fun i => by
        simp only [reflectedField, map_smul, LinearMap.smul_apply, smul_comm c])

variable {D : Module.End R M}

/-- The definition of `φ_{w,i}b` as the coefficient of `xⁱ` in `e^{xD} Y(b, -x)w`. -/
theorem fieldOfVector_apply (i : ℤ) (w : M) (b : V) :
    fieldOfVector D i w b = expSeries D (reflectedField (R := R) b w) i := rfl

/-- **The coefficients as finite sums**: `φ_{w,i}b = ∑_{k ≥ 0} (-1)^{i-k} Dᵏ b₍ₖ₋ᵢ₋₁₎w/k!`. -/
theorem fieldOfVector_eq_finiteSum (i : ℤ) (w : M) (b : V) : fieldOfVector D i w b =
    finiteSum fun k : ℕ => (invFact R k * intSign R (i - k)) • (D ^ k) (act (R := R) (k - i - 1) b w) :=
  finiteSum_congr fun k => by
    rw [reflectedField, map_smul, smul_smul, show -1 - (i - (k : ℤ)) = k - i - 1 by ring]

/-- **The coefficients are bounded below**: if `b₍ₙ₎w = 0` for `n ≥ N`, then `φ_{w,i}b = 0` for `i < -N`. -/
theorem fieldOfVector_eq_zero {w : M} {b : V} {N : ℤ} (h : ∀ n, N ≤ n → act (R := R) n b w = 0) {i : ℤ} (hi : i < -N) :
    fieldOfVector D i w b = 0 :=
  expSeries_eq_zero (B := -N) (fun j hj => by rw [reflectedField, h _ (by omega), smul_zero]) hi

/-- For all vectors `w` and `b` the powers of `x` in `φ_w(x)b` are bounded below. -/
theorem exists_fieldOfVector_eq_zero (D : Module.End R M) (w : M) (b : V) :
    ∃ B : ℤ, ∀ i < B, fieldOfVector D i w b = 0 := by
  obtain ⟨N, hN⟩ := VertexModule.truncation (R := R) b w
  exact ⟨-N, fun i hi => fieldOfVector_eq_zero hN hi⟩

/-- `φ_w(x)|0⟩` contains no negative powers of `x`. -/
theorem fieldOfVector_vac_of_neg {i : ℤ} (hi : i < 0) (w : M) : fieldOfVector D i w (vac (𝕜 := R) (V := V)) = 0 :=
  fieldOfVector_eq_zero (N := 0) (fun n hn => vac_ne n w (by omega)) (by omega)

/-- **The value on the vacuum**: `φ_w(x)|0⟩ = e^{xD}w`. -/
theorem fieldOfVector_vac (i : ℕ) (w : M) :
    fieldOfVector D i w (vac (𝕜 := R) (V := V)) = invFact R i • (D ^ i) w := by
  rw [fieldOfVector_eq_finiteSum, finiteSum_eq_single i fun k hk => by rw [vac_ne _ _ (by omega), map_zero, smul_zero],
    sub_self, zero_sub, VertexModule.vac_neg_one, intSign_zero, mul_one]

/-- **The field creates the vector from the vacuum**: `φ_w(0)|0⟩ = w`. -/
theorem fieldOfVector_zero_vac (w : M) : fieldOfVector D 0 w (vac (𝕜 := R) (V := V)) = w := by
  simpa using fieldOfVector_vac (D := D) (V := V) 0 w

/-- **Homomorphisms of modules**: if `f : M → M'` is a homomorphism with `fD = D'f`, then `f φ_w(x) = φ_{f(w)}(x)`. -/
theorem map_fieldOfVector {M' : Type*} [AddCommGroup M'] [Module R M'] [VertexModule R V M'] {D' : Module.End R M'}
    {f : M →ₗ[R] M'} (hf : IsHom R V f) (h : ∀ x, f (D x) = D' (f x)) (i : ℤ) (w : M) (b : V) :
    f (fieldOfVector D i w b) = fieldOfVector D' i (f w) b := by
  have h1 : ∀ (k : ℕ) (x : M), f ((D ^ k) x) = (D' ^ k) (f x) := fun k x => by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, h, ih]
  rw [fieldOfVector_apply, fieldOfVector_apply, expSeries, map_finiteSum f
    (expSeries_support D (reflectedField_support b w) i)]
  exact finiteSum_congr fun k => by rw [map_smul, h1, reflectedField, reflectedField, map_smul, hf]

/-- **The vertex algebra as a module over itself**: if `D` is the translation operator, then `φ_w(x)` is the field
`Y(w, x)`, that is, the coefficient of `xⁱ` is the mode `w₍₋₁₋ᵢ₎`. This is the skew-symmetry of the vertex algebra. -/
theorem fieldOfVector_adjoint (i : ℤ) (w b : V) : letI := VertexModule.adjoint R V
    fieldOfVector (T (𝕜 := R)) i w b = prod (𝕜 := R) (-1 - i) w b := by
  let := VertexModule.adjoint R V
  rw [skew_formula, fieldOfVector_eq_finiteSum]
  refine finiteSum_congr fun k => ?_
  rw [pow_apply_eq_iterate, mul_comm, show (k : ℤ) - i - 1 = -1 - i + k by ring,
    show -1 - i + 1 + (k : ℤ) = -(i - k) by ring, intSign_neg]
  rfl

end Definition

/-! ### The commutators and the normally ordered products -/

section Formulas

variable {R V M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V]
  [AddCommGroup M] [Module R M] [VertexModule R V M] {D : Module.End R M}

/-- **The operator `L₋₁`.** Let `ω` be a vector with `ω₍₀₎a = Ta` for all `a`, for example a conformal vector. Then on
every module the operator `D = ω₍₀₎` satisfies `[D, a₍ₙ₎] = -n a₍ₙ₋₁₎`. -/
theorem act_zero_act_of_translation {ω : V} (hω : ∀ a : V, prod (𝕜 := R) 0 ω a = T (𝕜 := R) a) (a : V) (n : ℤ) (x : M) :
    act (R := R) 0 ω (act (R := R) n a x) =
      act (R := R) n a (act (R := R) 0 ω x) - (n : R) • act (R := R) (n - 1) a x := by
  rw [act_zero_act, hω, act_T, neg_smul, ← sub_eq_add_neg]

/-- `e^{xD}`, applied to the sum of a series `f(x)` and of a finite combination of series `x^{m-j} Y(bⱼ, -x)wⱼ`. -/
private theorem expSeries_add_sum {f : ℤ → M} (hf : ∃ B : ℤ, ∀ i < B, f i = 0) (s : Finset ℕ) (c : ℕ → R) (b : ℕ → V)
    (w : ℕ → M) (m i : ℤ) :
    expSeries D (fun i => f i + ∑ j ∈ s, c j • reflectedField (R := R) (b j) (w j) (i - m + j)) i =
      expSeries D f i + ∑ j ∈ s, c j • fieldOfVector D (i - m + j) (w j) (b j) := by
  classical
  -- the powers of `x` in the sum are bounded below as well
  have hs : ∀ s : Finset ℕ, (∃ B : ℤ, ∀ i < B,
      ∑ j ∈ s, c j • reflectedField (R := R) (b j) (w j) (i - m + j) = 0) ∧
        expSeries D (fun i => ∑ j ∈ s, c j • reflectedField (R := R) (b j) (w j) (i - m + j)) i =
          ∑ j ∈ s, c j • fieldOfVector D (i - m + j) (w j) (b j) := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨⟨0, fun _ _ => Finset.sum_empty⟩, by
        simp only [Finset.sum_empty]
        exact expSeries_eq_zero (B := i + 1) (fun _ _ => rfl) (by omega)⟩
    | insert j s hj ih =>
      obtain ⟨B, hB⟩ := reflectedField_support (R := R) (b j) (w j)
      obtain ⟨⟨B', hB'⟩, ih⟩ := ih
      have h1 : ∃ B : ℤ, ∀ i < B, reflectedField (R := R) (b j) (w j) (i - m + j) = 0 :=
        ⟨B + m - j, fun i hi => hB _ (by omega)⟩
      have h2 : expSeries D (fun i => reflectedField (R := R) (b j) (w j) (i - m + j)) i =
          fieldOfVector D (i - m + j) (w j) (b j) := finiteSum_congr fun k => by
        dsimp only
        rw [sub_right_comm, sub_add_eq_add_sub]
      simp only [Finset.sum_insert hj]
      refine ⟨⟨min (B + m - j) B', fun i hi => by rw [hB _ (by omega), hB' i (by omega), smul_zero, add_zero]⟩, ?_⟩
      rw [expSeries_add (h1.imp fun B hB i hi => by rw [hB i hi, smul_zero]) ⟨B', hB'⟩, expSeries_smul _ h1, h2, ih]
  rw [expSeries_add hf (hs s).1, (hs s).2]

variable (hD : ∀ (a : V) (n : ℤ) (x : M),
  D (act (R := R) n a x) = act (R := R) n a (D x) - (n : R) • act (R := R) (n - 1) a x)

include hD

/-- **The derivative**: `φ_{Dw}(x) = ∂φ_w(x)`. -/
theorem fieldOfVector_translate (i : ℤ) (w : M) (b : V) :
    fieldOfVector D i (D w) b = ((i : R) + 1) • fieldOfVector D (i + 1) w b := by
  rw [fieldOfVector_apply, fieldOfVector_apply, succ_smul_expSeries (reflectedField_support b w)]
  refine congrArg (expSeries D · i) (funext fun i => ?_)
  simp only [reflectedField]
  rw [map_smul, hD, intSign_add, intSign_one, show -1 - (i + 1) = -1 - i - 1 by ring]
  push_cast
  module

/-- **Translations**: `D φ_w(x) - φ_w(x) T = ∂φ_w(x)`, where `T` is the translation operator of the vertex algebra. -/
theorem translate_fieldOfVector (i : ℤ) (w : M) (b : V) : D (fieldOfVector D i w b) =
    fieldOfVector D i w (T (𝕜 := R) b) + ((i : R) + 1) • fieldOfVector D (i + 1) w b := by
  rw [← fieldOfVector_translate hD, fieldOfVector_apply, fieldOfVector_apply, fieldOfVector_apply,
    apply_expSeries (reflectedField_support b w),
    ← expSeries_add (reflectedField_support _ _) (reflectedField_support _ _)]
  refine congrArg (expSeries D · i) (funext fun i => ?_)
  simp only [reflectedField]
  rw [map_smul, hD, act_T]
  push_cast
  module

/-- **The commutators with the modes of the vertex algebra**:
`a₍ₘ₎φ_w(x) - φ_w(x)a₍ₘ₎ = ∑_{j ≥ 0} C(m,j) x^{m-j} φ_{a₍ⱼ₎w}(x)`. -/
theorem act_fieldOfVector (a : V) (m i : ℤ) (w : M) (b : V) : act (R := R) m a (fieldOfVector D i w b) =
    fieldOfVector D i w (prod (𝕜 := R) m a b) +
      finiteSum fun j : ℕ => genChoose (m : R) j • fieldOfVector D (i - m + j) (act (R := R) (j : ℤ) a w) b := by
  obtain ⟨N, hN⟩ := VertexModule.truncation (R := R) a w
  have hN' : ∀ j : ℕ, N ≤ j → act (R := R) (j : ℤ) a w = 0 := fun j hj => hN j (by exact_mod_cast hj)
  -- before the operator `e^{xD}` is applied, the statement is the iterate formula
  have h1 : ∀ i : ℤ, finiteSum (fun j : ℕ => genChoose (m : R) j •
      act (R := R) (m - j) a (reflectedField (R := R) b w (i - j))) =
        reflectedField (R := R) (prod (𝕜 := R) m a b) w i +
          ∑ j ∈ range N, genChoose (m : R) j • reflectedField (R := R) b (act (R := R) (j : ℤ) a w) (i - m + j) := by
    intro i
    obtain ⟨K, hK⟩ := truncation_nat (R := R) b w (-1 - i)
    rw [reflectedField, VertexModule.iterate_formula, ← finiteSum_smul _ ⟨N + K, fun j hj => by
        rw [hK j (by omega), hN' j (by omega), map_zero, map_zero, smul_zero, sub_zero, smul_zero]⟩,
      ← finiteSum_eq_sum_range (f := fun j : ℕ => genChoose (m : R) j •
        reflectedField (R := R) b (act (R := R) (j : ℤ) a w) (i - m + j)) (N := N) (fun j hj => by
          rw [hN' j hj, reflectedField, map_zero, smul_zero, smul_zero]),
      ← finiteSum_add ⟨N + K, fun j hj => by
        rw [hK j (by omega), hN' j (by omega), map_zero, map_zero, smul_zero, sub_zero, smul_zero, smul_zero]⟩
        ⟨N, fun j hj => by rw [hN' j hj, reflectedField, map_zero, smul_zero, smul_zero]⟩]
    refine finiteSum_congr fun j => ?_
    simp only [reflectedField]
    rw [map_smul, show -1 - (i - (j : ℤ)) = -1 - i + j by ring,
      show -1 - (i - m + (j : ℤ)) = -1 - i + m - j by ring, intSign_sub, intSign_add, intSign_sub, intSign_natCast]
    module
  rw [fieldOfVector_apply, mode_expSeries (hD a) (reflectedField_support b w), funext h1,
    expSeries_add_sum (reflectedField_support _ _) (range N) (fun j => genChoose (m : R) j) (fun _ => b),
    finiteSum_eq_sum_range (N := N) fun j hj => by rw [hN' j hj, map_zero, LinearMap.zero_apply, smul_zero]]
  rfl

/-- **The field of `a₍ₖ₎w`** for all integers `k`:
`φ_{a₍ₖ₎w}(x) = ∑_{j ≥ 0} (-1)ʲ C(k,j) (xʲ a₍ₖ₋ⱼ₎φ_w(x) - (-1)ᵏ x^{k-j} φ_w(x)a₍ⱼ₎)`. -/
theorem fieldOfVector_act (a : V) (k i : ℤ) (w : M) (b : V) : fieldOfVector D i (act (R := R) k a w) b =
    finiteSum fun j : ℕ => ((-1 : R) ^ j * genChoose (k : R) j) •
      (act (R := R) (k - j) a (fieldOfVector D (i - j) w b) -
        intSign R k • fieldOfVector D (i - k + j) w (prod (𝕜 := R) (j : ℤ) a b)) := by
  obtain ⟨N, hN⟩ := VertexSuperAlgebra.truncation (𝕜 := R) a b
  have hN' : ∀ j : ℕ, N ≤ j → prod (𝕜 := R) (j : ℤ) a b = 0 := fun j hj => hN j (by exact_mod_cast hj)
  -- before the operator `e^{xD}` is applied, the statement is the commutator formula
  have h1 : ∀ i : ℤ, reflectedField (R := R) b (act (R := R) k a w) i =
      act (R := R) k a (reflectedField (R := R) b w i) +
        ∑ j ∈ range N, (-((-1 : R) ^ j * genChoose (k : R) j * intSign R k)) •
          reflectedField (R := R) (prod (𝕜 := R) (j : ℤ) a b) w (i - k + j) := by
    intro i
    simp only [reflectedField]
    rw [map_smul, VertexModule.comm_formula a b w k (-1 - i), finiteSum_eq_sum_range (N := N) fun j hj => by
      rw [hN' j hj, map_zero, LinearMap.zero_apply, smul_zero], smul_add, Finset.smul_sum, add_assoc,
      ← Finset.sum_add_distrib, left_eq_add]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [show -1 - (i - k + (j : ℤ)) = k + (-1 - i) - j by ring, intSign_add, intSign_sub, intSign_natCast, smul_smul,
      smul_smul, ← add_smul]
    have h2 := intSign_mul_self (𝕜 := R) k
    have h3 : (-1 : R) ^ j * (-1) ^ j = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    have h4 : intSign R i * genChoose (k : R) j +
        -((-1) ^ j * genChoose (k : R) j * intSign R k) * (intSign R i * intSign R k * (-1) ^ j) = 0 := by
      linear_combination (-(intSign R i * genChoose (k : R) j * ((-1) ^ j * (-1) ^ j))) * h2 -
        intSign R i * genChoose (k : R) j * h3
    rw [h4, zero_smul]
  obtain ⟨B, hB⟩ := exists_fieldOfVector_eq_zero D w b
  have h2 : ∀ j : ℕ, (i - B).toNat + 1 ≤ j → ((-1 : R) ^ j * genChoose (k : R) j) •
      act (R := R) (k - j) a (fieldOfVector D (i - j) w b) = 0 := fun j hj => by
    rw [hB _ (by omega), map_zero, smul_zero]
  have h3 : ∀ j : ℕ, N ≤ j → ((-1 : R) ^ j * genChoose (k : R) j) •
      intSign R k • fieldOfVector D (i - k + j) w (prod (𝕜 := R) (j : ℤ) a b) = 0 := fun j hj => by
    rw [hN' j hj, map_zero, smul_zero, smul_zero]
  simp only [smul_sub]
  rw [finiteSum_sub ⟨_, h2⟩ ⟨N, h3⟩, finiteSum_eq_sum_range h3, fieldOfVector_apply, funext h1,
    expSeries_add_sum ((reflectedField_support b w).imp fun B hB i hi => by rw [hB i hi, map_zero]) (range N) _
      (fun j => prod (𝕜 := R) (j : ℤ) a b) fun _ => w,
    expSeries_mode (hD a) (reflectedField_support b w), sub_eq_add_neg (finiteSum _), ← Finset.sum_neg_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  rw [smul_smul, ← neg_smul]

/-- **The normally ordered product**:
`φ_{a₍₋₁₎w}(x) = ∑_{j ≥ 0} (xʲ a₍₋₁₋ⱼ₎φ_w(x) + x^{-1-j} φ_w(x)a₍ⱼ₎)`. -/
theorem fieldOfVector_act_neg_one (a : V) (i : ℤ) (w : M) (b : V) : fieldOfVector D i (act (R := R) (-1) a w) b =
    finiteSum fun j : ℕ => act (R := R) (-1 - j) a (fieldOfVector D (i - j) w b) +
      fieldOfVector D (i + 1 + j) w (prod (𝕜 := R) (j : ℤ) a b) := by
  rw [fieldOfVector_act hD]
  refine finiteSum_congr fun j => ?_
  rw [Int.cast_neg, Int.cast_one, genChoose_neg_one, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul,
    intSign_neg_one, neg_smul, one_smul, sub_neg_eq_add, sub_neg_eq_add]

/-- **The commutators for a vector of lowest weight**: if `a₍ⱼ₎w = 0` for all `j > 0`, then
`a₍ₘ₎φ_w(x) - φ_w(x)a₍ₘ₎ = xᵐ φ_{a₍₀₎w}(x)`. -/
theorem act_fieldOfVector_of_pos {a : V} {w : M} (h : ∀ j : ℕ, 0 < j → act (R := R) (j : ℤ) a w = 0) (m i : ℤ)
    (b : V) : act (R := R) m a (fieldOfVector D i w b) =
      fieldOfVector D i w (prod (𝕜 := R) m a b) + fieldOfVector D (i - m) (act (R := R) 0 a w) b := by
  rw [act_fieldOfVector hD, finiteSum_eq_single 0 fun j hj => by
    rw [h j (Nat.pos_of_ne_zero hj), map_zero, LinearMap.zero_apply, smul_zero], genChoose_zero_right, one_smul,
    Nat.cast_zero, add_zero]

/-- **The commutators with the zero modes**: `a₍₀₎φ_w(x) - φ_w(x)a₍₀₎ = φ_{a₍₀₎w}(x)`. -/
theorem act_zero_fieldOfVector (a : V) (i : ℤ) (w : M) (b : V) : act (R := R) 0 a (fieldOfVector D i w b) =
    fieldOfVector D i w (prod (𝕜 := R) 0 a b) + fieldOfVector D i (act (R := R) 0 a w) b := by
  rw [act_fieldOfVector hD, finiteSum_eq_single 0 fun j hj => by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    rw [Int.cast_zero, genChoose_zero_succ, zero_smul], genChoose_zero_right, one_smul, sub_zero, Nat.cast_zero,
    add_zero]

end Formulas

/-! ### The Borcherds identity -/

section Identity

variable {R V M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V]
  [AddCommGroup M] [Module R M] [VertexModule R V M] {D : Module.End R M}
  (hD : ∀ (a : V) (n : ℤ) (x : M),
    D (act (R := R) n a x) = act (R := R) n a (D x) - (n : R) • act (R := R) (n - 1) a x)

include hD

/-- **The Borcherds identity for the fields of vectors.** For `a, b ∈ V`, `w ∈ M` and `w₍ₙ₎b = φ_{w,-1-n}b` the sum
`∑ⱼ C(m,j) (a₍ₖ₊ⱼ₎w)₍ₘ₊ₙ₋ⱼ₎b` is equal to `∑ⱼ (-1)ʲ C(k,j) (a₍ₘ₊ₖ₋ⱼ₎w₍ₙ₊ⱼ₎b - (-1)ᵏ w₍ₙ₊ₖ₋ⱼ₎a₍ₘ₊ⱼ₎b)`, for all integers
`m`, `n`, `k`. So `w ↦ φ_w(x)` is an intertwining operator. -/
theorem borcherds_fieldOfVector (a b : V) (w : M) (m n k : ℤ) :
    finiteSum (fun j : ℕ => genChoose (m : R) j •
      fieldOfVector D (-1 - (m + n - j)) (act (R := R) (k + j) a w) b) =
      finiteSum fun j : ℕ => ((-1 : R) ^ j * genChoose (k : R) j) •
        (act (R := R) (m + k - j) a (fieldOfVector D (-1 - (n + j)) w b) -
          intSign R k • fieldOfVector D (-1 - (n + k - j)) w (prod (𝕜 := R) (m + j) a b)) := by
  -- the three families of vectors in the identity
  let F : ℤ → ℤ → M := fun q p => act (R := R) p a (fieldOfVector D (-1 - q) w b)
  let G : ℤ → ℤ → M := fun p q => fieldOfVector D (-1 - q) w (prod (𝕜 := R) p a b)
  let H : ℤ → ℤ → M := fun k q => fieldOfVector D (-1 - q) (act (R := R) k a w) b
  have hF : ModeFamily.Truncated F := by
    obtain ⟨B, hB⟩ := exists_fieldOfVector_eq_zero D w b
    refine .of_forall ⟨-B, fun q p hq => ?_⟩ fun q => ?_
    · simp only [F]
      rw [hB _ (by omega), map_zero]
    · obtain ⟨N, hN⟩ := VertexModule.truncation (R := R) a (fieldOfVector D (-1 - q) w b)
      exact ⟨N, hN⟩
  have hG : ModeFamily.Truncated G := by
    obtain ⟨N, hN⟩ := VertexSuperAlgebra.truncation (𝕜 := R) a b
    refine .of_forall ⟨N, fun p q hp => ?_⟩ fun p => ?_
    · simp only [G]
      rw [hN _ hp, map_zero]
    · obtain ⟨B, hB⟩ := exists_fieldOfVector_eq_zero D w (prod (𝕜 := R) p a b)
      exact ⟨-B, fun q hq => hB _ (by omega)⟩
  have hH : ModeFamily.Truncated H := by
    obtain ⟨N, hN⟩ := VertexModule.truncation (R := R) a w
    refine .of_forall ⟨N, fun k q hk => ?_⟩ fun k => ?_
    · simp only [H]
      rw [hN _ hk, map_zero, LinearMap.zero_apply]
    · obtain ⟨B, hB⟩ := exists_fieldOfVector_eq_zero D (act (R := R) k a w) b
      exact ⟨-B, fun q hq => hB _ (by omega)⟩
  refine (ModeFamily.borcherds_iff H hF hG).mp (ModeFamily.borcherds_of_comm_of_iterate hF hG hH (fun m n => ?_)
    fun k n => ?_) m n k
  · rw [ModeFamily.binSum, ← MathlibComparison.finiteSum_eq_finsum, eq_sub_iff_add_eq, add_comm]
    refine Eq.symm ((act_fieldOfVector hD a m (-1 - n) w b).trans (congrArg _ (finiteSum_congr fun j => ?_)))
    simp only [H]
    rw [one_pow, one_mul, zero_add, show -1 - n - m + (j : ℤ) = -1 - (m + n - j) by ring]
  · have h1 := (hF.finite n fun j => k + 0 - j).fun_smul_right fun j => (-1 : R) ^ j * genChoose (k : R) j
    have h2 := (hG.finite 0 fun j => k + n - j).fun_smul_right fun j => (-1 : R) ^ j * genChoose (k : R) j
    refine (fieldOfVector_act hD a k (-1 - n) w b).trans ?_
    rw [MathlibComparison.finiteSum_eq_finsum, ModeFamily.binSum, ModeFamily.binSum, smul_finsum' _ h2,
      ← finsum_sub_distrib h1 (h2.fun_smul_right _)]
    refine finsum_congr fun j => ?_
    simp only [F, G]
    rw [smul_sub, smul_comm (intSign R k), add_zero, zero_add, show -1 - n - (j : ℤ) = -1 - (n + j) by ring,
      show -1 - n - k + (j : ℤ) = -1 - (k + n - j) by ring]

/-! ### Uniqueness, and exponential fields -/

/-- **Uniqueness.** Let the vectors `g i` generate the vertex algebra, and let `F` be a set of vectors of `M` that
contains with `w` all vectors `(g i)₍ⱼ₎w`, `j ≥ 0`. For `w ∈ F` let `Φ_w(x)` be a series of operators `V → M` with
`Φ_w(x)|0⟩ = e^{xD}w`, and suppose that the commutators of the `Φ_w(x)` with the modes of all `g i` are those of
`act_fieldOfVector`. Then `Φ_w = φ_w`. -/
theorem eq_fieldOfVector {ι : Type*} {g : ι → V} (hg : vertexClosure R (Set.range g) = ⊤) {F : Set M}
    (hF : ∀ (s : ι) (j : ℕ), ∀ w ∈ F, act (R := R) (j : ℤ) (g s) w ∈ F) {Φ : M → ℤ → V →ₗ[R] M}
    (hvac : ∀ w ∈ F, ∀ i, Φ w i (vac (𝕜 := R)) = fieldOfVector D i w (vac (𝕜 := R) (V := V)))
    (hact : ∀ (s : ι) (m i : ℤ), ∀ w ∈ F, ∀ b, act (R := R) m (g s) (Φ w i b) = Φ w i (prod (𝕜 := R) m (g s) b) +
      finiteSum fun j : ℕ => genChoose (m : R) j • Φ (act (R := R) (j : ℤ) (g s) w) (i - m + j) b)
    {w : M} (hw : w ∈ F) (i : ℤ) : Φ w i = fieldOfVector D i w := by
  -- the vectors on which all the operators agree
  let Z : Submodule R V := ⨅ (w : F) (i : ℤ), LinearMap.eqLocus (Φ w i) (fieldOfVector D i (w : M))
  have hZ : ∀ b, b ∈ Z ↔ ∀ w ∈ F, ∀ i, Φ w i b = fieldOfVector D i w b := fun b => by
    simp only [Z, Submodule.mem_iInf, LinearMap.mem_eqLocus, Subtype.forall]
  have h1 : vertexClosure R (Set.range g) ≤ Z := vertexClosure_le_of_modes ((hZ _).mpr hvac) fun s m b hb =>
    (hZ _).mpr fun w hw i => by
      rw [hZ] at hb
      have h2 := hact s m i w hw b
      rw [hb w hw, act_fieldOfVector hD, finiteSum_congr fun j => by rw [← hb _ (hF s j w hw)]] at h2
      exact (add_right_cancel h2).symm
  exact LinearMap.ext fun b => (hZ b).mp (h1 (hg ▸ Submodule.mem_top)) w hw i

/-- **Exponential fields.** Let `h` be a vector of the vertex algebra, and let `w` be a vector of the module with
`h₍₀₎w = qw`, `h₍ₙ₎w = 0` for `n > 0`, and `κDw = q h₍₋₁₎w`. Then `[h₍ₙ₎, φ_w(x)] = q xⁿ φ_w(x)` and
`κ ∂φ_w(x) = q :h(x)φ_w(x):`. -/
theorem isExponential_fieldOfVector {h : V} {κ q : R} {w : M} (h₀ : act (R := R) 0 h w = q • w)
    (h₁ : ∀ n : ℕ, 0 < n → act (R := R) (n : ℤ) h w = 0) (hκ : κ • D w = q • act (R := R) (-1) h w) :
    ExponentialFields.IsExponential (fun n => prod (𝕜 := R) n h) (fun n => act (R := R) (M := M) n h) κ q 0
      fun i => fieldOfVector D i w where
  bounded b := exists_fieldOfVector_eq_zero D w b
  current n i b := by rw [act_fieldOfVector_of_pos hD h₁, h₀, map_smul, LinearMap.smul_apply]
  deriv i b := by
    have h2 := fieldOfVector_act_neg_one hD h i w b
    rw [MathlibComparison.finiteSum_eq_finsum] at h2
    rw [add_zero, mul_smul, ← fieldOfVector_translate hD, ExponentialFields.normal, ← h2, ← LinearMap.smul_apply,
      ← map_smul, hκ, map_smul, LinearMap.smul_apply]

end Identity

/-! ### Series on which an operator acts by the derivative -/

section Series

variable {R M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M] {D : Module.End R M} {f g : ℤ → M}
  (h : ∀ i : ℤ, D (f i) = ((i : R) + 1) • f (i + 1))

include h

/-- **Series with `Df(x) = ∂f(x)`.** Let `D` be an operator on a module, and let `f(x) = ∑ᵢ fᵢ xⁱ` be a series with
`Dfᵢ = (i+1)fᵢ₊₁` for all `i`. If the powers of `x` are bounded below, then `f(x)` is a power series. -/
theorem coeff_eq_zero_of_translation (hf : ∃ B : ℤ, ∀ i < B, f i = 0) {i : ℤ} (hi : i < 0) : f i = 0 := by
  obtain ⟨B, hB⟩ := hf
  have key : ∀ k : ℕ, ∀ i : ℤ, i < 0 → i < B + k → f i = 0 := fun k => by
    induction k with
    | zero => exact fun i _ hi => hB i (by simpa using hi)
    | succ k ih =>
      intro i hi hk
      -- the coefficient with the index `i - 1` vanishes, and the number `i` is invertible
      have h1 := h (i - 1)
      rw [ih (i - 1) (by omega) (by push_cast at hk; omega), map_zero, sub_add_cancel] at h1
      obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (a := -i) (by omega)
      refine (isUnit_natCast_of_pos (R := R) (n := n) (by omega)).smul_left_cancel.mp ?_
      rw [smul_zero, ← neg_eq_zero, ← neg_smul, h1]
      congr 1
      rw [← Int.cast_natCast (R := R) n, ← hn]
      push_cast
      ring
  exact key (-B).toNat i hi (by omega)

/-- If `Df(x) = ∂f(x)`, then `fᵢ = Dⁱf₀/i!` for `i ≥ 0`. So if `f(x)` is a power series, then `f(x) = e^{xD} f(0)`. -/
theorem coeff_eq_exp_of_translation (i : ℕ) : f i = invFact R i • (D ^ i) (f 0) := by
  induction i with
  | zero => rw [invFact_zero, one_smul, pow_zero, one_apply_eq_self, Nat.cast_zero]
  | succ i ih =>
    refine (isUnit_natCast_of_pos (R := R) i.succ_pos).smul_left_cancel.mp ?_
    rw [smul_smul, invFact_succ_mul, pow_succ', mul_apply_eq_comp, ← map_smul D, ← ih, h]
    push_cast
    rfl

/-- **Uniqueness.** Let `f(x)` and `g(x)` be series with `Df(x) = ∂f(x)` and `Dg(x) = ∂g(x)`, in which the powers of `x`
are bounded below. If `f(0) = g(0)`, then `f(x) = g(x)`. -/
theorem coeff_ext_of_translation (h' : ∀ i : ℤ, D (g i) = ((i : R) + 1) • g (i + 1)) (hf : ∃ B : ℤ, ∀ i < B, f i = 0)
    (hg : ∃ B : ℤ, ∀ i < B, g i = 0) (h0 : f 0 = g 0) (i : ℤ) : f i = g i := by
  rcases lt_or_ge i 0 with hi | hi
  · rw [coeff_eq_zero_of_translation h hf hi, coeff_eq_zero_of_translation h' hg hi]
  · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    rw [coeff_eq_exp_of_translation h, coeff_eq_exp_of_translation h', h0]

end Series

/-! ### Normally ordered products with derivatives -/

/-- **Normally ordered products with derivatives of a field**:
`φ_{a₍₋₁₋ᵣ₎w}(x) = ∑_{j ≥ 0} C(j+r,r) (xʲ a₍₋₁₋ᵣ₋ⱼ₎φ_w(x) + (-1)ʳ x^{-1-r-j} φ_w(x)a₍ⱼ₎)`. -/
theorem fieldOfVector_act_neg_succ {R V M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V]
    [VertexAlgebra R V] [AddCommGroup M] [Module R M] [VertexModule R V M] {D : Module.End R M}
    (hD : ∀ (a : V) (n : ℤ) (x : M),
      D (act (R := R) n a x) = act (R := R) n a (D x) - (n : R) • act (R := R) (n - 1) a x)
    (r : ℕ) (a : V) (i : ℤ) (w : M) (b : V) :
    fieldOfVector D i (act (R := R) (-1 - r) a w) b = finiteSum fun j : ℕ => ((j + r).choose r : R) •
      (act (R := R) (-1 - r - j) a (fieldOfVector D (i - j) w b) +
        (-1 : R) ^ r • fieldOfVector D (i + 1 + r + j) w (prod (𝕜 := R) (j : ℤ) a b)) := by
  rw [fieldOfVector_act hD]
  refine finiteSum_congr fun j => ?_
  rw [genChoose_neg, show (j : R) - ((-1 - (r : ℤ) : ℤ) : R) - 1 = ((j + r : ℕ) : R) by push_cast; ring,
    genChoose_natCast, Nat.choose_symm_add, intSign_sub, intSign_neg_one, intSign_natCast, neg_one_mul, neg_smul,
    sub_neg_eq_add, show i - (-1 - (r : ℤ)) + j = i + 1 + r + j by ring]

end VertexAlgebraTools
