module

public import W1Infinity.Foundation.VertexAlgebra
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.Algebra.Vertex.VertexOperator
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.Binomial

import Mathlib.Tactic.Ring

/-!
# The vertex algebras of this library in the notions of Mathlib

A vertex algebra of this library is an instance of the class `VertexSuperAlgebra 𝕜 V`: a module `V` over a
commutative `ℚ`-algebra `𝕜` with the products `a₍ₙ₎b = prod n a b`, a vacuum, a translation operator `T`, and a
parity. Its axiom, the Borcherds identity, is written with four notions of the library itself: the parity `Parity`,
the sums `finiteSum` of sequences that vanish from some index on, the binomial coefficients `genChoose`, and the signs
`intSign`. Mathlib has a notion for each of them: `ZMod 2`, `finsum`, `Ring.choose` and `Int.negOnePow`. This file
proves that the two agree, and it describes the products of a vector as one vertex operator in the sense of Mathlib.

## Main statements

* `parityEquiv : Parity ≃+ ZMod 2` sends the even parity to `0` and the odd parity to `1`. The Koszul sign is
  `koszulSign 𝕜 p q = (-1)^(pq)` with `pq` computed in `ZMod 2` (`koszulSign_eq`).
* `finiteSum_eq_finsum`: `finiteSum f = ∑ᶠ j, f j`. Both are the sum of the sequence if it vanishes from some index
  on, and `0` otherwise.
* `genChoose_intCast`: for an integer `m`, the binomial coefficient `genChoose m j` is the integer `Ring.choose m j`,
  mapped to `𝕜`. `genChoose_eq_ringChoose`: if `𝕜` has binomial coefficients in the sense of Mathlib
  (`BinomialRing`, for example `ℚ` and the polynomial rings over `ℚ`), then `genChoose a j = Ring.choose a j` for all
  `a`.
* `intSign_eq_negOnePow`: `intSign 𝕜 k = (-1)^k` is the integer `Int.negOnePow k`, mapped to `𝕜`.
* `borcherds_mathlib`: the Borcherds identity in these notions,

      ∑ᶠ j, C(m, j) (a₍ₖ₊ⱼ₎b)₍ₘ₊ₙ₋ⱼ₎c
        = ∑ᶠ j, (-1)^j C(k, j) (a₍ₘ₊ₖ₋ⱼ₎(b₍ₙ₊ⱼ₎c) - (-1)^k ε(a, b) b₍ₙ₊ₖ₋ⱼ₎(a₍ₘ₊ⱼ₎c)),

  for `a`, `b` of parities `p`, `q`, where `ε(a, b) = koszulSign 𝕜 p q`. Only integer binomial coefficients and
  signs appear, so the identity makes sense over every commutative ring. `VertexAlgebra.borcherds_mathlib` is the
  same identity for even vertex algebras, where `ε(a, b) = 1`.
* `mode a n` is the operator `b ↦ a₍ₙ₎b`, and `Y a : VertexOperator 𝕜 V` is the vertex operator
  `Y(a, z) = ∑ₙ a₍ₙ₎ z^{-n-1}`. Mathlib writes `A[[n]]` for the coefficient of `z^{-n-1}` in a vertex operator `A`,
  so `(Y a)[[n]] = mode a n` (`ncoeff_Y`): the conventions agree, and no index is shifted. The map `a ↦ Y a` is
  linear and injective (`Y_injective`), `Y` of the vacuum is the identity field (`ncoeff_Y_vac`), and
  `(Y (T a))[[n]] = -n (Y a)[[n - 1]]` (`ncoeff_Y_T`).

## Proofs

The parity has two values, so every statement about it is checked value by value. A sequence `f` that vanishes from
`N` on has its support in `{0, …, N - 1}`, so both sums are the sum over this range; a sequence that does not vanish
from some index on has infinite support, and then both sums are `0` by definition. The binomial coefficient
`genChoose a j` is `(j!)⁻¹ a(a - 1)⋯(a - j + 1)`, and Mathlib proves `j! Ring.choose a j = a(a - 1)⋯(a - j + 1)`;
since `j!` is invertible in `𝕜`, the two agree. The signs agree because both are `1` for even `k` and `-1` for odd
`k`. The vertex operator `Y a` has the coefficient `a₍₋ₖ₋₁₎` at `z^k`; this coefficient vanishes for all small `k`
by the truncation axiom, which is the condition of Mathlib's `VertexOperator.of_coeff`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Foundation

open W1Infinity.VOA VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact
open scoped VertexOperator

/-! ### Parity -/

/-- The parity as an element of `ZMod 2`: the even parity is `0`, the odd parity is `1`. The map is an isomorphism
of additive structures. -/
def parityEquiv : Parity ≃+ ZMod 2 where
  toFun
    | .even => 0
    | .odd => 1
  invFun z := if z = 0 then .even else .odd
  left_inv p := by cases p <;> decide
  right_inv z := by revert z; decide
  map_add' p q := by cases p <;> cases q <;> decide

/-- The even parity is `0` in `ZMod 2`. -/
@[simp] theorem parityEquiv_even : parityEquiv Parity.even = 0 := rfl

/-- The odd parity is `1` in `ZMod 2`. -/
@[simp] theorem parityEquiv_odd : parityEquiv Parity.odd = 1 := rfl

/-- The element `0` of `ZMod 2` is the even parity. -/
@[simp] theorem parityEquiv_symm_zero : parityEquiv.symm 0 = Parity.even := rfl

/-- The element `1` of `ZMod 2` is the odd parity. -/
@[simp] theorem parityEquiv_symm_one : parityEquiv.symm 1 = Parity.odd := rfl

/-- The Koszul sign is `(-1)^(pq)`, with the product `pq` computed in `ZMod 2`. -/
theorem koszulSign_eq (𝕜 : Type*) [Ring 𝕜] (p q : Parity) :
    Parity.koszulSign 𝕜 p q = (-1 : 𝕜) ^ (parityEquiv p * parityEquiv q).val := by
  cases p <;> cases q <;> simp [Parity.koszulSign, ZMod.val_one]

/-! ### Sums of eventually vanishing sequences -/

/-- The sum `finiteSum f` of a sequence is Mathlib's sum `∑ᶠ j, f j` over its support. -/
theorem finiteSum_eq_finsum {M : Type*} [AddCommMonoid M] (f : ℕ → M) : finiteSum f = ∑ᶠ j, f j := by
  by_cases h : ∃ N : ℕ, ∀ j : ℕ, N ≤ j → f j = 0
  · -- the support lies in `{0, …, N - 1}`
    obtain ⟨N, hN⟩ := h
    rw [finiteSum_eq_sum_range hN, finsum_eq_sum_of_support_subset f (s := Finset.range N)]
    intro j hj
    by_contra hjN
    exact hj (hN j (by simpa using hjN))
  · -- an infinite support
    have h0 : finiteSum f = 0 := by unfold finiteSum; rw [dite_eq_right h]
    rw [h0, finsum_of_infinite_support]
    intro hfin
    obtain ⟨N, hN⟩ := hfin.bddAbove
    exact h ⟨N + 1, fun j hj => by
      by_contra hj'
      have := hN hj'
      omega⟩

/-! ### Binomial coefficients and signs -/

section Binomial

/-- The falling factorial `a(a - 1)⋯(a - j + 1)` of an element of a commutative ring, in the form of Mathlib's
binomial coefficients: the integer polynomial `descPochhammer ℤ j` evaluated at `a`. -/
theorem descPochhammer_eval_eq_smeval {𝕜 : Type*} [CommRing 𝕜] (a : 𝕜) (j : ℕ) :
    (descPochhammer 𝕜 j).eval a = (descPochhammer ℤ j).smeval a := by
  rw [← descPochhammer_map (algebraMap ℤ 𝕜), Polynomial.eval_map_algebraMap, Polynomial.aeval_eq_smeval]

/-- The sign `intSign 𝕜 k = (-1)^k` is the integer `Int.negOnePow k`. -/
theorem intSign_eq_negOnePow {𝕜 : Type*} [Ring 𝕜] (k : ℤ) : intSign 𝕜 k = ((k.negOnePow : ℤ) : 𝕜) := by
  rcases Int.even_or_odd k with h | h
  · rw [Int.negOnePow_even k h, intSign, ite_eq_left (Int.even_iff.mp h)]
    simp
  · rw [Int.negOnePow_odd k h, intSign, ite_eq_right (by rw [Int.odd_iff.mp h]; decide)]
    simp

variable {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜]

/-- If `𝕜` has binomial coefficients in the sense of Mathlib, they are the coefficients `genChoose`. -/
theorem genChoose_eq_ringChoose [BinomialRing 𝕜] (a : 𝕜) (j : ℕ) : genChoose a j = Ring.choose a j := by
  rw [genChoose, descPochhammer_eval_eq_smeval, Ring.descPochhammer_eq_factorial_smul_choose, nsmul_eq_mul,
    ← mul_assoc, invFact_mul_factorial, one_mul]

/-- For an integer `m`, the binomial coefficient `genChoose m j` is the integer `Ring.choose m j`. -/
theorem genChoose_intCast (m : ℤ) (j : ℕ) : genChoose (m : 𝕜) j = ((Ring.choose m j : ℤ) : 𝕜) := by
  have h : (descPochhammer 𝕜 j).eval (m : 𝕜) = ((j.factorial • Ring.choose m j : ℤ) : 𝕜) := by
    rw [← descPochhammer_map (Int.castRingHom 𝕜), Polynomial.eval_intCast_map, eq_intCast, Int.cast_id,
      Polynomial.eval_eq_smeval, Ring.descPochhammer_eq_factorial_smul_choose]
  rw [genChoose, h, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, ← mul_assoc, invFact_mul_factorial, one_mul]

end Binomial

/-! ### The Borcherds identity -/

section Borcherds

variable {𝕜 V : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] [AddCommGroup V] [Module 𝕜 V]

/-- **The Borcherds identity in the notions of Mathlib.** For `a` of parity `p`, `b` of parity `q` and all integers
`m`, `n`, `k`:

    ∑ᶠ j, C(m, j) (a₍ₖ₊ⱼ₎b)₍ₘ₊ₙ₋ⱼ₎c
      = ∑ᶠ j, (-1)^j C(k, j) (a₍ₘ₊ₖ₋ⱼ₎(b₍ₙ₊ⱼ₎c) - (-1)^k ε(p, q) b₍ₙ₊ₖ₋ⱼ₎(a₍ₘ₊ⱼ₎c)),

with the binomial coefficients `C = Ring.choose` of integers and the sign `(-1)^k = Int.negOnePow k`. This is the
axiom `borcherds` of the class. -/
theorem borcherds_mathlib [VertexSuperAlgebra 𝕜 V] {p q : Parity} {a b : V} (c : V) (m n k : ℤ)
    (ha : proj (𝕜 := 𝕜) p a = a) (hb : proj (𝕜 := 𝕜) q b = b) :
    ∑ᶠ j : ℕ, ((Ring.choose m j : ℤ) : 𝕜) • prod (𝕜 := 𝕜) (m + n - j) (prod (𝕜 := 𝕜) (k + j) a b) c =
      ∑ᶠ j : ℕ, ((-1 : 𝕜) ^ j * ((Ring.choose k j : ℤ) : 𝕜)) •
        (prod (𝕜 := 𝕜) (m + k - j) a (prod (𝕜 := 𝕜) (n + j) b c) -
          (((k.negOnePow : ℤ) : 𝕜) * Parity.koszulSign 𝕜 p q) •
            prod (𝕜 := 𝕜) (n + k - j) b (prod (𝕜 := 𝕜) (m + j) a c)) := by
  have h := borcherds (𝕜 := 𝕜) c m n k ha hb
  simp only [finiteSum_eq_finsum, genChoose_intCast, intSign_eq_negOnePow] at h
  exact h

/-- **The Borcherds identity of an even vertex algebra in the notions of Mathlib**: for all `a`, `b`, `c` and all
integers `m`, `n`, `k`,

    ∑ᶠ j, C(m, j) (a₍ₖ₊ⱼ₎b)₍ₘ₊ₙ₋ⱼ₎c = ∑ᶠ j, (-1)^j C(k, j) (a₍ₘ₊ₖ₋ⱼ₎(b₍ₙ₊ⱼ₎c) - (-1)^k b₍ₙ₊ₖ₋ⱼ₎(a₍ₘ₊ⱼ₎c)). -/
theorem VertexAlgebra.borcherds_mathlib [VertexAlgebra 𝕜 V] (a b c : V) (m n k : ℤ) :
    ∑ᶠ j : ℕ, ((Ring.choose m j : ℤ) : 𝕜) • prod (𝕜 := 𝕜) (m + n - j) (prod (𝕜 := 𝕜) (k + j) a b) c =
      ∑ᶠ j : ℕ, ((-1 : 𝕜) ^ j * ((Ring.choose k j : ℤ) : 𝕜)) •
        (prod (𝕜 := 𝕜) (m + k - j) a (prod (𝕜 := 𝕜) (n + j) b c) -
          ((k.negOnePow : ℤ) : 𝕜) • prod (𝕜 := 𝕜) (n + k - j) b (prod (𝕜 := 𝕜) (m + j) a c)) := by
  have h := Foundation.borcherds_mathlib (𝕜 := 𝕜) c m n k (VertexAlgebra.proj_even_eq a)
    (VertexAlgebra.proj_even_eq b)
  simpa only [Parity.koszulSign_even_left, mul_one] using h

end Borcherds

/-! ### Modes and vertex operators -/

section VertexOperator

variable {𝕜 V : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] [AddCommGroup V] [Module 𝕜 V] [VertexSuperAlgebra 𝕜 V]

/-- The mode `a₍ₙ₎` of a vector `a`: the operator `b ↦ a₍ₙ₎b` on `V`. It is the coefficient of `z^{-n-1}` in the
vertex operator `Y(a, z)`. -/
def mode (a : V) (n : ℤ) : Module.End 𝕜 V := prod n a

/-- The mode `a₍ₙ₎` applied to `b` is the product `a₍ₙ₎b`. -/
@[simp] theorem mode_apply (a b : V) (n : ℤ) : mode (𝕜 := 𝕜) a n b = prod (𝕜 := 𝕜) n a b := rfl

/-- For fixed `a` and `b`, the vectors `a₍₋ₖ₋₁₎b` vanish for all small integers `k`: the coefficients of the Laurent
series `Y(a, z)b` are bounded below. -/
theorem bddBelow_support_prod (a b : V) :
    BddBelow (Function.support fun k : ℤ => prod (𝕜 := 𝕜) (-k - 1) a b) := by
  obtain ⟨N, hN⟩ := truncation (𝕜 := 𝕜) a b
  refine ⟨-(N : ℤ), fun k hk => ?_⟩
  by_contra h
  exact hk (hN _ (by omega))

variable (𝕜) in
/-- The vertex operator `Y(a, z) = ∑ₙ a₍ₙ₎ z^{-n-1}` of `a`, as a vertex operator in the sense of Mathlib: a linear
map from `V` to Laurent series with coefficients in `V`. Its coefficient at `z^k` is `a₍₋ₖ₋₁₎`. -/
def Y : V →ₗ[𝕜] VertexOperator 𝕜 V where
  toFun a := VertexOperator.of_coeff (fun k => prod (-k - 1) a) (bddBelow_support_prod a)
  map_add' a b := HVertexOperator.coeff_inj (by
    rw [map_add]
    funext k
    exact map_add (prod (𝕜 := 𝕜) (-k - 1)) a b)
  map_smul' c a := HVertexOperator.coeff_inj (by
    rw [map_smul]
    funext k
    exact map_smul (prod (𝕜 := 𝕜) (-k - 1)) c a)

/-- The coefficient of `z^k` in `Y(a, z)` is `a₍₋ₖ₋₁₎`. -/
theorem coeff_Y (a : V) (k : ℤ) : HVertexOperator.coeff (Y 𝕜 a) k = prod (𝕜 := 𝕜) (-k - 1) a := rfl

/-- The coefficient of `z^{-n-1}` in `Y(a, z)`, written `(Y a)[[n]]` in Mathlib, is the mode `a₍ₙ₎`. -/
@[simp] theorem ncoeff_Y (a : V) (n : ℤ) : (Y 𝕜 a)[[n]] = mode a n := by
  rw [VertexOperator.ncoeff_apply, coeff_Y, mode, show -(-n - 1) - 1 = n by ring]

/-- The coefficient `(Y a)[[n]]` applied to `b` is the product `a₍ₙ₎b`. -/
theorem ncoeff_Y_apply (a b : V) (n : ℤ) : ((Y 𝕜 a)[[n]]) b = prod (𝕜 := 𝕜) n a b := by
  rw [ncoeff_Y, mode_apply]

/-- `Y` of the vacuum is the identity field: its only nonzero coefficient is `𝟙₍₋₁₎ = 1`. -/
theorem ncoeff_Y_vac (n : ℤ) : (Y 𝕜 (vac (𝕜 := 𝕜) : V))[[n]] = if n = -1 then 1 else 0 := by
  ext b
  rw [ncoeff_Y_apply]
  split
  · rename_i h
    rw [h, vac_neg_one, one_apply_eq_self]
  · rename_i h
    rw [vac_prod_ne n b h, LinearMap.zero_apply]

/-- A vector is determined by its vertex operator: `a = a₍₋₁₎𝟙`. -/
theorem Y_injective : Function.Injective (Y 𝕜 (V := V)) := by
  intro a b h
  have h' := congrArg (fun A : VertexOperator 𝕜 V => (A[[-1]]) (vac (𝕜 := 𝕜) : V)) h
  simpa only [ncoeff_Y_apply, prod_vac_neg_one] using h'

/-- Translation in modes: `(Ta)₍ₙ₎ = -n a₍ₙ₋₁₎`, so the coefficients of `Y(Ta, z)` are those of the derivative
`∂_z Y(a, z)`. -/
theorem ncoeff_Y_T (a : V) (n : ℤ) : (Y 𝕜 (T (𝕜 := 𝕜) a))[[n]] = -(n : 𝕜) • (Y 𝕜 a)[[n - 1]] := by
  ext b
  rw [ncoeff_Y_apply, LinearMap.smul_apply, ncoeff_Y_apply, prod_T_left]

end VertexOperator

end W1Infinity.Foundation
