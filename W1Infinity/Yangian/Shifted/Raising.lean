module

public import W1Infinity.Foundation.RationalScalars
public import Mathlib.Algebra.Lie.OfAssociative

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases

/-!
# The relations of the algebra of M2 branes, and their reduction to a seed

The algebra `A` of M2 branes (Gaiotto–Rapčák, arXiv:2012.04118, §2; the algebra `𝖠^{(1)}` of Gaiotto–Rapčák–Zhou,
arXiv:2309.16929, §2) has generators `t_{n,m}`, `n, m ≥ 0`. This file works in an arbitrary associative algebra `B`
over a commutative `ℚ`-algebra `R` and asks when a family `u n m` of elements of `B` satisfies the relations of `A`.

## Main statements

* `M2Relations σ₂ σ₃ u`: the relations of `A` for `u n m = t_{n,m}`: the brackets
  `[t_{p,q}, t_{n,m}] = (mp - nq) t_{p+n-1,q+m-1}` for `p + q ≤ 2`, and the cubic relations for `[t₃,₀, t₀,d₊₃]`. The
  parameters are those of the affine Yangian, `σ₂ = ε₁ε₂ + ε₂ε₃ + ε₃ε₁` and `σ₃ = ε₁ε₂ε₃`. The fields are the laws
  of the rank-one algebra of Gaiotto, Rapčák and Zhou.
* `raise R E v`: the family with `u₀,ₘ = v m` and `u_{n+1,m} = [E, u_{n,m+1}] / (2(m+1))`. If `E` is the image of `t₂,₀`
  and `v m` the image of `t₀,ₘ`, this is the image of every `t_{n,m}`, because `[t₂,₀, t_{n,m+1}] = 2(m+1) t_{n+1,m}` in
  `A`.
* `M2Seed R E v`: five relations between `E` and the `v m`: `v₀`, `v₁`, `v₂` commute with all `v n`;
  `[E, u_{d,0}] = 0`; `[[E, v₂], E] = -8E`; `[[E, v₁], v_{d+1}] = 2(d+1) v_d`; `[[E, v₂], v_d] = 4d v_d`.
* `M2Seed.low`: **the seed implies all relations `[t_{p,q}, t_{n,m}] = (mp - nq) t_{p+n-1,q+m-1}`, `p + q ≤ 2`,**
  for the family `raise R E v`.
* `M2Seed.relations`: the seed and the cubic relations give `M2Relations`.

## Proof

The elements `u₀,₀, u₀,₁, u₀,₂` are the `v q`, `q ≤ 2`, and `u₁,₀, u₁,₁, u₂,₀` are brackets of `E` with them. The
relation at `(2, 0)` is the definition of the family and the field `top`. The other five are proved by induction on `n`.
The case `n = 0` is in the seed. The step writes `u_{n+1,m}` as `[E, u_{n,m+1}] / (2(m+1))` and uses the Jacobi identity
`[u_{p,q}, [E, x]] = [[u_{p,q}, E], x] + [E, [u_{p,q}, x]]`, where `[u_{p,q}, E]` is a multiple of an element with
`p + q ≤ 2` (`[u₁,₁, E] = -2E` comes from `[[E, v₂], E] = -8E`). The coefficients match because of the identity
`(-2q((m+1)(p+1) - n(q-1)) + 2(q+m)((m+1)p - nq)) / (2(m+1)) = mp - (n+1)q`. Finally `u₂,₀ = E`
(`raise_two_zero_of`): `8 u₂,₀ = [E, [E, v₂]] = -[[E, v₂], E] = 8E`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.Shifted

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type*} [CommRing R] [Algebra ℚ R] {B : Type*} [Ring B] [Algebra R B]

/-- **The relations of the algebra of M2 branes** for elements `u n m = t_{n,m}` of an associative algebra, with the
parameters `σ₂ = ε₁ε₂ + ε₂ε₃ + ε₃ε₁` and `σ₃ = ε₁ε₂ε₃` of the affine Yangian. The fields are the laws of the
rank-one algebra of Gaiotto, Rapčák and Zhou, with the same `σ₂`; (2.3) of Gaiotto and Rapčák has the opposite sign. -/
structure M2Relations (σ₂ σ₃ : R) (u : ℕ → ℕ → B) : Prop where
  /-- `[t_{p,q}, t_{n,m}] = (mp - nq) t_{p+n-1,q+m-1}` for `p + q ≤ 2` (natural subtraction: where an index would be
  negative, the coefficient vanishes). -/
  low : ∀ p q, p + q ≤ 2 → ∀ n m, ⁅u p q, u n m⁆ = ((m : R) * p - (n : R) * q) • u (p + n - 1) (q + m - 1)
  /-- The cubic relations: `[t₃,₀, t₀,d₊₃] = 3(d+3) t₂,d₊₂ - ¼(d+3)(d+2)(d+1) σ₂ t₀,d
  + (3/2) σ₃ ∑_{m=0}^{d} (m+1)(d+1-m) t₀,ₘ t₀,d₋ₘ`. -/
  cubic : ∀ d : ℕ, ⁅u 3 0, u 0 (d + 3)⁆ = (3 * ((d : R) + 3)) • u 2 (d + 2) +
    (-(((d : R) + 3) * (d + 2) * (d + 1) * algebraMap ℚ R (1 / 4) * σ₂) • u 0 d +
      (algebraMap ℚ R (3 / 2) * σ₃) • ∑ m ∈ Finset.range (d + 1),
        (((m : R) + 1) * ((d : R) + 1 - m)) • (u 0 m * u 0 (d - m)))

variable (R) in
/-- The family obtained by raising: `u₀,ₘ = v m` and `u_{n+1,m} = [E, u_{n,m+1}] / (2(m+1))`. -/
def raise (E : B) (v : ℕ → B) : ℕ → ℕ → B
  | 0, m => v m
  | n + 1, m => ratInv R (2 * (m + 1)) • ⁅E, raise E v n (m + 1)⁆

variable (R) in
/-- **The seed**: five relations between `E` (the image of `t₂,₀`) and the `v m` (the images of `t₀,ₘ`). -/
structure M2Seed (E : B) (v : ℕ → B) : Prop where
  /-- `v₀`, `v₁`, `v₂` commute with all `v n`. -/
  comm : ∀ q, q ≤ 2 → ∀ n, ⁅v q, v n⁆ = 0
  /-- `[E, u_{d,0}] = 0`, that is `ad_E^{d+1} v_d = 0`. -/
  top : ∀ d, ⁅E, raise R E v d 0⁆ = 0
  /-- `[[E, v₂], E] = -8E`. -/
  weight_E : ⁅⁅E, v 2⁆, E⁆ = -((8 : R) • E)
  /-- `[[E, v₁], v_{d+1}] = 2(d+1) v_d`. -/
  shift : ∀ d, ⁅⁅E, v 1⁆, v (d + 1)⁆ = (2 * ((d : R) + 1)) • v d
  /-- `[[E, v₂], v_d] = 4d v_d`. -/
  weight : ∀ d, ⁅⁅E, v 2⁆, v d⁆ = (4 * (d : R)) • v d

section Raise

variable {E : B} {v : ℕ → B}

/-- The first column of the family is the sequence `v`: `raise R E v 0 m = v m`. -/
theorem raise_zero (m : ℕ) : raise R E v 0 m = v m := rfl

/-- A nonzero natural number can be cancelled in a module over a `ℚ`-algebra: `n x = n y` implies `x = y`. -/
theorem eq_of_natCast_smul_eq {M : Type*} [AddCommGroup M] [Module R M] {n : ℕ} (hn : n ≠ 0)
    {x y : M} (h : (n : R) • x = (n : R) • y) : x = y :=
  sub_eq_zero.mp (eq_zero_of_natCast_smul (R := R) hn (by rw [smul_sub, h, sub_self]))

/-- `2(m+1) · 1/(2(m+1)) = 1`. -/
theorem two_mul_ratInv (m : ℕ) : (2 * ((m : R) + 1)) * ratInv R (2 * (m + 1)) = 1 := by
  rw [ratInv, show (2 * ((m : R) + 1)) = algebraMap ℚ R ((2 * (m + 1) : ℕ) : ℚ) by
    rw [map_natCast]; push_cast; ring, ← map_mul, mul_inv_cancel₀ (by positivity), map_one]

/-- **Raising**: `[E, u_{n,m+1}] = 2(m+1) u_{n+1,m}`. -/
theorem lie_raise (n m : ℕ) : ⁅E, raise R E v n (m + 1)⁆ = (2 * ((m : R) + 1)) • raise R E v (n + 1) m := by
  rw [raise, smul_smul, two_mul_ratInv, one_smul]

/-- `2(m+1) u_{n+1,m} = [E, u_{n,m+1}]`, with the factor as a natural number. -/
theorem nat_smul_raise (n m : ℕ) :
    ((2 * (m + 1) : ℕ) : R) • raise R E v (n + 1) m = ⁅E, raise R E v n (m + 1)⁆ := by
  rw [lie_raise]; push_cast; rfl

/-- `u₂,₀ = E` if `[[E, v₂], E] = -8E`. -/
theorem raise_two_zero_of (hw : ⁅⁅E, v 2⁆, E⁆ = -((8 : R) • E)) : raise R E v 2 0 = E := by
  -- `8 u₂,₀ = [E, [E, v₂]] = -[[E, v₂], E] = 8E`
  refine eq_of_natCast_smul_eq (R := R) (n := 8) (by norm_num) ?_
  have h1 := nat_smul_raise (R := R) (E := E) (v := v) 1 0
  have h2 := nat_smul_raise (R := R) (E := E) (v := v) 0 1
  have h3 : ((8 : ℕ) : R) • raise R E v 2 0 = ⁅E, ⁅E, v 2⁆⁆ := by
    rw [← raise_zero (R := R) (E := E) (v := v) 2, ← h2, lie_smul, ← h1, smul_smul]
    norm_num
  rw [h3, ← lie_skew, hw, neg_neg]
  norm_num

variable (h : M2Seed R E v)
include h

/-- `u₂,₀ = E`. -/
theorem M2Seed.raise_two_zero : raise R E v 2 0 = E := raise_two_zero_of h.weight_E

/-- `[u₀,₀, E] = 0`. -/
theorem M2Seed.lie_E_zero_zero : ⁅raise R E v 0 0, E⁆ = 0 := by
  rw [← lie_skew, h.top 0, neg_zero]

/-- `[u₁,₀, E] = 0`. -/
theorem M2Seed.lie_E_one_zero : ⁅raise R E v 1 0, E⁆ = 0 := by
  rw [← lie_skew, h.top 1, neg_zero]

/-- `[u₁,₁, E] = -2E`. -/
theorem M2Seed.lie_E_one_one : ⁅raise R E v 1 1, E⁆ = -((2 : R) • E) := by
  refine eq_of_natCast_smul_eq (R := R) (n := 4) (by norm_num) ?_
  have h2 := nat_smul_raise (R := R) (E := E) (v := v) 0 1
  rw [← smul_lie, show ((4 : ℕ) : R) = ((2 * (1 + 1) : ℕ) : R) by norm_num, h2, raise_zero, h.weight_E]
  module

/-- **`(2, 0)`**: `[u₂,₀, u_{n,m}] = 2m u_{n+1,m-1}`. -/
theorem M2Seed.low_two_zero (n m : ℕ) :
    ⁅raise R E v 2 0, raise R E v n m⁆ = (2 * (m : R)) • raise R E v (n + 1) (m - 1) := by
  rw [h.raise_two_zero]
  cases m with
  | zero => rw [h.top, Nat.cast_zero, mul_zero, zero_smul]
  | succ m => rw [lie_raise, Nat.add_sub_cancel]; push_cast; rfl

/-- **`(0, 0)`**: `u₀,₀` is central in the family. -/
theorem M2Seed.low_zero_zero (n m : ℕ) : ⁅raise R E v 0 0, raise R E v n m⁆ = 0 := by
  induction n generalizing m with
  | zero => exact h.comm 0 (by norm_num) m
  | succ n ih =>
    refine eq_of_natCast_smul_eq (R := R) (n := 2 * (m + 1)) (by omega) ?_
    rw [← lie_smul, nat_smul_raise, leibniz_lie, h.lie_E_zero_zero, zero_lie, ih, lie_zero, add_zero, smul_zero]

/-- **`(1, 0)`**: `[u₁,₀, u_{n,m}] = m u_{n,m-1}`. -/
theorem M2Seed.low_one_zero (n m : ℕ) :
    ⁅raise R E v 1 0, raise R E v n m⁆ = (m : R) • raise R E v n (m - 1) := by
  have h1 := nat_smul_raise (R := R) (E := E) (v := v) 0 0
  induction n generalizing m with
  | zero =>
    refine eq_of_natCast_smul_eq (R := R) (n := 2 * (0 + 1)) (by omega) ?_
    rw [← smul_lie, h1, raise_zero, raise_zero, raise_zero]
    cases m with
    | zero =>
      -- `[[E, v₁], v₀] = [E, [v₁, v₀]] - [v₁, [E, v₀]] = 0`
      rw [lie_lie, h.comm 1 (by norm_num), lie_zero, ← raise_zero (R := R) (E := E) (v := v) 0, h.top 0, lie_zero,
        sub_zero, Nat.cast_zero, zero_smul, smul_zero]
    | succ m =>
      rw [h.shift, Nat.add_sub_cancel, smul_smul]
      push_cast
      ring_nf
  | succ n ih =>
    refine eq_of_natCast_smul_eq (R := R) (n := 2 * (m + 1)) (by omega) ?_
    rw [← lie_smul, nat_smul_raise, leibniz_lie, h.lie_E_one_zero, zero_lie, zero_add, ih, lie_smul]
    cases m with
    | zero => rw [h.top, smul_zero, Nat.cast_zero, zero_smul, smul_zero]
    | succ m =>
      rw [Nat.add_sub_cancel, Nat.add_sub_cancel, lie_raise, smul_smul, smul_smul]
      push_cast
      ring_nf

/-- **`(1, 1)`**: `[u₁,₁, u_{n,m}] = (m - n) u_{n,m}`. -/
theorem M2Seed.low_one_one (n m : ℕ) :
    ⁅raise R E v 1 1, raise R E v n m⁆ = ((m : R) - n) • raise R E v n m := by
  induction n generalizing m with
  | zero =>
    -- `4 [u₁,₁, v_m] = [[E, v₂], v_m] = 4m v_m`
    refine eq_of_natCast_smul_eq (R := R) (n := 2 * (1 + 1)) (by omega) ?_
    rw [← smul_lie, nat_smul_raise, raise_zero, raise_zero, h.weight, smul_smul]
    push_cast
    ring_nf
  | succ n ih =>
    refine eq_of_natCast_smul_eq (R := R) (n := 2 * (m + 1)) (by omega) ?_
    rw [← lie_smul, nat_smul_raise, leibniz_lie, h.lie_E_one_one, neg_lie, smul_lie, ih, lie_smul, smul_comm,
      ← nat_smul_raise]
    push_cast
    module

/-- **`(0, 1)`**: `[u₀,₁, u_{n,m}] = -n u_{n-1,m}`. -/
theorem M2Seed.low_zero_one (n m : ℕ) :
    ⁅raise R E v 0 1, raise R E v n m⁆ = (-(n : R)) • raise R E v (n - 1) m := by
  induction n generalizing m with
  | zero => rw [raise_zero, raise_zero, h.comm 1 (by norm_num), Nat.cast_zero, neg_zero, zero_smul]
  | succ n ih =>
    refine eq_of_natCast_smul_eq (R := R) (n := 2 * (m + 1)) (by omega) ?_
    have h1 := nat_smul_raise (R := R) (E := E) (v := v) 0 0
    -- `[u₀,₁, E] = -2 u₁,₀`
    have hE : ⁅raise R E v 0 1, E⁆ = -((2 : R) • raise R E v 1 0) := by
      rw [← lie_skew, ← h1]; norm_num
    rw [← lie_smul, nat_smul_raise, leibniz_lie, hE, neg_lie, smul_lie, h.low_one_zero, ih, lie_smul,
      Nat.add_sub_cancel, Nat.add_sub_cancel]
    cases n with
    | zero => rw [Nat.cast_zero, neg_zero, zero_smul, add_zero]; push_cast; module
    | succ n =>
      rw [Nat.add_sub_cancel, lie_raise]
      push_cast
      module

/-- **`(0, 2)`**: `[u₀,₂, u_{n,m}] = -2n u_{n-1,m+1}`. -/
theorem M2Seed.low_zero_two (n m : ℕ) :
    ⁅raise R E v 0 2, raise R E v n m⁆ = (-(2 * (n : R))) • raise R E v (n - 1) (m + 1) := by
  induction n generalizing m with
  | zero => rw [raise_zero, raise_zero, h.comm 2 (by norm_num), Nat.cast_zero, mul_zero, neg_zero, zero_smul]
  | succ n ih =>
    refine eq_of_natCast_smul_eq (R := R) (n := 2 * (m + 1)) (by omega) ?_
    have h2 := nat_smul_raise (R := R) (E := E) (v := v) 0 1
    -- `[u₀,₂, E] = -4 u₁,₁`
    have hE : ⁅raise R E v 0 2, E⁆ = -((4 : R) • raise R E v 1 1) := by
      rw [← lie_skew, ← h2]; norm_num
    rw [← lie_smul, nat_smul_raise, leibniz_lie, hE, neg_lie, smul_lie, h.low_one_one, ih, lie_smul,
      Nat.add_sub_cancel]
    cases n with
    | zero => rw [Nat.cast_zero, mul_zero, neg_zero, zero_smul, add_zero]; push_cast; module
    | succ n =>
      rw [Nat.add_sub_cancel, lie_raise]
      push_cast
      module

/-- **The reduction**: the seed implies all relations `[t_{p,q}, t_{n,m}] = (mp - nq) t_{p+n-1,q+m-1}`, `p + q ≤ 2`,
for the family obtained by raising. -/
theorem M2Seed.low (p q : ℕ) (hpq : p + q ≤ 2) (n m : ℕ) :
    ⁅raise R E v p q, raise R E v n m⁆ = ((m : R) * p - (n : R) * q) • raise R E v (p + n - 1) (q + m - 1) := by
  have hp : p ≤ 2 := by omega
  have hq : q ≤ 2 - p := by omega
  interval_cases p <;> interval_cases q <;> simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, mul_zero,
    mul_one, sub_zero, zero_sub, sub_self, zero_smul] <;> try omega
  · exact h.low_zero_zero n m
  · rw [h.low_zero_one, show 0 + n - 1 = n - 1 by omega, show 1 + m - 1 = m by omega]
  · rw [h.low_zero_two, show 0 + n - 1 = n - 1 by omega, show 2 + m - 1 = m + 1 by omega]; ring_nf
  · rw [h.low_one_zero, show 1 + n - 1 = n by omega, show 0 + m - 1 = m - 1 by omega]
  · rw [h.low_one_one, show 1 + n - 1 = n by omega, show 1 + m - 1 = m by omega]
  · rw [h.low_two_zero, show 2 + n - 1 = n + 1 by omega, show 0 + m - 1 = m - 1 by omega]; ring_nf

omit h in
/-- **The seed and the cubic relations give all relations of the algebra of M2 branes** for the family obtained by
raising. -/
theorem M2Seed.relations {σ₂ σ₃ : R} (h : M2Seed R E v) (hc : ∀ d : ℕ, ⁅raise R E v 3 0, v (d + 3)⁆ =
    (3 * ((d : R) + 3)) • raise R E v 2 (d + 2) +
      (-(((d : R) + 3) * (d + 2) * (d + 1) * algebraMap ℚ R (1 / 4) * σ₂) • v d +
        (algebraMap ℚ R (3 / 2) * σ₃) • ∑ m ∈ Finset.range (d + 1),
          (((m : R) + 1) * ((d : R) + 1 - m)) • (v m * v (d - m)))) :
    M2Relations σ₂ σ₃ (raise R E v) :=
  ⟨h.low, hc⟩

end Raise

end W1Infinity.Yangian.Shifted
