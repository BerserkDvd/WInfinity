module

public import VertexAlgebraTools.DifferentialOperators.SpinHamiltonians

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Particles with spins in the fundamental representation and in its dual

In `VertexAlgebraTools.DifferentialOperators.SpinHamiltonians` the Hamiltonian
`H = ∑ᵢ mᵢ ∂ᵢ² - ∑_{i,j} q_{ij}² (w_{ij} + ε ω_{ij})` of particles with spin commutes with the first-order operator
`Q^{ab}` if an identity holds for the spins at every pair of points. This file proves the identity for particles of two
kinds. Let `I` have `K` elements. The spin of a particle is

* *fundamental* (`IsFundamental`): `e_ab e_cd = δ_bc e_ad` and `∑ₐ e_aa = 1`, as for the matrix units of size `K`, or
* *dual* (`IsDual`): `e_ab e_cd = -δ_ad e_cb` and `∑ₐ e_aa = -1`, as for the matrices `-E_ba`.

For two particles of one kind, `ω_{ij}` exchanges the spins. For two particles of different kinds `-ω_{ij}/K` is the
projection to the invariant in the tensor product of the two representations.

**Theorem** (`commute_spinHamiltonianOf_of_kinds`). Let all fundamental particles have the mass `μ` and all dual
particles the mass `ν`, where `μ + ν + Kε = 0`. Let `w_{ij} = 0` for particles of different kinds, and let
`mᵢ w_{ij} = ε²` for particles of the same kind (`IsTwoKinds`). Then `H` commutes with `Q^{ab}` for `a ≠ b`.

If there is only one kind of particles, there is no condition on the mass.

*Sources.* For one kind of particles the theorem is (10) in D. Bernard, K. Hikami and M. Wadati, arXiv:hep-th/9412194v1.
It goes back to D. Bernard, M. Gaudin, F. D. M. Haldane and V. Pasquier, arXiv:hep-th/9301084, and to K. Hikami and
M. Wadati, J. Phys. Soc. Jpn. 62 (1993) 4203.
Hamiltonians for two types of particles with spin are in M. Feigin, M. Vasilev and M. Vrabec, arXiv:2509.14099v2,
(3.12), for special values of the coupling constant. For all masses with `μ + ν + Kε = 0` the theorem can be obtained
from D. Gaiotto, M. Rapčák and Y. Zhou, arXiv:2309.16929v3: from the relation (A2), the representations (2.23) and
(2.33), and the coproduct in Proposition 5.0.2.
-/

@[expose] public section

namespace VertexAlgebraTools

variable {R A ι I : Type*} [CommRing R] [Ring A] [Algebra R A] [Fintype I] [DecidableEq I]

/-- **The fundamental representation** at the point `i`: `e_ab e_cd = δ_bc e_ad`, and `∑ₐ e_aa = 1`. -/
structure IsFundamental (e : ι → I → I → A) (i : ι) : Prop where
  /-- The product of two matrix units. -/
  mul : ∀ a b c c', e i a b * e i c c' = if b = c then e i a c' else 0
  /-- The identity matrix acts as the identity. -/
  sum : ∑ a, e i a a = 1

/-- **The dual of the fundamental representation** at the point `i`: `e_ab e_cd = -δ_ad e_cb`, and `∑ₐ e_aa = -1`. -/
structure IsDual (e : ι → I → I → A) (i : ι) : Prop where
  /-- The product of two matrix units. -/
  mul : ∀ a b c c', e i a b * e i c c' = if a = c' then -e i c b else 0
  /-- The identity matrix acts as `-1`. -/
  sum : ∑ a, e i a a = -1

/-- The commutators of the matrix units in the fundamental representation. -/
theorem IsFundamental.bracket {e : ι → I → I → A} {i : ι} (hi : IsFundamental e i) (a b c c' : I) :
    e i a b * e i c c' =
      e i c c' * e i a b + (if b = c then e i a c' else 0) - if a = c' then e i c b else 0 := by
  rw [hi.mul, hi.mul, if_congr (eq_comm (a := c')) rfl rfl]; abel

/-- The commutators of the matrix units in the dual representation. -/
theorem IsDual.bracket {e : ι → I → I → A} {i : ι} (hi : IsDual e i) (a b c c' : I) : e i a b * e i c c' =
    e i c c' * e i a b + (if b = c then e i a c' else 0) - if a = c' then e i c b else 0 := by
  rw [hi.mul, hi.mul, if_congr (eq_comm (a := c)) rfl rfl]
  split_ifs <;> abel

/-- **The masses and the couplings of particles of two kinds**, for `K` states of a spin. Particles of the same kind
have the same mass, and `mᵢ w_{ij} = ε²`. For particles of different kinds `mᵢ + mⱼ + Kε = 0` and `w_{ij} = 0`. -/
structure IsTwoKinds (K : R) (s : ι → Bool) (m : ι → R) (ε : R) (w : ι → ι → R) : Prop where
  /-- Particles of the same kind have the same mass. -/
  mass_eq : ∀ i j, s i = s j → m i = m j
  /-- The coupling of two particles of the same kind. -/
  coupling : ∀ i j, s i = s j → m i * w i j = ε ^ 2
  /-- The masses of particles of different kinds. -/
  mass_add : ∀ i j, s i ≠ s j → m i + m j + K * ε = 0
  /-- The coupling of two particles of different kinds. -/
  coupling_of_ne : ∀ i j, s i ≠ s j → w i j = 0

namespace IsSpinSystem

variable {d : ι → A} {q : ι → ι → A} {e : ι → I → I → A} (h : IsSpinSystem d q e) {i j : ι} (hij : i ≠ j)

/-! ### Products of a spin with the invariant of two spins -/

/-- `e_ab^{(i)} ω_{ij} = B_{ij}^{ab}` if the spin at `i` is fundamental. -/
theorem _root_.VertexAlgebraTools.IsFundamental.mul_casimir (hi : IsFundamental e i) (j : ι) (a b : I) :
    e i a b * casimir e i j = spinPairProd e a b i j := by
  simp only [casimir, spinPairProd, Finset.mul_sum, ← mul_assoc, hi.mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- `e_ab^{(i)} ω_{ij} = -B_{ji}^{ab}` if the spin at `i` is dual. -/
theorem _root_.VertexAlgebraTools.IsDual.mul_casimir (hi : IsDual e i) (j : ι) (a b : I) :
    e i a b * casimir e i j = -∑ c, e i c b * e j a c := by
  simp only [casimir, Finset.mul_sum, ← mul_assoc, hi.mul, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, neg_mul, Finset.sum_neg_distrib]

include h hij

/-- `ω_{ij} e_ab^{(i)}` for a fundamental spin at `i`. -/
theorem casimir_mul_of_isFundamental (hi : IsFundamental e i) (a b : I) :
    casimir e i j * e i a b = spinPairProd e a b j i := by
  have h1 := h.mul_casimir_left hij a b
  rw [hi.mul_casimir, pairBracket] at h1
  linear_combination (norm := abel) -h1

/-- `ω_{ij} e_ab^{(i)}` for a dual spin at `i`. -/
theorem casimir_mul_of_isDual (hi : IsDual e i) (a b : I) : casimir e i j * e i a b = -spinPairProd e a b i j := by
  have h1 := h.mul_casimir_left hij a b
  have h2 : ∑ c, e i c b * e j a c = spinPairProd e a b j i := Finset.sum_congr rfl fun c _ => (h.comm hij c b a c).eq
  rw [hi.mul_casimir, h2, pairBracket] at h1
  linear_combination (norm := abel) -h1

/-! ### The square of the invariant -/

omit [DecidableEq I] h hij in
/-- The product with `ω_{ij}` as a sum. -/
private theorem mul_casimir_eq_sum (x : A) : x * casimir e i j = ∑ a, ∑ b, x * e i a b * e j b a := by
  simp only [casimir, Finset.mul_sum, mul_assoc]

/-- `ω_{ij}² = 1` for two fundamental spins. -/
theorem casimir_sq_of_isFundamental (hi : IsFundamental e i) (hj : IsFundamental e j) :
    casimir e i j * casimir e i j = 1 := by
  have h1 (a b : I) : casimir e i j * e i a b * e j b a = e j a a * e i b b := by
    rw [h.casimir_mul_of_isFundamental hij hi, spinPairProd, Finset.sum_mul, Finset.sum_eq_single_of_mem b
      (Finset.mem_univ b) fun c _ hc => ?_]
    · rw [mul_assoc, (h.comm hij b b b a).eq, ← mul_assoc, hj.mul, ite_eq_left rfl]
    · rw [mul_assoc, (h.comm hij c b b a).eq, ← mul_assoc, hj.mul, ite_eq_right hc, zero_mul]
  simp only [mul_casimir_eq_sum, h1, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hi.sum, hj.sum, one_mul]

/-- `ω_{ij}² = 1` for two dual spins. -/
theorem casimir_sq_of_isDual (hi : IsDual e i) (hj : IsDual e j) : casimir e i j * casimir e i j = 1 := by
  have h1 (a b : I) : casimir e i j * e i a b * e j b a = e i a a * e j b b := by
    rw [h.casimir_mul_of_isDual hij hi, spinPairProd, neg_mul, Finset.sum_mul, Finset.sum_eq_single_of_mem a
      (Finset.mem_univ a) fun c _ hc => ?_]
    · rw [mul_assoc, hj.mul, ite_eq_left rfl, mul_neg, neg_neg]
    · rw [mul_assoc, hj.mul, ite_eq_right hc, mul_zero]
  simp only [mul_casimir_eq_sum, h1, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hi.sum, hj.sum, neg_one_mul, neg_neg]

/-- `ω_{ij}² = -K ω_{ij}` for a fundamental and a dual spin. -/
theorem casimir_sq_of_ne (hi : IsFundamental e i) (hj : IsDual e j) :
    casimir e i j * casimir e i j = -(Fintype.card I : R) • casimir e i j := by
  have h1 (a b : I) : casimir e i j * e i a b * e j b a = -∑ c, e j b c * e i c b := by
    rw [h.casimir_mul_of_isFundamental hij hi, spinPairProd, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [mul_assoc, (h.comm hij c b b a).eq, ← mul_assoc, hj.mul, ite_eq_left rfl, neg_mul]
  rw [mul_casimir_eq_sum]
  simp only [h1]
  rw [Finset.sum_const, Finset.sum_neg_distrib, ← casimir, h.casimir_swap hij, Finset.card_univ, neg_smul,
    Nat.cast_smul_eq_nsmul, smul_neg]

/-- `ω_{ij} e_ab^{(i)} ω_{ij} = 0` for `a ≠ b`, a fundamental spin at `i` and a dual spin at `j`. -/
theorem casimir_mul_mul_casimir (hi : IsFundamental e i) (hj : IsDual e j) {a b : I} (hab : a ≠ b) :
    casimir e i j * (e i a b * casimir e i j) = 0 := by
  rw [← mul_assoc, h.casimir_mul_of_isFundamental hij hi, spinPairProd, Finset.sum_mul]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [mul_assoc, hi.mul_casimir, spinPairProd, Finset.mul_sum]
  refine Finset.sum_eq_zero fun c' _ => ?_
  rw [← mul_assoc, mul_assoc (e j a c), (h.comm hij c c' c' b).eq, ← mul_assoc, hj.mul, ite_eq_right hab, zero_mul]

/-! ### The identity for the spins at two points -/

/-- **The identity for two spins of the same kind.** -/
theorem pair_identity_of_same {μ ε w : R} (hw : μ * w = ε ^ 2) {a b : I}
    (h1 : e i a b * casimir e i j = casimir e i j * e j a b) (h2 : casimir e i j * e i a b = e j a b * casimir e i j)
    (h3 : casimir e i j * casimir e i j = 1) :
    (ε * (μ + μ)) • pairBracket e a b i j +
      (2 : R) • ((μ • e j a b - μ • e i a b) * (w • 1 + ε • casimir e i j)) =
        ε ^ 2 • (casimir e i j * pairBracket e a b i j - pairBracket e a b i j * casimir e i j) := by
  have hD : pairBracket e a b i j = e i a b * casimir e i j - e j a b * casimir e i j := by
    rw [← h2, h.mul_casimir_left hij, add_sub_cancel_left]
  have h4 : casimir e i j * pairBracket e a b i j = e j a b - e i a b := by
    rw [hD, h1, ← h2, mul_sub, ← mul_assoc, ← mul_assoc, h3, one_mul, one_mul]
  have h5 : pairBracket e a b i j * casimir e i j = e i a b - e j a b := by
    rw [hD, sub_mul, mul_assoc, mul_assoc, h3, mul_one, mul_one]
  rw [h4, h5, hD, ← hw]
  simp only [mul_add, sub_mul, smul_mul_assoc, mul_smul_comm, mul_one]
  module

/-- **The identity for a fundamental spin at `i` and a dual spin at `j`.** -/
theorem pair_identity_of_ne (hi : IsFundamental e i) (hj : IsDual e j) {μ ν ε : R}
    (hμ : μ + ν + Fintype.card I * ε = 0) {a b : I} (hab : a ≠ b) :
    (ε * (μ + ν)) • pairBracket e a b i j + (2 : R) • ((ν • e j a b - μ • e i a b) * (ε • casimir e i j)) =
        ε ^ 2 • (casimir e i j * pairBracket e a b i j - pairBracket e a b i j * casimir e i j) := by
  have h0 : spinPairProd e a b i j = ∑ c, e j c b * e i a c := Finset.sum_congr rfl fun c _ => (h.comm hij a c c b).eq
  have h1 : e j a b * casimir e i j = -(e i a b * casimir e i j) := by
    rw [← h.casimir_swap hij, hj.mul_casimir, h.casimir_swap hij, hi.mul_casimir, h0]
  have hD : pairBracket e a b i j = e i a b * casimir e i j - casimir e i j * e i a b := by
    rw [h.mul_casimir_left hij, add_sub_cancel_left]
  have h2 := h.casimir_mul_mul_casimir hij hi hj hab
  have h3 := h.casimir_sq_of_ne (R := R) hij hi hj
  have h4 : casimir e i j * pairBracket e a b i j = (Fintype.card I : R) • (casimir e i j * e i a b) := by
    rw [hD, mul_sub, h2, ← mul_assoc, h3, smul_mul_assoc]; module
  have h5 : pairBracket e a b i j * casimir e i j = -(Fintype.card I : R) • (e i a b * casimir e i j) := by
    rw [hD, sub_mul, mul_assoc, mul_assoc, h2, h3, mul_smul_comm, sub_zero]
  obtain rfl : ν = -(Fintype.card I * ε) - μ := by linear_combination hμ
  rw [h4, h5, hD, mul_smul_comm, sub_mul, smul_mul_assoc, smul_mul_assoc, h1]
  module

omit hij in
/-- **The Hamiltonian for particles of two kinds commutes with the first-order operators.** The spin at `i` is
fundamental for `s i = true` and dual for `s i = false`. If the masses and couplings satisfy `IsTwoKinds`, then `H`
commutes with `Q^{ab}` for `a ≠ b`. -/
theorem commute_spinHamiltonianOf_of_kinds [Fintype ι] [DecidableEq ι] [Algebra ℚ R] (hq : IsInverseDifferences d q)
    {s : ι → Bool} (hF : ∀ i, s i = true → IsFundamental e i) (hD : ∀ i, s i = false → IsDual e i) {m : ι → R} {ε : R}
    {w : ι → ι → R} (H : IsTwoKinds (Fintype.card I : R) s m ε w) {a b : I} (hab : a ≠ b) :
    Commute (spinHamiltonianOf m ε w d q e) (spinCharge m ε d q e a b) := by
  obtain ⟨hm, hw, hm', hw'⟩ := H
  -- a fundamental spin at the first point and a dual spin at the second one
  have key (i j : ι) (hij : i ≠ j) (hi : s i = true) (hj : s j = false) : (ε * (m i + m j)) • pairBracket e a b i j +
      (2 : R) • ((m j • e j a b - m i • e i a b) * (w i j • 1 + ε • casimir e i j)) =
        ε ^ 2 • (casimir e i j * pairBracket e a b i j - pairBracket e a b i j * casimir e i j) := by
    have hs : s i ≠ s j := by rw [hi, hj]; decide
    rw [hw' i j hs, zero_smul, zero_add]
    exact h.pair_identity_of_ne hij (hF i hi) (hD j hj) (hm' i j hs) hab
  refine h.commute_spinHamiltonianOf_spinCharge hq fun i j hij => ?_
  rcases hi : s i with _ | _ <;> rcases hj : s j with _ | _
  · -- two dual spins
    have hs : s i = s j := hi.trans hj.symm
    have h1 (i j : ι) (hij : i ≠ j) (hi : IsDual e i) (hj : IsDual e j) :
        e i a b * casimir e i j = casimir e i j * e j a b := by
      rw [hi.mul_casimir, ← h.casimir_swap hij, h.casimir_mul_of_isDual hij.symm hj, spinPairProd]
      exact congrArg _ (Finset.sum_congr rfl fun c _ => (h.comm hij c b a c).eq)
    rw [← hm i j hs]
    refine h.pair_identity_of_same hij (hw i j hs) (h1 i j hij (hD i hi) (hD j hj)) ?_
      (h.casimir_sq_of_isDual hij (hD i hi) (hD j hj))
    rw [← h.casimir_swap hij, h1 j i hij.symm (hD j hj) (hD i hi)]
  · -- a dual spin at the first point: exchange the points
    have h1 := key j i hij.symm hj hi
    have hs : s i ≠ s j := by rw [hi, hj]; decide
    rw [hw' j i hs.symm, h.casimir_swap hij, pairBracket_swap] at h1
    rw [hw' i j hs, ← neg_sub (m i • e i a b), neg_mul]
    linear_combination (norm := (simp only [mul_neg, neg_mul]; module)) -h1
  · exact key i j hij hi hj
  · -- two fundamental spins
    have hs : s i = s j := hi.trans hj.symm
    have h1 (i j : ι) (hij : i ≠ j) (hi : IsFundamental e i) (hj : IsFundamental e j) :
        e i a b * casimir e i j = casimir e i j * e j a b := by
      rw [hi.mul_casimir, ← h.casimir_swap hij, h.casimir_mul_of_isFundamental hij.symm hj]
    rw [← hm i j hs]
    refine h.pair_identity_of_same hij (hw i j hs) (h1 i j hij (hF i hi) (hF j hj)) ?_
      (h.casimir_sq_of_isFundamental hij (hF i hi) (hF j hj))
    rw [← h.casimir_swap hij, h1 j i hij.symm (hF j hj) (hF i hi)]

end IsSpinSystem

end VertexAlgebraTools
