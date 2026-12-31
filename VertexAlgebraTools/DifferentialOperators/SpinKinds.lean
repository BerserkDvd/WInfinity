module

public import VertexAlgebraTools.DifferentialOperators.SpinHamiltonians

import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Particles with spins in the fundamental representation and in its dual

In `VertexAlgebraTools.DifferentialOperators.SpinHamiltonians` the Hamiltonian
`H = ∑ᵢ mᵢ ∂ᵢ² - ∑_{i,j} q_{ij}² (w_{ij} + ε Ω_{ij})` of particles with spin commutes with the first-order operator
`Q^{ab}` if an identity holds for the spins at every pair of points. This file proves the identity for particles of two
kinds.

**The general theorem.** Suppose that for two particles of one kind `Ω_{ij}` exchanges the spins, that is,

`Ω_{ij}² = 1` and `e_ab^{(i)} Ω_{ij} = Ω_{ij} e_ab^{(j)}` (`IsSpinExchange`),

and that for two particles of different kinds it is a contraction with a number `κ`, that is,

`Ω_{ij}² = -κ Ω_{ij}`, `(e_ab^{(i)} + e_ab^{(j)}) Ω_{ij} = 0`, and `Ω_{ij} e_ab^{(i)} Ω_{ij} = 0` for `a ≠ b`
(`IsSpinContraction`).

Let all particles of the first kind have the mass `μ` and all particles of the second kind the mass `ν`, where
`μ + ν + κε = 0`. Let `w_{ij} = 0` for particles of different kinds, and let `mᵢ w_{ij} = ε²` for particles of the same
kind (`IsTwoKinds`). Then `H` commutes with `Q^{ab}` for `a ≠ b`
(`IsInvariantPairing.commute_invariantHamiltonian_of_kinds`). If there is only one kind of particles, there is no
condition on the mass.

**The two representations.** Let the elements `a` of `I` have the parities `|a| = p a`. The spin of a particle is

* *fundamental* (`IsSuperFundamental p`): `e_ab e_cd = δ_bc σ(a,b,c) e_ad` and `∑ₐ (-1)^{|a|} e_aa = 1`, or
* *dual* (`IsSuperDual p`): `e_ab e_cd = -δ_ad σ(a,b,c) e_cb` and `∑ₐ (-1)^{|a|} e_aa = -1`,

with the sign `σ(a,b,c) = (-1)^{|a||b| + |b||c| + |c||a|}` (`triSign`). In terms of matrix units `E_ab` these are the
relations of `e_ab = (-1)^{|a|} E_ab` and of `e_ab = -(-1)^{|a||b|} E_ba`. Consider the invariant
`ω_{ij} = ∑_{a,b} (-1)^{|a|} e_ab^{(i)} e_ba^{(j)}`. It exchanges two spins of the same kind
(`IsSuperSpinSystem.isSpinExchange_of_kinds`), and for a fundamental and a dual spin it is a contraction, where
`κ = ∑ₐ (-1)^{|a|}` is the superdimension (`IsSuperSpinSystem.isSpinContraction_of_kinds`). So for `K₁` even and `K₂`
odd indices `H` commutes with `Q^{ab}`, `a ≠ b`, if `μ + ν + (K₁ - K₂)ε = 0`
(`IsSuperSpinSystem.commute_invariantHamiltonian_of_kinds`).

**One even and one odd index.** Let `a` be even, let `b` be odd, and let there be no other indices. Then `κ = 0`, so the
masses of the two kinds are `μ` and `-μ`, and the Hamiltonian is an anticommutator:

`Q^{ab} Q^{ba} + Q^{ba} Q^{ab} = -μ H`   (`IsSuperSpinSystem.spinCharge_anticommutator_of_kinds`).

For arbitrary masses the left side is a differential operator of second order without terms of first order
(`IsSuperSpinSystem.spinCharge_anticommutator`). *Proof.* Let `σᵢ = 1` for a fundamental and `σᵢ = -1` for a dual spin,
and let `Wᵢ = ∑ⱼ σⱼ q_{ij}`. Because of `e_aa^{(i)} - e_bb^{(i)} = σᵢ` the two operators are linear in the odd spins:
`Q^{ab} = ∑ᵢ e_ab^{(i)} (mᵢ ∂ᵢ - εWᵢ)` and `Q^{ba} = ∑ᵢ e_ba^{(i)} (mᵢ ∂ᵢ + εWᵢ)`. Odd spins at different points
anticommute, and `e_ab^{(i)} e_ba^{(i)} + e_ba^{(i)} e_ab^{(i)} = -σᵢ`. In `∑ᵢ σᵢ Wᵢ²` the terms for three different
points add up to zero, because `q_{ij} q_{jk} + q_{jk} q_{ki} + q_{ki} q_{ij} = 0`.

**Even indices.** If all indices are even, there are no signs, and `κ` is the number `K` of elements of `I`. The two
representations are those with `e_ab e_cd = δ_bc e_ad` and `∑ₐ e_aa = 1` (`IsFundamental`), as for the matrix units of
size `K`, and with `e_ab e_cd = -δ_ad e_cb` and `∑ₐ e_aa = -1` (`IsDual`), as for the matrices `-E_ba`. For two
particles of different kinds `-ω_{ij}/K` is the projection to the invariant in the tensor product of the two
representations. The theorem is `IsSpinSystem.commute_spinHamiltonianOf_of_kinds`.

*Sources.* For one kind of particles and even indices the theorem is (10) in D. Bernard, K. Hikami and M. Wadati,
arXiv:hep-th/9412194v1. It goes back to D. Bernard, M. Gaudin, F. D. M. Haldane and V. Pasquier, arXiv:hep-th/9301084,
and to K. Hikami and M. Wadati, J. Phys. Soc. Jpn. 62 (1993) 4203.
Hamiltonians for two types of particles with spin are in M. Feigin, M. Vasilev and M. Vrabec, arXiv:2509.14099v2,
(3.12), for special values of the coupling constant. For all masses with `μ + ν + Kε = 0` the theorem can be obtained
from D. Gaiotto, M. Rapčák and Y. Zhou, arXiv:2309.16929v3: from the relation (A2), the representations (2.23) and
(2.33), and the coproduct in Proposition 5.0.2.
For even and odd indices and one kind of particles `H` and `Q^{ab}` are in section 4 of C. Ahn and W. M. Koo,
arXiv:hep-th/9505060, where `H` is written as a sum of anticommutators, if there are as many even as odd indices; see
also G. Ju, S. Wang and K. Wu, arXiv:q-alg/9710005, (2.1), (2.9) and (3.8).
-/

@[expose] public section

namespace VertexAlgebraTools

variable {R A ι I : Type*} [CommRing R] [Ring A] [Algebra R A]

/-! ### The identity for the spins at two points -/

/-- **An exchange of two spins**: `Ω² = 1`, and `x_ab Ω = Ω y_ab` for all `a` and `b`. -/
structure IsSpinExchange (x y : I → I → A) (Ω : A) : Prop where
  /-- The square of `Ω` is one. -/
  sq : Ω * Ω = 1
  /-- `Ω` exchanges the two spins. -/
  mul_left : ∀ a b, x a b * Ω = Ω * y a b

/-- **A contraction of two spins** with the number `κ`: `Ω² = -κ Ω`, `(x_ab + y_ab) Ω = 0` for all `a` and `b`, and
`Ω x_ab Ω = 0` for `a ≠ b`. -/
structure IsSpinContraction (κ : R) (x y : I → I → A) (Ω : A) : Prop where
  /-- The square of `Ω` is a multiple of `Ω`. -/
  sq : Ω * Ω = -κ • Ω
  /-- The product of the sum of the two spins with `Ω` is zero. -/
  mul_right : ∀ a b, y a b * Ω = -(x a b * Ω)
  /-- The products of `Ω` with the spins `x_ab`, `a ≠ b`, vanish between two factors `Ω`. -/
  mul_mul : ∀ a b, a ≠ b → Ω * (x a b * Ω) = 0

/-- `y_ab Ω = Ω x_ab` for an exchange. -/
theorem IsSpinExchange.mul_right {x y : I → I → A} {Ω : A} (h : IsSpinExchange x y Ω) (a b : I) :
    y a b * Ω = Ω * x a b := by
  rw [← one_mul (y a b * Ω), ← h.sq, mul_assoc, ← mul_assoc Ω (y a b), ← h.mul_left, mul_assoc, h.sq, mul_one]

/-- A contraction is symmetric in the two spins. -/
theorem IsSpinContraction.symm {κ : R} {x y : I → I → A} {Ω : A} (h : IsSpinContraction κ x y Ω) :
    IsSpinContraction κ y x Ω where
  sq := h.sq
  mul_right a b := by rw [h.mul_right, neg_neg]
  mul_mul a b hab := by rw [h.mul_right, mul_neg, h.mul_mul a b hab, neg_zero]

/-- The identity for two spins `x`, `y` and an exchange `Ω`, where `D = [x, Ω]`. -/
private theorem pair_identity_of_exchange {x y D Ω : A} (hD : x * Ω = Ω * x + D) (h1 : x * Ω = Ω * y)
    (h2 : Ω * x = y * Ω) (h3 : Ω * Ω = 1) {μ ε w : R} (hw : μ * w = ε ^ 2) :
    (ε * (μ + μ)) • D + (2 : R) • ((μ • y - μ • x) * (w • 1 + ε • Ω)) = ε ^ 2 • (Ω * D - D * Ω) := by
  obtain rfl : D = x * Ω - y * Ω := by rw [← h2, hD, add_sub_cancel_left]
  have h4 : Ω * (x * Ω - y * Ω) = y - x := by rw [h1, ← h2, mul_sub, ← mul_assoc, ← mul_assoc, h3, one_mul, one_mul]
  have h5 : (x * Ω - y * Ω) * Ω = x - y := by rw [sub_mul, mul_assoc, mul_assoc, h3, mul_one, mul_one]
  rw [h4, h5, ← hw]
  simp only [mul_add, sub_mul, smul_mul_assoc, mul_smul_comm, mul_one]
  module

/-- The identity for two spins `x`, `y` and a contraction `Ω`, where `D = [x, Ω]`. -/
private theorem pair_identity_of_contraction {κ : R} {x y D Ω : A} (hD : x * Ω = Ω * x + D) (h1 : y * Ω = -(x * Ω))
    (h2 : Ω * (x * Ω) = 0) (h3 : Ω * Ω = -κ • Ω) {μ ν ε : R} (hμ : μ + ν + κ * ε = 0) :
    (ε * (μ + ν)) • D + (2 : R) • ((ν • y - μ • x) * (ε • Ω)) = ε ^ 2 • (Ω * D - D * Ω) := by
  obtain rfl : D = x * Ω - Ω * x := by rw [hD, add_sub_cancel_left]
  have h4 : Ω * (x * Ω - Ω * x) = κ • (Ω * x) := by rw [mul_sub, h2, ← mul_assoc, h3, smul_mul_assoc]; module
  have h5 : (x * Ω - Ω * x) * Ω = -κ • (x * Ω) := by rw [sub_mul, mul_assoc, mul_assoc, h2, h3, mul_smul_comm, sub_zero]
  obtain rfl : ν = -(κ * ε) - μ := by linear_combination hμ
  rw [h4, h5, mul_smul_comm, sub_mul, smul_mul_assoc, smul_mul_assoc, h1]
  module

/-- **The masses and the couplings of particles of two kinds**, for a number `K`. Particles of the same kind have the
same mass, and `mᵢ w_{ij} = ε²`. For particles of different kinds `mᵢ + mⱼ + Kε = 0` and `w_{ij} = 0`. If the spins are
the fundamental representation of `𝔤𝔩(I)` and its dual, `K` is the number of elements of `I`, or the superdimension if
some of the elements are odd. -/
structure IsTwoKinds (K : R) (s : ι → Bool) (m : ι → R) (ε : R) (w : ι → ι → R) : Prop where
  /-- Particles of the same kind have the same mass. -/
  mass_eq : ∀ i j, s i = s j → m i = m j
  /-- The coupling of two particles of the same kind. -/
  coupling : ∀ i j, s i = s j → m i * w i j = ε ^ 2
  /-- The masses of particles of different kinds. -/
  mass_add : ∀ i j, s i ≠ s j → m i + m j + K * ε = 0
  /-- The coupling of two particles of different kinds. -/
  coupling_of_ne : ∀ i j, s i ≠ s j → w i j = 0

variable [Fintype I] {d : ι → A} {q : ι → ι → A} {e : ι → I → I → A}

/-- **The Hamiltonian for particles of two kinds commutes with the first-order operators.** Let `Ω_{ij}` be an exchange
of the spins at `i` and `j` if the two particles are of the same kind, and a contraction with the number `κ` if they are
of different kinds. If the masses and couplings satisfy `IsTwoKinds`, then `H` commutes with `Q^{ab}` for `a ≠ b`. -/
theorem IsInvariantPairing.commute_invariantHamiltonian_of_kinds [Fintype ι] [DecidableEq ι] [Algebra ℚ R]
    {Ω : ι → ι → A} (h : IsInvariantPairing d q e Ω) (hq : IsInverseDifferences d q) {κ : R} {s : ι → Bool}
    (hE : ∀ i j, i ≠ j → s i = s j → IsSpinExchange (e i) (e j) (Ω i j))
    (hC : ∀ i j, s i ≠ s j → IsSpinContraction κ (e i) (e j) (Ω i j)) {m : ι → R} {ε : R} {w : ι → ι → R}
    (H : IsTwoKinds κ s m ε w) {a b : I} (hab : a ≠ b) :
    Commute (invariantHamiltonian m ε w d q Ω) (spinCharge m ε d q e a b) := by
  refine h.commute_invariantHamiltonian_spinCharge hq fun i j hij => ?_
  by_cases hs : s i = s j
  · have h1 := hE i j hij hs
    rw [← H.mass_eq i j hs]
    exact pair_identity_of_exchange (h.mul_left hij a b) (h1.mul_left a b) (h1.mul_right a b).symm h1.sq
      (H.coupling i j hs)
  · have h1 := hC i j hs
    rw [H.coupling_of_ne i j hs, zero_smul, zero_add]
    exact pair_identity_of_contraction (h.mul_left hij a b) (h1.mul_right a b) (h1.mul_mul a b hab) h1.sq
      (H.mass_add i j hs)

/-! ### The two representations, for even and odd indices -/

/-- **The fundamental representation of the Lie superalgebra `𝔤𝔩(I)`** at the point `i`, for even and odd indices with
the parities `p`: `e_ab e_cd = δ_bc σ(a,b,c) e_ad`, and `∑ₐ (-1)^{|a|} e_aa = 1`. -/
structure IsSuperFundamental [DecidableEq I] (p : I → Parity) (e : ι → I → I → A) (i : ι) : Prop where
  /-- The product of two spins. -/
  mul : ∀ a b c c', e i a b * e i c c' = if b = c then triSign ℤ p a b c • e i a c' else 0
  /-- The identity matrix acts as the identity. -/
  sum : ∑ a, sgn ℤ (p a) • e i a a = 1

/-- **The dual of the fundamental representation of the Lie superalgebra `𝔤𝔩(I)`** at the point `i`, for even and odd
indices with the parities `p`: `e_ab e_cd = -δ_ad σ(a,b,c) e_cb`, and `∑ₐ (-1)^{|a|} e_aa = -1`. -/
structure IsSuperDual [DecidableEq I] (p : I → Parity) (e : ι → I → I → A) (i : ι) : Prop where
  /-- The product of two spins. -/
  mul : ∀ a b c c', e i a b * e i c c' = if a = c' then -(triSign ℤ p a b c • e i c b) else 0
  /-- The identity matrix acts as `-1`. -/
  sum : ∑ a, sgn ℤ (p a) • e i a a = -1

variable [DecidableEq I] {p : I → Parity} {i j : ι}

/-- The supercommutators of the spins in the fundamental representation. -/
theorem IsSuperFundamental.bracket (hi : IsSuperFundamental p e i) (a b c c' : I) : e i a b * e i c c' =
    Parity.koszulSign ℤ (p a + p b) (p c + p c') • (e i c c' * e i a b) +
      triSign ℤ p a b c • ((if b = c then e i a c' else 0) - if a = c' then e i c b else 0) := by
  rw [hi.mul, hi.mul]
  obtain rfl | h := eq_or_ne a c'
  · rw [ite_eq_left rfl, ite_eq_left rfl, smul_smul, triSign_self_right, ← triSign_self_outer a b,
      koszulSign_mul_triSign, smul_sub, add_sub_cancel, smul_ite, smul_zero]
  · rw [ite_eq_right h.symm, ite_eq_right h, smul_zero, zero_add, sub_zero, smul_ite, smul_zero]

/-- The supercommutators of the spins in the dual representation. -/
theorem IsSuperDual.bracket (hi : IsSuperDual p e i) (a b c c' : I) : e i a b * e i c c' =
    Parity.koszulSign ℤ (p a + p b) (p c + p c') • (e i c c' * e i a b) +
      triSign ℤ p a b c • ((if b = c then e i a c' else 0) - if a = c' then e i c b else 0) := by
  rw [hi.mul, hi.mul]
  obtain rfl | h := eq_or_ne b c
  · rw [ite_eq_left rfl, ite_eq_left rfl, smul_neg, smul_smul, triSign_rotate b, triSign_rotate c',
      koszulSign_mul_triSign]
    split_ifs <;> module
  · rw [ite_eq_right h.symm, ite_eq_right h, smul_zero, zero_add, zero_sub]
    split_ifs <;> module

/-- `e_ab^{(i)} ω_{ij} = B_{ij}^{ab}` if the spin at `i` is fundamental. -/
theorem IsSuperFundamental.mul_superCasimir (hi : IsSuperFundamental p e i) (j : ι) (a b : I) :
    e i a b * superCasimir p e i j = spinPairProd e a b i j := by
  simp only [superCasimir, spinPairProd, Finset.mul_sum, mul_smul_comm, ← mul_assoc, hi.mul, ite_mul, zero_mul,
    smul_mul_assoc]
  rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ b) fun c _ hc => by simp [hc.symm]]
  simp only [ite_true, ← Finset.smul_sum, smul_smul, triSign_self_right, sgn_mul_self, one_smul]

/-- `e_ab^{(i)} ω_{ij} = -∑_c (-1)^{(|c|+|b|)(|a|+|c|)} e_cb^{(i)} e_ac^{(j)}` if the spin at `i` is dual. -/
theorem IsSuperDual.mul_superCasimir (hi : IsSuperDual p e i) (j : ι) (a b : I) : e i a b * superCasimir p e i j =
    -∑ c, Parity.koszulSign ℤ (p c + p b) (p a + p c) • (e i c b * e j a c) := by
  have h (c : I) : sgn ℤ (p c) * triSign ℤ p a b c = Parity.koszulSign ℤ (p c + p b) (p a + p c) := by
    simp only [triSign]; cases p a <;> cases p b <;> cases p c <;> rfl
  simp only [superCasimir, spinPairProd, Finset.mul_sum, mul_smul_comm, ← mul_assoc, hi.mul, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, neg_mul, smul_mul_assoc, smul_neg, smul_smul, h,
    Finset.sum_neg_distrib]

/-! ### The invariant of two spins -/

namespace IsSuperSpinSystem

omit [DecidableEq I] in
/-- The product with `ω_{ij}` as a sum. -/
private theorem mul_superCasimir_eq_sum (x : A) :
    x * superCasimir p e i j = ∑ a, sgn ℤ (p a) • ∑ b, x * e i a b * e j b a := by
  simp only [superCasimir, spinPairProd, Finset.mul_sum, mul_smul_comm, mul_assoc]

variable (h : IsSuperSpinSystem p d q e) {i j : ι} (hij : i ≠ j)
include h hij

/-- `e_ab^{(i)} ω_{ij} = -B_{ji}^{ab}` if the spin at `i` is dual. -/
theorem mul_superCasimir_of_isSuperDual (hi : IsSuperDual p e i) (a b : I) :
    e i a b * superCasimir p e i j = -spinPairProd e a b j i := by
  simp only [hi.mul_superCasimir, spinPairProd, h.comm hij, smul_smul, Parity.koszulSign_mul_self, one_smul]

/-- `ω_{ij} e_ab^{(i)} = B_{ji}^{ab}` if the spin at `i` is fundamental. -/
theorem superCasimir_mul_of_isSuperFundamental (hi : IsSuperFundamental p e i) (a b : I) :
    superCasimir p e i j * e i a b = spinPairProd e a b j i := by
  have h1 := h.mul_superCasimir_left hij a b
  rw [hi.mul_superCasimir, pairBracket] at h1
  linear_combination (norm := abel) -h1

/-- `ω_{ij} e_ab^{(i)} = -B_{ij}^{ab}` if the spin at `i` is dual. -/
theorem superCasimir_mul_of_isSuperDual (hi : IsSuperDual p e i) (a b : I) :
    superCasimir p e i j * e i a b = -spinPairProd e a b i j := by
  have h1 := h.mul_superCasimir_left hij a b
  rw [h.mul_superCasimir_of_isSuperDual hij hi, pairBracket] at h1
  linear_combination (norm := abel) -h1

/-- **The invariant exchanges two fundamental spins.** -/
theorem isSpinExchange_of_isSuperFundamental (hi : IsSuperFundamental p e i) (hj : IsSuperFundamental p e j) :
    IsSpinExchange (e i) (e j) (superCasimir p e i j) where
  sq := by
    have h1 (a b : I) : superCasimir p e i j * e i a b * e j b a = e j a a * sgn ℤ (p b) • e i b b := by
      rw [h.superCasimir_mul_of_isSuperFundamental hij hi, spinPairProd, Finset.sum_mul, Finset.sum_eq_single_of_mem b
        (Finset.mem_univ b) fun c _ hc => ?_]
      · rw [mul_assoc, h.comm hij, Parity.add_self, Parity.koszulSign_even_left, one_smul, ← mul_assoc, hj.mul,
          ite_eq_left rfl, triSign_self_right, smul_mul_assoc, mul_smul_comm]
      · rw [mul_assoc, h.comm hij, mul_smul_comm, ← mul_assoc, hj.mul, ite_eq_right hc, zero_mul, smul_zero]
    simp only [mul_superCasimir_eq_sum, h1, ← Finset.mul_sum, hi.sum, hj.sum, mul_one]
  mul_left a b := by
    rw [hi.mul_superCasimir, ← h.superCasimir_swap hij, h.superCasimir_mul_of_isSuperFundamental hij.symm hj]

/-- **The invariant exchanges two dual spins.** -/
theorem isSpinExchange_of_isSuperDual (hi : IsSuperDual p e i) (hj : IsSuperDual p e j) :
    IsSpinExchange (e i) (e j) (superCasimir p e i j) where
  sq := by
    have h1 (a b : I) : superCasimir p e i j * e i a b * e j b a = e i a a * sgn ℤ (p b) • e j b b := by
      rw [h.superCasimir_mul_of_isSuperDual hij hi, spinPairProd, neg_mul, Finset.sum_mul, Finset.sum_eq_single_of_mem a
        (Finset.mem_univ a) fun c _ hc => ?_]
      · rw [mul_assoc, hj.mul, ite_eq_left rfl, triSign_self_right, mul_neg, neg_neg]
      · rw [mul_assoc, hj.mul, ite_eq_right hc, mul_zero]
    simp only [mul_superCasimir_eq_sum, h1, ← Finset.mul_sum, hj.sum, mul_neg_one, smul_neg, Finset.sum_neg_distrib,
      hi.sum, neg_neg]
  mul_left a b := by
    rw [h.mul_superCasimir_of_isSuperDual hij hi, ← h.superCasimir_swap hij,
      h.superCasimir_mul_of_isSuperDual hij.symm hj]

variable (R) in
/-- **The invariant of a fundamental and a dual spin is a contraction**, and the number `κ` is the superdimension
`∑ₐ (-1)^{|a|}`. -/
theorem isSpinContraction (hi : IsSuperFundamental p e i) (hj : IsSuperDual p e j) :
    IsSpinContraction (sdim R p) (e i) (e j) (superCasimir p e i j) where
  sq := by
    have h1 (a b c : I) : Parity.koszulSign ℤ (p c + p b) (p b + p a) * triSign ℤ p a c b = sgn ℤ (p b) := by
      simp only [triSign]; cases p a <;> cases p b <;> cases p c <;> rfl
    have h2 (a b : I) : superCasimir p e i j * e i a b * e j b a = -(sgn ℤ (p b) • spinPairProd e b b j i) := by
      rw [h.superCasimir_mul_of_isSuperFundamental hij hi, spinPairProd, spinPairProd, Finset.sum_mul, Finset.smul_sum,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [mul_assoc, h.comm hij, mul_smul_comm, ← mul_assoc, hj.mul, ite_eq_left rfl, neg_mul, smul_mul_assoc,
        smul_neg, smul_smul, h1]
    simp only [mul_superCasimir_eq_sum, h2, Finset.sum_neg_distrib, smul_neg, ← Finset.sum_smul]
    rw [← superCasimir, ← sdim, h.superCasimir_swap hij, sdim_zsmul R, neg_smul]
  mul_right a b := by
    rw [← h.superCasimir_swap hij, h.mul_superCasimir_of_isSuperDual hij.symm hj, h.superCasimir_swap hij,
      hi.mul_superCasimir]
  mul_mul a b hab := by
    rw [← mul_assoc, h.superCasimir_mul_of_isSuperFundamental hij hi, spinPairProd, Finset.sum_mul]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [mul_assoc, hi.mul_superCasimir, spinPairProd, Finset.mul_sum]
    refine Finset.sum_eq_zero fun c' _ => ?_
    rw [h.comm hij, mul_smul_comm, ← mul_assoc, hj.mul, ite_eq_right hab, zero_mul, smul_zero]

section Kinds

variable {s : ι → Bool} (hF : ∀ i, s i = true → IsSuperFundamental p e i) (hD : ∀ i, s i = false → IsSuperDual p e i)
include hF hD

/-- The invariant exchanges two spins of the same kind. The spin at `i` is fundamental for `s i = true` and dual for
`s i = false`. -/
theorem isSpinExchange_of_kinds (hs : s i = s j) : IsSpinExchange (e i) (e j) (superCasimir p e i j) := by
  cases hi : s i
  · exact h.isSpinExchange_of_isSuperDual hij (hD i hi) (hD j (hs.symm.trans hi))
  · exact h.isSpinExchange_of_isSuperFundamental hij (hF i hi) (hF j (hs.symm.trans hi))

omit hij in
variable (R) in
/-- The invariant is a contraction of two spins of different kinds. The spin at `i` is fundamental for `s i = true` and
dual for `s i = false`. -/
theorem isSpinContraction_of_kinds (hs : s i ≠ s j) :
    IsSpinContraction (sdim R p) (e i) (e j) (superCasimir p e i j) := by
  have hij : i ≠ j := fun h => hs (h ▸ rfl)
  cases hi : s i <;> cases hj : s j
  · exact absurd (hi.trans hj.symm) hs
  · rw [← h.superCasimir_swap hij]
    exact (h.isSpinContraction R hij.symm (hF j hj) (hD i hi)).symm
  · exact h.isSpinContraction R hij (hF i hi) (hD j hj)
  · exact absurd (hi.trans hj.symm) hs

end Kinds

omit hij in
/-- **The Hamiltonian for particles of two kinds commutes with the first-order operators**, for even and odd indices.
The spin at `i` is fundamental for `s i = true` and dual for `s i = false`. If the masses and couplings satisfy
`IsTwoKinds` with the superdimension, then `H` commutes with `Q^{ab}` for `a ≠ b`. -/
theorem commute_invariantHamiltonian_of_kinds [Fintype ι] [DecidableEq ι] [Algebra ℚ R]
    (hq : IsInverseDifferences d q) {s : ι → Bool} (hF : ∀ i, s i = true → IsSuperFundamental p e i)
    (hD : ∀ i, s i = false → IsSuperDual p e i) {m : ι → R} {ε : R} {w : ι → ι → R}
    (H : IsTwoKinds (sdim R p) s m ε w) {a b : I} (hab : a ≠ b) :
    Commute (invariantHamiltonian m ε w d q (superCasimir p e)) (spinCharge m ε d q e a b) :=
  h.isInvariantPairing.commute_invariantHamiltonian_of_kinds hq
    (fun _ _ hij hs => h.isSpinExchange_of_kinds hij hF hD hs) (fun _ _ => h.isSpinContraction_of_kinds R hF hD) H hab

end IsSuperSpinSystem

/-! ### One even and one odd index -/

section Supercharges

variable [Fintype ι] [DecidableEq ι] {a b : I}

omit [Fintype I] [DecidableEq I] in
/-- Let `σᵢ² = 1` and `Wᵢ = ∑ⱼ σⱼ q_{ij}`. Then `∑ᵢ σᵢ Wᵢ² = ∑_{i,j} σᵢ q_{ij}²`, because the terms for three different
points add up to zero. -/
private theorem sum_smul_sq [Algebra ℚ R] (hq : IsInverseDifferences d q) {σ : ι → R} (hσ : ∀ i, σ i * σ i = 1) :
    ∑ i, σ i • (∑ j, σ j • q i j) ^ 2 = ∑ i, ∑ j, σ i • q i j ^ 2 := by
  have h := sum_eq_zero_of_cyclic R (F := fun i j l => (σ i * (σ j * σ l)) • (q i j * q i l) -
    if j = l then σ i • q i j ^ 2 else 0) fun i j l => by
      have h1 : σ j * (σ l * σ i) = σ i * (σ j * σ l) := by ring
      have h2 : σ l * (σ i * σ j) = σ i * (σ j * σ l) := by ring
      by_cases hij : i = j
      · subst hij; simp +contextual [hq.self, hσ, pow_two]
      by_cases hjl : j = l
      · subst hjl; simp [hq.self, hσ, pow_two, hij]
      by_cases hli : l = i
      · subst hli; simp [hq.self, mul_left_comm, hσ, pow_two, hjl]
      have h3 := hq.cyclic hij hjl hli
      rw [ite_eq_right hij, ite_eq_right hjl, ite_eq_right hli, h1, h2, sub_zero, sub_zero, sub_zero, ← smul_add,
        ← smul_add, hq.swap l i, hq.swap i j, hq.swap j l]
      refine (congrArg _ ?_).trans (smul_zero _)
      linear_combination (norm := noncomm_ring) -h3 - (hq.comm i j l i).eq - (hq.comm j l i j).eq - (hq.comm l i j l).eq
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, sub_eq_zero] at h
  rw [← h]
  simp only [pow_two, Finset.sum_mul_sum, Finset.smul_sum, smul_mul_smul_comm, smul_smul]

omit [Fintype ι] [DecidableEq ι] in
/-- **The spins for an even index `a` and an odd index `b`**, if there are no other indices. Let `σ = 1` for a
fundamental spin and `σ = -1` for a dual one. -/
private theorem spins_of_two (ha : p a = .even) (hb : p b = .odd) (hI : (Finset.univ : Finset I) = {a, b}) {i : ι}
    {σ : R} (hi : (IsSuperFundamental p e i ∧ σ = 1) ∨ (IsSuperDual p e i ∧ σ = -1)) :
    e i a a - e i b b = σ • 1 ∧ e i a b * e i b a + e i b a * e i a b = -σ • 1 ∧
      e i a b * e i b a - e i b a * e i a b = -σ • (e i a a + e i b b) := by
  have hab : a ≠ b := fun h => by rw [h, hb] at ha; exact Parity.noConfusion ha
  obtain ⟨hi, rfl⟩ | ⟨hi, rfl⟩ := hi <;>
  · have h1 := hi.sum
    have h2 := hi.mul a b b a
    have h3 := hi.mul b a a b
    simp only [hI, Finset.sum_pair hab, ha, hb, sgn_even, sgn_odd, one_smul, neg_one_smul, ite_true, triSign_self_right,
      neg_neg] at h1 h2 h3
    rw [h2, h3]
    exact ⟨by linear_combination (norm := module) h1, by linear_combination (norm := module) -h1, by module⟩

/-- **For two indices `c ≠ c'` the operator `Q^{cc'}` is linear in the spins** `e_cc'^{(i)}`. -/
private theorem spinCharge_of_two (h : IsSuperSpinSystem p d q e) (hq : IsInverseDifferences d q) (m : ι → R) (ε : R)
    {c c' : I} (hc : c ≠ c') (hI : (Finset.univ : Finset I) = {c, c'}) {σ : ι → R} {τ : R}
    (hσ : ∀ i, e i c' c' - e i c c = τ • σ i • 1) :
    spinCharge m ε d q e c c' = ∑ i, e i c c' * (m i • d i + (ε * τ) • ∑ j, σ j • q i j) := by
  have h1 (i j : ι) : q i j * spinPairProd e c c' i j =
      e i c c' * (q i j * e j c' c') - e j c c' * (q j i * e i c c) := by
    by_cases hij : i = j
    · subst hij; simp [hq.self]
    · have h2 := (h.inv_comm i j i c c').eq
      have h3 := (h.inv_comm i j j c c').eq
      have h4 := h.comm hij c c c c'
      rw [Parity.add_self, Parity.koszulSign_even_left, one_smul] at h4
      rw [spinPairProd, hI, Finset.sum_pair hc, h4, hq.swap i j]
      linear_combination (norm := noncomm_ring) h2 * e j c' c' + h3 * e i c c
  have h2 (i j : ι) : e i c c' * (q i j * e j c' c') =
      e i c c' * (q i j * e j c c) + e i c c' * τ • σ j • q i j := by
    rw [← mul_add, eq_add_of_sub_eq' (hσ j), mul_add, mul_smul_comm, mul_smul_comm, mul_one]
  simp only [spinCharge, h1, h2, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_add, mul_smul_comm, Finset.mul_sum,
    mul_smul]
  rw [Finset.sum_comm (f := fun i j => e j c c' * (q j i * e i c c)), add_sub_cancel_left]
  simp only [Finset.smul_sum]

/-- **The anticommutator of the two operators of first order, if there are only one even index `a` and one odd index
`b`.** The masses `mᵢ` are arbitrary. Let `σᵢ = 1` for a fundamental spin and `σᵢ = -1` for a dual one. Then
`Q^{ab} Q^{ba} + Q^{ba} Q^{ab}` is `-∑ᵢ σᵢ mᵢ² ∂ᵢ²` plus a potential. There are no terms with one derivative. -/
theorem IsSuperSpinSystem.spinCharge_anticommutator [Algebra ℚ R] (h : IsSuperSpinSystem p d q e)
    (hq : IsInverseDifferences d q) {σ : ι → R}
    (hσ : ∀ i, (IsSuperFundamental p e i ∧ σ i = 1) ∨ (IsSuperDual p e i ∧ σ i = -1)) (m : ι → R) (ε : R)
    (ha : p a = .even) (hb : p b = .odd) (hI : ∀ c, c = a ∨ c = b) :
    spinCharge m ε d q e a b * spinCharge m ε d q e b a + spinCharge m ε d q e b a * spinCharge m ε d q e a b =
      ∑ i, (-(σ i * m i * m i)) • d i ^ 2 + ∑ i, ∑ j, ((ε ^ 2 * σ i) • 1 +
        (ε * (σ i * m i) * σ j) • (e i a a + e i b b) + (ε * (σ i * m i + σ j * m j)) • (e i a b * e j b a)) *
          q i j ^ 2 := by
  have hab : a ≠ b := fun h => by rw [h, hb] at ha; exact Parity.noConfusion ha
  have hu : (Finset.univ : Finset I) = {a, b} := Finset.ext fun c => by simpa using hI c
  have hσ' (i : ι) : σ i * σ i = 1 := by obtain ⟨-, h⟩ | ⟨-, h⟩ := hσ i <;> rw [h] <;> simp
  have hs (i : ι) := spins_of_two ha hb hu (hσ i)
  let W (i : ι) : A := ∑ j, σ j • q i j
  let S (i : ι) : A := ∑ j, σ j • q i j ^ 2
  let P (t : R) (i : ι) : A := m i • d i + (ε * t) • W i
  have hQ : spinCharge m ε d q e a b = ∑ i, e i a b * P (-1) i := spinCharge_of_two h hq m ε hab hu fun i => by
    rw [neg_one_smul, ← (hs i).1, neg_sub]
  have hQ' : spinCharge m ε d q e b a = ∑ i, e i b a * P 1 i :=
    spinCharge_of_two h hq m ε hab.symm (hu.trans (Finset.pair_comm a b)) fun i => by rw [one_smul, (hs i).1]
  -- the factors `P` commute with the spins
  have hP (t : R) (i j : ι) (c c' : I) : P t j * e i c c' = e i c c' * P t j :=
    (((h.deriv_comm j i c c').smul_left _).add_left
      ((Commute.sum_left _ _ _ fun k _ => (h.inv_comm j k i c c').smul_left _).smul_left _)).eq
  -- the derivatives of the functions `Wᵢ`
  have hW (i : ι) : d i * W i = W i * d i - S i := by
    simp only [W, S, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, hq.deriv, smul_sub,
      Finset.sum_sub_distrib]
  have hW' {i j : ι} (hij : i ≠ j) : d i * W j = W j * d i + σ i • q i j ^ 2 := by
    rw [← sub_eq_iff_eq_add']
    simp only [W, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, ← Finset.sum_sub_distrib,
      ← smul_sub]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun k _ hk => by
      rw [(hq.deriv_of_ne hij hk.symm).eq, sub_self, smul_zero], hq.deriv_right, add_sub_cancel_left, hq.swap i j,
      neg_sq]
  -- the terms of the anticommutator for a pair of points
  let D (i : ι) : A := (-(σ i * m i * m i)) • d i ^ 2 + (ε ^ 2 * σ i) • W i ^ 2 +
    (ε * (σ i * m i)) • ((e i a a + e i b b) * S i)
  have hG (i j : ι) : e i a b * P (-1) i * (e j b a * P 1 j) + e j b a * P 1 j * (e i a b * P (-1) i) =
      (ε * (σ i * m i + σ j * m j)) • (e i a b * e j b a * q i j ^ 2) + if i = j then D i else 0 := by
    have h1 : e i a b * P (-1) i * (e j b a * P 1 j) = e i a b * e j b a * (P (-1) i * P 1 j) := by
      rw [mul_assoc, ← mul_assoc _ (e j b a), hP, mul_assoc, mul_assoc]
    have h2 : e j b a * P 1 j * (e i a b * P (-1) i) = e j b a * e i a b * (P 1 j * P (-1) i) := by
      rw [mul_assoc, ← mul_assoc _ (e i a b), hP, mul_assoc, mul_assoc]
    rw [h1, h2]
    by_cases hij : i = j
    · subst hij
      let K : A := (m i * m i) • d i ^ 2 - ε ^ 2 • W i ^ 2
      let c : A := (ε * m i) • S i
      have h3 : P (-1) i * P 1 i = K - c ∧ P 1 i * P (-1) i = K + c := by
        constructor <;> simp only [P, add_mul, mul_add, smul_mul_smul_comm, hW, K, c, pow_two (d i), pow_two (W i)] <;>
          module
      have h4 : e i a b * e i b a * (K - c) + e i b a * e i a b * (K + c) =
          (e i a b * e i b a + e i b a * e i a b) * K - (e i a b * e i b a - e i b a * e i a b) * c := by noncomm_ring
      rw [ite_eq_left rfl, hq.self, zero_pow two_ne_zero, mul_zero, smul_zero, zero_add, h3.1, h3.2, h4, (hs i).2.1,
        (hs i).2.2]
      simp only [D, K, c, smul_mul_assoc, one_mul, mul_smul_comm]
      module
    · have h3 : e j b a * e i a b = -(e i a b * e j b a) := by
        rw [h.comm hij a b b a, ha, hb]; simp
      have h4 : P (-1) i * P 1 j = P 1 j * P (-1) i + (ε * (σ i * m i + σ j * m j)) • q i j ^ 2 := by
        have h5 := hW' (Ne.symm hij)
        have h6 : W j * W i = W i * W j := (Commute.sum_left _ _ _ fun k _ => Commute.sum_right _ _ _ fun l _ =>
          ((hq.comm j k i l).smul_left _).smul_right _).eq
        rw [hq.swap i j, neg_sq] at h5
        simp only [P, mul_add, add_mul, smul_mul_smul_comm, hW' hij, h5, (hq.deriv_comm j i).eq, h6]
        module
      rw [h3, h4, ite_eq_right hij, add_zero, neg_mul, mul_add, add_neg_cancel_comm, mul_smul_comm]
  -- the sum of all terms
  have h1 : ∑ i, (ε ^ 2 * σ i) • W i ^ 2 = ∑ i, ∑ j, (ε ^ 2 * σ i) • q i j ^ 2 := by
    simpa only [Finset.smul_sum, smul_smul] using congrArg (ε ^ 2 • ·) (sum_smul_sq hq hσ')
  rw [hQ, hQ', Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (f := fun i j => e i b a * _ * (e j a b * _)),
    ← Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib, hG]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, D, h1, S, add_mul, smul_mul_assoc,
    one_mul, Finset.mul_sum, mul_smul_comm, Finset.smul_sum, smul_smul]
  abel

/-- **The Hamiltonian as an anticommutator**, if there are only one even index `a` and one odd index `b`. Let `μ` be the
mass of the particles with a fundamental spin and `-μ` the mass of those with a dual spin. If the couplings satisfy
`IsTwoKinds`, then `Q^{ab} Q^{ba} + Q^{ba} Q^{ab} = -μ H`. -/
theorem IsSuperSpinSystem.spinCharge_anticommutator_of_kinds [Algebra ℚ R] (h : IsSuperSpinSystem p d q e)
    (hq : IsInverseDifferences d q) {s : ι → Bool} (hF : ∀ i, s i = true → IsSuperFundamental p e i)
    (hD : ∀ i, s i = false → IsSuperDual p e i) {m : ι → R} {ε μ : R} {w : ι → ι → R}
    (H : IsTwoKinds (sdim R p) s m ε w) (hμ : ∀ i, m i = if s i then μ else -μ) (ha : p a = .even) (hb : p b = .odd)
    (hI : ∀ c, c = a ∨ c = b) :
    spinCharge m ε d q e a b * spinCharge m ε d q e b a + spinCharge m ε d q e b a * spinCharge m ε d q e a b =
      -μ • invariantHamiltonian m ε w d q (superCasimir p e) := by
  have hab : a ≠ b := fun h => by rw [h, hb] at ha; exact Parity.noConfusion ha
  have hu : (Finset.univ : Finset I) = {a, b} := Finset.ext fun c => by simpa using hI c
  let σ (i : ι) : R := if s i then 1 else -1
  have hσ (i : ι) : (IsSuperFundamental p e i ∧ σ i = 1) ∨ (IsSuperDual p e i ∧ σ i = -1) := by
    simp only [σ]
    cases hs : s i
    exacts [.inr ⟨hD i hs, by simp⟩, .inl ⟨hF i hs, by simp⟩]
  have hm (i : ι) : σ i * m i = μ := by rw [hμ]; simp only [σ]; split_ifs <;> simp
  -- the invariant in terms of the spins
  have hΩ {i j : ι} (hij : i ≠ j) : σ j • (e i a a + e i b b) + σ i • (e j a a + e j b b) +
      (2 : R) • (e i a b * e j b a + e j a b * e i b a) = (2 : R) • superCasimir p e i j := by
    have h1 (i j : ι) : σ j • (e i a a + e i b b) = (e i a a + e i b b) * (e j a a - e j b b) := by
      rw [(spins_of_two ha hb hu (hσ j)).1, mul_smul_comm, mul_one]
    have h2 (c c' : I) : e j c c * e i c' c' = e i c' c' * e j c c := by
      rw [h.comm hij.symm, Parity.add_self, Parity.koszulSign_even_left, one_smul]
    have h3 : e j a b * e i b a = -(e i b a * e j a b) := by
      rw [h.comm hij b a a b, ha, hb]; simp
    have h4 : superCasimir p e i j =
        e i a a * e j a a + e i a b * e j b a - (e i b a * e j a b + e i b b * e j b b) := by
      simp only [superCasimir, spinPairProd, hu, Finset.sum_pair hab, ha, hb, sgn_even, sgn_odd, one_smul, neg_one_smul,
        sub_eq_add_neg]
    rw [h1 i j, h1 j i, h3, h4, add_mul, add_mul, mul_sub, mul_sub, mul_sub, mul_sub, h2, h2, h2, h2]
    module
  -- the difference of the two sides is a sum of antisymmetric terms
  let z (i j : ι) : A := (ε ^ 2 * σ i) • 1 + (ε * μ) • (σ j • (e i a a + e i b b) + (2 : R) • (e i a b * e j b a)) -
    μ • (w i j • 1 + ε • superCasimir p e i j)
  have hz (i j : ι) : z i j * q i j ^ 2 + z j i * q j i ^ 2 = 0 := by
    by_cases hij : i = j
    · subst hij; simp [hq.self]
    have h1 : ε ^ 2 * (σ i + σ j) = μ * (w i j + w j i) := by
      by_cases hk : s i = s j
      · linear_combination σ i * -H.coupling i j hk - σ j * H.coupling j i hk.symm + w i j * hm i + w j i * hm j
      · have h2 : σ i + σ j = 0 := by simp only [σ, Bool.eq_not_of_ne hk]; cases s j <;> simp
        rw [H.coupling_of_ne i j hk, H.coupling_of_ne j i (Ne.symm hk), h2, add_zero, mul_zero, mul_zero]
    have h2 : z i j + z j i = 0 := by
      simp only [z, h.superCasimir_swap hij]
      linear_combination (norm := module) h1 • (1 : A) + (ε * μ) • hΩ hij
    rw [hq.swap i j, neg_sq, ← add_mul, h2, zero_mul]
  have hz' : ∑ i, ∑ j, z i j * q i j ^ 2 = 0 := by
    have h1 : (2 : R) • ∑ i, ∑ j, z i j * q i j ^ 2 = 0 := by
      rw [two_smul]
      nth_rw 2 [Finset.sum_comm]
      simp only [← Finset.sum_add_distrib, hz, Finset.sum_const_zero]
    have h2 : algebraMap ℚ R (1 / 2) * 2 = 1 := by
      rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num
    rw [← one_smul R (∑ i, ∑ j, z i j * q i j ^ 2), ← h2, mul_smul, h1, smul_zero]
  have h2 (i j : ι) : q i j ^ 2 * (w i j • 1 + ε • superCasimir p e i j) =
      (w i j • 1 + ε • superCasimir p e i j) * q i j ^ 2 := by
    refine ((Commute.smul_right (Commute.one_right _) _).add_right (Commute.smul_right ?_ _)).eq
    exact (h.isInvariantPairing.inv_comm_pairing i j i j).pow_left 2
  rw [h.spinCharge_anticommutator hq hσ m ε ha hb hI, invariantHamiltonian, smul_sub, sub_eq_add_neg, ← sub_eq_zero,
    ← hz']
  simp only [z, hm, h2, Finset.smul_sum, ← Finset.sum_neg_distrib, smul_smul, neg_mul, add_sub_add_left_eq_sub,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [neg_smul, neg_neg, ← smul_mul_assoc μ, ← sub_mul]
  refine congrArg (· * _) ?_
  module

end Supercharges

/-! ### Even indices -/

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

/-- If all indices are even, the relations of the fundamental representation have no signs. -/
theorem isSuperFundamental_even : IsSuperFundamental (fun _ => Parity.even) e i ↔ IsFundamental e i :=
  ⟨fun h => ⟨by simpa using h.mul, by simpa [sgn_even] using h.sum⟩,
    fun h => ⟨by simpa using h.mul, by simpa [sgn_even] using h.sum⟩⟩

/-- If all indices are even, the relations of the dual representation have no signs. -/
theorem isSuperDual_even : IsSuperDual (fun _ => Parity.even) e i ↔ IsDual e i :=
  ⟨fun h => ⟨by simpa using h.mul, by simpa [sgn_even] using h.sum⟩,
    fun h => ⟨by simpa using h.mul, by simpa [sgn_even] using h.sum⟩⟩

/-- The commutators of the matrix units in the fundamental representation. -/
theorem IsFundamental.bracket (hi : IsFundamental e i) (a b c c' : I) : e i a b * e i c c' =
    e i c c' * e i a b + (if b = c then e i a c' else 0) - if a = c' then e i c b else 0 := by
  simpa [add_sub_assoc] using (isSuperFundamental_even.mpr hi).bracket a b c c'

/-- The commutators of the matrix units in the dual representation. -/
theorem IsDual.bracket (hi : IsDual e i) (a b c c' : I) : e i a b * e i c c' =
    e i c c' * e i a b + (if b = c then e i a c' else 0) - if a = c' then e i c b else 0 := by
  simpa [add_sub_assoc] using (isSuperDual_even.mpr hi).bracket a b c c'

/-- `e_ab^{(i)} ω_{ij} = B_{ij}^{ab}` if the spin at `i` is fundamental. -/
theorem IsFundamental.mul_casimir (hi : IsFundamental e i) (j : ι) (a b : I) :
    e i a b * casimir e i j = spinPairProd e a b i j := by
  simpa [superCasimir_even] using (isSuperFundamental_even.mpr hi).mul_superCasimir j a b

/-- `e_ab^{(i)} ω_{ij} = -∑_c e_cb^{(i)} e_ac^{(j)}` if the spin at `i` is dual. -/
theorem IsDual.mul_casimir (hi : IsDual e i) (j : ι) (a b : I) :
    e i a b * casimir e i j = -∑ c, e i c b * e j a c := by
  simpa [superCasimir_even] using (isSuperDual_even.mpr hi).mul_superCasimir j a b

namespace IsSpinSystem

variable (h : IsSpinSystem d q e) {i j : ι} (hij : i ≠ j)
include h hij

/-- `ω_{ij} e_ab^{(i)}` for a fundamental spin at `i`. -/
theorem casimir_mul_of_isFundamental (hi : IsFundamental e i) (a b : I) :
    casimir e i j * e i a b = spinPairProd e a b j i := by
  simpa only [superCasimir_even] using
    (isSuperSpinSystem_even.mpr h).superCasimir_mul_of_isSuperFundamental hij (isSuperFundamental_even.mpr hi) a b

/-- `ω_{ij} e_ab^{(i)}` for a dual spin at `i`. -/
theorem casimir_mul_of_isDual (hi : IsDual e i) (a b : I) : casimir e i j * e i a b = -spinPairProd e a b i j := by
  simpa only [superCasimir_even] using
    (isSuperSpinSystem_even.mpr h).superCasimir_mul_of_isSuperDual hij (isSuperDual_even.mpr hi) a b

/-- **The invariant exchanges two fundamental spins.** -/
theorem isSpinExchange_of_isFundamental (hi : IsFundamental e i) (hj : IsFundamental e j) :
    IsSpinExchange (e i) (e j) (casimir e i j) := by
  simpa only [superCasimir_even] using (isSuperSpinSystem_even.mpr h).isSpinExchange_of_isSuperFundamental hij
    (isSuperFundamental_even.mpr hi) (isSuperFundamental_even.mpr hj)

/-- **The invariant exchanges two dual spins.** -/
theorem isSpinExchange_of_isDual (hi : IsDual e i) (hj : IsDual e j) :
    IsSpinExchange (e i) (e j) (casimir e i j) := by
  simpa only [superCasimir_even] using (isSuperSpinSystem_even.mpr h).isSpinExchange_of_isSuperDual hij
    (isSuperDual_even.mpr hi) (isSuperDual_even.mpr hj)

variable (R) in
/-- **The invariant of a fundamental and a dual spin is a contraction**, and the number `κ` is the number of elements
of `I`. -/
theorem isSpinContraction (hi : IsFundamental e i) (hj : IsDual e j) :
    IsSpinContraction (Fintype.card I : R) (e i) (e j) (casimir e i j) := by
  simpa [superCasimir_even, sdim, sgn_even] using (isSuperSpinSystem_even.mpr h).isSpinContraction R hij
    (isSuperFundamental_even.mpr hi) (isSuperDual_even.mpr hj)

/-- `ω_{ij}² = 1` for two fundamental spins. -/
theorem casimir_sq_of_isFundamental (hi : IsFundamental e i) (hj : IsFundamental e j) :
    casimir e i j * casimir e i j = 1 := (h.isSpinExchange_of_isFundamental hij hi hj).sq

/-- `ω_{ij}² = 1` for two dual spins. -/
theorem casimir_sq_of_isDual (hi : IsDual e i) (hj : IsDual e j) : casimir e i j * casimir e i j = 1 :=
  (h.isSpinExchange_of_isDual hij hi hj).sq

/-- `ω_{ij}² = -K ω_{ij}` for a fundamental and a dual spin. -/
theorem casimir_sq_of_ne (hi : IsFundamental e i) (hj : IsDual e j) :
    casimir e i j * casimir e i j = -(Fintype.card I : R) • casimir e i j := (h.isSpinContraction R hij hi hj).sq

/-- `ω_{ij} e_ab^{(i)} ω_{ij} = 0` for `a ≠ b`, a fundamental spin at `i` and a dual spin at `j`. -/
theorem casimir_mul_mul_casimir (hi : IsFundamental e i) (hj : IsDual e j) {a b : I} (hab : a ≠ b) :
    casimir e i j * (e i a b * casimir e i j) = 0 := (h.isSpinContraction ℤ hij hi hj).mul_mul a b hab

/-- **The identity for two spins of the same kind.** -/
theorem pair_identity_of_same {μ ε w : R} (hw : μ * w = ε ^ 2) {a b : I}
    (h1 : e i a b * casimir e i j = casimir e i j * e j a b) (h2 : casimir e i j * e i a b = e j a b * casimir e i j)
    (h3 : casimir e i j * casimir e i j = 1) :
    (ε * (μ + μ)) • pairBracket e a b i j +
      (2 : R) • ((μ • e j a b - μ • e i a b) * (w • 1 + ε • casimir e i j)) =
        ε ^ 2 • (casimir e i j * pairBracket e a b i j - pairBracket e a b i j * casimir e i j) :=
  pair_identity_of_exchange (h.mul_casimir_left hij a b) h1 h2 h3 hw

/-- **The identity for a fundamental spin at `i` and a dual spin at `j`.** -/
theorem pair_identity_of_ne (hi : IsFundamental e i) (hj : IsDual e j) {μ ν ε : R}
    (hμ : μ + ν + Fintype.card I * ε = 0) {a b : I} (hab : a ≠ b) :
    (ε * (μ + ν)) • pairBracket e a b i j + (2 : R) • ((ν • e j a b - μ • e i a b) * (ε • casimir e i j)) =
        ε ^ 2 • (casimir e i j * pairBracket e a b i j - pairBracket e a b i j * casimir e i j) :=
  have h1 := h.isSpinContraction R hij hi hj
  pair_identity_of_contraction (h.mul_casimir_left hij a b) (h1.mul_right a b) (h1.mul_mul a b hab) h1.sq hμ

omit hij in
/-- **The Hamiltonian for particles of two kinds commutes with the first-order operators.** The spin at `i` is
fundamental for `s i = true` and dual for `s i = false`. If the masses and couplings satisfy `IsTwoKinds`, then `H`
commutes with `Q^{ab}` for `a ≠ b`. -/
theorem commute_spinHamiltonianOf_of_kinds [Fintype ι] [DecidableEq ι] [Algebra ℚ R] (hq : IsInverseDifferences d q)
    {s : ι → Bool} (hF : ∀ i, s i = true → IsFundamental e i) (hD : ∀ i, s i = false → IsDual e i) {m : ι → R} {ε : R}
    {w : ι → ι → R} (H : IsTwoKinds (Fintype.card I : R) s m ε w) {a b : I} (hab : a ≠ b) :
    Commute (spinHamiltonianOf m ε w d q e) (spinCharge m ε d q e a b) := by
  have h1 := (isSuperSpinSystem_even.mpr h).commute_invariantHamiltonian_of_kinds hq
    (fun i hi => isSuperFundamental_even.mpr (hF i hi)) (fun i hi => isSuperDual_even.mpr (hD i hi)) (m := m) (ε := ε)
    (w := w) (by simpa [sdim, sgn_even] using H) hab
  rwa [superCasimir_even] at h1

end IsSpinSystem

end VertexAlgebraTools
