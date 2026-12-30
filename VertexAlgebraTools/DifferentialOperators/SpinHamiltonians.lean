module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.BigOperators.Ring.Finset

import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

/-!
# Calogero Hamiltonians for particles with spin

Let `A` be an associative algebra over a commutative ring, with elements `∂ᵢ` and `q_{ij}`, `i, j ∈ ι`, that have the
relations of the derivatives and of the functions `1/(xᵢ - xⱼ)` of finitely many points (`IsInverseDifferences`). Let
every point carry a representation of the Lie algebra `𝔤𝔩(I)`, given by elements `e_ab^{(i)}`, `a, b ∈ I`, that commute
with each other for different points, and with all `∂ᵢ` and `q_{ij}` (`IsSpinSystem`). Put

* `B_{ij}^{ab} = ∑_c e_ac^{(i)} e_cb^{(j)}` (`spinPairProd`) and `D_{ij}^{ab} = B_{ij}^{ab} - B_{ji}^{ab}`
  (`pairBracket`),
* `ω_{ij} = ∑_{a,b} e_ab^{(i)} e_ba^{(j)}` (`casimir`).

For numbers `mᵢ`, `ε` and `w_{ij}` consider the operators

`Q^{ab} = ∑ᵢ mᵢ e_ab^{(i)} ∂ᵢ + ε ∑_{i,j} q_{ij} B_{ij}^{ab}` (`spinCharge`),

`H = ∑ᵢ mᵢ ∂ᵢ² - ∑_{i,j} q_{ij}² (w_{ij} + ε ω_{ij})` (`spinHamiltonianOf`).

The number `mᵢ` is called the *mass* of the particle `i` in the files on particles with spin, although `2mᵢ` is the
inverse mass in the usual sense.

**Theorem** (`commute_spinHamiltonianOf_spinCharge`). Let `W = w_{ij} + ε ω_{ij}`. If for all pairs of points

`ε (mᵢ + mⱼ) D_{ij}^{ab} + 2 (mⱼ e_ab^{(j)} - mᵢ e_ab^{(i)}) W = ε (W D_{ij}^{ab} - D_{ij}^{ab} W)`,

then `H` commutes with `Q^{ab}`.

*Proof.* The terms with one derivative cancel, because `[e_ab^{(i)}, ω_{ij}] = D_{ij}^{ab} = -[e_ab^{(j)}, ω_{ij}]`. The
terms with `q_{ij}³` cancel by the hypothesis. The other terms belong to three different points. The commutator of
`ω_{ij}` with the potential of `Q^{ab}` is `∑ₗ (q_{il} - q_{jl}) Y`, where
`Y = ∑_c (e_ac^{(l)} D_{ij}^{cb} - D_{ij}^{ac} e_cb^{(l)})` (`casimir_comm_sum`). With
`q_{ij}(q_{il} - q_{jl}) = -q_{il}q_{jl}` the terms are `-q_{ij}q_{il}q_{jl} Y`. The product of the three functions does
not change under cyclic permutations of `(i, j, l)`, and the sum of the three elements `Y` is zero.

*Sources.* For one kind of particles with spins in the fundamental representation the operators `Q^{ab}` are the
operators `J₁^{ab}` of D. Bernard, K. Hikami and M. Wadati, arXiv:hep-th/9412194v1, (5). The Hamiltonian is (1) there,
and by (10) it commutes with them. This goes back to D. Bernard, M. Gaudin, F. D. M. Haldane and V. Pasquier,
arXiv:hep-th/9301084, (2.6), (3.12) and (3.13), with trigonometric functions, and to K. Hikami and M. Wadati, J. Phys.
Soc. Jpn. 62 (1993) 4203. For the Hamiltonian see also J. A. Minahan and A. P. Polychronakos,
arXiv:hep-th/9206046v1, (11). For spins of `𝔰𝔬(N)` and `𝔰𝔭(N)` operators of this kind commute with a Hamiltonian if the
coupling constant has one particular value, see N. Crampé, arXiv:math-ph/0511062v2, (2.1), (2.6), (2.10) and (2.12).
-/

@[expose] public section

namespace VertexAlgebraTools

variable {R A ι I : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- **The relations** of the derivatives `∂ᵢ` and of the functions `q_{ij} = 1/(xᵢ - xⱼ)` of finitely many points, with
the convention `q_{ii} = 0`. -/
structure IsInverseDifferences (d : ι → A) (q : ι → ι → A) : Prop where
  /-- The convention for equal points. -/
  self : ∀ i, q i i = 0
  /-- The functions are antisymmetric. -/
  swap : ∀ i j, q j i = -q i j
  /-- The functions commute. -/
  comm : ∀ i j k l, Commute (q i j) (q k l)
  /-- The identity for three different points. -/
  cyclic : ∀ {i j k}, i ≠ j → j ≠ k → k ≠ i → q i j * q j k + q j k * q k i + q k i * q i j = 0
  /-- The derivatives commute. -/
  deriv_comm : ∀ i j, Commute (d i) (d j)
  /-- The derivative of `1/(xᵢ - xⱼ)` with respect to `xᵢ`. -/
  deriv : ∀ i j, d i * q i j = q i j * d i - q i j ^ 2
  /-- The derivative with respect to another point. -/
  deriv_of_ne : ∀ {i j k}, i ≠ j → i ≠ k → Commute (d i) (q j k)

/-- A homomorphism of rings preserves the relations. -/
theorem IsInverseDifferences.map {B : Type*} [Ring B] {d : ι → A} {q : ι → ι → A} (h : IsInverseDifferences d q)
    (f : A →+* B) : IsInverseDifferences (fun i => f (d i)) fun i j => f (q i j) where
  self i := by rw [h.self, map_zero]
  swap i j := by rw [h.swap i j, map_neg]
  comm i j k l := (h.comm i j k l).map f
  cyclic hij hjk hki := by rw [← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_add, h.cyclic hij hjk hki, map_zero]
  deriv_comm i j := (h.deriv_comm i j).map f
  deriv i j := by rw [← map_mul, h.deriv, map_sub, map_mul, map_pow]
  deriv_of_ne hj hk := (h.deriv_of_ne hj hk).map f

variable [Fintype I] [DecidableEq I]

/-- **A representation of the Lie algebra `𝔤𝔩(I)` at every point.** The matrix unit `E_ab` acts at the point `i` by
`e_ab^{(i)}`. The elements for different points commute, and they commute with the derivatives and with the functions.
-/
structure IsSpinSystem (d : ι → A) (q : ι → ι → A) (e : ι → I → I → A) : Prop where
  /-- Elements for different points commute. -/
  comm : ∀ {i j}, i ≠ j → ∀ a b c c', Commute (e i a b) (e j c c')
  /-- The commutators of matrix units. -/
  bracket : ∀ i a b c c', e i a b * e i c c' =
    e i c c' * e i a b + (if b = c then e i a c' else 0) - if a = c' then e i c b else 0
  /-- The spins commute with the derivatives. -/
  deriv_comm : ∀ i j a b, Commute (d i) (e j a b)
  /-- The spins commute with the functions. -/
  inv_comm : ∀ i j k a b, Commute (q i j) (e k a b)

/-! ### Products of the spins at two points -/

/-- The product `B_{ij}^{ab} = ∑_c e_ac^{(i)} e_cb^{(j)}` of the matrices of the spins at two points. -/
def spinPairProd (e : ι → I → I → A) (a b : I) (i j : ι) : A := ∑ c, e i a c * e j c b

/-- The difference `D_{ij}^{ab} = B_{ij}^{ab} - B_{ji}^{ab}`, the commutator of `e_ab^{(i)}` with `ω_{ij}`. -/
def pairBracket (e : ι → I → I → A) (a b : I) (i j : ι) : A := spinPairProd e a b i j - spinPairProd e a b j i

/-- The invariant `ω_{ij} = ∑_{a,b} e_ab^{(i)} e_ba^{(j)}` of the spins at two points. -/
def casimir (e : ι → I → I → A) (i j : ι) : A := ∑ a, ∑ b, e i a b * e j b a

omit [DecidableEq I] in
/-- `D_{ji}^{ab} = -D_{ij}^{ab}`. -/
theorem pairBracket_swap (e : ι → I → I → A) (a b : I) (i j : ι) : pairBracket e a b j i = -pairBracket e a b i j := by
  rw [pairBracket, pairBracket, neg_sub]

namespace IsSpinSystem

variable {d : ι → A} {q : ι → ι → A} {e : ι → I → I → A} (h : IsSpinSystem d q e)
include h

/-- `ω_{ij} = ω_{ji}` for different points. -/
theorem casimir_swap {i j : ι} (hij : i ≠ j) : casimir e j i = casimir e i j := by
  rw [casimir, casimir, Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => (h.comm hij a b b a).symm

/-- `[e_ab^{(i)}, ω_{ij}] = D_{ij}^{ab}`. -/
theorem mul_casimir_left {i j : ι} (hij : i ≠ j) (a b : I) :
    e i a b * casimir e i j = casimir e i j * e i a b + pairBracket e a b i j := by
  have h1 (c c' : I) : e i a b * (e i c c' * e j c' c) = e i c c' * e j c' c * e i a b +
      ((if b = c then e i a c' * e j c' b else 0) - if a = c' then e j a c * e i c b else 0) := by
    rw [mul_assoc (e i c c'), ← (h.comm hij a b c' c).eq, ← mul_assoc, ← mul_assoc, h.bracket]
    split_ifs with h1 h2 h2
    · subst h1 h2; rw [(h.comm hij b b a b).symm.eq]; noncomm_ring
    · subst h1; noncomm_ring
    · subst h2; rw [(h.comm hij c b a c).symm.eq]; noncomm_ring
    · noncomm_ring
  simp only [casimir, Finset.mul_sum, Finset.sum_mul, h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, pairBracket, spinPairProd]
  rw [Finset.sum_comm (f := fun c c' => if b = c then e i a c' * e j c' b else 0)]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- `[e_ab^{(j)}, ω_{ij}] = -D_{ij}^{ab}`. -/
theorem mul_casimir_right {i j : ι} (hij : i ≠ j) (a b : I) :
    e j a b * casimir e i j = casimir e i j * e j a b - pairBracket e a b i j := by
  rw [← h.casimir_swap hij, h.mul_casimir_left hij.symm, pairBracket_swap, sub_eq_add_neg]

/-- `ω_{ij}` commutes with the spins at all other points. -/
theorem commute_casimir {i j k : ι} (hi : k ≠ i) (hj : k ≠ j) (a b : I) : Commute (e k a b) (casimir e i j) :=
  Commute.sum_right _ _ _ fun c _ => Commute.sum_right _ _ _ fun c' _ =>
    (h.comm hi a b c c').mul_right (h.comm hj a b c' c)

/-- The commutator of a spin with `ω_{ij}`, in one formula for all points. -/
theorem casimir_mul [DecidableEq ι] {i j : ι} (hij : i ≠ j) (k : ι) (a b : I) : casimir e i j * e k a b =
    e k a b * casimir e i j + (if k = j then pairBracket e a b i j else 0) -
      if k = i then pairBracket e a b i j else 0 := by
  by_cases h1 : k = i
  · subst h1
    rw [ite_eq_right hij, ite_eq_left rfl, h.mul_casimir_left hij]; abel
  by_cases h2 : k = j
  · subst h2
    rw [ite_eq_left rfl, ite_eq_right h1, h.mul_casimir_right hij]; abel
  · rw [ite_eq_right h1, ite_eq_right h2, (h.commute_casimir h1 h2 a b).eq, add_zero, sub_zero]

/-- **The commutator of `ω_{ij}` with a sum over pairs of points.** For antisymmetric functions `q` it is
`∑ₗ (q_{il} - q_{jl}) ∑_c (e_ac^{(l)} D_{ij}^{cb} - D_{ij}^{ac} e_cb^{(l)})`. -/
theorem casimir_comm_sum [DecidableEq ι] [Fintype ι] (hq : ∀ i j, q j i = -q i j) {i j : ι} (hij : i ≠ j) (a b : I) :
    casimir e i j * ∑ k, ∑ l, q k l * spinPairProd e a b k l =
      (∑ k, ∑ l, q k l * spinPairProd e a b k l) * casimir e i j +
        ∑ l, (q i l - q j l) * ∑ c, (e l a c * pairBracket e c b i j - pairBracket e a c i j * e l c b) := by
  have hc (k l : ι) : Commute (casimir e i j) (q k l) :=
    (Commute.sum_right _ _ _ fun a _ => Commute.sum_right _ _ _ fun b _ =>
      (h.inv_comm k l i a b).mul_right (h.inv_comm k l j b a)).symm
  let f (k l : ι) (c : I) : A := q k l * (pairBracket e a c i j * e l c b)
  let g (k l : ι) (c : I) : A := q k l * (e k a c * pairBracket e c b i j)
  -- one pair of points
  have h1 (k l : ι) : casimir e i j * (q k l * spinPairProd e a b k l) =
      q k l * spinPairProd e a b k l * casimir e i j + ((∑ c, if k = j then f k l c else 0) -
        (∑ c, if k = i then f k l c else 0) + (∑ c, if l = j then g k l c else 0) -
          ∑ c, if l = i then g k l c else 0) := by
    rw [← mul_assoc, (hc k l).eq, mul_assoc, mul_assoc, spinPairProd, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← mul_assoc (casimir e i j), h.casimir_mul hij k a c]
    have h2 : e k a c * casimir e i j * e l c b = e k a c * (e l c b * casimir e i j +
        (if l = j then pairBracket e c b i j else 0) - if l = i then pairBracket e c b i j else 0) := by
      rw [mul_assoc, h.casimir_mul hij l c b]
    rw [sub_mul, add_mul, h2]
    simp only [f, g]
    split_ifs <;> noncomm_ring
  -- the sums over the points
  have h3 (F : ι → ι → I → A) (p : ι) : ∑ k, ∑ l, ∑ c, (if k = p then F k l c else 0) = ∑ l, ∑ c, F p l c := by
    rw [Finset.sum_eq_single_of_mem p (Finset.mem_univ p) fun k _ hk =>
      Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun c _ => ite_eq_right hk]
    simp only [ite_true]
  have h4 (F : ι → ι → I → A) (p : ι) : ∑ k, ∑ l, ∑ c, (if l = p then F k l c else 0) = ∑ k, ∑ c, F k p c := by
    rw [Finset.sum_comm]
    exact h3 (fun l k c => F k l c) p
  simp only [Finset.mul_sum, Finset.sum_mul, h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, h3, h4]
  rw [add_right_inj, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [f, g]
  rw [hq i l, hq j l]
  noncomm_ring

omit h [DecidableEq I] in
/-- **The three elements `Y` for the cyclic permutations of three points add up to zero.** -/
theorem sum_cyclic_eq_zero (e : ι → I → I → A) (a b : I) (i j l : ι) :
    ∑ c, (e l a c * pairBracket e c b i j - pairBracket e a c i j * e l c b) +
      ∑ c, (e i a c * pairBracket e c b j l - pairBracket e a c j l * e i c b) +
        ∑ c, (e j a c * pairBracket e c b l i - pairBracket e a c l i * e j c b) = 0 := by
  let t (i j k : ι) : A := ∑ c, ∑ c', e i a c * (e j c c' * e k c' b)
  have h1 (i j l : ι) : ∑ c, (e l a c * pairBracket e c b i j - pairBracket e a c i j * e l c b) =
      t l i j - t l j i - (t i j l - t j i l) := by
    have h2 (i j k : ι) : ∑ c, spinPairProd e a c i j * e k c b = t i j k := by
      simp only [t, spinPairProd, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [mul_assoc]
    have h3 (i j k : ι) : ∑ c, e i a c * spinPairProd e c b j k = t i j k := by
      simp only [t, spinPairProd, Finset.mul_sum]
    simp only [pairBracket, mul_sub, sub_mul, Finset.sum_sub_distrib, h2, h3]
  rw [h1, h1, h1]
  abel

/-- The commutator of `ω_{ij}` with `D_{ij}^{ab}`, in the form of `casimir_comm_sum`. -/
theorem casimir_comm_pairBracket {i j : ι} (hij : i ≠ j) (a b : I) :
    casimir e i j * pairBracket e a b i j - pairBracket e a b i j * casimir e i j =
      ∑ c, (e i a c * pairBracket e c b i j - pairBracket e a c i j * e i c b) +
        ∑ c, (e j a c * pairBracket e c b i j - pairBracket e a c i j * e j c b) := by
  have h1 (c : I) : casimir e i j * (e i a c * e j c b) - e i a c * e j c b * casimir e i j =
      e i a c * pairBracket e c b i j - pairBracket e a c i j * e j c b := by
    have h2 := h.mul_casimir_left hij a c
    have h3 := h.mul_casimir_right hij c b
    linear_combination (norm := noncomm_ring) -h2 * e j c b - e i a c * h3
  have h1' (c : I) : casimir e i j * (e j a c * e i c b) - e j a c * e i c b * casimir e i j =
      pairBracket e a c i j * e i c b - e j a c * pairBracket e c b i j := by
    have h2 := h.mul_casimir_right hij a c
    have h3 := h.mul_casimir_left hij c b
    linear_combination (norm := noncomm_ring) -h2 * e i c b - e j a c * h3
  have h4 : casimir e i j * spinPairProd e a b i j - spinPairProd e a b i j * casimir e i j =
      ∑ c, (e i a c * pairBracket e c b i j - pairBracket e a c i j * e j c b) := by
    rw [spinPairProd, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun c _ => h1 c
  have h5 : casimir e i j * spinPairProd e a b j i - spinPairProd e a b j i * casimir e i j =
      ∑ c, (pairBracket e a c i j * e i c b - e j a c * pairBracket e c b i j) := by
    rw [spinPairProd, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun c _ => h1' c
  have h6 : casimir e i j * pairBracket e a b i j - pairBracket e a b i j * casimir e i j =
      casimir e i j * spinPairProd e a b i j - spinPairProd e a b i j * casimir e i j -
        (casimir e i j * spinPairProd e a b j i - spinPairProd e a b j i * casimir e i j) := by
    rw [pairBracket]; noncomm_ring
  rw [h6, h4, h5, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => by abel

end IsSpinSystem

/-! ### The operators -/

variable [Fintype ι]

/-- **The first-order operator** `Q^{ab} = ∑ᵢ mᵢ e_ab^{(i)} ∂ᵢ + ε ∑_{i,j} q_{ij} B_{ij}^{ab}`. -/
def spinCharge (m : ι → R) (ε : R) (d : ι → A) (q : ι → ι → A) (e : ι → I → I → A) (a b : I) : A :=
  ∑ i, m i • (e i a b * d i) + ε • ∑ i, ∑ j, q i j * spinPairProd e a b i j

/-- **The Hamiltonian** `H = ∑ᵢ mᵢ ∂ᵢ² - ∑_{i,j} q_{ij}² (w_{ij} + ε ω_{ij})` of particles with spin. -/
def spinHamiltonianOf (m : ι → R) (ε : R) (w : ι → ι → R) (d : ι → A) (q : ι → ι → A) (e : ι → I → I → A) : A :=
  ∑ i, m i • d i ^ 2 - ∑ i, ∑ j, q i j ^ 2 * (w i j • 1 + ε • casimir e i j)

/-! ### The commutator -/

namespace IsInverseDifferences

variable {d : ι → A} {q : ι → ι → A} (hq : IsInverseDifferences d q)
include hq

omit [Fintype ι] in
/-- The derivative of `q_{ij}` with respect to the second point. -/
theorem deriv_right (i j : ι) : d j * q i j = q i j * d j + q i j ^ 2 := by
  have h := hq.deriv j i
  rw [hq.swap i j] at h
  linear_combination (norm := noncomm_ring) -h

omit [Fintype ι] in
/-- The second derivative of `q_{ij}` with respect to the first point, as a commutator. -/
theorem deriv_sq_left (i j : ι) :
    d i ^ 2 * q i j = q i j * d i ^ 2 - (2 : R) • (q i j ^ 2 * d i) + (2 : R) • q i j ^ 3 := by
  have h := hq.deriv i j
  rw [two_smul, two_smul]
  linear_combination (norm := noncomm_ring) d i * h + h * d i - h * q i j - q i j * h

omit [Fintype ι] in
/-- The second derivative of `q_{ij}` with respect to the second point, as a commutator. -/
theorem deriv_sq_right (i j : ι) :
    d j ^ 2 * q i j = q i j * d j ^ 2 + (2 : R) • (q i j ^ 2 * d j) + (2 : R) • q i j ^ 3 := by
  have h := hq.deriv_right i j
  rw [two_smul, two_smul]
  linear_combination (norm := noncomm_ring) d j * h + h * d j + h * q i j + q i j * h

/-- The commutator of the kinetic term with `q_{ij}`. -/
theorem kinetic_comm [DecidableEq ι] (m : ι → R) {i j : ι} (hij : i ≠ j) :
    (∑ k, m k • d k ^ 2) * q i j - q i j * ∑ k, m k • d k ^ 2 =
      (2 : R) • (q i j ^ 2 * (m j • d j - m i • d i)) + (2 * (m i + m j)) • q i j ^ 3 := by
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_eq_add i j hij (fun k _ hk => by
    rw [smul_mul_assoc, mul_smul_comm, ((hq.deriv_of_ne hk.1 hk.2).pow_left 2).eq, sub_self])
    (fun h => absurd (Finset.mem_univ i) h) fun h => absurd (Finset.mem_univ j) h, smul_mul_assoc, smul_mul_assoc,
    mul_smul_comm, mul_smul_comm, hq.deriv_sq_left (R := R), hq.deriv_sq_right (R := R), mul_sub, mul_smul_comm,
    mul_smul_comm]
  module

end IsInverseDifferences

namespace IsSpinSystem

variable {d : ι → A} {q : ι → ι → A} {e : ι → I → I → A} (h : IsSpinSystem d q e)
include h

omit [Fintype ι] in
/-- The products of two spins commute with functions. -/
theorem inv_commute_pairProd (i j k l : ι) (a b : I) : Commute (q i j) (spinPairProd e a b k l) :=
  Commute.sum_right _ _ _ fun c _ => (h.inv_comm i j k a c).mul_right (h.inv_comm i j l c b)

omit [Fintype ι] in
/-- The products of two spins commute with derivatives. -/
theorem deriv_commute_pairProd (i k l : ι) (a b : I) : Commute (d i) (spinPairProd e a b k l) :=
  Commute.sum_right _ _ _ fun c _ => (h.deriv_comm i k a c).mul_right (h.deriv_comm i l c b)

omit [Fintype ι] in
/-- The invariant of two spins commutes with functions. -/
theorem inv_commute_casimir (i j k l : ι) : Commute (q i j) (casimir e k l) :=
  Commute.sum_right _ _ _ fun a _ => Commute.sum_right _ _ _ fun b _ =>
    (h.inv_comm i j k a b).mul_right (h.inv_comm i j l b a)

omit [Fintype ι] in
/-- The invariant of two spins commutes with derivatives. -/
theorem deriv_commute_casimir (i k l : ι) : Commute (d i) (casimir e k l) :=
  Commute.sum_right _ _ _ fun a _ => Commute.sum_right _ _ _ fun b _ =>
    (h.deriv_comm i k a b).mul_right (h.deriv_comm i l b a)

variable (hq : IsInverseDifferences d q)
include hq

/-- The commutator of the kinetic term of `H` with the potential of `Q^{ab}`. -/
theorem kinetic_comm_potential [DecidableEq ι] (m : ι → R) (a b : I) :
    (∑ k, m k • d k ^ 2) * (∑ i, ∑ j, q i j * spinPairProd e a b i j) -
      (∑ i, ∑ j, q i j * spinPairProd e a b i j) * ∑ k, m k • d k ^ 2 =
        ∑ i, ∑ j, ((2 : R) • (q i j ^ 2 * (m j • d j - m i • d i) * spinPairProd e a b i j) +
          (2 * (m i + m j)) • (q i j ^ 3 * spinPairProd e a b i j)) := by
  let κ : A := ∑ k, m k • d k ^ 2
  have hc (i j : ι) : Commute κ (spinPairProd e a b i j) :=
    Commute.sum_left _ _ _ fun k _ => ((h.deriv_commute_pairProd k i j a b).pow_left 2).smul_left _
  change κ * _ - _ * κ = _
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst hij; simp only [hq.self]; simp
  rw [mul_assoc (q i j), ← (hc i j).eq, ← mul_assoc, ← mul_assoc, ← sub_mul, hq.kinetic_comm m hij, add_mul,
    smul_mul_assoc, smul_mul_assoc]

omit [Algebra R A] [Fintype I] [DecidableEq I] [Fintype ι] h hq in
/-- A commutator in an associative algebra. -/
private theorem mul_mul_sub_mul_mul {x f D' W y : A} (hx : Commute x f) (hW : Commute D' W)
    (hf : D' * f = f * D' - f ^ 2) (hy : W * x = x * W - y) :
    f ^ 2 * W * (x * D') - x * D' * (f ^ 2 * W) = f ^ 3 * (x * W) + f ^ 3 * (x * W) - f ^ 2 * y * D' := by
  have h1 : D' * f ^ 2 = f ^ 2 * D' - 2 * f ^ 3 := by linear_combination (norm := noncomm_ring) hf * f + f * hf
  linear_combination (norm := noncomm_ring) f ^ 2 * hy * D' - x * h1 * W - (hx.pow_right 2).eq * D' * W +
    2 * (hx.pow_right 3).eq * W - f ^ 2 * x * hW.eq

/-- The commutator of the potential of `H` with the kinetic term of `Q^{ab}`. -/
theorem potential_comm_kinetic [DecidableEq ι] (m : ι → R) (ε : R) (w : ι → ι → R) (a b : I) :
    (∑ i, ∑ j, q i j ^ 2 * (w i j • 1 + ε • casimir e i j)) * (∑ k, m k • (e k a b * d k)) -
      (∑ k, m k • (e k a b * d k)) * ∑ i, ∑ j, q i j ^ 2 * (w i j • 1 + ε • casimir e i j) =
        ∑ i, ∑ j, (ε • (q i j ^ 2 * (m j • d j - m i • d i) * pairBracket e a b i j) +
          (2 : R) • (q i j ^ 3 * ((m i • e i a b - m j • e j a b) * (w i j • 1 + ε • casimir e i j)))) := by
  let κ : A := ∑ k, m k • (e k a b * d k)
  change _ * κ - κ * _ = _
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst hij; simp only [hq.self]; simp
  let W : A := w i j • 1 + ε • casimir e i j
  change q i j ^ 2 * W * κ - κ * (q i j ^ 2 * W) = _
  -- the terms with other points vanish
  have h1 (k : ι) (hk : k ≠ i ∧ k ≠ j) :
      q i j ^ 2 * W * m k • (e k a b * d k) - m k • (e k a b * d k) * (q i j ^ 2 * W) = 0 := by
    have h2 : Commute (e k a b * d k) (q i j ^ 2 * W) := by
      refine Commute.mul_left (Commute.mul_right ((h.inv_comm i j k a b).symm.pow_right 2) ?_)
        (Commute.mul_right ((hq.deriv_of_ne hk.1 hk.2).pow_right 2) ?_)
      · exact ((Commute.one_right _).smul_right _).add_right ((h.commute_casimir hk.1 hk.2 a b).smul_right _)
      · exact ((Commute.one_right _).smul_right _).add_right ((h.deriv_commute_casimir k i j).smul_right _)
    rw [mul_smul_comm, smul_mul_assoc, h2.eq, sub_self]
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_eq_add i j hij (fun k _ hk => h1 k hk)
    (fun h => absurd (Finset.mem_univ i) h) fun h => absurd (Finset.mem_univ j) h]
  have hWd (k : ι) : W * d k = d k * W :=
    ((((Commute.one_right _).smul_right _).add_right ((h.deriv_commute_casimir k i j).smul_right _)).eq).symm
  have hWi : W * e i a b = e i a b * W - ε • pairBracket e a b i j := by
    simp only [W, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h.mul_casimir_left hij]
    module
  have hWj : W * e j a b = e j a b * W - ε • pairBracket e a b j i := by
    simp only [W, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h.mul_casimir_right hij,
      pairBracket_swap e a b i j]
    module
  have hDd (k l l' : ι) : pairBracket e a b l l' * d k = d k * pairBracket e a b l l' :=
    ((h.deriv_commute_pairProd k l l' a b).sub_right (h.deriv_commute_pairProd k l' l a b)).eq.symm
  have h2 := mul_mul_sub_mul_mul (h.inv_comm i j i a b).symm (hWd i).symm (hq.deriv i j) hWi
  have h3 := mul_mul_sub_mul_mul (h.inv_comm j i j a b).symm (hWd j).symm (hq.deriv j i) hWj
  have h4 : q j i ^ 2 = q i j ^ 2 := by rw [hq.swap i j, neg_sq]
  have h5 : q j i ^ 3 = -q i j ^ 3 := by rw [hq.swap i j, Odd.neg_pow (by decide)]
  rw [h4, h5, pairBracket_swap e a b i j] at h3
  rw [mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, ← smul_sub, ← smul_sub, h2, h3]
  simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, hDd, neg_mul, mul_neg, smul_neg, W]
  module

/-- The commutator of the two potentials: the terms for two points. The terms for three points add up to zero. -/
theorem potential_comm_potential [DecidableEq ι] [Algebra ℚ R] (ε : R) (w : ι → ι → R) (a b : I) :
    (∑ i, ∑ j, q i j ^ 2 * (w i j • 1 + ε • casimir e i j)) * (∑ k, ∑ l, q k l * spinPairProd e a b k l) -
      (∑ k, ∑ l, q k l * spinPairProd e a b k l) * ∑ i, ∑ j, q i j ^ 2 * (w i j • 1 + ε • casimir e i j) =
        ∑ i, ∑ j, ε • (q i j ^ 3 * (casimir e i j * pairBracket e a b i j -
          pairBracket e a b i j * casimir e i j)) := by
  let V : A := ∑ k, ∑ l, q k l * spinPairProd e a b k l
  let y (i j l : ι) : A := ∑ c, (e l a c * pairBracket e c b i j - pairBracket e a c i j * e l c b)
  have hc (i j : ι) : Commute (q i j) V := Commute.sum_right _ _ _ fun k _ => Commute.sum_right _ _ _ fun l _ =>
    (hq.comm i j k l).mul_right (h.inv_commute_pairProd i j k l a b)
  -- the commutator for one pair `(i, j)`
  have h1 (i j : ι) : q i j ^ 2 * (w i j • 1 + ε • casimir e i j) * V - V * (q i j ^ 2 * (w i j • 1 +
      ε • casimir e i j)) = ε • ∑ l, q i j ^ 2 * ((q i l - q j l) * y i j l) := by
    by_cases hij : i = j
    · subst hij; simp [hq.self]
    have h2 := h.casimir_comm_sum hq.swap hij a b
    change casimir e i j * V = V * casimir e i j + ∑ l, (q i l - q j l) * y i j l at h2
    rw [← Finset.mul_sum, ← sub_eq_iff_eq_add'.mpr h2, mul_add, mul_smul_comm, mul_smul_comm, mul_one, add_mul, mul_add,
      smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm, ((hc i j).pow_left 2).eq, ← mul_assoc V,
      ← ((hc i j).pow_left 2).eq]
    simp only [mul_sub, mul_assoc]
    module
  -- the three functions for three points
  let c (i j l : ι) : A := if i ≠ j ∧ j ≠ l ∧ l ≠ i then q i j * (q j l * q l i) else 0
  have hc0 {i j l : ι} (h' : ¬(i ≠ j ∧ j ≠ l ∧ l ≠ i)) : c i j l = 0 := ite_eq_right h'
  have h3 {i j l : ι} (hij : i ≠ j) (hjl : j ≠ l) (hli : l ≠ i) : q i j ^ 2 * (q i l - q j l) = c i j l := by
    rw [show c i j l = q i j * (q j l * q l i) from ite_eq_left ⟨hij, hjl, hli⟩]
    have h4 := hq.cyclic hij hjl hli
    rw [hq.swap i l] at h4 ⊢
    linear_combination (norm := noncomm_ring) -q i j * h4 + q i j * (hq.comm i j i l).eq
  have h4 (i j : ι) (hij : i ≠ j) : ∑ l, q i j ^ 2 * ((q i l - q j l) * y i j l) =
      q i j ^ 3 * (casimir e i j * pairBracket e a b i j - pairBracket e a b i j * casimir e i j) +
        ∑ l, c i j l * y i j l := by
    have h5 (l : ι) : q i j ^ 2 * ((q i l - q j l) * y i j l) = (if l = i then q i j ^ 3 * y i j l else 0) +
        (if l = j then q i j ^ 3 * y i j l else 0) + c i j l * y i j l := by
      by_cases hi : l = i
      · subst hi
        rw [ite_eq_left rfl, ite_eq_right hij, hq.self, hq.swap l j, hc0 fun h' => h'.2.2 rfl]
        noncomm_ring
      by_cases hj : l = j
      · subst hj
        rw [ite_eq_left rfl, ite_eq_right hi, hq.self, hc0 fun h' => h'.2.1 rfl]
        noncomm_ring
      · rw [ite_eq_right hi, ite_eq_right hj, ← h3 hij (Ne.symm hj) hi]
        noncomm_ring
    rw [h.casimir_comm_pairBracket hij, Finset.sum_congr rfl fun l _ => h5 l, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_ite_eq' _ i, Finset.sum_ite_eq' _ j, ite_eq_left (Finset.mem_univ i),
      ite_eq_left (Finset.mem_univ j), mul_add]
  -- the terms for three points
  have hcyc (i j l : ι) : c i j l = c j l i := by
    simp only [c]
    by_cases hd : i ≠ j ∧ j ≠ l ∧ l ≠ i
    · rw [ite_eq_left hd, ite_eq_left ⟨hd.2.1, hd.2.2, hd.1⟩, ((hq.comm i j j l).mul_right (hq.comm i j l i)).eq,
        mul_assoc]
    · rw [ite_eq_right hd, ite_eq_right fun h' => hd ⟨h'.2.2, h'.1, h'.2.1⟩]
  have hsum : ∑ i, ∑ j, ∑ l, c i j l * y i j l = 0 := by
    have hrot (F : ι → ι → ι → A) : ∑ i, ∑ j, ∑ l, F j l i = ∑ i, ∑ j, ∑ l, F i j l := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
    have h5 : ∑ i, ∑ j, ∑ l, (c i j l * y i j l + c j l i * y j l i + c l i j * y l i j) = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun l _ => by
        rw [← hcyc i j l, hcyc l i j, ← mul_add, ← mul_add]
        exact (congrArg _ (sum_cyclic_eq_zero e a b i j l)).trans (mul_zero _)
    simp only [Finset.sum_add_distrib] at h5
    rw [hrot fun i j l => c i j l * y i j l, hrot fun i j l => c j l i * y j l i,
      hrot fun i j l => c i j l * y i j l] at h5
    have h6 : (3 : R) • ∑ i, ∑ j, ∑ l, c i j l * y i j l = 0 := by
      rw [← h5]; module
    have h7 : algebraMap ℚ R (1 / 3) * 3 = 1 := by
      rw [← map_ofNat (algebraMap ℚ R) 3, ← map_mul]; norm_num
    rw [← one_smul R (∑ i, ∑ j, ∑ l, c i j l * y i j l), ← h7, mul_smul, h6, smul_zero]
  change _ * V - V * _ = _
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have h8 (i j : ι) : q i j ^ 2 * (w i j • 1 + ε • casimir e i j) * V - V * (q i j ^ 2 * (w i j • 1 +
      ε • casimir e i j)) = ε • (q i j ^ 3 * (casimir e i j * pairBracket e a b i j -
        pairBracket e a b i j * casimir e i j)) + ε • ∑ l, c i j l * y i j l := by
    by_cases hij : i = j
    · subst hij; simp [hq.self, c]
    · rw [h1, h4 i j hij, smul_add]
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, h8, Finset.sum_add_distrib]
  rw [add_eq_left]
  simp only [← Finset.smul_sum, hsum, smul_zero]

omit [DecidableEq I] h hq in
/-- A sum over pairs of points with the antisymmetric elements `D_{ij}^{ab}`. -/
theorem sum_mul_pairBracket (f : ι → ι → A) (a b : I) :
    ∑ i, ∑ j, f i j * pairBracket e a b i j = ∑ i, ∑ j, (f i j - f j i) * spinPairProd e a b i j := by
  simp only [pairBracket, mul_sub, sub_mul, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i j => f j i * spinPairProd e a b i j)]

/-- **The Hamiltonian commutes with the first-order operator.** The hypothesis is an identity for the spins at two
points. -/
theorem commute_spinHamiltonianOf_spinCharge [DecidableEq ι] [Algebra ℚ R] {m : ι → R} {ε : R} {w : ι → ι → R}
    {a b : I} (H : ∀ i j, i ≠ j → (ε * (m i + m j)) • pairBracket e a b i j +
      (2 : R) • ((m j • e j a b - m i • e i a b) * (w i j • 1 + ε • casimir e i j)) =
        ε ^ 2 • (casimir e i j * pairBracket e a b i j - pairBracket e a b i j * casimir e i j)) :
    Commute (spinHamiltonianOf m ε w d q e) (spinCharge m ε d q e a b) := by
  have h1 := h.kinetic_comm_potential hq m a b
  have h2 := h.potential_comm_kinetic hq m ε w a b
  have h3 := h.potential_comm_potential hq ε w a b
  have h4 : (∑ k, m k • d k ^ 2) * (∑ k, m k • (e k a b * d k)) = (∑ k, m k • (e k a b * d k)) * ∑ k, m k • d k ^ 2 :=
    Commute.sum_left _ _ _ fun k _ => Commute.sum_right _ _ _ fun l _ => (Commute.smul_left (Commute.smul_right
      (((h.deriv_comm k l a b).mul_right (hq.deriv_comm k l)).pow_left 2) _) _)
  -- the sums over the pairs of points are made antisymmetric
  have h5 : ∑ i, ∑ j, ε • (q i j ^ 2 * (m j • d j - m i • d i) * pairBracket e a b i j) =
      ∑ i, ∑ j, (ε * 2) • (q i j ^ 2 * (m j • d j - m i • d i) * spinPairProd e a b i j) := by
    simp only [← Finset.smul_sum]
    rw [sum_mul_pairBracket, mul_smul]
    refine congrArg _ ?_
    simp only [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hq.swap i j, neg_sq, ← smul_mul_assoc, ← mul_sub, ← mul_smul_comm]
    congr 2
    module
  have h6 : ∑ i, ∑ j, (ε * (2 * (m i + m j))) • (q i j ^ 3 * spinPairProd e a b i j) =
      ∑ i, ∑ j, (ε * (m i + m j)) • (q i j ^ 3 * pairBracket e a b i j) := by
    simp only [← smul_mul_assoc]
    rw [sum_mul_pairBracket]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hq.swap i j, Odd.neg_pow (by decide)]
    congr 1
    module
  -- the terms with the third power of `q_{ij}` cancel by the hypothesis
  have h7 : ∑ i, ∑ j, ((ε * (m i + m j)) • (q i j ^ 3 * pairBracket e a b i j) -
      (2 : R) • (q i j ^ 3 * ((m i • e i a b - m j • e j a b) * (w i j • 1 + ε • casimir e i j))) -
        ε • ε • (q i j ^ 3 * (casimir e i j * pairBracket e a b i j - pairBracket e a b i j * casimir e i j))) = 0 :=
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
      by_cases hij : i = j
      · subst hij; simp [hq.self]
      · have h8 : q i j ^ 3 * _ = q i j ^ 3 * _ := congrArg (q i j ^ 3 * ·) (H i j hij)
        rw [mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm] at h8
        rw [smul_smul, ← pow_two, ← h8, ← neg_sub (m j • e j a b) (m i • e i a b), neg_mul, mul_neg]
        module
  have h9 (T U K V : A) : (T - U) * (K + ε • V) - (K + ε • V) * (T - U) =
      (T * K - K * T) + ε • (T * V - V * T) - (U * K - K * U) - ε • (U * V - V * U) := by
    simp only [sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
    module
  rw [commute_iff_eq, ← sub_eq_zero, spinHamiltonianOf, spinCharge, h9, h1, h2, h3, h4, sub_self, zero_add]
  simp only [Finset.smul_sum, smul_add, Finset.sum_add_distrib, smul_smul ε, Finset.sum_sub_distrib] at h7 ⊢
  rw [h5, h6, ← h7]
  abel

end IsSpinSystem

end VertexAlgebraTools
