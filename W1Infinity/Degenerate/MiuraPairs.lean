module

public import W1Infinity.Degenerate.MiuraInsertions
public import W1Infinity.FormalCalculus.PairArrays

import W1Infinity.Degenerate.MiuraUniqueness
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Miura operators from pairs of line ends

Let `φ(x)` be a line that ends from the left and `χ(x')` a line that ends from the right, with the same parameter `ε`.
Suppose that their product has the form

`φ(x) χ(x') = (x - x')^{-1-λ} ∑_{d ≥ 0} (x' - x)^d W_d(x)`,

where `λ = -σ₃ψ/ε`. This is the channel of the vacuum if `W₀ = 1`. In formal terms, the condition is that the series
`(x - x')^{1+λ} φ(x) χ(x')` has poles of bounded order at `x = 0` on every vector (`IsVacuumChannel`). Then it can be
expanded in `x' - x`, and the coefficients are the fields `W_d` (`fusion`).

* `isInsertion_fusion`: the operator `∑_d λ(λ-1)⋯(λ-d+1) W_d(x) (-ε)^d (-ε∂)^{λ-d}` is an insertion with both actions,
  a line that crosses the surface.
* `fusion_eq_miuraField`: **if `W₀ = 1`, it is the Miura operator**: `(-εₖ)^d λₖ(λₖ-1)⋯(λₖ-d+1) W_d(x)` is the
  coefficient `t⁽ᵏ⁾_d(x)`, on every module and at every level.

So the integral kernel of a Miura operator is the product of two line ends. Gaiotto and Rapčák, arXiv:2012.04118, §3.4,
find this for one boson of another kind (`fusion_fock_eq_miuraField`), and Gaiotto and Zeng, arXiv:2603.08783,
(3.19)–(3.21), state it for all three kinds and general parameters. Here nothing is assumed about the surface except the
form of the product.

*Proof.* The product is an insertion with a left action at `x` and a right action at `x'`, without a potential between
them. Multiply by `(x - x')^{1+λ}`, and expand in `u = x' - x`. The kinetic term is `mulPower_kinetic` followed by
`taylorCoeff_kinetic`. The action of `x'ⁿ = (x + u)ⁿ` becomes the right action on `W_d ∂^{λ-d}`. The second statement
follows from the first one and `eq_miuraOp_iff`. -/

@[expose] public section

noncomputable section

namespace W1Infinity.Degenerate

open Calogero FormalCalculus
open W1Infinity.VOA W1Infinity.Fock VertexSuperAlgebra W1Inf Filter
open W1Infinity.Algebra hiding invFact
open Finset (range)

/-! ### The fusion of two line ends -/

variable {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₂ ψ : R} {M M' N : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M'] [AddCommGroup N] [Module R N]

/-- **The channel of the vacuum**: the series `(1 - x'/x)^μ φ(x) χ(x')` is bounded below in the powers of `x` on every
vector, uniformly in the powers of `x'`. Here `χ(x')` is bounded below as well. -/
structure IsVacuumChannel (φ : ℤ → N →ₗ[R] M') (χ : ℤ → M →ₗ[R] N) (μ : R) : Prop where
  /-- The field `χ` is bounded below on every vector. -/
  right : ∀ v, ∃ K : ℕ, ∀ j : ℤ, j < -K → χ j v = 0
  /-- The product, multiplied by `(1 - x'/x)^μ`, is bounded below in the powers of `x`. -/
  left : ∀ v, ∃ K : ℕ, ∀ p q : ℤ, p < -K → mulPower μ (fun i j => φ i (χ j v)) p q = 0

variable {φ : ℤ → N →ₗ[R] M'} {χ : ℤ → M →ₗ[R] N} {μ : R}

namespace IsVacuumChannel

variable (h : IsVacuumChannel φ χ μ)
include h

/-- The array of the regular part of the product is bounded. -/
theorem isBounded (v : M) : IsBounded (mulPower μ fun i j => φ i (χ j v)) := by
  obtain ⟨K, hK⟩ := h.right v
  obtain ⟨K', hK'⟩ := h.left v
  refine ⟨max K K', fun p q hpq => ?_⟩
  by_cases hp : p < -K'
  · exact hK' p q hp
  · rw [mulPower_eq_sum μ (L := 0) fun l _ => by rw [hK _ (by omega), map_zero], Finset.range_zero, Finset.sum_empty]

/-- A bound for two vectors at the same time. -/
theorem exists_right (v w : M) : ∃ K : ℤ, (∀ i j, j < K → φ i (χ j v) = 0) ∧ ∀ i j, j < K → φ i (χ j w) = 0 := by
  obtain ⟨K, hK⟩ := h.right v
  obtain ⟨K', hK'⟩ := h.right w
  exact ⟨-(max K K' : ℕ), fun i j hj => by rw [hK _ (by omega), map_zero],
    fun i j hj => by rw [hK' _ (by omega), map_zero]⟩

/-- The regular part of the product is linear in the vector. -/
theorem mulPower_add_smul' (c : R) (v w : M) (p q : ℤ) : mulPower μ (fun i j => φ i (χ j (v + c • w))) p q =
    mulPower μ (fun i j => φ i (χ j v)) p q + c • mulPower μ (fun i j => φ i (χ j w)) p q := by
  obtain ⟨K, hv, hw⟩ := h.exists_right v w
  rw [← mulPower_add_smul μ c hv hw]
  simp only [map_add, map_smul]

end IsVacuumChannel

/-- **The fields `W_d`** in the expansion `φ(x)χ(x') = (x - x')^{-μ} ∑ (x' - x)^d W_d(x)`: the coefficient of `xⁱ` in
`W_d`. The number `κ` is the power of `x'` in `χ(x')`. -/
def fusion (h : IsVacuumChannel φ χ μ) (κ : R) (x : ℤ × ℕ) : M →ₗ[R] M' where
  toFun v := taylorCoeff κ (mulPower μ fun i j => φ i (χ j v)) x.2 x.1
  map_add' v w := by
    have e := h.mulPower_add_smul' 1 v w
    simp only [one_smul] at e
    have e2 := antiSum_add_smul (fun q : ℤ => genChoose ((q : R) + κ) x.2) 1 (h.isBounded v) (h.isBounded w) (x.1 + x.2)
    simp only [one_smul] at e2
    rw [taylorCoeff, taylorCoeff, taylorCoeff, ← e2]
    exact congrArg (fun f => antiSum _ f _) (funext fun p => funext fun q => e p q)
  map_smul' c v := by
    have e := h.mulPower_add_smul' c 0 v
    have z : ∀ p q, mulPower μ (fun i j => φ i (χ j (0 : M))) p q = 0 := fun p q => by
      simp only [map_zero, mulPower, smul_zero, finsum_zero]
    have hz : IsBounded fun _ _ : ℤ => (0 : M') := ⟨0, fun _ _ _ => rfl⟩
    have e2 := antiSum_add_smul (fun q : ℤ => genChoose ((q : R) + κ) x.2) c hz (h.isBounded v) (x.1 + x.2)
    simp only [zero_add, z] at e e2
    rw [taylorCoeff, taylorCoeff, RingHom.id_apply]
    refine Eq.trans ?_ (e2.trans ?_)
    · exact congrArg (fun f => antiSum _ f _) (funext fun p => funext fun q => e p q)
    · rw [antiSum, finsum_eq_zero_of_forall_eq_zero fun q => smul_zero _, zero_add]

/-- The value of `W_d` on a vector is a Taylor coefficient of the regular part of the product. -/
theorem fusion_apply (h : IsVacuumChannel φ χ μ) (κ : R) (d : ℕ) (i : ℤ) (v : M) :
    fusion h κ (i, d) v = taylorCoeff κ (mulPower μ fun i j => φ i (χ j v)) d i := rfl

/-- The coefficients of `φ(x)χ(x')`, multiplied by `(1 - x'/x)^μ`. -/
def regularPart (φ : ℤ → N →ₗ[R] M') (χ : ℤ → M →ₗ[R] N) (μ : R) (v : M) (p q : ℤ) : M' :=
  mulPower μ (fun i j => φ i (χ j v)) p q

section Bounds

variable [VertexModule R (W1Inf R ε₁ ε₂ ψ) M]

/-- The powers of `x'` that occur in the products are bounded below, uniformly in the modes of the current. -/
theorem IsVacuumChannel.exists_right_bound (h : IsVacuumChannel φ χ μ) (q : ℤ) (v : M) : ∃ L : ℕ, ∀ l : ℕ, L ≤ l →
    χ (q - l) v = 0 ∧ χ (q - l + 2) v = 0 ∧ χ (q - l) (energyOp ε₁ ε₂ ψ M v) = 0 ∧
      ∀ m : ℕ, χ (q - l + m + 2) (modeJ ε₁ ε₂ ψ M m v) = 0 := by
  have b : ∀ (w : M) (c : ℤ), ∀ᶠ l : ℕ in atTop, χ (c - l) w = 0 := fun w c => by
    obtain ⟨K, hK⟩ := h.right w
    filter_upwards [eventually_ge_atTop ((c + K).toNat + 1)] with l hl
    exact hK _ (by omega)
  obtain ⟨m₀, hm⟩ := smooth_modeJ ε₁ ε₂ ψ M v
  obtain ⟨L, hL⟩ := eventually_atTop.mp ((b v q).and ((b v (q + 2)).and ((b (energyOp ε₁ ε₂ ψ M v) q).and
    ((Finset.eventually_all (range m₀)).mpr fun m _ => b (modeJ ε₁ ε₂ ψ M m v) (q + m + 2)))))
  refine ⟨L, fun l hl => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := hL l hl
  refine ⟨a1, by rw [show q - (l : ℤ) + 2 = q + 2 - l by ring]; exact a2, a3, fun m => ?_⟩
  by_cases hm' : m < m₀
  · rw [show q - (l : ℤ) + m + 2 = q + m + 2 - l by ring]
    exact a4 m (Finset.mem_range.mpr hm')
  · rw [hm m (by omega), map_zero]

/-- The arrays of the regular parts are bounded, uniformly in the modes of the current. -/
theorem IsVacuumChannel.exists_bound (h : IsVacuumChannel φ χ μ) (v : M) : ∃ K : ℕ, ∀ p q : ℤ, p < -K ∨ q < -K →
    regularPart φ χ μ v p q = 0 ∧ regularPart φ χ μ (energyOp ε₁ ε₂ ψ M v) p q = 0 ∧
      ∀ m : ℕ, regularPart φ χ μ (modeJ ε₁ ε₂ ψ M m v) p (q + m + 2) = 0 := by
  have b : ∀ (w : M) (c : ℕ), ∀ᶠ K : ℕ in atTop, ∀ p q : ℤ, p < -K ∨ q < -K → regularPart φ χ μ w p (q + c) = 0 :=
    fun w c => by
      obtain ⟨K, hK⟩ := h.isBounded w
      filter_upwards [eventually_ge_atTop (K + c)] with l hl p q hpq
      exact hK _ _ (by omega)
  obtain ⟨m₀, hm⟩ := smooth_modeJ ε₁ ε₂ ψ M v
  obtain ⟨K, hK⟩ := ((b v 0).and ((b (energyOp ε₁ ε₂ ψ M v) 0).and
    ((Finset.eventually_all (range m₀)).mpr fun m _ => b (modeJ ε₁ ε₂ ψ M m v) (m + 2)))).exists
  refine ⟨K, fun p q hpq => ?_⟩
  obtain ⟨a1, a2, a3⟩ := hK
  have a1 := a1 p q hpq
  have a2 := a2 p q hpq
  rw [Nat.cast_zero, add_zero] at a1 a2
  refine ⟨a1, a2, fun m => ?_⟩
  by_cases hm' : m < m₀
  · have := a3 m (Finset.mem_range.mpr hm') p q hpq
    rwa [Nat.cast_add, ← add_assoc] at this
  · rw [hm m (by omega), regularPart, mulPower]
    simp only [map_zero, smul_zero, finsum_zero]

end Bounds

section Laws

variable [VertexModule R (W1Inf R ε₁ ε₂ ψ) M] [VertexModule R (W1Inf R ε₁ ε₂ ψ) M']
  [VertexModule R (W1Inf R ε₁ ε₂ ψ) N] {ε ε' s s' : R}

/-- Finite linear combinations of equations of the form that appears for `energyOp`. -/
theorem eventually_sum_smul {ι : Type*} (S : Finset ι) (w : ι → R) {X Y Z : ι → M'} {A B : ℕ → ι → M'} {c c' : R}
    (h : ∀ l ∈ S, ∀ᶠ k : ℕ in atTop, energyOp ε₁ ε₂ ψ M' (X l) = Y l - c • Z l + c' •
      ∑ m ∈ range k, ((m : R) + 1) • (A m l - modeJ ε₁ ε₂ ψ M' (-(m : ℤ) - 2) (B m l))) :
    ∀ᶠ k : ℕ in atTop, energyOp ε₁ ε₂ ψ M' (∑ l ∈ S, w l • X l) =
      ∑ l ∈ S, w l • Y l - c • ∑ l ∈ S, w l • Z l + c' • ∑ m ∈ range k, ((m : R) + 1) •
        (∑ l ∈ S, w l • A m l - modeJ ε₁ ε₂ ψ M' (-(m : ℤ) - 2) (∑ l ∈ S, w l • B m l)) := by
  filter_upwards [(Finset.eventually_all S).mpr h] with k hk
  have e : ∀ m ∈ range k, ((m : R) + 1) • (∑ l ∈ S, w l • A m l - modeJ ε₁ ε₂ ψ M' (-(m : ℤ) - 2)
      (∑ l ∈ S, w l • B m l)) = ∑ l ∈ S, w l • (((m : R) + 1) • (A m l - modeJ ε₁ ε₂ ψ M' (-(m : ℤ) - 2) (B m l))) :=
    fun m _ => by
      rw [map_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_smul]
      module
  rw [Finset.sum_congr rfl e, Finset.sum_comm, Finset.smul_sum, Finset.smul_sum, map_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [map_smul, hk l hl, ← Finset.smul_sum]
  module

variable (h1 : IsInsertion ε₁ ε₂ ψ (leftEnd ε ε' s) (fieldOp φ))
  (h2 : IsInsertion ε₁ ε₂ ψ (rightEnd ε ε' s') (fieldOp χ))
include h1 h2

/-- The commutator of the modes of the current with the product of the two ends. -/
theorem modeJ_pair (n i j : ℤ) (v : M) : modeJ ε₁ ε₂ ψ M' n (φ i (χ j v)) =
    φ i (χ j (modeJ ε₁ ε₂ ψ M n v)) + ε' • φ i (χ (j - n) v) - ε' • φ (i - n) (χ j v) := by
  rw [(isInsertion_leftEnd_iff.mp h1).1, (isInsertion_rightEnd_iff.mp h2).1, map_add, map_smul]

/-- The commutator of `energyOp` with the product of the two ends. There is no potential between them. -/
theorem energyOp_pair (i j : ℤ) (v : M) : ∀ᶠ k : ℕ in atTop, energyOp ε₁ ε₂ ψ M' (φ i (χ j v)) =
    φ i (χ j (energyOp ε₁ ε₂ ψ M v)) - ε • ((((i : R) + 1 + s) * ((i : R) + 2 + s)) • φ (i + 2) (χ j v) -
      (((j : R) + 1 + s') * ((j : R) + 2 + s')) • φ i (χ (j + 2) v)) + (2 * sigma₃ ε₁ ε₂ * ε') •
        ∑ m ∈ range k, ((m : R) + 1) • (φ i (χ (j + m + 2) (modeJ ε₁ ε₂ ψ M m v)) -
          modeJ ε₁ ε₂ ψ M' (-(m : ℤ) - 2) (φ (i - m) (χ j v))) := by
  filter_upwards [(isInsertion_leftEnd_iff.mp h1).2 i (χ j v), (isInsertion_rightEnd_iff.mp h2).2 j v] with k hk hk'
  rw [hk, hk']
  simp only [map_add, map_smul, map_sum, smul_sub, Finset.sum_sub_distrib]
  module

/-- The commutator of the modes of the current with the regular part. -/
theorem modeJ_regularPart (h : IsVacuumChannel φ χ μ) (n p q : ℤ) (v : M) :
    modeJ ε₁ ε₂ ψ M' n (regularPart φ χ μ v p q) = regularPart φ χ μ (modeJ ε₁ ε₂ ψ M n v) p q +
      ε' • regularPart φ χ μ v p (q - n) - ε' • regularPart φ χ μ v (p - n) q := by
  obtain ⟨K, hK⟩ := h.right v
  obtain ⟨K', hK'⟩ := h.right (modeJ ε₁ ε₂ ψ M n v)
  let L := (q + K + K').toNat + n.natAbs + 1
  have e1 := mulPower_eq_sum μ (Φ := fun i j => φ i (χ j v)) (p := p) (q := q) (L := L) fun l hl => by
    rw [hK _ (by omega), map_zero]
  have e2 := mulPower_eq_sum μ (Φ := fun i j => φ i (χ j (modeJ ε₁ ε₂ ψ M n v))) (p := p) (q := q) (L := L)
    fun l hl => by rw [hK' _ (by omega), map_zero]
  have e3 := mulPower_eq_sum μ (Φ := fun i j => φ i (χ j v)) (p := p) (q := q - n) (L := L) fun l hl => by
    rw [hK _ (by omega), map_zero]
  have e4 := mulPower_eq_sum μ (Φ := fun i j => φ i (χ j v)) (p := p - n) (q := q) (L := L) fun l hl => by
    rw [hK _ (by omega), map_zero]
  rw [regularPart, regularPart, regularPart, regularPart, e1, e2, e3, e4, map_sum, Finset.smul_sum, Finset.smul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, modeJ_pair h1 h2, show q - (l : ℤ) - n = q - n - l by ring, show p + (l : ℤ) - n = p - n + l by ring]
  module

/-- The commutator of `energyOp` with the regular part. -/
theorem energyOp_regularPart (h : IsVacuumChannel φ χ μ) (p q : ℤ) (v : M) : ∀ᶠ k : ℕ in atTop,
    energyOp ε₁ ε₂ ψ M' (regularPart φ χ μ v p q) = regularPart φ χ μ (energyOp ε₁ ε₂ ψ M v) p q -
      ε • mulPower μ (fun i j => (((i : R) + 1 + s) * ((i : R) + 2 + s)) • φ (i + 2) (χ j v) -
        (((j : R) + 1 + s') * ((j : R) + 2 + s')) • φ i (χ (j + 2) v)) p q + (2 * sigma₃ ε₁ ε₂ * ε') •
          ∑ m ∈ range k, ((m : R) + 1) • (regularPart φ χ μ (modeJ ε₁ ε₂ ψ M m v) p (q + m + 2) -
            modeJ ε₁ ε₂ ψ M' (-(m : ℤ) - 2) (regularPart φ χ μ v (p - m) q)) := by
  obtain ⟨L, hL⟩ := h.exists_right_bound (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ) q v
  filter_upwards [eventually_sum_smul (range L) (fun l : ℕ => powerCoeff μ l) fun l _ =>
    energyOp_pair h1 h2 (p + l) (q - l) v] with k hk
  have e1 := mulPower_eq_sum μ (Φ := fun i j => φ i (χ j v)) (p := p) (q := q) (L := L) fun l hl => by
    rw [(hL l hl).1, map_zero]
  have e2 := mulPower_eq_sum μ (Φ := fun i j => φ i (χ j (energyOp ε₁ ε₂ ψ M v))) (p := p) (q := q) (L := L)
    fun l hl => by rw [(hL l hl).2.2.1, map_zero]
  have e3 := mulPower_eq_sum μ (Φ := fun i j => (((i : R) + 1 + s) * ((i : R) + 2 + s)) • φ (i + 2) (χ j v) -
    (((j : R) + 1 + s') * ((j : R) + 2 + s')) • φ i (χ (j + 2) v)) (p := p) (q := q) (L := L) fun l hl => by
      rw [(hL l hl).1, (hL l hl).2.1, map_zero, map_zero, smul_zero, smul_zero, sub_zero]
  rw [regularPart, regularPart, e1, e2, e3, hk]
  congr 2
  refine Finset.sum_congr rfl fun m _ => ?_
  have e4 := mulPower_eq_sum μ (Φ := fun i j => φ i (χ j (modeJ ε₁ ε₂ ψ M m v))) (p := p) (q := q + m + 2) (L := L)
    fun l hl => by
      have := (hL l hl).2.2.2 m
      rw [show q - (l : ℤ) + m + 2 = q + m + 2 - l by ring] at this
      rw [this, map_zero]
  have e5 := mulPower_eq_sum μ (Φ := fun i j => φ i (χ j v)) (p := p - m) (q := q) (L := L) fun l hl => by
    rw [(hL l hl).1, map_zero]
  rw [regularPart, regularPart, e4, e5]
  congr 2
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [show q - (l : ℤ) + m + 2 = q + m + 2 - l by ring]
  · refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
    rw [show p + (l : ℤ) - m = p - m + l by ring]

/-- The image of `(∂ₓ² - ∂ₓ'²) φ(x)χ(x')` after multiplication by `(1 - x'/x)^μ` is bounded below in both variables.
This does not hold for every product, because the derivatives of `(x - x')^{-μ}` produce the factor `1/(x - x')`. -/
theorem isBounded_kinetic (h : IsVacuumChannel φ χ μ) (hε : ε' * ε = 1) (v : M) :
    IsBounded (mulPower μ fun i j => (((i : R) + 1 + s) * ((i : R) + 2 + s)) • φ (i + 2) (χ j v) -
      (((j : R) + 1 + s') * ((j : R) + 2 + s')) • φ i (χ (j + 2) v)) := by
  obtain ⟨K, hK⟩ := h.exists_bound (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ) v
  refine ⟨K, fun p q hpq => ?_⟩
  obtain ⟨k, hk⟩ := (energyOp_regularPart h1 h2 h p q v).exists
  obtain ⟨a1, a2, a3⟩ := hK p q hpq
  have z : ∀ m ∈ range k, ((m : R) + 1) • (regularPart φ χ μ (modeJ ε₁ ε₂ ψ M m v) p (q + m + 2) -
      modeJ ε₁ ε₂ ψ M' (-(m : ℤ) - 2) (regularPart φ χ μ v (p - m) q)) = 0 := fun m _ => by
    rw [a3 m, (hK (p - m) q (by omega)).1, map_zero, sub_zero, smul_zero]
  rw [a1, a2, map_zero, Finset.sum_eq_zero z, smul_zero, add_zero, zero_sub, eq_comm, neg_eq_zero] at hk
  have := congrArg (ε' • ·) hk
  rwa [smul_smul, hε, one_smul, smul_zero] at this

variable (h : IsVacuumChannel φ χ μ)
include h

/-- The commutator of the modes of the current with the fields `W_d`. -/
theorem modeJ_fusion (n i : ℤ) (d : ℕ) (v : M) : modeJ ε₁ ε₂ ψ M' n (fusion h s' (i, d) v) =
    fusion h s' (i, d) (modeJ ε₁ ε₂ ψ M n v) + ε' • ∑ k ∈ range (d + 1), genChoose (n : R) k •
      fusion h s' (i - n + k, d - k) v - ε' • fusion h s' (i - n, d) v := by
  simp only [fusion_apply]
  rw [← taylorCoeff_right s' (h.isBounded v), ← taylorCoeff_left, taylorCoeff, taylorCoeff, taylorCoeff, taylorCoeff,
    antiSum_map _ _ (h.isBounded v)]
  have b1 : IsBounded fun p q => mulPower μ (fun i j => φ i (χ j v)) p (q - n) := by
    obtain ⟨K, hK⟩ := h.isBounded v
    exact ⟨K + n.natAbs, fun p q hpq => hK _ _ (by omega)⟩
  have b2 : IsBounded fun p q => mulPower μ (fun i j => φ i (χ j v)) (p - n) q := by
    obtain ⟨K, hK⟩ := h.isBounded v
    exact ⟨K + n.natAbs, fun p q hpq => hK _ _ (by omega)⟩
  have e1 := antiSum_add_smul (fun q : ℤ => genChoose ((q : R) + s') d) ε' (h.isBounded (modeJ ε₁ ε₂ ψ M n v)) b1
    (i + d)
  have e2 := antiSum_add_smul (fun q : ℤ => genChoose ((q : R) + s') d) (-ε')
    ((h.isBounded (modeJ ε₁ ε₂ ψ M n v)).add_smul b1 ε') b2 (i + d)
  rw [e1, neg_smul, ← sub_eq_add_neg] at e2
  rw [← e2]
  refine congrArg (fun f => antiSum _ f _) (funext fun p => funext fun q => ?_)
  rw [neg_smul, ← sub_eq_add_neg]
  exact modeJ_regularPart h1 h2 h n p q v

/-- The commutator of `energyOp` with the fields `W_d`. -/
theorem energyOp_fusion (hs : s + s' + μ = 0) (hε : ε' * ε = 1) (i : ℤ) (d : ℕ) (v : M) : ∀ᶠ k : ℕ in atTop,
    energyOp ε₁ ε₂ ψ M' (fusion h s' (i, d) v) = fusion h s' (i, d) (energyOp ε₁ ε₂ ψ M v) -
      ε • ((((i : R) + 1) * ((i : R) + 2)) • fusion h s' (i + 2, d) v +
        (2 * (((i : R) + 1) * (μ - 1 - d))) • fusion h s' (i + 1, d + 1) v) + (2 * sigma₃ ε₁ ε₂ * ε') •
          ∑ m ∈ range k, ((m : R) + 1) • (∑ j ∈ range (d + 1), genChoose ((-(m : ℤ) - 2 : ℤ) : R) j •
            fusion h s' (i + m + 2 + j, d - j) (modeJ ε₁ ε₂ ψ M m v) -
              modeJ ε₁ ε₂ ψ M' (-(m : ℤ) - 2) (fusion h s' (i - m, d) v)) := by
  have hT := isBounded_kinetic h1 h2 h hε v
  -- the kinetic term
  have kin := taylorCoeff_kinetic (μ := μ) (κ := s') hT (h.isBounded v) (fun p q => by
    obtain ⟨K, hK⟩ := h.right v
    exact mulPower_kinetic (Φ := fun i j => φ i (χ j v)) hs (K := -K) (fun i j hj => by rw [hK j hj, map_zero]) p q) d i
  simp only [fusion_apply]
  rw [← kin]
  -- a common bound for all arrays
  obtain ⟨K₁, hK₁⟩ := h.exists_bound (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ) v
  obtain ⟨K₂, hK₂⟩ := hT
  let K := K₁ + K₂
  let g : ℤ → R := fun q => genChoose ((q : R) + s') d
  filter_upwards [eventually_sum_smul (Finset.Icc (-(K : ℤ)) (i + d + K)) g fun q _ =>
    energyOp_regularPart h1 h2 h (i + d - q) q v] with k hk
  have e1 := antiSum_eq_sum g (f := regularPart φ χ μ v) (K := K) (fun p q hpq => (hK₁ p q (by omega)).1) (i + d)
  have e2 := antiSum_eq_sum g (f := regularPart φ χ μ (energyOp ε₁ ε₂ ψ M v)) (K := K)
    (fun p q hpq => (hK₁ p q (by omega)).2.1) (i + d)
  have e3 := antiSum_eq_sum g (K := K) (fun p q hpq => hK₂ p q (by omega)) (i + d)
  change energyOp ε₁ ε₂ ψ M' (antiSum g (regularPart φ χ μ v) (i + d)) =
    antiSum g (regularPart φ χ μ (energyOp ε₁ ε₂ ψ M v)) (i + d) - ε • antiSum g _ (i + d) + _
  rw [e1, e2, e3, hk]
  congr 2
  refine Finset.sum_congr rfl fun m _ => ?_
  have e4 := antiSum_eq_sum g (f := fun p q => regularPart φ χ μ (modeJ ε₁ ε₂ ψ M m v) p (q + m + 2)) (K := K)
    (fun p q hpq => (hK₁ p q (by omega)).2.2 m) (i + d)
  have e5 := antiSum_eq_sum g (f := fun p q => regularPart φ χ μ v (p - m) q) (K := K)
    (fun p q hpq => (hK₁ (p - m) q (by omega)).1) (i + d)
  rw [← e4, ← e5]
  congr 2
  · have r := taylorCoeff_right s' (h.isBounded (modeJ ε₁ ε₂ ψ M m v)) d i (-(m : ℤ) - 2)
    refine Eq.trans ?_ (r.trans ?_)
    · refine congrArg (fun f => antiSum g f (i + d)) (funext fun p => funext fun q => ?_)
      rw [regularPart, show q - (-(m : ℤ) - 2) = q + m + 2 by ring]
    · exact Finset.sum_congr rfl fun j _ => by rw [show i - (-(m : ℤ) - 2) + j = i + m + 2 + j by ring]
  · exact congrArg _ (taylorCoeff_left s' (regularPart φ χ μ v) d i m)

end Laws

section Fusion

variable [VertexModule R (W1Inf R ε₁ ε₂ ψ) M] [VertexModule R (W1Inf R ε₁ ε₂ ψ) M']
  [VertexModule R (W1Inf R ε₁ ε₂ ψ) N] {ε ε' s s' lam : R}

/-- **The fusion of two line ends is a line that crosses the surface.** Let `φ` end from the left and `χ` from the
right, with the same parameter `ε`, and let `φ(x)χ(x') = (x - x')^{-1-λ} ∑ (x' - x)^d W_d(x)` in the sense of
`IsVacuumChannel`. Then `∑_d λ(λ-1)⋯(λ-d+1) W_d(x) (-ε)^d (-ε∂)^{λ-d}` is an insertion with both actions. -/
theorem isInsertion_fusion (h1 : IsInsertion ε₁ ε₂ ψ (leftEnd ε ε' s) (fieldOp φ))
    (h2 : IsInsertion ε₁ ε₂ ψ (rightEnd ε ε' s') (fieldOp χ)) (h : IsVacuumChannel φ χ (1 + lam))
    (hs : s + s' + (1 + lam) = 0) (hε : ε' * ε = 1) : IsInsertion ε₁ ε₂ ψ (miuraLine (-ε) ε' lam)
      (fieldOp fun x : ℤ × ℕ => ((-ε) ^ x.2 * descPoch lam x.2) • fusion h s' x) := by
  -- the coefficients of the right action
  have hc : ∀ (n : ℤ) (d j : ℕ), j ≤ d → (-ε) ^ j * genChoose (lam - d + j) j * descPoch (n : R) j *
      ((-ε) ^ (d - j) * descPoch lam (d - j)) = ((-ε) ^ d * descPoch lam d) * genChoose (n : R) j := fun n d j hj => by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hj
    have e1 := genChoose_mul_descPoch (n : R) (lam - r) j
    have e2 := descPoch_add_nat lam r j
    rw [Nat.add_sub_cancel, pow_add, e2]
    push_cast
    rw [show lam - ((r : R) + j) + j = lam - r by ring]
    linear_combination (-ε) ^ j * ((-ε) ^ r * descPoch lam r) * e1
  have right : ∀ (n i : ℤ) (d : ℕ) (v : M), (fieldOp fun x : ℤ × ℕ => ((-ε) ^ x.2 * descPoch lam x.2) • fusion h s' x)
      ((miuraLine (-ε) ε' lam).right n (Finsupp.single (i, d) 1)) v = ε' • ((-ε) ^ d * descPoch lam d) •
        ∑ j ∈ range (d + 1), genChoose (n : R) j • fusion h s' (i - n + j, d - j) v := fun n i d v => by
    rw [miuraLine_right, Finset.smul_sum (r := (-ε) ^ d * descPoch lam d)]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [fieldOp_single, one_smul, LinearMap.smul_apply, smul_smul, smul_smul,
      hc n d j (by have := Finset.mem_range.mp hj; omega)]
  rw [isInsertion_iff_single]
  refine ⟨fun n x v => ?_, fun x v => ?_⟩
  · obtain ⟨i, d⟩ := x
    rw [right, miuraLine_left]
    simp only [fieldOp_single, one_smul, LinearMap.smul_apply, map_smul]
    rw [modeJ_fusion h1 h2 h]
    module
  · obtain ⟨i, d⟩ := x
    filter_upwards [energyOp_fusion h1 h2 h hs hε i d v] with k hk
    have e : descPoch lam (d + 1) = descPoch lam d * (lam - d) := descPoch_succ lam d
    rw [miuraLine_kinetic]
    simp only [right, miuraLine_left, show (miuraLine (-ε) ε' lam).potential = 0 from rfl, Pi.zero_apply,
      LinearMap.zero_apply, map_zero, zero_sub]
    simp only [fieldOp_single, one_smul, LinearMap.smul_apply, map_smul, hk]
    have e2 : ∀ m ∈ range k, ((m : R) + 1) • -((2 * sigma₃ ε₁ ε₂) • (ε' • ((-ε) ^ d * descPoch lam d) •
        modeJ ε₁ ε₂ ψ M' (-(m : ℤ) - 2) (fusion h s' (i - m, d) v) - ε' • ((-ε) ^ d * descPoch lam d) •
          ∑ j ∈ range (d + 1), genChoose ((-(m : ℤ) - 2 : ℤ) : R) j •
            fusion h s' (i - (-(m : ℤ) - 2) + j, d - j) (modeJ ε₁ ε₂ ψ M m v))) =
        ((-ε) ^ d * descPoch lam d * (2 * sigma₃ ε₁ ε₂ * ε')) • ((m : R) + 1) •
          (∑ j ∈ range (d + 1), genChoose ((-(m : ℤ) - 2 : ℤ) : R) j •
            fusion h s' (i + m + 2 + j, d - j) (modeJ ε₁ ε₂ ψ M m v) -
              modeJ ε₁ ε₂ ψ M' (-(m : ℤ) - 2) (fusion h s' (i - m, d) v)) := fun m _ => by
      rw [show i - (-(m : ℤ) - 2) = i + m + 2 by ring]
      module
    rw [Finset.sum_congr rfl e2, ← Finset.smul_sum, e, pow_succ]
    module

/-- **The Miura operators are the fusion of two line ends in the channel of the vacuum.** Let `φ` and `χ` be line ends
of the direction `k` with a product `φ(x)χ(x') = (x - x')^{-1-λₖ} ∑ (x' - x)^d W_d(x)`, such that `W₀ = 1`. Then `W_d`
is, up to the factor `(-εₖ)^d λₖ(λₖ-1)⋯(λₖ-d+1)`, the coefficient `t⁽ᵏ⁾_d` of the Miura operator. -/
theorem fusion_eq_miuraField (ε : Fin 3 → R) (hε : ∑ i, ε i = 0) (ψ : R) (k : Fin 3) (hk : ε' * ε k = 1)
    [VertexModule R (W1Inf R (ε 0) (ε 1) ψ) M] [VertexModule R (W1Inf R (ε 0) (ε 1) ψ) N] {φ : ℤ → N →ₗ[R] M}
    (h1 : IsInsertion (ε 0) (ε 1) ψ (leftEnd (ε k) ε' s) (fieldOp φ))
    (h2 : IsInsertion (ε 0) (ε 1) ψ (rightEnd (ε k) ε' s') (fieldOp χ))
    (h : IsVacuumChannel φ χ (1 + exponent ε ψ k)) (hs : s + s' + (1 + exponent ε ψ k) = 0)
    (h0 : ∀ i, fusion h s' (i, 0) = if i = 0 then LinearMap.id else 0) (i : ℤ) (d : ℕ) :
    ((-ε k) ^ d * descPoch (exponent ε ψ k) d) • fusion h s' (i, d) =
      VertexModule.act (R := R) (-i - 1) (miuraField ε hε ψ k d) := by
  have e := (eq_miuraOp_iff ε hε ψ k hk (M := M) fun i => ?_).mp (isInsertion_fusion h1 h2 h hs hk)
  · have e' := LinearMap.congr_fun e (Finsupp.single (i, d) 1)
    rwa [miuraOp, fieldOp_single, fieldOp_single, one_smul, one_smul] at e'
  · rw [fieldOp_single, one_smul, h0, pow_zero, descPoch_zero, mul_one, one_smul]

end Fusion

end W1Infinity.Degenerate
