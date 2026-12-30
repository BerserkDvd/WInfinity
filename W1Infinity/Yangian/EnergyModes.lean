module

public import W1Infinity.Yangian.LowRelations
public import W1Infinity.Yangian.Shifted.Raising

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The energy operator and the creation operators

Let `J_n`, `L_n`, `V_n` be the modes of the fields of spins one, two and three on a module of `W_{1+∞}`, and let
`E = V₋₂ + σ₃ ∑_{m ≥ 0} (m+1) J₋ₘ₋₂ J_m` be the image of the generator `t₂,₀` of the algebra of M2 branes. This file
computes the commutators of the images of `t₂,₀`, `t₁,_q`, `t₂,₁` and `t₃,₀` with the creation operators `J₋₁, J₋₂, …`:

* `energy_lie_J_neg`: `[E, J₋ₖ₋₁] = 2(k+1) L₋ₖ₋₃ + (k+1)(k+2)σ₃ψ J₋ₖ₋₃`,
* `lie_raise_one_J`: `[t₁,_q, J₋ₖ₋₁] = -(k+1) J_{q-k-2}`, up to a number for `q = k + 2`,
* `lie_raise_two_J`: `(k+1) [t₂,₁, J₋ₖ₋₂] = (k+2) [E, J₋ₖ₋₁] + (k+2)(k+1)σ₃ψ J₋ₖ₋₃`,
* `lie_J_raise_three`: the commutator of `t₃,₀` with `J₋ₖ₋₂`. It has the form of the cubic relations of the algebra of
  M2 branes, for negative modes.

*Proof.* `t₁,_q = -L_{q-1} - (q/2)σ₃ψ J_{q-1}` (`raise_one`), `4 t₂,₁ = [E, t₁,₂]` and `2 t₃,₀ = [E, t₂,₁]`. By the
Jacobi identity everything follows from `[E, L₋ₚ]`, which contains `V₋ₚ₋₂` and a quadratic sum in the modes of the
current (`energy_lie_L_neg`). In the last relation three quadratic sums appear, and a linear relation between them
(`quadSum_lower_relation`) holds coefficient by coefficient. -/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian

open VertexAlgebraTools

open Finset (range)

attribute [local instance 100] LieRing.ofAssociativeRing

section Quad

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {J : ℤ → Module.End R M}

/-- A quadratic sum with finitely many coefficients is a finite sum. -/
theorem quadSum_eq_sum (h : Smooth J) {c : ℕ → R} {N : ℕ} (hc : ∀ m, N ≤ m → c m = 0) (p q : ℤ) :
    quadSum J h c p q = ∑ m ∈ range N, c m • (J (p - m) * J (q + m)) := by
  rw [quadSum_shift h N, quadSum_congr (d := fun _ => 0 * 0) h rfl rfl fun m => by
    rw [hc _ (Nat.le_add_left N m), mul_zero], quadSum_smul, zero_smul, add_zero]

variable {ψ : R} (h : Smooth J)
  (hJ : ∀ m n : ℤ, ⁅J m, J n⁆ = if m + n = 0 then ((m : R) * ψ) • (1 : Module.End R M) else 0)
include hJ

/-- The commutator of a quadratic sum with a mode of the current, if only the right factor contributes. -/
theorem quadSum_lie_J_right (c : ℕ → R) {p q n : ℤ} (k : ℕ) (hk : q + k + n = 0) (hp : ∀ m : ℕ, p - m + n ≠ 0) :
    ⁅quadSum J h c p q, J n⁆ = (c k * ((q + k) * ψ)) • J (p - k) := by
  rw [quadSum, locSum_lie, locSum_eq_single _ k fun m hm => ?_]
  · rw [smul_lie, mul_lie_eq, hJ, hJ, ite_eq_left hk, ite_eq_right (hp k), zero_mul, add_zero, mul_smul_comm, mul_one,
      smul_smul]
    push_cast
    rfl
  · rw [smul_lie, mul_lie_eq, hJ, hJ, ite_eq_right (hp m), ite_eq_right (by omega), zero_mul, mul_zero, add_zero,
      smul_zero]

/-- The commutator of a quadratic sum with a mode of the current, if only the left factor contributes. -/
theorem quadSum_lie_J_left (c : ℕ → R) {p q n : ℤ} (k : ℕ) (hk : p - k + n = 0) (hq : ∀ m : ℕ, q + m + n ≠ 0) :
    ⁅quadSum J h c p q, J n⁆ = (c k * ((p - k) * ψ)) • J (q + k) := by
  rw [quadSum, locSum_lie, locSum_eq_single _ k fun m hm => ?_]
  · rw [smul_lie, mul_lie_eq, hJ, hJ, ite_eq_left hk, ite_eq_right (hq k), mul_zero, zero_add, smul_mul_assoc, one_mul,
      smul_smul]
    push_cast
    rfl
  · rw [smul_lie, mul_lie_eq, hJ, hJ, ite_eq_right (hq m), ite_eq_right (by omega), zero_mul, mul_zero, add_zero,
      smul_zero]

end Quad

namespace CurrentModes

variable {R M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M] {σ₂ σ₃ ψ : R}
  {J L V : ℤ → Module.End R M} (h : CurrentModes σ₂ σ₃ ψ J L V)

/-- The operator `V₋₂ + σ₃ ∑_{m ≥ 0} (m+1) J₋ₘ₋₂ J_m`, the image of `t₂,₀`. -/
def energy : Module.End R M := V (-2) + σ₃ • quadSum J h.smooth (fun m => (m : R) + 1) (-2) 0

include h

/-- `[E, J₋ₖ₋₁] = 2(k+1) L₋ₖ₋₃ + (k+1)(k+2)σ₃ψ J₋ₖ₋₃`. -/
theorem energy_lie_J_neg (k : ℕ) : ⁅h.energy, J (-(k : ℤ) - 1)⁆ = (2 * ((k : R) + 1)) • L (-(k : ℤ) - 3) +
    (((k : R) + 1) * (k + 2) * (σ₃ * ψ)) • J (-(k : ℤ) - 3) := by
  rw [energy, add_lie, smul_lie, h.VJ, quadSum_lie_J_right h.smooth h.JJ _ (k + 1) (by push_cast; ring)
    (fun m => by omega), show (-2 : ℤ) + (-k - 1) = -k - 3 by ring,
    show (-2 : ℤ) - ((k + 1 : ℕ) : ℤ) = -k - 3 by push_cast; ring]
  push_cast
  module

/-- `[E, J_{q+1}] = -(2(q+1) L_{q-1} + (q+1)q σ₃ψ J_{q-1})`. -/
theorem energy_lie_J_pos (q : ℕ) : ⁅h.energy, J ((q : ℤ) + 1)⁆ = -((2 * ((q : R) + 1)) • L ((q : ℤ) - 1) +
    (((q : R) + 1) * q * (σ₃ * ψ)) • J ((q : ℤ) - 1)) := by
  have e : ⁅quadSum J h.smooth (fun m => (m : R) + 1) (-2) 0, J ((q : ℤ) + 1)⁆ =
      -((((q : R) + 1) * q * ψ) • J ((q : ℤ) - 1)) := by
    rcases q with _ | q
    · rw [quadSum, locSum_lie, locSum_eq_zero _ fun m => ?_]
      · simp
      · rw [smul_lie, mul_lie_eq, h.JJ, h.JJ, ite_eq_right (by omega), ite_eq_right (by omega), zero_mul, mul_zero,
          add_zero, smul_zero]
    · rw [quadSum_lie_J_left h.smooth h.JJ _ q (by push_cast; ring) (fun m => by omega),
        show (0 : ℤ) + q = ((q + 1 : ℕ) : ℤ) - 1 by push_cast; ring]
      push_cast
      module
  rw [energy, add_lie, smul_lie, h.VJ, e, show (-2 : ℤ) + (q + 1) = q - 1 by ring]
  push_cast
  module

omit [Algebra ℚ R] h in
/-- The coefficients of the quadratic part of `[E, L₋ₚ]`. -/
def lowerCoeff (R : Type*) [CommRing R] (p m : ℕ) : R :=
  ((m : R) + 1) * m - if p ≤ m then ((m : R) - p + 1) * ((m : R) - p + 2) else 0

/-- `[E, L₋ₚ]`, with a quadratic sum in the modes of the current. -/
theorem energy_lie_L_neg (p : ℕ) : ⁅h.energy, L (-(p : ℤ))⁆ = (2 * ((p : R) - 1)) • V (-(p : ℤ) - 2) -
    (ratInv R 6 * ((p : R) ^ 3 - p) * (σ₂ + σ₃ ^ 2 * ψ ^ 2)) • J (-(p : ℤ) - 2) +
      σ₃ • quadSum J h.smooth (lowerCoeff R p) (-2) (-(p : ℤ)) := by
  have e : ⁅quadSum J h.smooth (fun m => (m : R) + 1) (-2) 0, L (-(p : ℤ))⁆ =
      quadSum J h.smooth (lowerCoeff R p) (-2) (-(p : ℤ)) := by
    refine quadSum_lie_down h.smooth p (fun n => h.JL n _) (by ring) (fun m hm => ?_) fun m => ?_
    · rw [lowerCoeff, ite_eq_right (not_le.mpr hm)]
      push_cast
      ring
    · rw [lowerCoeff, ite_eq_left (Nat.le_add_left p m)]
      push_cast
      ring
  rw [energy, add_lie, smul_lie, h.VL, e, show (-2 : ℤ) + -p = -p - 2 by ring]
  push_cast
  module

/-- The commutator of the quadratic part of `[E, L₋ₚ]` with `L₁`. -/
theorem quadSum_lower_lie_L_one {p : ℕ} (hp : p ≠ 0) : ⁅quadSum J h.smooth (lowerCoeff R p) (-2) (-(p : ℤ)), L 1⁆ =
    quadSum J h.smooth (fun m => lowerCoeff R p m * ((m : R) - p) - lowerCoeff R p (m + 1) * ((m : R) + 3)) (-2)
      (-(p : ℤ) + 1) := by
  rw [quadSum_lie_up h.smooth 1 (c := lowerCoeff R p) (d := fun m => Nat.casesOn m 0 fun m =>
    lowerCoeff R p m * ((m : R) - p) - lowerCoeff R p (m + 1) * ((m : R) + 3)) (p' := -1) (fun n => h.JL n 1)
    (by norm_num) (fun m hm => ?_) fun m => ?_, quadSum_succ]
  · change (0 : R) • _ + _ = _
    rw [zero_smul, zero_add]
    rfl
  · obtain rfl : m = 0 := by omega
    simp [lowerCoeff, hp]
  · push_cast
    ring

/-- The commutator of the quadratic part of `[E, L₋ₚ]` with `J₁`. -/
theorem quadSum_lower_lie_J_one (p : ℕ) : ⁅quadSum J h.smooth (lowerCoeff R (p + 1)) (-2) (-((p + 1 : ℕ) : ℤ)), J 1⁆ =
    -(((p : R) * (p + 1) * ψ) • J (-((p + 1 : ℕ) : ℤ) - 1)) := by
  rw [quadSum_lie_J_right h.smooth h.JJ _ p (by push_cast; ring) (fun m => by omega), lowerCoeff,
    ite_eq_right (by omega), show (-2 : ℤ) - p = -((p + 1 : ℕ) : ℤ) - 1 by push_cast; ring]
  push_cast
  module

/-- The relation between the quadratic sums in the cubic relations for the creation operators. -/
theorem quadSum_lower_relation (k : ℕ) :
    (((k : R) + 3) * (k + 8)) • quadSum J h.smooth (lowerCoeff R (k + 3)) (-2) (-(k : ℤ) - 3) +
      ((k : R) + 2) • quadSum J h.smooth (fun m => lowerCoeff R (k + 4) m * ((m : R) - (k + 4 : ℕ)) -
        lowerCoeff R (k + 4) (m + 1) * ((m : R) + 3)) (-2) (-(k : ℤ) - 3) +
          (6 : R) • ∑ i ∈ range (k + 2),
            (((i : R) + 1) * ((k : R) + 2 - i)) • (J (-(i : ℤ) - 2) * J ((i : ℤ) - k - 3)) = 0 := by
  have e : ∑ i ∈ range (k + 2), (((i : R) + 1) * ((k : R) + 2 - i)) • (J (-(i : ℤ) - 2) * J ((i : ℤ) - k - 3)) =
      quadSum J h.smooth (fun m => if m < k + 2 then ((m : R) + 1) * ((k : R) + 2 - m) else 0) (-2) (-(k : ℤ) - 3) := by
    rw [quadSum_eq_sum h.smooth (N := k + 2) fun m hm => ite_eq_right (by omega)]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [ite_eq_left (Finset.mem_range.mp hi), show (-2 : ℤ) - i = -i - 2 by ring,
      show -(k : ℤ) - 3 + i = i - k - 3 by ring]
  rw [e, ← quadSum_smul, ← quadSum_smul, ← quadSum_smul, ← quadSum_add, ← quadSum_add]
  refine (quadSum_congr (d := fun _ => 0 * 0) h.smooth rfl rfl fun m => ?_).trans (by rw [quadSum_smul, zero_smul])
  rcases lt_trichotomy m (k + 2) with hm | rfl | hm
  · rw [lowerCoeff, lowerCoeff, lowerCoeff, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left hm]
    push_cast
    ring
  · rw [lowerCoeff, lowerCoeff, lowerCoeff, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
    push_cast
    ring
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (show k + 3 ≤ m by omega)
    rcases n with _ | n
    · rw [lowerCoeff, lowerCoeff, lowerCoeff, ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
        ite_eq_right (by omega)]
      push_cast
      ring
    · rw [lowerCoeff, lowerCoeff, lowerCoeff, ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
        ite_eq_right (by omega)]
      push_cast
      ring

/-! ### The brackets with `t₁,_q`, `t₂,₁` and `t₃,₀` -/

open Shifted

omit h [Algebra ℚ R] in
/-- The Jacobi identity for an element `w` with `c w = [a, b]`. -/
theorem smul_lie_of_eq_lie {a b w : Module.End R M} {c : R} (hw : c • w = ⁅a, b⁆) (x : Module.End R M) :
    c • ⁅x, w⁆ = -⁅⁅a, x⁆, b⁆ - ⁅a, ⁅b, x⁆⁆ := by
  rw [← lie_smul, hw, leibniz_lie x a b, ← lie_skew x a, ← lie_skew x b, neg_lie, lie_neg, sub_eq_add_neg]

/-- The image of `t₁,_q` is `-L_{q-1} - (q/2)σ₃ψ J_{q-1}`. -/
theorem raise_one (q : ℕ) : raise R h.energy (fun n : ℕ => J n) 1 q =
    -L ((q : ℤ) - 1) - (ratHalf R * q * (σ₃ * ψ)) • J ((q : ℤ) - 1) := by
  refine eq_of_natCast_smul (R := R) (n := 2 * (q + 1)) (by omega) ?_
  rw [nat_smul_raise, Shifted.raise_zero, Nat.cast_succ, h.energy_lie_J_pos]
  have h2 := two_mul_ratHalf (R := R)
  push_cast
  linear_combination (norm := module) (h2 * (((q : R) + 1) * q * (σ₃ * ψ))) • J ((q : ℤ) - 1)

/-- `[t₁,_q, J₋ₖ₋₁] = -(k+1) J_{q-k-2}`, up to a number for `q = k + 2`. -/
theorem lie_raise_one_J (q k : ℕ) : ⁅raise R h.energy (fun n : ℕ => J n) 1 q, J (-(k : ℤ) - 1)⁆ =
    -(((k : R) + 1) • J ((q : ℤ) - k - 2)) -
      if q = k + 2 then (algebraMap ℚ R (1 / 2) * σ₃ * ψ ^ 2 * (q * (q - 1))) • (1 : Module.End R M) else 0 := by
  rw [h.raise_one, sub_lie, neg_lie, smul_lie, h.LJ, h.JJ, show (q : ℤ) - 1 + (-k - 1) = q - k - 2 by ring]
  have e : ratHalf R = algebraMap ℚ R (1 / 2) := rfl
  by_cases hq : q = k + 2
  · rw [ite_eq_left (by omega), ite_eq_left hq, e]
    push_cast
    module
  · rw [ite_eq_right (by omega), ite_eq_right hq]
    push_cast
    module

/-- `[J₋ⱼ₋₁, [t₂,₀, J₋ₖ₋₁]] = -2(j+1)(k+1) J₋ⱼ₋ₖ₋₄`. -/
theorem lie_J_energy_J (j k : ℕ) : ⁅J (-(j : ℤ) - 1), ⁅h.energy, J (-(k : ℤ) - 1)⁆⁆ =
    -((2 * ((j : R) + 1) * (k + 1)) • J (-(j : ℤ) - k - 4)) := by
  rw [h.energy_lie_J_neg, lie_add, lie_smul, lie_smul, h.JL, h.JJ, ite_eq_right (by omega), smul_zero, add_zero,
    show -(j : ℤ) - 1 + (-k - 3) = -j - k - 4 by ring]
  push_cast
  module

/-- The image of `t₁,₂`. -/
theorem raise_one_two : raise R h.energy (fun n : ℕ => J n) 1 2 = -L 1 - (σ₃ * ψ) • J 1 := by
  rw [h.raise_one, show ((2 : ℕ) : ℤ) - 1 = 1 by norm_num]
  have h2 := two_mul_ratHalf (R := R)
  push_cast
  linear_combination (norm := module) (-(h2 * (σ₃ * ψ))) • J 1

/-- `[t₁,₂, Lₙ] = (n-1) Lₙ₊₁ - σ₃ψ Jₙ₊₁`. -/
theorem lie_raise_one_two_L (n : ℤ) : ⁅raise R h.energy (fun n : ℕ => J n) 1 2, L n⁆ =
    ((n : R) - 1) • L (n + 1) - (σ₃ * ψ) • J (n + 1) := by
  rw [h.raise_one_two, sub_lie, neg_lie, smul_lie, h.LL 1 n (by norm_num), h.JL, add_comm 1 n]
  push_cast
  module

/-- `[t₁,₂, Jₙ] = n Jₙ₊₁` for `n ≠ -1`. -/
theorem lie_raise_one_two_J {n : ℤ} (hn : n ≠ -1) : ⁅raise R h.energy (fun n : ℕ => J n) 1 2, J n⁆ =
    (n : R) • J (n + 1) := by
  rw [h.raise_one_two, sub_lie, neg_lie, smul_lie, h.LJ, h.JJ, ite_eq_right (by omega), add_comm 1 n]
  module

/-- `[t₁,₂, Vₙ] = (n-2) Vₙ₊₁ - 2σ₃ψ Lₙ₊₁`. -/
theorem lie_raise_one_two_V (n : ℤ) : ⁅raise R h.energy (fun n : ℕ => J n) 1 2, V n⁆ =
    ((n : R) - 2) • V (n + 1) - (2 * (σ₃ * ψ)) • L (n + 1) := by
  rw [h.raise_one_two, sub_lie, neg_lie, smul_lie, h.LV, h.JV, add_comm 1 n]
  push_cast
  module

/-- The bracket of `t₂,₁` with the creation operators. -/
theorem lie_raise_two_J (k : ℕ) : ((k : R) + 1) • ⁅raise R h.energy (fun n : ℕ => J n) 2 1, J (-(k : ℤ) - 2)⁆ =
    ((k : R) + 2) • ⁅h.energy, J (-(k : ℤ) - 1)⁆ + (((k : R) + 2) * (k + 1) * (σ₃ * ψ)) • J (-(k : ℤ) - 3) := by
  refine eq_of_natCast_smul (R := R) (n := 4) (by norm_num) ?_
  have e1 : ((4 : ℕ) : R) • raise R h.energy (fun n : ℕ => J n) 2 1 =
      ⁅h.energy, raise R h.energy (fun n : ℕ => J n) 1 2⁆ := nat_smul_raise 1 1
  have e2 := h.energy_lie_J_neg (k + 1)
  rw [show -((k + 1 : ℕ) : ℤ) - 1 = -k - 2 by push_cast; ring,
    show -((k + 1 : ℕ) : ℤ) - 3 = -k - 4 by push_cast; ring] at e2
  rw [smul_comm, ← smul_lie, e1, lie_lie, h.lie_raise_one_two_J (by omega), e2, lie_smul, lie_add, lie_smul, lie_smul,
    h.lie_raise_one_two_L, h.lie_raise_one_two_J (by omega), show -(k : ℤ) - 2 + 1 = -k - 1 by ring,
    show -(k : ℤ) - 4 + 1 = -k - 3 by ring, h.energy_lie_J_neg]
  push_cast
  module

/-- **The bracket of `t₃,₀` with the creation operators**: the cubic relations for negative modes. -/
theorem lie_J_raise_three (k : ℕ) :
    (2 * ((k : R) + 1)) • ⁅J (-(k : ℤ) - 2), raise R h.energy (fun n : ℕ => J n) 3 0⁆ =
      algebraMap ℚ R (3 / 2) • ⁅h.energy, ⁅h.energy, J (-(k : ℤ) - 1)⁆⁆ -
        (algebraMap ℚ R (1 / 2) * σ₂ * (((k : R) + 1) * (k + 2) * (k + 3) * (k + 4))) • J (-(k : ℤ) - 5) +
          (3 * σ₃ * ((k : R) + 1)) • ∑ i ∈ range (k + 2),
            (((i : R) + 1) * ((k : R) + 2 - i)) • (J (-(i : ℤ) - 2) * J ((i : ℤ) - k - 3)) := by
  -- all rational numbers as multiples of `u = 1/6`
  obtain ⟨u, hu, a6, a2, a3⟩ : ∃ u : R, 6 * u = 1 ∧ ratInv R 6 = u ∧ algebraMap ℚ R (1 / 2) = 3 * u ∧
      algebraMap ℚ R (3 / 2) = 9 * u := by
    have h6 := mul_ratInv R (n := 6) (by norm_num)
    push_cast at h6
    have e : ratInv R 6 = algebraMap ℚ R (1 / 6) := by rw [ratInv, one_div]; norm_num
    refine ⟨ratInv R 6, h6, rfl, ?_, ?_⟩
    · rw [e, ← map_ofNat (algebraMap ℚ R) 3, ← map_mul]; norm_num
    · rw [e, ← map_ofNat (algebraMap ℚ R) 9, ← map_mul]; norm_num
  rw [a2, a3]
  -- the brackets of `t₂,₀`
  have l1 := h.energy_lie_J_neg k
  have l2 := h.energy_lie_J_neg (k + 1)
  have l3 := h.energy_lie_J_neg (k + 2)
  have l4 := h.energy_lie_J_neg (k + 3)
  have m3 := h.energy_lie_L_neg (k + 3)
  have m4 := h.energy_lie_L_neg (k + 4)
  rw [a6] at m3 m4
  rw [show -((k + 1 : ℕ) : ℤ) - 1 = -k - 2 by push_cast; ring,
    show -((k + 1 : ℕ) : ℤ) - 3 = -k - 4 by push_cast; ring] at l2
  rw [show -((k + 2 : ℕ) : ℤ) - 1 = -k - 3 by push_cast; ring,
    show -((k + 2 : ℕ) : ℤ) - 3 = -k - 5 by push_cast; ring] at l3
  rw [show -((k + 3 : ℕ) : ℤ) - 1 = -k - 4 by push_cast; ring,
    show -((k + 3 : ℕ) : ℤ) - 3 = -k - 6 by push_cast; ring] at l4
  rw [show -((k + 3 : ℕ) : ℤ) = -k - 3 by push_cast; ring, show -(k : ℤ) - 3 - 2 = -k - 5 by ring] at m3
  rw [show -((k + 4 : ℕ) : ℤ) = -k - 4 by push_cast; ring, show -(k : ℤ) - 4 - 2 = -k - 6 by ring] at m4
  -- the brackets of `t₁,₂`
  have d1 := h.lie_raise_one_two_L (-(k : ℤ) - 4)
  have d2 := h.lie_raise_one_two_J (n := -(k : ℤ) - 4) (by omega)
  have d3 := h.lie_raise_one_two_L (-(k : ℤ) - 6)
  have d4 := h.lie_raise_one_two_J (n := -(k : ℤ) - 6) (by omega)
  have d5 := h.lie_raise_one_two_V (-(k : ℤ) - 6)
  rw [show -(k : ℤ) - 4 + 1 = -k - 3 by ring] at d1 d2
  rw [show -(k : ℤ) - 6 + 1 = -k - 5 by ring] at d3 d4 d5
  have d6 : ⁅raise R h.energy (fun n : ℕ => J n) 1 2,
      quadSum J h.smooth (lowerCoeff R (k + 4)) (-2) (-(k : ℤ) - 4)⁆ =
        quadSum J h.smooth (fun m => lowerCoeff R (k + 4) m * ((m : R) - (k + 4 : ℕ)) -
          lowerCoeff R (k + 4) (m + 1) * ((m : R) + 3)) (-2) (-(k : ℤ) - 3) -
            (((k : R) + 3) * (k + 4) * (σ₃ * ψ) * ψ) • J (-(k : ℤ) - 5) := by
    have q1 := h.quadSum_lower_lie_L_one (p := k + 4) (by omega)
    have q2 := h.quadSum_lower_lie_J_one (k + 3)
    rw [show -((k + 4 : ℕ) : ℤ) = -k - 4 by push_cast; ring, show -(k : ℤ) - 4 + 1 = -k - 3 by ring] at q1
    rw [show -((k + 3 + 1 : ℕ) : ℤ) = -k - 4 by push_cast; ring, show -(k : ℤ) - 4 - 1 = -k - 5 by ring] at q2
    rw [h.raise_one_two, sub_lie, neg_lie, smul_lie, ← lie_skew (L 1), ← lie_skew (J 1), q1, q2]
    push_cast
    module
  have rel := h.quadSum_lower_relation k
  -- the Jacobi identities
  have w1 : (2 : R) • raise R h.energy (fun n : ℕ => J n) 3 0 =
      ⁅h.energy, raise R h.energy (fun n : ℕ => J n) 2 1⁆ := by
    rw [lie_raise 2 0]
    norm_num
  have w2 : (4 : R) • raise R h.energy (fun n : ℕ => J n) 2 1 =
      ⁅h.energy, raise R h.energy (fun n : ℕ => J n) 1 2⁆ := by
    rw [lie_raise 1 1]
    norm_num
  have g1 := smul_lie_of_eq_lie w1 (J (-(k : ℤ) - 2))
  have g2 := smul_lie_of_eq_lie w2 ⁅h.energy, J (-(k : ℤ) - 2)⁆
  rw [lie_skew] at g2
  have g3 := congrArg (fun Y => ⁅h.energy, Y⁆) (h.lie_raise_two_J k)
  simp only [lie_smul, lie_add] at g3
  generalize ⁅⁅h.energy, J (-(k : ℤ) - 2)⁆, raise R h.energy (fun n : ℕ => J n) 2 1⁆ = Y at g1 g2
  generalize ⁅h.energy, ⁅raise R h.energy (fun n : ℕ => J n) 2 1, J (-(k : ℤ) - 2)⁆⁆ = Z at g1 g3
  -- the values
  rw [l1, lie_add, lie_smul, lie_smul, m3, l3] at g3 ⊢
  simp only [l2, l4, m3, m4, l3, d1, d2, d3, d4, d5, d6, lie_add, lie_sub, lie_smul] at g2
  refine eq_of_natCast_smul (R := R) (n := 4) (by norm_num) ?_
  push_cast at g2 g3 rel ⊢
  linear_combination (norm := module) (4 * ((k : R) + 1)) • g1 - ((k : R) + 1) • g2 - (4 : R) • g3 -
    (2 * ((k : R) + 1) * σ₃) • rel - (hu * (24 * ((k : R) + 1) * (k + 2))) • V (-(k : ℤ) - 5) -
      (hu * (12 * ((k : R) + 1) * (k + 2) * (k + 3) * (σ₃ * ψ))) • L (-(k : ℤ) - 5) -
        (hu * (12 * ((k : R) + 1) * σ₃)) • quadSum J h.smooth (lowerCoeff R (k + 3)) (-2) (-(k : ℤ) - 3) +
          (hu * (((k : R) + 1) * (k + 2) * (k + 3) * (k + 4) * (12 * u * σ₂ + (12 * u - 8) * (σ₃ * ψ) ^ 2))) •
            J (-(k : ℤ) - 5)

end CurrentModes

end W1Infinity.Yangian
