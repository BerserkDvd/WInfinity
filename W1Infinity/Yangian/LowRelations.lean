module

public import W1Infinity.Yangian.Basic

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The low relations of the affine Yangian from the commutators of `J`, `T` and `V`

Let `Jₙ`, `Lₙ`, `Vₙ` be operators with the commutators of the modes of the fields of spins one, two and three of
`W_{1+∞}` (`CurrentModes`), and let `t = (V₀ + σ₃ ∑ m J₋ₘJₘ - σ₃ψ L₀ + (σ₃/6) J₀²)/2`, `e₀ = J₋₁`, `f₀ = -J₁`. This file
computes

* `CurrentModes.eMode_one`, `fMode_one`: `e₁ = L₋₁`, `f₁ = -L₁`;
* `CurrentModes.psi_zero`, …, `psi_three`: `ψ₀ = ψ`, `ψ₁ = J₀`, `ψ₂ = 2L₀`, `ψ₃ = 6t + 2σ₃ψ L₀`;
* `CurrentModes.seed_ee`, `seed_ff`: the cubic relations at `(0, 0)`.

Together they give `CurrentModes.seed`: if `t` commutes with all `ψₙ`, then `t`, `e₀`, `f₀` satisfy the relations of
`Seed`, from which all relations of the affine Yangian of `gl₁` follow.

The computations take place in the span of `Jₙ`, `Lₙ`, `Vₙ`, products of two `J`, and the locally finite sums
`quadSum J h c p q = ∑_{m ≥ 0} c(m) J_{p-m} J_{q+m}`. The commutator of such a sum with `Lₖ` is again such a sum
(`quadSum_lie_down`, `quadSum_lie_up`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian

open W1Infinity.VOA
open Finset (range)

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Identities in an associative algebra -/

namespace LowRelations

variable {A : Type*} [Ring A]

/-- `[e_{j+1}, y] = [t, [e_j, y]] - [e_j, [t, y]]`. -/
theorem eMode_succ_lie (t e₀ y : A) (j : ℕ) :
    ⁅eMode t e₀ (j + 1), y⁆ = ⁅t, ⁅eMode t e₀ j, y⁆⁆ - ⁅eMode t e₀ j, ⁅t, y⁆⁆ := lie_lie _ _ _

/-- `ψ_{n+1} = [t, ψ_n] + [e_n, f₁]`. -/
theorem psiMode_succ (t e₀ f₀ : A) (n : ℕ) :
    psiMode t e₀ f₀ (n + 1) = ⁅t, psiMode t e₀ f₀ n⁆ + ⁅eMode t e₀ n, fMode t f₀ 1⁆ := by
  rw [psiMode, psiMode, eMode_succ_lie, fMode, fMode, lie_neg, sub_eq_add_neg]

/-- `[e₃, e₀] = [t, [t, [e₁, e₀]]] - [e₂, e₁]`. -/
theorem eMode_three_lie (t e₀ : A) :
    ⁅eMode t e₀ 3, eMode t e₀ 0⁆ = ⁅t, ⁅t, ⁅eMode t e₀ 1, eMode t e₀ 0⁆⁆⁆ - ⁅eMode t e₀ 2, eMode t e₀ 1⁆ := by
  have h : ⁅t, eMode t e₀ 0⁆ = eMode t e₀ 1 := rfl
  rw [eMode_succ_lie t e₀ _ 2, eMode_succ_lie t e₀ _ 1, h, lie_self, sub_zero]

/-- `[f₃, f₀] = [t, [t, [f₁, f₀]]] - [f₂, f₁]`. -/
theorem fMode_three_lie (t f₀ : A) :
    ⁅fMode t f₀ 3, fMode t f₀ 0⁆ = ⁅t, ⁅t, ⁅fMode t f₀ 1, fMode t f₀ 0⁆⁆⁆ - ⁅fMode t f₀ 2, fMode t f₀ 1⁆ := by
  simp only [← eMode_neg]
  rw [eMode_three_lie, neg_lie, neg_lie, lie_neg, neg_neg]

end LowRelations

open LowRelations

/-! ### Locally finite sums: linearity, shift and commutators -/

section LocallyFinite

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {f g : ℕ → Module.End R M}

/-- The larger of two cutoffs on a vector works for the termwise sum. -/
theorem LocFin.add (hf : LocFin f) (hg : LocFin g) : LocFin fun m => f m + g m := fun v => by
  obtain ⟨N₁, h₁⟩ := hf v
  obtain ⟨N₂, h₂⟩ := hg v
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  rw [LinearMap.add_apply, h₁ n (le_trans (le_max_left _ _) hn), h₂ n (le_trans (le_max_right _ _) hn), add_zero]

/-- Scalar multiplication preserves local finiteness of a sequence of operators. -/
theorem LocFin.smul (c : R) (hf : LocFin f) : LocFin fun m => c • f m := fun v => by
  obtain ⟨N, h⟩ := hf v
  exact ⟨N, fun n hn => by rw [LinearMap.smul_apply, h n hn, smul_zero]⟩

/-- For a commutator with `X` it suffices to bound the original sequence on both `v` and `X v`. -/
theorem LocFin.lie (hf : LocFin f) (X : Module.End R M) : LocFin fun m => ⁅f m, X⁆ := fun v => by
  obtain ⟨N₁, h₁⟩ := hf v
  obtain ⟨N₂, h₂⟩ := hf (X v)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  beta_reduce
  rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    h₁ n (le_trans (le_max_left _ _) hn), h₂ n (le_trans (le_max_right _ _) hn), map_zero, sub_zero]

/-- Dropping the first operator preserves local finiteness. -/
theorem LocFin.tail (hf : LocFin f) : LocFin fun m => f (m + 1) := fun v => by
  obtain ⟨N, h⟩ := hf v
  exact ⟨N, fun n hn => h _ (by omega)⟩

/-- Termwise equal sequences define the same locally finite operator sum. -/
theorem locSum_congr (hf : LocFin f) (hg : LocFin g) (h : ∀ m, f m = g m) : locSum f hf = locSum g hg := by
  obtain rfl : f = g := funext h
  rfl

/-- The locally finite sum of a termwise sum is the sum of the two operators. -/
theorem locSum_add (hf : LocFin f) (hg : LocFin g) :
    locSum (fun m => f m + g m) (hf.add hg) = locSum f hf + locSum g hg := by
  ext v
  rw [LinearMap.add_apply, locSum_apply, locSum_apply, locSum_apply]
  exact finiteSum_add (hf v) (hg v)

/-- A constant scalar can be taken outside a locally finite operator sum. -/
theorem locSum_smul (c : R) (hf : LocFin f) :
    locSum (fun m => c • f m) (hf.smul c) = c • locSum f hf := by
  ext v
  rw [LinearMap.smul_apply, locSum_apply, locSum_apply]
  exact finiteSum_smul c (hf v)

/-- The commutator with a locally finite sum is taken term by term. -/
theorem locSum_lie (hf : LocFin f) (X : Module.End R M) :
    ⁅locSum f hf, X⁆ = locSum (fun m => ⁅f m, X⁆) (hf.lie X) := by
  ext v
  rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, locSum_apply, locSum_apply,
    locSum_apply, map_finiteSum X (hf v)]
  refine (finiteSum_sub (hf (X v)) ?_).symm
  obtain ⟨N, h⟩ := hf v
  exact ⟨N, fun n hn => by rw [h n hn, map_zero]⟩

/-- Splitting off the first term. -/
theorem locSum_succ (hf : LocFin f) : locSum f hf = f 0 + locSum (fun m => f (m + 1)) hf.tail := by
  ext v
  obtain ⟨N, h⟩ := hf v
  rw [LinearMap.add_apply, locSum_eq_sum f hf (N := N + 1) fun n hn => h n (by omega),
    locSum_eq_sum _ hf.tail (N := N) fun n hn => h (n + 1) (by omega), Finset.sum_range_succ', add_comm]

/-- A sum with one nonzero term. -/
theorem locSum_eq_single (hf : LocFin f) (k : ℕ) (h : ∀ m, m ≠ k → f m = 0) : locSum f hf = f k := by
  ext v
  rw [locSum_apply]
  exact finiteSum_eq_single k fun m hm => by rw [h m hm, LinearMap.zero_apply]

/-- A locally finite sum vanishes when every operator in the sequence vanishes. -/
theorem locSum_eq_zero (hf : LocFin f) (h : ∀ m, f m = 0) : locSum f hf = 0 := by
  ext v
  rw [locSum_apply]
  exact finiteSum_eq_zero fun m => by rw [h m, LinearMap.zero_apply]

end LocallyFinite

/-! ### One-sided quadratic sums in the modes of `J` -/

section Quad

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {J : ℤ → Module.End R M}

/-- For smooth modes the rightmost factor `J (q+m)` makes the weighted quadratic sum locally finite. -/
theorem Smooth.locFin_quad (h : Smooth J) (c : ℕ → R) (p q : ℤ) :
    LocFin fun m : ℕ => c m • (J (p - m) * J (q + m)) := fun v => by
  obtain ⟨N, hN⟩ := h v
  refine ⟨N + q.natAbs, fun n hn => ?_⟩
  beta_reduce
  rw [LinearMap.smul_apply, mul_apply_eq_comp, hN _ (by omega), map_zero, smul_zero]

/-- The operator `∑_{m ≥ 0} c(m) J_{p-m} J_{q+m}`. -/
def quadSum (J : ℤ → Module.End R M) (h : Smooth J) (c : ℕ → R) (p q : ℤ) : Module.End R M :=
  locSum (fun m : ℕ => c m • (J (p - m) * J (q + m))) (h.locFin_quad c p q)

/-- A quadratic mode sum depends only on the two shifts and the values of the coefficient sequence. -/
theorem quadSum_congr (h : Smooth J) {c d : ℕ → R} {p q p' q' : ℤ} (hp : p = p') (hq : q = q')
    (hcd : ∀ m, c m = d m) : quadSum J h c p q = quadSum J h d p' q' := by
  subst hp hq
  obtain rfl : c = d := funext hcd
  rfl

/-- Quadratic mode sums are additive in the coefficient sequence. -/
theorem quadSum_add (h : Smooth J) (c d : ℕ → R) (p q : ℤ) :
    quadSum J h (fun m => c m + d m) p q = quadSum J h c p q + quadSum J h d p q := by
  unfold quadSum
  rw [← locSum_add]
  exact locSum_congr _ _ fun m => add_smul _ _ _

/-- Multiplying every coefficient by `r` scales the quadratic mode sum by `r`. -/
theorem quadSum_smul (h : Smooth J) (r : R) (c : ℕ → R) (p q : ℤ) :
    quadSum J h (fun m => r * c m) p q = r • quadSum J h c p q := by
  unfold quadSum
  rw [← locSum_smul]
  exact locSum_congr _ _ fun m => mul_smul _ _ _

/-- Negating all coefficients negates the quadratic mode sum. -/
theorem quadSum_neg (h : Smooth J) (c : ℕ → R) (p q : ℤ) :
    quadSum J h (fun m => -c m) p q = -quadSum J h c p q := by
  rw [← neg_one_smul R, ← quadSum_smul]
  exact quadSum_congr h rfl rfl fun m => (neg_one_mul _).symm

/-- Shift of the summation index by one. -/
theorem quadSum_succ (h : Smooth J) (c : ℕ → R) (p q : ℤ) :
    quadSum J h c p q = c 0 • (J p * J q) + quadSum J h (fun m => c (m + 1)) (p - 1) (q + 1) := by
  unfold quadSum
  rw [locSum_succ, Nat.cast_zero, sub_zero, add_zero]
  congr 1
  refine locSum_congr _ _ fun m => ?_
  have e₁ : p - ((m + 1 : ℕ) : ℤ) = p - 1 - m := by push_cast; ring
  have e₂ : q + ((m + 1 : ℕ) : ℤ) = q + 1 + m := by push_cast; ring
  rw [e₁, e₂]

/-- The commutator of a quadratic sum with an operator `X` that shifts the modes, `[Jₙ, X] = n Jₙ₊ₖ`. -/
theorem quadSum_lie (h : Smooth J) (c : ℕ → R) (p q k : ℤ) {X : Module.End R M}
    (hX : ∀ n : ℤ, ⁅J n, X⁆ = (n : R) • J (n + k)) :
    ⁅quadSum J h c p q, X⁆ = quadSum J h (fun m => c m * (q + m)) p (q + k) +
      quadSum J h (fun m => c m * (p - m)) (p + k) q := by
  unfold quadSum
  rw [locSum_lie, ← locSum_add]
  refine locSum_congr _ _ fun m => ?_
  have e₁ : p + k - (m : ℤ) = p - m + k := by ring
  have e₂ : q + k + (m : ℤ) = q + m + k := by ring
  rw [e₁, e₂, smul_lie, mul_lie_eq, hX, hX, mul_smul_comm, smul_mul_assoc]
  push_cast
  module

/-- Shift of the summation index by `j`. -/
theorem quadSum_shift (h : Smooth J) (j : ℕ) (c : ℕ → R) (p q : ℤ) :
    quadSum J h c p q = ∑ m ∈ range j, c m • (J (p - m) * J (q + m)) +
      quadSum J h (fun m => c (m + j)) (p - j) (q + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [ih, quadSum_succ h (fun m => c (m + j)), Finset.sum_range_succ, ← add_assoc, zero_add]
    congr 1
    refine quadSum_congr h (by push_cast; ring) (by push_cast; ring) fun m => ?_
    rw [add_right_comm, add_assoc]

/-- The commutator with an operator that lowers the mode numbers by `j`, as one sum: `d(m) = c(m)(q+m)` for `m < j` and
`d(m+j) = c(m+j)(q+m+j) + c(m)(p-m)`. -/
theorem quadSum_lie_down (h : Smooth J) (j : ℕ) {c d : ℕ → R} {p q q' : ℤ} {X : Module.End R M}
    (hX : ∀ n : ℤ, ⁅J n, X⁆ = (n : R) • J (n + -j)) (hq : q' = q - j) (h0 : ∀ m < j, d m = c m * (q + m))
    (hs : ∀ m, d (m + j) = c (m + j) * (q + m + j) + c m * (p - m)) :
    ⁅quadSum J h c p q, X⁆ = quadSum J h d p q' := by
  subst hq
  rw [quadSum_lie h c p q _ hX, quadSum_shift h j d, quadSum_shift h j (fun m => c m * (q + m)), add_assoc]
  congr 1
  · refine Finset.sum_congr (by rfl) fun m hm => ?_
    rw [h0 m (Finset.mem_range.mp hm), ← sub_eq_add_neg]
  · have e : quadSum J h (fun m => c (m + j) * ((q : R) + ((m + j : ℕ) : R))) (p - j) (q + -j + j) =
        quadSum J h (fun m => c (m + j) * ((q : R) + ((m + j : ℕ) : R))) (p + -j) q :=
      quadSum_congr h (sub_eq_add_neg _ _) (by ring) fun _ => rfl
    rw [e, ← quadSum_add]
    refine quadSum_congr h (sub_eq_add_neg _ _).symm (by ring) fun m => ?_
    rw [hs]
    push_cast
    ring

/-- The commutator with an operator that raises the mode numbers by `j`, as one sum: `d(m) = c(m)(p-m)` for `m < j` and
`d(m+j) = c(m)(q+m) + c(m+j)(p-m-j)`. -/
theorem quadSum_lie_up (h : Smooth J) (j : ℕ) {c d : ℕ → R} {p q p' : ℤ} {X : Module.End R M}
    (hX : ∀ n : ℤ, ⁅J n, X⁆ = (n : R) • J (n + j)) (hp : p' = p + j) (h0 : ∀ m < j, d m = c m * (p - m))
    (hs : ∀ m, d (m + j) = c m * (q + m) + c (m + j) * (p - m - j)) :
    ⁅quadSum J h c p q, X⁆ = quadSum J h d p' q := by
  subst hp
  rw [quadSum_lie h c p q _ hX, quadSum_shift h j d, quadSum_shift h j (fun m => c m * (p - m)), add_left_comm]
  congr 1
  · refine Finset.sum_congr (by rfl) fun m hm => ?_
    rw [h0 m (Finset.mem_range.mp hm)]
  · have e : quadSum J h (fun m => c (m + j) * ((p : R) - ((m + j : ℕ) : R))) (p + j - j) (q + j) =
        quadSum J h (fun m => c (m + j) * ((p : R) - ((m + j : ℕ) : R))) p (q + j) :=
      quadSum_congr h (by ring) rfl fun _ => rfl
    rw [e, ← quadSum_add]
    refine quadSum_congr h (by ring) rfl fun m => ?_
    rw [hs]
    push_cast
    ring

end Quad

/-! ### Commutators with the operator `t` -/

section Modes

variable {R M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M] {σ₂ σ₃ ψ : R}
  {J L V : ℤ → Module.End R M}

omit [Algebra ℚ R] in
/-- Write the bilocal operator as a quadratic mode sum with shifts `-1, 1` and weights `m+1`. -/
theorem bilocal_eq_quadSum (h : Smooth J) : bilocal J h = quadSum J h (fun m => (m : R) + 1) (-1) 1 := by
  unfold bilocal quadSum
  refine locSum_congr _ _ fun m => ?_
  have e₁ : -((m : ℤ) + 1) = -1 - m := by ring
  have e₂ : (m : ℤ) + 1 = 1 + m := by ring
  rw [e₁, e₂]

/-- The commutator of `t` with an operator that commutes with `J₀`. -/
theorem hamiltonian_lie (h : Smooth J) {X : Module.End R M} (hX : ⁅J 0, X⁆ = 0) :
    ⁅hamiltonian σ₃ ψ J L V h, X⁆ =
      half R • (⁅V 0, X⁆ + σ₃ • ⁅bilocal J h, X⁆ - (σ₃ * ψ) • ⁅L 0, X⁆) := by
  rw [hamiltonian, smul_lie, add_lie, sub_lie, add_lie, smul_lie, smul_lie, smul_lie, mul_lie_eq, hX, mul_zero,
    zero_mul, add_zero, smul_zero, add_zero]

namespace CurrentModes

variable (h : CurrentModes σ₂ σ₃ ψ J L V)
include h

/-- The operator `t`. -/
local notation "t" => hamiltonian σ₃ ψ J L V h.smooth

/-- `[Jₙ, Lₖ] = n Jₙ₊ₖ`. -/
theorem JL (n k : ℤ) : ⁅J n, L k⁆ = (n : R) • J (n + k) := by
  rw [← lie_skew, h.LJ, neg_smul, neg_neg, add_comm]

/-- `[Vₙ, Jₖ] = -2k Lₙ₊ₖ`. -/
theorem VJ (n k : ℤ) : ⁅V n, J k⁆ = (-(2 * (k : R))) • L (n + k) := by
  rw [← lie_skew, h.JV, neg_smul, add_comm]

/-- `[∑ m J₋ₘJₘ, Jₙ] = -n|n|ψ Jₙ`. -/
theorem bilocal_lie_J (n : ℤ) : ⁅bilocal J h.smooth, J n⁆ = (-((n : R) * n.natAbs * ψ)) • J n := by
  -- only the term with `m = |n|` contributes
  have h0 : ∀ m : ℕ, -((m : ℤ) + 1) + n ≠ 0 → (m : ℤ) + 1 + n ≠ 0 →
      ⁅((m : R) + 1) • (J (-((m : ℤ) + 1)) * J (m + 1)), J n⁆ = 0 := fun m h₁ h₂ => by
    rw [smul_lie, mul_lie_eq, h.JJ, h.JJ, ite_eq_right h₁, ite_eq_right h₂, zero_mul, mul_zero, add_zero, smul_zero]
  unfold bilocal
  rw [locSum_lie]
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -((k : ℤ) + 1) := ⟨(-n - 1).toNat, by omega⟩
    have e : (-((k : ℤ) + 1)).natAbs = k + 1 := by omega
    rw [locSum_eq_single _ k fun m hm => h0 m (by omega) (by omega), smul_lie, mul_lie_eq, h.JJ, h.JJ,
      ite_eq_left (by omega), ite_eq_right (by omega), zero_mul, add_zero, mul_smul_comm, mul_one, smul_smul, e]
    push_cast
    congr 1
    ring
  · rw [locSum_eq_zero _ fun m => h0 m (by omega) (by omega), Int.cast_zero, zero_mul, zero_mul, neg_zero, zero_smul]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = (k : ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
    have e : ((k : ℤ) + 1).natAbs = k + 1 := by omega
    rw [locSum_eq_single _ k fun m hm => h0 m (by omega) (by omega), smul_lie, mul_lie_eq, h.JJ, h.JJ,
      ite_eq_right (by omega), ite_eq_left (by omega), mul_zero, zero_add, smul_mul_assoc, one_mul, smul_smul, e]
    push_cast
    congr 1
    ring

/-- `[t, Jₙ] = -n Lₙ + (σ₃ψ/2)(n - n|n|) Jₙ`. -/
theorem hamiltonian_lie_J (n : ℤ) : ⁅t, J n⁆ =
    (-(n : R)) • L n + (half R * (σ₃ * ψ) * ((n : R) - n * n.natAbs)) • J n := by
  have h0 : ⁅J 0, J n⁆ = 0 := by
    rw [h.JJ]
    split
    · rw [Int.cast_zero, zero_mul, zero_smul]
    · rfl
  rw [hamiltonian_lie h.smooth h0, h.VJ, h.bilocal_lie_J, h.LJ, zero_add]
  have h2 := two_mul_half (R := R)
  match_scalars
  · linear_combination (-(n : R)) * h2
  · ring

/-- `[∑ m J₋ₘJₘ, L₋₁] = ∑_{m ≥ 0} (2m+1) J₋ₘ₋₁Jₘ`. -/
theorem bilocal_lie_L_neg_one : ⁅bilocal J h.smooth, L (-1)⁆ =
    quadSum J h.smooth (fun m => 2 * (m : R) + 1) (-1) 0 := by
  rw [bilocal_eq_quadSum]
  refine quadSum_lie_down h.smooth 1 (fun n => h.JL n (-1)) (by norm_num) (fun m hm => ?_) fun m => ?_
  · obtain rfl : m = 0 := by omega
    simp
  · push_cast
    ring

/-- `[∑ m J₋ₘJₘ, L₁] = -∑_{m ≥ 0} (2m+1) J₋ₘJₘ₊₁`. -/
theorem bilocal_lie_L_one : ⁅bilocal J h.smooth, L 1⁆ =
    -quadSum J h.smooth (fun m => 2 * (m : R) + 1) 0 1 := by
  rw [bilocal_eq_quadSum, ← quadSum_neg]
  refine quadSum_lie_up h.smooth 1 (fun n => h.JL n 1) (by norm_num) (fun m hm => ?_) fun m => ?_
  · obtain rfl : m = 0 := by omega
    simp
  · push_cast
    ring

/-- `[∑ m J₋ₘJₘ, L₋₂] = J₋₁² + 4 ∑_{m ≥ 0} (m+1) J₋ₘ₋₂Jₘ`. -/
theorem bilocal_lie_L_neg_two : ⁅bilocal J h.smooth, L (-2)⁆ =
    J (-1) * J (-1) + (4 : R) • quadSum J h.smooth (fun m => (m : R) + 1) (-2) 0 := by
  rw [bilocal_eq_quadSum, quadSum_lie_down (d := fun m => 4 * (m : R) + if m = 0 then 1 else 0) (q' := -1)
    h.smooth 2 (fun n => h.JL n (-2)) (by norm_num) (fun m hm => ?_) fun m => ?_, quadSum_succ, ← quadSum_smul]
  · congr 1
    · simp
    · refine quadSum_congr h.smooth (by norm_num) (by norm_num) fun m => ?_
      rw [ite_eq_right (by omega)]
      push_cast
      ring
  · obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
    · simp
    · norm_num
  · rw [ite_eq_right (by omega)]
    push_cast
    ring

/-- `[∑ m J₋ₘJₘ, L₂] = -(J₁² + 4 ∑_{m ≥ 0} (m+1) J₋ₘJₘ₊₂)`. -/
theorem bilocal_lie_L_two : ⁅bilocal J h.smooth, L 2⁆ =
    -(J 1 * J 1 + (4 : R) • quadSum J h.smooth (fun m => (m : R) + 1) 0 2) := by
  rw [bilocal_eq_quadSum, quadSum_lie_up (d := fun m => -(4 * (m : R) + if m = 0 then 1 else 0)) (p' := 1)
    h.smooth 2 (fun n => h.JL n 2) (by norm_num) (fun m hm => ?_) fun m => ?_, quadSum_neg, quadSum_succ,
    ← quadSum_smul]
  · congr 2
    · simp
    · refine quadSum_congr h.smooth (by norm_num) (by norm_num) fun m => ?_
      rw [ite_eq_right (by omega)]
      push_cast
      ring
  · obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
    · simp
    · norm_num
  · rw [ite_eq_right (by omega)]
    push_cast
    ring

/-- The dilation operator `L₀` commutes with `∑ m J₋ₘJₘ`. -/
theorem bilocal_lie_L_zero : ⁅bilocal J h.smooth, L 0⁆ = 0 := by
  rw [bilocal_eq_quadSum, quadSum_lie h.smooth _ _ _ 0 fun n => h.JL n 0, add_zero, add_zero, ← quadSum_add]
  refine (quadSum_congr (d := fun m => 0 * 0) h.smooth rfl rfl fun m => ?_).trans ?_
  · push_cast
    ring
  · rw [quadSum_smul, zero_smul]

/-! The sums `∑_{m ≥ 0} (2m+1) J₋ₘ₋₁Jₘ` and `∑_{m ≥ 0} (2m+1) J₋ₘJₘ₊₁`, which appear in `e₂` and `f₂`, are called
`lowerSum` and `raiseSum` in the names of the next three lemmas. -/

/-- `[∑_{m ≥ 0} (2m+1) J₋ₘ₋₁Jₘ, L₋₁] = 2 ∑_{m ≥ 0} (m+1) J₋ₘ₋₂Jₘ`. -/
theorem lowerSum_lie_L_neg_one : ⁅quadSum J h.smooth (fun m => 2 * (m : R) + 1) (-1) 0, L (-1)⁆ =
    (2 : R) • quadSum J h.smooth (fun m => (m : R) + 1) (-2) 0 := by
  rw [quadSum_lie_down (d := fun m => 2 * (m : R)) (q' := -1) h.smooth 1 (fun n => h.JL n (-1)) (by norm_num)
    (fun m hm => ?_) fun m => ?_, quadSum_smul, quadSum_succ, Nat.cast_zero, zero_smul, zero_add]
  · congr 1
    exact quadSum_congr h.smooth (by norm_num) (by norm_num) fun m => by push_cast; rfl
  · obtain rfl : m = 0 := by omega
    simp
  · push_cast
    ring

/-- `[∑_{m ≥ 0} (2m+1) J₋ₘ₋₁Jₘ, L₁] = -(J₀² + 6 ∑ m J₋ₘJₘ)`. -/
theorem lowerSum_lie_L_one : ⁅quadSum J h.smooth (fun m => 2 * (m : R) + 1) (-1) 0, L 1⁆ =
    -(J 0 * J 0 + (6 : R) • bilocal J h.smooth) := by
  rw [quadSum_lie_up (d := fun m => -(6 * (m : R) + if m = 0 then 1 else 0)) (p' := 0) h.smooth 1
    (fun n => h.JL n 1) (by norm_num) (fun m hm => ?_) fun m => ?_, quadSum_neg, quadSum_succ, bilocal_eq_quadSum,
    ← quadSum_smul]
  · congr 2
    · simp
    · refine quadSum_congr h.smooth (by norm_num) (by norm_num) fun m => ?_
      rw [ite_eq_right (by omega)]
      push_cast
      ring
  · obtain rfl : m = 0 := by omega
    simp
  · rw [ite_eq_right (by omega)]
    push_cast
    ring

/-- `[∑_{m ≥ 0} (2m+1) J₋ₘJₘ₊₁, L₁] = -2 ∑_{m ≥ 0} (m+1) J₋ₘJₘ₊₂`. -/
theorem raiseSum_lie_L_one : ⁅quadSum J h.smooth (fun m => 2 * (m : R) + 1) 0 1, L 1⁆ =
    -((2 : R) • quadSum J h.smooth (fun m => (m : R) + 1) 0 2) := by
  rw [quadSum_lie_up (d := fun m => -(2 * (m : R))) (p' := 1) h.smooth 1 (fun n => h.JL n 1) (by norm_num)
    (fun m hm => ?_) fun m => ?_, quadSum_neg, quadSum_smul, quadSum_succ, Nat.cast_zero, zero_smul, zero_add]
  · congr 2
    exact quadSum_congr h.smooth (by norm_num) (by norm_num) fun m => by push_cast; rfl
  · obtain rfl : m = 0 := by omega
    simp
  · push_cast
    ring

/-- `[Vₙ, Lₖ] = (n-2k) Vₙ₊ₖ + ((k³-k)/6)(σ₂ + σ₃²ψ²) Jₙ₊ₖ`. -/
theorem VL (n k : ℤ) : ⁅V n, L k⁆ = ((n : R) - 2 * k) • V (n + k) +
    (ratInv R 6 * ((k : R) ^ 3 - k) * (σ₂ + σ₃ ^ 2 * ψ ^ 2)) • J (n + k) := by
  rw [← lie_skew, h.LV, add_comm k n]
  module

/-- The zero mode of the current commutes with every Virasoro mode. -/
theorem J_zero_lie_L (k : ℤ) : ⁅J 0, L k⁆ = 0 := by
  rw [h.JL, Int.cast_zero, zero_smul]

/-- `[t, L₀] = 0`. -/
theorem hamiltonian_lie_L_zero : ⁅t, L 0⁆ = 0 := by
  rw [hamiltonian_lie h.smooth (h.J_zero_lie_L 0), h.VL, h.bilocal_lie_L_zero, lie_self]
  simp

/-- `[t, L₋₁] = V₋₁ + (σ₃/2) ∑_{m ≥ 0} (2m+1) J₋ₘ₋₁Jₘ - (σ₃ψ/2) L₋₁`. -/
theorem hamiltonian_lie_L_neg_one : ⁅t, L (-1)⁆ =
    V (-1) + (half R * σ₃) • quadSum J h.smooth (fun m => 2 * (m : R) + 1) (-1) 0 -
      (half R * (σ₃ * ψ)) • L (-1) := by
  rw [hamiltonian_lie h.smooth (h.J_zero_lie_L (-1)), h.VL, h.bilocal_lie_L_neg_one, h.LL _ _ (by norm_num)]
  have h2 := two_mul_half (R := R)
  push_cast
  linear_combination (norm := module) h2 • V (-1)

/-- `[t, L₁] = -V₁ - (σ₃/2) ∑_{m ≥ 0} (2m+1) J₋ₘJₘ₊₁ + (σ₃ψ/2) L₁`. -/
theorem hamiltonian_lie_L_one : ⁅t, L 1⁆ =
    -V 1 - (half R * σ₃) • quadSum J h.smooth (fun m => 2 * (m : R) + 1) 0 1 + (half R * (σ₃ * ψ)) • L 1 := by
  rw [hamiltonian_lie h.smooth (h.J_zero_lie_L 1), h.VL, h.bilocal_lie_L_one, h.LL _ _ (by norm_num), zero_add]
  have h2 := two_mul_half (R := R)
  push_cast
  linear_combination (norm := module) -h2 • V 1

/-- `[t, [t, J₋₂]] = 4V₋₂ - σ₂J₋₂ + σ₃J₋₁² + 4σ₃ ∑_{m ≥ 0} (m+1) J₋ₘ₋₂Jₘ`. -/
theorem hamiltonian_lie_lie_J_neg_two : ⁅t, ⁅t, J (-2)⁆⁆ =
    (4 : R) • V (-2) - σ₂ • J (-2) + σ₃ • (J (-1) * J (-1)) +
      (4 * σ₃) • quadSum J h.smooth (fun m => (m : R) + 1) (-2) 0 := by
  have h2 := two_mul_half (R := R)
  have h6 := mul_ratInv R (n := 6) (by norm_num)
  have hJ : ⁅t, J (-2)⁆ = (2 : R) • L (-2) + (σ₃ * ψ) • J (-2) := by
    have e : (-2 : ℤ).natAbs = 2 := rfl
    rw [h.hamiltonian_lie_J, e]
    push_cast
    linear_combination (norm := module) ((σ₃ * ψ) * h2) • J (-2)
  have hL : ⁅t, L (-2)⁆ = (2 : R) • V (-2) -
      (half R * (σ₂ + σ₃ ^ 2 * ψ ^ 2)) • J (-2) + (half R * σ₃) • (J (-1) * J (-1)) +
        (2 * σ₃) • quadSum J h.smooth (fun m => (m : R) + 1) (-2) 0 - (σ₃ * ψ) • L (-2) := by
    rw [hamiltonian_lie h.smooth (h.J_zero_lie_L (-2)), h.VL, h.bilocal_lie_L_neg_two, h.LL _ _ (by norm_num)]
    push_cast at h6 ⊢
    linear_combination (norm := module) (2 * h2) • V (-2) - (half R * (σ₂ + σ₃ ^ 2 * ψ ^ 2) * h6) • J (-2) +
      (2 * σ₃ * h2) • quadSum J h.smooth (fun m => (m : R) + 1) (-2) 0 - (σ₃ * ψ * h2) • L (-2)
  rw [hJ, lie_add, lie_smul, lie_smul, hJ, hL]
  linear_combination (norm := module) (σ₃ * h2) • (J (-1) * J (-1)) - ((σ₂ + σ₃ ^ 2 * ψ ^ 2) * h2) • J (-2)

/-- `[t, [t, J₂]] = 4V₂ - σ₂J₂ + σ₃J₁² + 4σ₃ ∑_{m ≥ 0} (m+1) J₋ₘJₘ₊₂`. -/
theorem hamiltonian_lie_lie_J_two : ⁅t, ⁅t, J 2⁆⁆ =
    (4 : R) • V 2 - σ₂ • J 2 + σ₃ • (J 1 * J 1) +
      (4 * σ₃) • quadSum J h.smooth (fun m => (m : R) + 1) 0 2 := by
  have h2 := two_mul_half (R := R)
  have h6 := mul_ratInv R (n := 6) (by norm_num)
  have hJ : ⁅t, J 2⁆ = -((2 : R) • L 2) - (σ₃ * ψ) • J 2 := by
    have e : (2 : ℤ).natAbs = 2 := rfl
    rw [h.hamiltonian_lie_J, e]
    push_cast
    linear_combination (norm := module) (-(σ₃ * ψ) * h2) • J 2
  have hL : ⁅t, L 2⁆ = -((2 : R) • V 2) +
      (half R * (σ₂ + σ₃ ^ 2 * ψ ^ 2)) • J 2 - (half R * σ₃) • (J 1 * J 1) -
        (2 * σ₃) • quadSum J h.smooth (fun m => (m : R) + 1) 0 2 + (σ₃ * ψ) • L 2 := by
    rw [hamiltonian_lie h.smooth (h.J_zero_lie_L 2), h.VL, h.bilocal_lie_L_two, h.LL _ _ (by norm_num), zero_add]
    push_cast at h6 ⊢
    linear_combination (norm := module) (-2 * h2) • V 2 + (half R * (σ₂ + σ₃ ^ 2 * ψ ^ 2) * h6) • J 2 -
      (2 * σ₃ * h2) • quadSum J h.smooth (fun m => (m : R) + 1) 0 2 + (σ₃ * ψ * h2) • L 2
  rw [hJ, lie_sub, lie_neg, lie_smul, lie_smul, hJ, hL]
  linear_combination (norm := module) (σ₃ * h2) • (J 1 * J 1) - ((σ₂ + σ₃ ^ 2 * ψ ^ 2) * h2) • J 2

/-! ### The generators of low degree -/

/-- `e₁ = L₋₁`. -/
theorem eMode_one : eMode t (J (-1)) 1 = L (-1) := by
  have e : (-1 : ℤ).natAbs = 1 := rfl
  rw [eMode, eMode, h.hamiltonian_lie_J, e]
  push_cast
  module

/-- `f₁ = -L₁`. -/
theorem fMode_one : fMode t (-J 1) 1 = -L 1 := by
  have e : (1 : ℤ).natAbs = 1 := rfl
  rw [fMode, fMode, lie_neg, h.hamiltonian_lie_J, e]
  push_cast
  module

/-- `e₂ = V₋₁ + (σ₃/2) ∑_{m ≥ 0} (2m+1) J₋ₘ₋₁Jₘ - (σ₃ψ/2) L₋₁`. -/
theorem eMode_two : eMode t (J (-1)) 2 =
    V (-1) + (half R * σ₃) • quadSum J h.smooth (fun m => 2 * (m : R) + 1) (-1) 0 -
      (half R * (σ₃ * ψ)) • L (-1) := by
  rw [eMode, h.eMode_one, h.hamiltonian_lie_L_neg_one]

/-- `f₂ = -V₁ - (σ₃/2) ∑_{m ≥ 0} (2m+1) J₋ₘJₘ₊₁ + (σ₃ψ/2) L₁`. -/
theorem fMode_two : fMode t (-J 1) 2 =
    -V 1 - (half R * σ₃) • quadSum J h.smooth (fun m => 2 * (m : R) + 1) 0 1 + (half R * (σ₃ * ψ)) • L 1 := by
  rw [fMode, h.fMode_one, lie_neg, neg_neg, h.hamiltonian_lie_L_one]

/-- `ψ₀ = ψ`. -/
theorem psi_zero : psiMode t (J (-1)) (-J 1) 0 = ψ • (1 : Module.End R M) := by
  rw [psiMode, eMode, lie_neg, h.JJ, ite_eq_left (by norm_num)]
  push_cast
  module

/-- `ψ₁ = J₀`. -/
theorem psi_one : psiMode t (J (-1)) (-J 1) 1 = J 0 := by
  rw [psiMode, h.eMode_one, lie_neg, h.LJ]
  push_cast
  module

/-- `ψ₂ = 2L₀`. -/
theorem psi_two : psiMode t (J (-1)) (-J 1) 2 = (2 : R) • L 0 := by
  rw [psiMode_succ, h.psi_one, h.eMode_one, h.fMode_one, h.hamiltonian_lie_J, lie_neg, h.LL _ _ (by norm_num)]
  push_cast
  module

/-- `ψ₃ = 6t + 2σ₃ψ L₀`. -/
theorem psi_three : psiMode t (J (-1)) (-J 1) 3 = (6 : R) • t + (2 * (σ₃ * ψ)) • L 0 := by
  have h2 := two_mul_half (R := R)
  have h6 := mul_ratInv R (n := 6) (by norm_num)
  rw [psiMode_succ, h.psi_two, h.eMode_two, h.fMode_one, lie_smul, h.hamiltonian_lie_L_zero, lie_neg, sub_lie,
    add_lie, smul_lie, smul_lie, h.VL, h.lowerSum_lie_L_one, h.LL _ _ (by norm_num), hamiltonian]
  push_cast at h6 ⊢
  linear_combination (norm := module) (-3 * h2) • V 0 + (2 * (σ₃ * ψ) * h2) • L 0 -
    (half R * σ₃ * h6) • (J 0 * J 0)

/-! ### The relations of `Seed` -/

/-- `[e₁, e₀] = J₋₂`. -/
theorem eMode_one_lie : ⁅eMode t (J (-1)) 1, eMode t (J (-1)) 0⁆ = J (-2) := by
  rw [h.eMode_one, eMode, h.LJ]
  push_cast
  module

/-- `[e₂, e₁] = V₋₂ + σ₃ ∑_{m ≥ 0} (m+1) J₋ₘ₋₂Jₘ`. -/
theorem eMode_two_lie : ⁅eMode t (J (-1)) 2, eMode t (J (-1)) 1⁆ =
    V (-2) + σ₃ • quadSum J h.smooth (fun m => (m : R) + 1) (-2) 0 := by
  have h2 := two_mul_half (R := R)
  rw [h.eMode_two, h.eMode_one, sub_lie, add_lie, smul_lie, smul_lie, h.VL, h.lowerSum_lie_L_neg_one, lie_self]
  push_cast
  linear_combination (norm := module) (σ₃ * h2) • quadSum J h.smooth (fun m => (m : R) + 1) (-2) 0

/-- The relation `ee` at `(0, 0)`. -/
theorem seed_ee : ⁅eMode t (J (-1)) 3, eMode t (J (-1)) 0⁆ - (3 : R) • ⁅eMode t (J (-1)) 2, eMode t (J (-1)) 1⁆ +
    σ₂ • ⁅eMode t (J (-1)) 1, eMode t (J (-1)) 0⁆ - σ₃ • (J (-1) * J (-1)) = 0 := by
  rw [eMode_three_lie, h.eMode_one_lie, h.eMode_two_lie, h.hamiltonian_lie_lie_J_neg_two]
  module

/-- `[f₁, f₀] = -J₂`. -/
theorem fMode_one_lie : ⁅fMode t (-J 1) 1, fMode t (-J 1) 0⁆ = -J 2 := by
  rw [h.fMode_one, fMode, neg_lie, lie_neg, h.LJ]
  push_cast
  module

/-- `[f₂, f₁] = -V₂ - σ₃ ∑_{m ≥ 0} (m+1) J₋ₘJₘ₊₂`. -/
theorem fMode_two_lie : ⁅fMode t (-J 1) 2, fMode t (-J 1) 1⁆ =
    -V 2 - σ₃ • quadSum J h.smooth (fun m => (m : R) + 1) 0 2 := by
  have h2 := two_mul_half (R := R)
  rw [h.fMode_two, h.fMode_one, lie_neg, add_lie, sub_lie, neg_lie, smul_lie, smul_lie, h.VL, h.raiseSum_lie_L_one,
    lie_self]
  push_cast
  linear_combination (norm := module) (-σ₃ * h2) • quadSum J h.smooth (fun m => (m : R) + 1) 0 2

/-- The relation `ff` at `(0, 0)`. -/
theorem seed_ff : ⁅fMode t (-J 1) 3, fMode t (-J 1) 0⁆ - (3 : R) • ⁅fMode t (-J 1) 2, fMode t (-J 1) 1⁆ +
    σ₂ • ⁅fMode t (-J 1) 1, fMode t (-J 1) 0⁆ + σ₃ • (-J 1 * -J 1) = 0 := by
  rw [fMode_three_lie, h.fMode_one_lie, h.fMode_two_lie, lie_neg, lie_neg, h.hamiltonian_lie_lie_J_two, neg_mul_neg]
  module

/-- **The low relations.** For the modes of the fields `J`, `T`, `V` of spins one, two and three, the operators `t`,
`e₀ = J₋₁` and `f₀ = -J₁` satisfy the relations `Seed`, provided that `t` commutes with all `ψₙ`. -/
theorem seed (hc : ∀ n, ⁅t, psiMode t (J (-1)) (-J 1) n⁆ = 0) : Seed σ₂ σ₃ ψ t (J (-1)) (-J 1) where
  psi_zero := by rw [h.psi_zero, Algebra.algebraMap_eq_smul_one]
  psi_one_e := by rw [h.psi_one, h.JJ, ite_eq_right (by norm_num)]
  psi_one_f := by rw [h.psi_one, lie_neg, h.JJ, ite_eq_right (by norm_num), neg_zero]
  psi_two_e := by
    rw [h.psi_two, smul_lie, h.LJ]
    push_cast
    module
  psi_two_f := by
    rw [h.psi_two, smul_lie, lie_neg, h.LJ]
    push_cast
    module
  psi_three := by
    rw [h.psi_three, h.psi_two]
    module
  ee := h.seed_ee
  ff := h.seed_ff
  serre_e := by rw [h.eMode_one, h.JL, lie_smul, h.JJ, ite_eq_right (by norm_num), smul_zero]
  serre_f := by
    rw [h.fMode_one, neg_lie, neg_lie, lie_neg, lie_neg, lie_neg, h.JL, lie_smul, h.JJ, ite_eq_right (by norm_num),
      smul_zero, neg_zero, neg_zero, neg_zero]
  conserved := hc

end CurrentModes

end Modes

end W1Infinity.Yangian
