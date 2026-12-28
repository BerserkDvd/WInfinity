module

public import W1Infinity.Yangian.Relations
public import W1Infinity.Foundation.RationalScalars
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The Cartan elements of the affine Yangian of `gl₁` commute

The relations `[ψ_i, ψ_j] = 0` follow from `[e_i, f_j] = ψ_{i+j}` and the relations of the `ψ_i` with the `e_j` and the
`f_j` (`psi_comm`). There is no assumption on `σ₃`.

Work in the power series ring `A⟦x⟧` over the associative algebra `A`, and let `h = ∑_j ψ_j x^{j+1}`. Let `S` be the
shift `(S g)_n = g_{n+1}` of sequences in `A⟦x⟧`, and let `P(c) = (1 - xS)³ + σ₂x²(1 - xS) + c` (`Cartan.twist`). The
relations of the `ψ_i` with the `e_j` and the `f_j` say (`Cartan.lie_twist_series`)

    [h, (P(-σ₃x³) e)_j] = 2x³ e_j (1 + σ₃h),    [h, (P(σ₃x³) f)_j] = -2x³ f_j (1 + σ₃h).

* They imply that `h` commutes with `[(P(-σ₃x³) e)_i, (P(σ₃x³) f)_0] = (P(-σ₃x³) P(σ₃x³) ψ)_i`
  (`Cartan.lie_lie_eq_zero`).
* The bracket with `h` commutes with `P(c)`. If `x` divides `c`, then `P(c) = 1 + O(x)` is injective
  (`Cartan.eq_zero_of_twist_eq_zero`). Hence `[h, ψ_i] = 0` for all `i`.

The computation is done in an algebra `B` over a commutative ring `K` with an element `x`
(`Cartan.lie_eq_zero_of_twist`). It is applied to `B = A⟦x⟧` and `K = R⟦x⟧` (`Cartan.seriesAlgebra`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian

open PowerSeries (X C coeff mk)
open scoped PowerSeries

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Cartan

/-! ### Shift operators on sequences -/

section Twist

variable {K B : Type*} [CommRing K]

/-- The operator `(1 - xS)³ + σx²(1 - xS) + c` on sequences, where `S` is the shift `(S G) n = G (n + 1)`. -/
def twist [AddCommGroup B] [Module K B] (x σ c : K) (G : ℕ → B) (n : ℕ) : B :=
  G n - (3 * x) • G (n + 1) + (3 * x ^ 2) • G (n + 2) - x ^ 3 • G (n + 3) +
    σ • (x ^ 2 • G n - x ^ 3 • G (n + 1)) + c • G n

/-- The operator `twist x σ c` is injective if `x` divides `c` and only zero is divisible by all powers of `x`. -/
theorem eq_zero_of_twist_eq_zero [AddCommGroup B] [Module K B] {x σ c : K} {G : ℕ → B}
    (hx : ∀ b : B, (∀ m : ℕ, ∃ b', b = x ^ m • b') → b = 0) (hc : x ∣ c) (hG : ∀ n, twist x σ c G n = 0) (n : ℕ) :
    G n = 0 := by
  obtain ⟨c, rfl⟩ := hc
  have h : ∀ m : ℕ, ∃ G' : ℕ → B, ∀ n, G n = x ^ m • G' n := fun m => by
    induction m with
    | zero => exact ⟨G, fun n => by rw [pow_zero, one_smul]⟩
    | succ m ih =>
      obtain ⟨G', hG'⟩ := ih
      refine ⟨fun n => (3 : K) • G' (n + 1) - (3 * x) • G' (n + 2) + x ^ 2 • G' (n + 3) -
        σ • (x • G' n - x ^ 2 • G' (n + 1)) - c • G' n, fun n => ?_⟩
      have h1 := hG n
      simp only [twist, hG'] at h1 ⊢
      linear_combination (norm := module) h1
  refine hx _ fun m => ?_
  obtain ⟨G', hG'⟩ := h m
  exact ⟨G' n, hG' n⟩

variable [Ring B] [Algebra K B]

/-- The bracket with a fixed element commutes with `twist x σ c`. -/
theorem lie_twist (x σ c : K) (h : B) (G : ℕ → B) (n : ℕ) :
    ⁅h, twist x σ c G n⁆ = twist x σ c (fun k => ⁅h, G k⁆) n := by
  simp only [twist, lie_add, lie_sub, lie_smul]

/-- The bracket with a fixed element commutes with `twist x σ c`. -/
theorem twist_lie (x σ c : K) (h : B) (G : ℕ → B) (n : ℕ) :
    ⁅twist x σ c G n, h⁆ = twist x σ c (fun k => ⁅G k, h⁆) n := by
  simp only [twist, add_lie, sub_lie, smul_lie]

/-- If `[h, e'] = ue(1 + sh)`, `[h, f'] = -uf(1 + sh)` and `[e, f'] - [e', f] = su[e, f]`, then `h` commutes with
`[e', f']`. -/
theorem lie_lie_eq_zero {u s : K} {h e e' f f' : B} (he : ⁅h, e'⁆ = u • (e + s • (e * h)))
    (hf : ⁅h, f'⁆ = -(u • (f + s • (f * h)))) (hef : ⁅e, f'⁆ - ⁅e', f⁆ = (s * u) • ⁅e, f⁆) : ⁅h, ⁅e', f'⁆⁆ = 0 := by
  simp only [LieRing.of_associative_ring_bracket] at he hf hef ⊢
  linear_combination (norm := skip) he * f' + e' * hf - hf * e' - f' * he + (u * s) • (e * hf) + (u * s) • (f * he) +
    u • hef + (u * s) • (hef * h)
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
  module

/-- Suppose that only zero is divisible by all powers of `x`. Let `[e_i, f_j] = p_{i+j}`, `P(c) = twist x σ c`, and let
`[h, (P(-sx³)e)_j] = 2x³e_j(1 + sh)`, `[h, (P(sx³)f)_j] = -2x³f_j(1 + sh)`. Then `h` commutes with all `p_n`. -/
theorem lie_eq_zero_of_twist {x σ s : K} {h : B} {e f p : ℕ → B}
    (hx : ∀ b : B, (∀ m : ℕ, ∃ b', b = x ^ m • b') → b = 0) (ef : ∀ i j, ⁅e i, f j⁆ = p (i + j))
    (he : ∀ j, ⁅h, twist x σ (-(s * x ^ 3)) e j⁆ = (2 * x ^ 3) • (e j + s • (e j * h)))
    (hf : ∀ j, ⁅h, twist x σ (s * x ^ 3) f j⁆ = -((2 * x ^ 3) • (f j + s • (f j * h)))) (n : ℕ) : ⁅h, p n⁆ = 0 := by
  have hdvd : x ∣ s * x ^ 3 := ⟨s * x ^ 2, by ring⟩
  have h1 : ∀ i, ⁅e i, twist x σ (s * x ^ 3) f 0⁆ = twist x σ (s * x ^ 3) p i := fun i => by
    rw [lie_twist]
    simp only [twist, ef, Nat.zero_add, Nat.add_zero]
  have h2 : ∀ i, ⁅h, twist x σ (-(s * x ^ 3)) (twist x σ (s * x ^ 3) p) i⁆ = 0 := fun i => by
    have h3 : ⁅twist x σ (-(s * x ^ 3)) e i, twist x σ (s * x ^ 3) f 0⁆ =
        twist x σ (-(s * x ^ 3)) (twist x σ (s * x ^ 3) p) i := by
      rw [twist_lie]
      simp only [h1]
    rw [← h3]
    refine lie_lie_eq_zero (he i) (hf 0) ?_
    rw [h1, twist_lie]
    simp only [twist, ef, Nat.add_zero]
    module
  have h4 : ∀ i, ⁅h, twist x σ (s * x ^ 3) p i⁆ = 0 :=
    eq_zero_of_twist_eq_zero (σ := σ) hx (dvd_neg.mpr hdvd) fun i => by rw [← lie_twist, h2]
  exact eq_zero_of_twist_eq_zero (σ := σ) hx hdvd (fun i => by rw [← lie_twist, h4]) n

end Twist

/-! ### Generating functions -/

section Series

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- The power series ring `A⟦x⟧` of an associative `R`-algebra `A` as an algebra over the commutative ring `R⟦x⟧`. -/
@[implicit_reducible]
def seriesAlgebra : Algebra R⟦X⟧ A⟦X⟧ :=
  RingHom.toAlgebra' (PowerSeries.map (algebraMap R A)) fun c y => by
    ext n
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
    simp only [Prod.fst_swap, Prod.snd_swap, PowerSeries.coeff_map, Algebra.commutes]

attribute [local instance] seriesAlgebra

/-- The scalar series `X` acts by multiplication by the formal variable in the target. -/
theorem X_smul_series (y : A⟦X⟧) : (X : R⟦X⟧) • y = X * y := by
  rw [Algebra.smul_def]
  change PowerSeries.map (algebraMap R A) X * y = _
  rw [PowerSeries.map_X]

/-- A constant scalar series acts coefficientwise by its constant value. -/
theorem C_smul_series (r : R) (y : A⟦X⟧) : (C r : R⟦X⟧) • y = r • y := by
  rw [Algebra.smul_def]
  change PowerSeries.map (algebraMap R A) (C r) * y = _
  rw [PowerSeries.map_C]
  ext n
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_smul, Algebra.smul_def]

/-- Multiplication by the scalar variable kills the constant term. -/
theorem coeff_zero_X_smul (y : A⟦X⟧) : coeff 0 ((X : R⟦X⟧) • y) = 0 := by
  rw [X_smul_series, PowerSeries.coeff_zero_X_mul]

/-- Multiplication by the scalar variable moves coefficient `n` to position `n+1`. -/
theorem coeff_succ_X_smul (n : ℕ) (y : A⟦X⟧) : coeff (n + 1) ((X : R⟦X⟧) • y) = coeff n y := by
  rw [X_smul_series, PowerSeries.coeff_succ_X_mul]

/-- Coefficient extraction is linear for the action of constant scalar series. -/
theorem coeff_C_smul (n : ℕ) (r : R) (y : A⟦X⟧) : coeff n ((C r : R⟦X⟧) • y) = r • coeff n y := by
  rw [C_smul_series, PowerSeries.coeff_smul]

/-- Only zero is divisible by all powers of `x`. -/
theorem series_eq_zero (y : A⟦X⟧) (h : ∀ m : ℕ, ∃ y' : A⟦X⟧, y = (X ^ m : R⟦X⟧) • y') : y = 0 := by
  ext n
  obtain ⟨y', rfl⟩ := h (n + 1)
  rw [map_zero]
  clear h
  induction n with
  | zero => rw [zero_add, pow_one, coeff_zero_X_smul]
  | succ n ih => rw [pow_succ', mul_smul, coeff_succ_X_smul, ih]

/-- The commutator of the shifted Cartan series with a constant has zero constant term. -/
theorem coeff_zero_lie_C (Ψ : ℕ → A) (g : A) : coeff 0 ⁅X * mk Ψ, C g⁆ = 0 := by
  rw [LieRing.of_associative_ring_bracket, map_sub, PowerSeries.coeff_mul_C, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_zero_X_mul, zero_mul, mul_zero, sub_zero]

/-- The coefficients of the bracket of `h = ∑_j ψ_j x^{j+1}` with a constant `g` are the brackets `[ψ_n, g]`. -/
theorem coeff_succ_lie_C (Ψ : ℕ → A) (g : A) (n : ℕ) : coeff (n + 1) ⁅X * mk Ψ, C g⁆ = ⁅Ψ n, g⁆ := by
  rw [LieRing.of_associative_ring_bracket, map_sub, PowerSeries.coeff_mul_C, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, LieRing.of_associative_ring_bracket]

/-- The relations of the `ψ_i` with a sequence `g`, written with the generating function `h = ∑_j ψ_j x^{j+1}`. This is
used for `g = e` with `ε = 1` and for `g = f` with `ε = -1`. -/
theorem lie_twist_series {σ₂ σ₃ ε : R} {Ψ G : ℕ → A} (h0 : ∀ i, ⁅Ψ 0, G i⁆ = 0) (h1 : ∀ i, ⁅Ψ 1, G i⁆ = 0)
    (h2 : ∀ i, ⁅Ψ 2, G i⁆ = ε • (2 : R) • G i) (h3 : ∀ i j, cubic σ₂ Ψ G i j = ε • σ₃ • anti (Ψ i) (G j)) (j : ℕ) :
    ⁅X * mk Ψ, twist (X : R⟦X⟧) (C σ₂) (-(C ε * (C σ₃ * X ^ 3))) (fun k => C (G k)) j⁆ =
      (C ε : R⟦X⟧) • (2 * X ^ 3 : R⟦X⟧) • (C (G j) + (C σ₃ : R⟦X⟧) • (C (G j) * (X * mk Ψ))) := by
  have h4 : ∀ (n : ℕ) (y : A⟦X⟧), coeff n ((2 : R⟦X⟧) • y) = (2 : R) • coeff n y := fun n y => by
    rw [← map_ofNat (C : R →+* R⟦X⟧) 2, coeff_C_smul]
  have h5 : ∀ (n : ℕ) (y : A⟦X⟧), coeff n ((3 : R⟦X⟧) • y) = (3 : R) • coeff n y := fun n y => by
    rw [← map_ofNat (C : R →+* R⟦X⟧) 3, coeff_C_smul]
  rw [lie_twist]
  ext n
  simp only [twist, pow_succ, pow_zero, one_mul, mul_smul, map_add, map_sub, neg_smul, map_neg, coeff_C_smul, h4, h5]
  -- The coefficients of `x⁰, …, x³` are the relations with `ψ₀`, `ψ₁`, `ψ₂`.
  rcases n with _ | _ | _ | _ | n <;>
    simp only [coeff_zero_X_smul, coeff_succ_X_smul, coeff_C_smul, coeff_zero_lie_C, coeff_succ_lie_C, h0, h1, h2,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_mk,
      PowerSeries.coeff_succ_C, PowerSeries.coeff_zero_C, map_add, zero_add, mul_zero, smul_zero, sub_zero, add_zero,
      neg_zero]
  have h6 := h3 n j
  simp only [cubic, anti, LieRing.of_associative_ring_bracket] at h6 ⊢
  linear_combination (norm := module) h6

end Series

end Cartan

open Cartan

/-- **The Cartan elements commute.** The relations `[ψ_i, ψ_j] = 0` of the affine Yangian of `gl₁` follow from the
relations `[e_i, f_j] = ψ_{i+j}` and the relations of the `ψ_i` with the `e_j` and the `f_j`, for all `σ₂` and `σ₃`. -/
theorem psi_comm {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {σ₂ σ₃ : R} {E F Ψ : ℕ → A}
    (ef : ∀ i j, ⁅E i, F j⁆ = Ψ (i + j))
    (psie : ∀ i j, cubic σ₂ Ψ E i j - σ₃ • anti (Ψ i) (E j) = 0)
    (psif : ∀ i j, cubic σ₂ Ψ F i j + σ₃ • anti (Ψ i) (F j) = 0)
    (psi0_e : ∀ i, ⁅Ψ 0, E i⁆ = 0) (psi0_f : ∀ i, ⁅Ψ 0, F i⁆ = 0)
    (psi1_e : ∀ i, ⁅Ψ 1, E i⁆ = 0) (psi1_f : ∀ i, ⁅Ψ 1, F i⁆ = 0)
    (psi2_e : ∀ i, ⁅Ψ 2, E i⁆ = (2 : R) • E i) (psi2_f : ∀ i, ⁅Ψ 2, F i⁆ = -((2 : R) • F i)) :
    ∀ i j, ⁅Ψ i, Ψ j⁆ = 0 := by
  intro i j
  let : Algebra R⟦X⟧ A⟦X⟧ := seriesAlgebra
  have h : ⁅(X * mk Ψ : A⟦X⟧), C (Ψ j)⁆ = 0 := by
    refine lie_eq_zero_of_twist (x := (X : R⟦X⟧)) (σ := C σ₂) (s := C σ₃) (e := fun k => C (E k))
      (f := fun k => C (F k)) (p := fun k => C (Ψ k)) series_eq_zero (fun i j => ?_) (fun k => ?_) (fun k => ?_) j
    · simp only [← ef, LieRing.of_associative_ring_bracket, map_sub, map_mul]
    · have h1 := lie_twist_series (ε := (1 : R)) psi0_e psi1_e (fun i => by rw [psi2_e, one_smul])
        (fun i j => by rw [one_smul]; exact sub_eq_zero.mp (psie i j)) k
      rwa [map_one, one_mul, one_smul] at h1
    · have h1 := lie_twist_series (ε := (-1 : R)) psi0_f psi1_f (fun i => by rw [psi2_f, neg_one_smul])
        (fun i j => by rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_left (psif i j)) k
      rwa [map_neg, map_one, neg_one_mul, neg_neg, neg_one_smul] at h1
  rw [← coeff_succ_lie_C, h, map_zero]

end W1Infinity.Yangian
