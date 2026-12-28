module

public import W1Infinity.Yangian.AffineYangian
public import W1Infinity.Yangian.Shifted.DualNumbers
public import W1Infinity.Yangian.Shifted.Raising

import Mathlib.Tactic.Module

/-!
# Sequences with the Serre relations: the iterated commutators `ad_{a₁}^m a₀` commute

Let `a₀, a₁, a₂, …` be elements of an associative algebra over a commutative `ℚ`-algebra. They satisfy the **Serre
relations** (`IsSerre a`) if for all `i, j, k` the sum of `[a_p, [a_q, a_{r+1}]]` over the permutations `(p, q, r)` of
`(i, j, k)` vanishes. These are the Serre relations of the affine Yangian of `gl₁` for `a_j = f_j`, for `a_j = e_j` and
for `a_j = e_{j+1}` (`IsSerre.shift`). No other relation of the affine Yangian is used in this file, and no parameter
enters.

## Main statements

* `IsSerre.lie_adIter`: **`[a₀, ad_{a₁}^m a₀] = 0` for all `m`.**
* `IsSerre.adIter_comm`: the elements `F_m = ad_{a₁}^m a₀` commute with each other.
* `IsSerre.lie_odd`: `[F₁, F_{2n}] = 0` for all `n`.
* `adIter_comm_of_odd`: in any ring, the elements `F_m = ad_x^m y` commute with each other as soon as
  `[F₁, F_{2n}] = 0` for all `n`; `adIter_comm_of_odd_le` is the version up to a given weight.
* `IsSerre.serreStage`: with `θ = ad a₀`, for every `n`: `θ^n a_n = (-1)^n F_n`,
  `2 θ^{n+1} a_{n+2} = (-1)^{n+1} (n + 2) [a₂, F_n]`, and `[F_i, F_j] = 0` for `i + j ≤ n` (`SerreStage`).
* `IsSerre.shift`, `IsSerre.dual`: the sequence `a_{j+1}`, and the sequence of dual numbers `a_j + ε a_{j+1}`, satisfy
  the Serre relations as well.
* Identities of all weights: `IsSerre.adIter_zero_succ`
  (`θ^{s+2} a_{k+1} = [a₁, θ^{s+1} a_k] + (s + 2) [[a₀, a₁], θ^s a_k]`), `IsSerre.lie_two_adIter`
  (`[a₂, F_{k+1}] + (k + 2) [[a₁, a₂], F_k] = 0`), `IsSerre.lie_lie_zero_two_adIter`
  (`(n + 2) [[a₀, a₂], F_n] = -2 F_{n+2}` once `[a₀, F_l] = 0` for `l ≤ n`); and of low weight:
  `IsSerre.lie_lie_two`, `IsSerre.lie_zero_one_two` (`[a₀, [a₀, a₂]] = F₂`, `[a₀, [a₁, a₂]] = -[a₁, [a₀, a₂]]`).

For `a_j = f_j` the elements `-F_m/m!` are the images `vertical (m + 1)` of the modes `t₀,ₘ₊₁` of the algebra of M2
branes (`W1Infinity.Yangian.Shifted.Family`); on a module of `W_{1+∞}` they act as the modes `J_{m+1}` of the current.

## Proof

Write `θ = ad a₀`, `ω = ad [a₀, a₁]`, `F_m = ad_{a₁}^m a₀`, `G_m = θ^{m-1} a_m` and `E_m = [a₂, F_{m-1}]`.

*Reduction to odd weights.* The case `m = 1` is the Serre relation at `(0, 0, 0)`, which is `6 [a₀, [a₀, a₁]] = 0`. If
the brackets `[F_i, F_j]` of weight `i + j < W` vanish, the bracket with `a₁` gives `[F_{i+1}, F_j] = -[F_i, F_{j+1}]`
for `i + j + 1 = W`. At even weight this and `[F_k, F_k] = 0` force all brackets of weight `W` to vanish; at odd weight
`W = 2n + 1` one bracket is left, `[F₁, F_{2n}]` (`adIter_comm_of_odd`, which uses no relation at all).

*Three families of identities.* (i) `ω` commutes with `θ` by the relation at `(0, 0, 0)`, and the relation at
`(0, 0, k)` is `θ² a_{k+1} = [a₁, θ a_k] + 2 ω a_k`; together they give the recursion `IsSerre.adIter_zero_succ`.
(ii) The relation at `(0, 1, 1)` gives `[a₂, F₁] + 2 [[a₁, a₂], a₀] = 0`, and the bracket with `a₁`, which kills
`[a₁, a₂]` by the relation at `(1, 1, 1)`, gives `[a₂, F_{k+1}] + (k + 2) [[a₁, a₂], F_k] = 0` for all `k`
(`IsSerre.lie_two_adIter`). (iii) With (ii), `(n + 2) [[a₀, a₂], F_n] = -2 F_{n+2}` follows by induction once
`[a₀, F_l] = 0` for `l ≤ n` (`IsSerre.lie_lie_zero_two_adIter`).

*The induction* (`IsSerre.serreStage`) is on `n`, for all sequences with the Serre relations in all algebras at
once. The stage `n` consists of `θ^n a_n = (-1)^n F_n`, `θ^{n+1} a_{n+1} = (-1)^{n+1} F_{n+1}`,
`2 G_{n+2} = (-1)^{n+1} (n + 2) E_{n+1}` and the vanishing of the brackets of weight `≤ n`.
* The recursion (i) at `(s, k) = (n, n)` with the first two statements gives `(n + 3) [a₀, F_{n+1}] = 0`
  (`IsSerre.lie_adIter_succ_of`), so the brackets of weight `n + 1` vanish.
* `θ` applied to the third statement gives `θ^{n+2} a_{n+2} = (-1)^{n+2} F_{n+2}`, by (iii).
* The derivation `a_j ↦ a_{j+1}` applied to this identity gives `G_{n+3} + [a₁, G_{n+2}] = (-1)^{n+2} E_{n+2}`
  (by (i) and (ii)), and with the third statement `2 G_{n+3} = (-1)^{n+2} (n + 3) E_{n+2}`. The derivation is not
  available in an arbitrary algebra; its image of the identity is the `ε`-part of the same identity for the sequence
  of dual numbers `a_j + ε a_{j+1}` (`IsSerre.dual`, `W1Infinity.Yangian.Shifted.DualNumbers`), for which the
  stage `n` holds as well. This is why the induction runs over all algebras.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.Shifted

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type*} [CommRing R] [Algebra ℚ R] {A : Type*} [Ring A] [Algebra R A]

/-- **The Serre relations of a sequence**: for all `i, j, k`, the sum of `[a_p, [a_q, a_{r+1}]]` over the
permutations `(p, q, r)` of `(i, j, k)` vanishes. The ring of scalars `R` does not enter the condition; it is an
argument so that the statements about such sequences can divide by integers. -/
def IsSerre (R : Type*) {A : Type*} [CommRing R] [Ring A] [Algebra R A] (a : ℕ → A) : Prop :=
  ∀ i j k, sym3 (fun p q r => ⁅a p, ⁅a q, a (r + 1)⁆⁆) i j k = 0

omit [Algebra ℚ R] in
/-- **Shift**: if `a₀, a₁, …` satisfy the Serre relations, so do `a₁, a₂, …`. -/
theorem IsSerre.shift {a : ℕ → A} (h : IsSerre R a) : IsSerre R (fun j => a (j + 1)) := fun i j k => by
  simpa only [sym3] using h (i + 1) (j + 1) (k + 1)

omit [Algebra ℚ R] in
/-- The Serre relations of the affine Yangian say that `f₀, f₁, …` satisfy the Serre relations. -/
theorem isSerre_f (σ₂ σ₃ : R) : IsSerre R (AffineYangian.f σ₂ σ₃) := (AffineYangian.relations σ₂ σ₃).serre_f

omit [Algebra ℚ R] in
/-- The Serre relations of the affine Yangian say that `e₀, e₁, …` satisfy the Serre relations. -/
theorem isSerre_e (σ₂ σ₃ : R) : IsSerre R (AffineYangian.e σ₂ σ₃) := (AffineYangian.relations σ₂ σ₃).serre_e

variable {a : ℕ → A}

/-- `[a₀, [a₀, a₁]] = 0`: the Serre relation at `(0, 0, 0)` is six times this element. -/
theorem IsSerre.lie_lie_zero (h : IsSerre R a) : ⁅a 0, ⁅a 0, a 1⁆⁆ = 0 := by
  have h0 := h 0 0 0
  simp only [sym3, Nat.zero_add] at h0
  have h6 : ((6 : ℕ) : R) • ⁅a 0, ⁅a 0, a 1⁆⁆ = 0 := by
    rw [← h0]
    push_cast
    module
  exact eq_zero_of_natCast_smul (R := R) (by norm_num) h6

/-- `[a₀, [a₀, a₂]] = ad_{a₁}² a₀`: the Serre relation at `(0, 0, 1)`. -/
theorem IsSerre.lie_lie_two (h : IsSerre R a) : ⁅a 0, ⁅a 0, a 2⁆⁆ = adIter (a 1) 2 (a 0) := by
  have h1 := h 0 0 1
  simp only [sym3, Nat.zero_add] at h1
  have h2 : ((2 : ℕ) : R) • (⁅a 0, ⁅a 0, a 2⁆⁆ - adIter (a 1) 2 (a 0)) = 0 := by
    rw [← h1]
    simp only [adIter, lie_self, lie_zero]
    rw [← lie_skew (a 1) (a 0), lie_neg]
    push_cast
    module
  exact sub_eq_zero.mp (eq_zero_of_natCast_smul (R := R) (by norm_num) h2)

/-- `[a₀, [a₁, a₂]] = -[a₁, [a₀, a₂]]`: the Serre relation at `(0, 1, 1)`. -/
theorem IsSerre.lie_zero_one_two (h : IsSerre R a) : ⁅a 0, ⁅a 1, a 2⁆⁆ = -⁅a 1, ⁅a 0, a 2⁆⁆ := by
  have h1 := h 0 1 1
  simp only [sym3, Nat.zero_add, lie_self, lie_zero, add_zero] at h1
  have h2 : ((2 : ℕ) : R) • (⁅a 0, ⁅a 1, a 2⁆⁆ + ⁅a 1, ⁅a 0, a 2⁆⁆) = 0 := by
    rw [← h1]
    push_cast
    module
  exact eq_neg_of_add_eq_zero_left (eq_zero_of_natCast_smul (R := R) (by norm_num) h2)

/-- **The brackets of even weight vanish by themselves**, up to a given weight. Let `F_i = ad_x^i y` in an associative
ring. If `[F₁, F_{2n}] = 0` whenever `2n + 1 ≤ W₀`, then `[F_i, F_j] = 0` whenever `i + j ≤ W₀`. The bracket with `x`
gives `[F_{i+1}, F_j] = -[F_i, F_{j+1}]` once the brackets of smaller weight `i + j` vanish; at even weight this and
`[F_k, F_k] = 0` force all brackets to vanish, at odd weight `2n + 1` the hypothesis does. -/
theorem adIter_comm_of_odd_le {B : Type*} [Ring B] {x y : B} (W₀ : ℕ)
    (hodd : ∀ n, 2 * n + 1 ≤ W₀ → ⁅adIter x 1 y, adIter x (2 * n) y⁆ = 0) (i j : ℕ) (hij : i + j ≤ W₀) :
    ⁅adIter x i y, adIter x j y⁆ = 0 := by
  suffices h : ∀ W, W ≤ W₀ → ∀ i j, i + j = W → ⁅adIter x i y, adIter x j y⁆ = 0 from h _ hij i j rfl
  intro W
  induction W using Nat.strong_induction_on with
  | _ W ih =>
  intro hW
  -- the chain `[F_{i+1}, F_j] = -[F_i, F_{j+1}]` for `i + j + 1 = W`
  have hchain : ∀ i j, i + j + 1 = W →
      ⁅adIter x (i + 1) y, adIter x j y⁆ = -⁅adIter x i y, adIter x (j + 1) y⁆ := by
    intro i j hij
    have h0 := ih (i + j) (by omega) (by omega) i j rfl
    have h1 : ⁅x, ⁅adIter x i y, adIter x j y⁆⁆ = 0 := by rw [h0, lie_zero]
    rw [leibniz_lie] at h1
    exact eq_neg_of_add_eq_zero_left h1
  have hpow : ∀ i, i ≤ W →
      ⁅adIter x i y, adIter x (W - i) y⁆ = ((-1 : ℤ) ^ i) • ⁅adIter x 0 y, adIter x W y⁆ := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ihi =>
      have h := hchain i (W - (i + 1)) (by omega)
      rw [show W - (i + 1) + 1 = W - i by omega] at h
      rw [h, ihi (by omega), pow_succ, mul_comm, mul_smul, neg_one_smul]
  have hx0 : ⁅adIter x 0 y, adIter x W y⁆ = 0 := by
    rcases Nat.even_or_odd W with ⟨k, hk⟩ | ⟨n, hn⟩
    · have h := hpow k (by omega)
      rw [show W - k = k by omega, lie_self] at h
      have h' := congrArg (fun z => ((-1 : ℤ) ^ k) • z) h
      simp only [smul_zero, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul] at h'
      exact h'.symm
    · have h := hpow 1 (by omega)
      rw [show W - 1 = 2 * n by omega, hodd n (by omega), pow_one, neg_one_smul] at h
      exact neg_eq_zero.mp h.symm
  intro i j hij
  have h := hpow i (by omega)
  rw [show W - i = j by omega, hx0, smul_zero] at h
  exact h

/-- **The brackets of even weight vanish by themselves.** Let `F_i = ad_x^i y` in an associative ring. If
`[F₁, F_{2n}] = 0` for all `n`, then all `F_i` commute (`adIter_comm_of_odd_le` for every weight). -/
theorem adIter_comm_of_odd {B : Type*} [Ring B] {x y : B}
    (hodd : ∀ n, ⁅adIter x 1 y, adIter x (2 * n) y⁆ = 0) (i j : ℕ) :
    ⁅adIter x i y, adIter x j y⁆ = 0 :=
  adIter_comm_of_odd_le (i + j) (fun n _ => hodd n) i j le_rfl

omit [Algebra ℚ R] in
/-- **The dual sequence**: if `a₀, a₁, …` satisfy the Serre relations, so do the dual numbers `a_j + ε a_{j+1}`
(`W1Infinity.Yangian.Shifted.dualNum`). The `ε`-part of the relation at `(i, j, k)` for them is the sum of the
relations at `(i + 1, j, k)`, `(i, j + 1, k)` and `(i, j, k + 1)`. -/
theorem IsSerre.dual (h : IsSerre R a) : IsSerre R (fun j => dualNum (a j) (a (j + 1))) := by
  intro i j k
  have key : ∀ p q r, ⁅dualNum (a p) (a (p + 1)), ⁅dualNum (a q) (a (q + 1)), dualNum (a (r + 1)) (a (r + 1 + 1))⁆⁆ =
      dualNum ⁅a p, ⁅a q, a (r + 1)⁆⁆
        (⁅a (p + 1), ⁅a q, a (r + 1)⁆⁆ + ⁅a p, ⁅a (q + 1), a (r + 1)⁆⁆ + ⁅a p, ⁅a q, a (r + 1 + 1)⁆⁆) := by
    intro p q r
    rw [dualNum_lie, dualNum_lie, lie_add]
    congr 1
    abel
  have h0 := h i j k
  have h1 := h (i + 1) j k
  have h2 := h i (j + 1) k
  have h3 := h i j (k + 1)
  simp only [sym3] at h0 h1 h2 h3 ⊢
  simp only [key, dualNum_add]
  have h123 := congrArg₂ (· + ·) (congrArg₂ (· + ·) h1 h2) h3
  simp only [add_zero] at h123
  rw [← dualNum_zero]
  refine congrArg₂ dualNum h0 ?_
  rw [← h123]
  abel

/-- `[ω, [a₀, x]] = [a₀, [ω, x]]` for `ω = [a₀, a₁]`: `ω` commutes with `a₀` by the Serre relation at `(0, 0, 0)`. -/
theorem IsSerre.omega_lie_comm (h : IsSerre R a) (x : A) :
    ⁅⁅a 0, a 1⁆, ⁅a 0, x⁆⁆ = ⁅a 0, ⁅⁅a 0, a 1⁆, x⁆⁆ := by
  rw [leibniz_lie ⁅a 0, a 1⁆ (a 0) x, ← lie_skew ⁅a 0, a 1⁆ (a 0), h.lie_lie_zero, neg_zero, zero_lie, zero_add]

/-- `[a₀, [a₀, a_{k+1}]] = [a₁, [a₀, a_k]] + 2 [ω, a_k]` with `ω = [a₀, a₁]`: the Serre relation at `(0, 0, k)`. -/
theorem IsSerre.lie_zero_lie_zero_succ (h : IsSerre R a) (k : ℕ) :
    ⁅a 0, ⁅a 0, a (k + 1)⁆⁆ = ⁅a 1, ⁅a 0, a k⁆⁆ + (2 : R) • ⁅⁅a 0, a 1⁆, a k⁆ := by
  have h0 := h 0 0 k
  simp only [sym3, Nat.zero_add] at h0
  have e1 : ⁅a 0, ⁅a k, a 1⁆⁆ = -(⁅a 1, ⁅a 0, a k⁆⁆ + ⁅⁅a 0, a 1⁆, a k⁆) := by
    rw [← lie_skew (a k) (a 1), lie_neg, leibniz_lie (a 0) (a 1) (a k)]
    abel
  have e2 : ⁅a k, ⁅a 0, a 1⁆⁆ = -⁅⁅a 0, a 1⁆, a k⁆ := by rw [← lie_skew]
  have h2 : ((2 : ℕ) : R) • (⁅a 0, ⁅a 0, a (k + 1)⁆⁆ - (⁅a 1, ⁅a 0, a k⁆⁆ + (2 : R) • ⁅⁅a 0, a 1⁆, a k⁆)) = 0 := by
    rw [← h0, e1, e2]
    push_cast
    module
  exact sub_eq_zero.mp (eq_zero_of_natCast_smul (R := R) (by norm_num) h2)

/-- **The recursion of the powers of `θ = ad a₀`**: `θ^{s+2} a_{k+1} = [a₁, θ^{s+1} a_k] + (s + 2) [ω, θ^s a_k]` with
`ω = [a₀, a₁]`, from the Serre relations at `(0, 0, k)` and `(0, 0, 0)`. -/
theorem IsSerre.adIter_zero_succ (h : IsSerre R a) (s k : ℕ) :
    adIter (a 0) (s + 2) (a (k + 1)) =
      ⁅a 1, adIter (a 0) (s + 1) (a k)⁆ + ((s : R) + 2) • ⁅⁅a 0, a 1⁆, adIter (a 0) s (a k)⁆ := by
  induction s with
  | zero => simpa [adIter] using h.lie_zero_lie_zero_succ k
  | succ s ih =>
    rw [show adIter (a 0) (s + 1 + 2) (a (k + 1)) = ⁅a 0, adIter (a 0) (s + 2) (a (k + 1))⁆ from rfl, ih, lie_add,
      lie_smul, leibniz_lie (a 0) (a 1), ← h.omega_lie_comm]
    simp only [adIter]
    push_cast
    module

/-- **`[a₂, F_{k+1}] + (k + 2) [[a₁, a₂], F_k] = 0`** for `F_m = ad_{a₁}^m a₀`: the Serre relation at `(0, 1, 1)` for
`k = 0`, and the bracket with `a₁` (which kills `[a₁, a₂]` by the relation at `(1, 1, 1)`) gives the next `k`. -/
theorem IsSerre.lie_two_adIter (h : IsSerre R a) (k : ℕ) :
    ⁅a 2, adIter (a 1) (k + 1) (a 0)⁆ + ((k : R) + 2) • ⁅⁅a 1, a 2⁆, adIter (a 1) k (a 0)⁆ = 0 := by
  induction k with
  | zero =>
    have e1 : ⁅⁅a 1, a 2⁆, a 0⁆ = ⁅a 1, ⁅a 0, a 2⁆⁆ := by rw [← lie_skew, h.lie_zero_one_two, neg_neg]
    have e2 : ⁅a 2, ⁅a 1, a 0⁆⁆ = -⁅⁅a 1, a 2⁆, a 0⁆ - ⁅a 1, ⁅a 0, a 2⁆⁆ := by
      rw [leibniz_lie, ← lie_skew (a 2) (a 1), ← lie_skew (a 2) (a 0), neg_lie, lie_neg]
      abel
    simp only [adIter, Nat.cast_zero, zero_add]
    rw [e2, e1]
    module
  | succ k ih =>
    have h112 : ⁅a 1, ⁅a 1, a 2⁆⁆ = 0 := by simpa using h.shift.lie_lie_zero
    have e := congrArg (fun z => ⁅a 1, z⁆) ih
    simp only [lie_zero, lie_add, lie_smul, leibniz_lie (a 1) (a 2), leibniz_lie (a 1) ⁅a 1, a 2⁆, h112,
      zero_lie, zero_add] at e
    rw [show adIter (a 1) (k + 1 + 1) (a 0) = ⁅a 1, adIter (a 1) (k + 1) (a 0)⁆ from rfl,
      show adIter (a 1) (k + 1) (a 0) = ⁅a 1, adIter (a 1) k (a 0)⁆ from rfl] at *
    rw [← e]
    push_cast
    module

/-- `(k + 2) [a₁, [a₂, F_k]] = (k + 1) [a₂, F_{k+1}]` for `F_m = ad_{a₁}^m a₀`, from `IsSerre.lie_two_adIter`. -/
theorem IsSerre.lie_one_lie_two_adIter (h : IsSerre R a) (k : ℕ) :
    ((k : R) + 2) • ⁅a 1, ⁅a 2, adIter (a 1) k (a 0)⁆⁆ = ((k : R) + 1) • ⁅a 2, adIter (a 1) (k + 1) (a 0)⁆ := by
  have hb : ((k : R) + 2) • ⁅⁅a 1, a 2⁆, adIter (a 1) k (a 0)⁆ = -⁅a 2, adIter (a 1) (k + 1) (a 0)⁆ :=
    eq_neg_of_add_eq_zero_right (h.lie_two_adIter k)
  rw [leibniz_lie, smul_add, hb, show ⁅a 1, adIter (a 1) k (a 0)⁆ = adIter (a 1) (k + 1) (a 0) from rfl]
  module

/-- **The derivative of `θ^{n+1} a_j`.** For the dual numbers `â_j = a_j + ε a_{j+1}`, the `ε`-part `D` of
`ad_{â₀}^{n+1} â_j` satisfies `2 D = (n + 2) (θ^{n+1} a_{j+1} + [a₁, θ^n a_j])`, with `θ = ad a₀`. Without relations
`D = θ^{n+1} a_{j+1} + ∑_{i ≤ n} θ^i [a₁, θ^{n-i} a_j]`; the recursion `IsSerre.adIter_zero_succ` gives the closed
form. -/
theorem IsSerre.two_adIterD_zero (h : IsSerre R a) (n j : ℕ) :
    (2 : R) • adIterD (a 0) (a 1) (n + 1) (a j) (a (j + 1)) =
      ((n : R) + 2) • (adIter (a 0) (n + 1) (a (j + 1)) + ⁅a 1, adIter (a 0) n (a j)⁆) := by
  induction n with
  | zero =>
    simp only [adIterD, adIter]
    push_cast
    module
  | succ n ih =>
    have hr := h.adIter_zero_succ n j
    rw [show adIterD (a 0) (a 1) (n + 1 + 1) (a j) (a (j + 1)) =
        ⁅a 0, adIterD (a 0) (a 1) (n + 1) (a j) (a (j + 1))⁆ + ⁅a 1, adIter (a 0) (n + 1) (a j)⁆ from rfl,
      smul_add, ← lie_smul, ih, lie_smul, lie_add, leibniz_lie (a 0) (a 1),
      show ⁅a 0, adIter (a 0) (n + 1) (a (j + 1))⁆ = adIter (a 0) (n + 2) (a (j + 1)) from rfl,
      show ⁅a 0, adIter (a 0) n (a j)⁆ = adIter (a 0) (n + 1) (a j) from rfl,
      show adIter (a 0) (n + 1 + 1) (a (j + 1)) = adIter (a 0) (n + 2) (a (j + 1)) from rfl, hr]
    push_cast
    module

/-- **The derivative of `F_{k+1}`.** For the dual numbers `â_j = a_j + ε a_{j+1}`, the `ε`-part `D` of
`ad_{â₁}^{k+1} â₀` satisfies `2 D = (k + 2) [a₂, F_k]`, from `IsSerre.lie_one_lie_two_adIter`. -/
theorem IsSerre.two_adIterD_one (h : IsSerre R a) (k : ℕ) :
    (2 : R) • adIterD (a 1) (a 2) (k + 1) (a 0) (a 1) = ((k : R) + 2) • ⁅a 2, adIter (a 1) k (a 0)⁆ := by
  induction k with
  | zero =>
    simp only [adIterD, adIter, lie_self, zero_add]
    push_cast
    module
  | succ k ih =>
    rw [show adIterD (a 1) (a 2) (k + 1 + 1) (a 0) (a 1) =
        ⁅a 1, adIterD (a 1) (a 2) (k + 1) (a 0) (a 1)⁆ + ⁅a 2, adIter (a 1) (k + 1) (a 0)⁆ from rfl,
      smul_add, ← lie_smul, ih, lie_smul, h.lie_one_lie_two_adIter k]
    push_cast
    module

/-- **`(n + 2) [[a₀, a₂], F_n] = -2 F_{n+2}`** for `F_m = ad_{a₁}^m a₀`, if `[a₀, F_l] = 0` for `l ≤ n`. By induction
on `n`: `[[a₀, a₂], F_{n+1}] = [a₀, [a₂, F_{n+1}]]` is computed with `IsSerre.lie_two_adIter` and
`[a₀, [a₁, a₂]] = -[a₁, [a₀, a₂]]`, which gives `(n + 3) [[a₀, a₂], F_{n+1}] = (n + 2) [a₁, [[a₀, a₂], F_n]]`. -/
theorem IsSerre.lie_lie_zero_two_adIter (h : IsSerre R a) (n : ℕ)
    (hX : ∀ l ≤ n, ⁅a 0, adIter (a 1) l (a 0)⁆ = 0) :
    ((n : R) + 2) • ⁅⁅a 0, a 2⁆, adIter (a 1) n (a 0)⁆ = -((2 : R) • adIter (a 1) (n + 2) (a 0)) := by
  induction n with
  | zero =>
    simp only [adIter, Nat.cast_zero, zero_add]
    rw [← lie_skew, h.lie_lie_two]
    simp only [adIter, smul_neg]
  | succ n ih =>
    have hXn : ⁅a 0, adIter (a 1) n (a 0)⁆ = 0 := hX n (by omega)
    have hXn1 : ⁅a 0, adIter (a 1) (n + 1) (a 0)⁆ = 0 := hX (n + 1) le_rfl
    have ih' := ih (fun l hl => hX l (by omega))
    have hb := h.lie_two_adIter n
    have e1 : ⁅⁅a 0, a 2⁆, adIter (a 1) (n + 1) (a 0)⁆ = ⁅a 0, ⁅a 2, adIter (a 1) (n + 1) (a 0)⁆⁆ := by
      rw [leibniz_lie (a 0) (a 2), hXn1, lie_zero, add_zero]
    have e2 : ⁅a 0, ⁅⁅a 1, a 2⁆, adIter (a 1) n (a 0)⁆⁆ = -⁅⁅a 1, ⁅a 0, a 2⁆⁆, adIter (a 1) n (a 0)⁆ := by
      rw [leibniz_lie (a 0) ⁅a 1, a 2⁆, hXn, lie_zero, add_zero, h.lie_zero_one_two, neg_lie]
    have e3 : ⁅⁅a 1, ⁅a 0, a 2⁆⁆, adIter (a 1) n (a 0)⁆ =
        ⁅a 1, ⁅⁅a 0, a 2⁆, adIter (a 1) n (a 0)⁆⁆ - ⁅⁅a 0, a 2⁆, adIter (a 1) (n + 1) (a 0)⁆ := by
      rw [leibniz_lie (a 1) ⁅a 0, a 2⁆, show ⁅a 1, adIter (a 1) n (a 0)⁆ = adIter (a 1) (n + 1) (a 0) from rfl]
      abel
    have e4 : ⁅a 2, adIter (a 1) (n + 1) (a 0)⁆ = -(((n : R) + 2) • ⁅⁅a 1, a 2⁆, adIter (a 1) n (a 0)⁆) :=
      eq_neg_of_add_eq_zero_left hb
    -- `(n + 3) [c₂, F_{n+1}] = (n + 2) [a₁, [c₂, F_n]] = [a₁, -2 F_{n+2}]`
    have key : ((n : R) + 3) • ⁅⁅a 0, a 2⁆, adIter (a 1) (n + 1) (a 0)⁆ =
        ⁅a 1, ((n : R) + 2) • ⁅⁅a 0, a 2⁆, adIter (a 1) n (a 0)⁆⁆ := by
      have e5 : ⁅⁅a 0, a 2⁆, adIter (a 1) (n + 1) (a 0)⁆ =
          ((n : R) + 2) • (⁅a 1, ⁅⁅a 0, a 2⁆, adIter (a 1) n (a 0)⁆⁆ - ⁅⁅a 0, a 2⁆, adIter (a 1) (n + 1) (a 0)⁆) := by
        calc ⁅⁅a 0, a 2⁆, adIter (a 1) (n + 1) (a 0)⁆ = ⁅a 0, ⁅a 2, adIter (a 1) (n + 1) (a 0)⁆⁆ := e1
          _ = ((n : R) + 2) • ⁅⁅a 1, ⁅a 0, a 2⁆⁆, adIter (a 1) n (a 0)⁆ := by
              rw [e4, lie_neg, lie_smul, e2]
              module
          _ = _ := by rw [e3]
      rw [lie_smul]
      calc ((n : R) + 3) • ⁅⁅a 0, a 2⁆, adIter (a 1) (n + 1) (a 0)⁆ =
            ⁅⁅a 0, a 2⁆, adIter (a 1) (n + 1) (a 0)⁆ + ((n : R) + 2) • ⁅⁅a 0, a 2⁆, adIter (a 1) (n + 1) (a 0)⁆ := by
            module
        _ = _ := by
            nth_rewrite 1 [e5]
            module
    rw [show ((n + 1 : ℕ) : R) + 2 = (n : R) + 3 by push_cast; ring, key, ih', lie_neg, lie_smul]
    rfl

/-- **The step of the induction**: if `θ^n a_n = (-1)^n F_n`, `θ^{n+1} a_{n+1} = (-1)^{n+1} F_{n+1}` (with `θ = ad a₀`,
`F_m = ad_{a₁}^m a₀`) and the brackets `[F_i, F_j]` of weight `i + j ≤ n` vanish, then `[a₀, F_{n+1}] = 0`. The
recursion `IsSerre.adIter_zero_succ` at `(s, k) = (n, n)` reads
`θ^{n+2} a_{n+1} = [a₁, θ^{n+1} a_n] + (n + 2) [ω, θ^n a_n]`: its left side is `(-1)^{n+1} [a₀, F_{n+1}]`, the
first term on the right vanishes, and `[ω, F_n] = [a₀, F_{n+1}]`. So `(n + 3) [a₀, F_{n+1}] = 0`. -/
theorem IsSerre.lie_adIter_succ_of (h : IsSerre R a) (n : ℕ)
    (hB0 : adIter (a 0) n (a n) = (-1 : R) ^ n • adIter (a 1) n (a 0))
    (hB1 : adIter (a 0) (n + 1) (a (n + 1)) = (-1 : R) ^ (n + 1) • adIter (a 1) (n + 1) (a 0))
    (hlow : ∀ i j, i + j ≤ n → ⁅adIter (a 1) i (a 0), adIter (a 1) j (a 0)⁆ = 0) :
    ⁅a 0, adIter (a 1) (n + 1) (a 0)⁆ = 0 := by
  have hr := h.adIter_zero_succ n n
  have hX0 : ⁅a 0, adIter (a 1) n (a 0)⁆ = 0 := hlow 0 n (by omega)
  have e0 : adIter (a 0) (n + 2) (a (n + 1)) = (-1 : R) ^ (n + 1) • ⁅a 0, adIter (a 1) (n + 1) (a 0)⁆ := by
    rw [show adIter (a 0) (n + 2) (a (n + 1)) = ⁅a 0, adIter (a 0) (n + 1) (a (n + 1))⁆ from rfl, hB1, lie_smul]
  have e1 : adIter (a 0) (n + 1) (a n) = 0 := by
    rw [show adIter (a 0) (n + 1) (a n) = ⁅a 0, adIter (a 0) n (a n)⁆ from rfl, hB0, lie_smul, hX0, smul_zero]
  -- `[ω, F_n] = -[F₁, F_n] = [F₀, F_{n+1}]`
  have e2 : ⁅⁅a 0, a 1⁆, adIter (a 1) n (a 0)⁆ = ⁅a 0, adIter (a 1) (n + 1) (a 0)⁆ := by
    have hc : ⁅adIter (a 1) 1 (a 0), adIter (a 1) n (a 0)⁆ =
        -⁅adIter (a 1) 0 (a 0), adIter (a 1) (n + 1) (a 0)⁆ := adIter_succ_lie_of (a 1) (a 0) 0 n hX0
    have hF1 : adIter (a 1) 1 (a 0) = -⁅a 0, a 1⁆ := by rw [adIter, adIter, ← lie_skew]
    rw [hF1, neg_lie] at hc
    exact neg_inj.mp hc
  rw [e0, e1, lie_zero, zero_add, hB0, lie_smul, e2, smul_smul] at hr
  set X := ⁅a 0, adIter (a 1) (n + 1) (a 0)⁆
  set ε := (-1 : R) ^ n with hε
  have hε2 : ε * ε = 1 := by rw [hε, ← mul_pow]; norm_num
  have hε1 : (-1 : R) ^ (n + 1) = -ε := by rw [pow_succ, mul_neg_one]
  rw [hε1] at hr
  have h' : (ε * ((n : R) + 3)) • X = 0 := by
    calc (ε * ((n : R) + 3)) • X = -((-ε) • X - (((n : R) + 2) * ε) • X) := by module
      _ = 0 := by rw [hr, sub_self, neg_zero]
  have h3 : ((n + 3 : ℕ) : R) • X = 0 := by
    calc ((n + 3 : ℕ) : R) • X = ε • ((ε * ((n : R) + 3)) • X) := by
          rw [smul_smul, ← mul_assoc, hε2, one_mul]
          push_cast
          rfl
      _ = 0 := by rw [h', smul_zero]
  exact eq_zero_of_natCast_smul (R := R) (by omega) h3

/-- **The statements of the induction at stage `n`** for a sequence `a`, with `θ = ad a₀` and
`F_m = ad_{a₁}^m a₀`: `θ^n a_n = (-1)^n F_n`, `θ^{n+1} a_{n+1} = (-1)^{n+1} F_{n+1}`,
`2 θ^{n+1} a_{n+2} = (-1)^{n+1} (n + 2) [a₂, F_n]`, and `[F_i, F_j] = 0` for `i + j ≤ n`. -/
def SerreStage (R : Type*) {A : Type*} [CommRing R] [Ring A] [Algebra R A] (a : ℕ → A) (n : ℕ) : Prop :=
  adIter (a 0) n (a n) = (-1 : R) ^ n • adIter (a 1) n (a 0) ∧
  adIter (a 0) (n + 1) (a (n + 1)) = (-1 : R) ^ (n + 1) • adIter (a 1) (n + 1) (a 0) ∧
  (2 : R) • adIter (a 0) (n + 1) (a (n + 2)) = ((-1 : R) ^ (n + 1) * ((n : R) + 2)) • ⁅a 2, adIter (a 1) n (a 0)⁆ ∧
  ∀ i j, i + j ≤ n → ⁅adIter (a 1) i (a 0), adIter (a 1) j (a 0)⁆ = 0

omit [Algebra ℚ R] in
/-- The stage `0` of the induction holds for every sequence, without any relation. -/
theorem serreStage_zero (a : ℕ → A) : SerreStage R a 0 := by
  refine ⟨by simp [adIter], ?_, ?_, fun i j hij => ?_⟩
  · simp only [adIter, zero_add, pow_one, neg_one_smul]
    rw [← lie_skew]
  · simp only [adIter, zero_add, pow_one, Nat.cast_zero]
    rw [← lie_skew (a 2) (a 0)]
    module
  · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
    exact lie_self _

universe u in
/-- **The induction**: every sequence with the Serre relations, in every algebra, satisfies the statements of every
stage `n` (`SerreStage`). The step from `n` to `n + 1`, with `θ = ad a₀`, `F_m = ad_{a₁}^m a₀`,
`G_m = θ^{m-1} a_m` and `E_m = [a₂, F_{m-1}]`:
* the brackets of weight `n + 1` vanish by `IsSerre.lie_adIter_succ_of` and `adIter_comm_of_odd_le`;
* `θ^{n+2} a_{n+2} = (-1)^{n+2} F_{n+2}` is `θ` applied to `2 G_{n+2} = (-1)^{n+1} (n + 2) E_{n+1}`, with
  `IsSerre.lie_lie_zero_two_adIter`;
* the derivative `a_j ↦ a_{j+1}` of the last identity is its `ε`-part for the dual sequence `a_j + ε a_{j+1}`
  (`IsSerre.dual`), to which the stage `n` applies as well. By `IsSerre.two_adIterD_zero` and
  `IsSerre.two_adIterD_one` it reads `G_{n+3} + [a₁, G_{n+2}] = (-1)^{n+2} E_{n+2}`, and with
  `2 G_{n+2} = (-1)^{n+1} (n + 2) E_{n+1}` this is `2 G_{n+3} = (-1)^{n+2} (n + 3) E_{n+2}`. -/
theorem IsSerre.serreStage (n : ℕ) :
    ∀ {B : Type u} [Ring B] [Algebra R B] {b : ℕ → B}, IsSerre R b → SerreStage R b n := by
  induction n with
  | zero => exact fun {B} _ _ {b} _ => serreStage_zero b
  | succ n ih =>
    -- `θ^{n+2} a_{n+2} = (-1)^{n+2} F_{n+2}` for every sequence, from `Γ_{n+2}` and `(n + 2) [c₂, F_n] = -2 F_{n+2}`
    have hB2 : ∀ {B : Type u} [Ring B] [Algebra R B] {b : ℕ → B}, IsSerre R b →
        adIter (b 0) (n + 2) (b (n + 2)) = (-1 : R) ^ (n + 2) • adIter (b 1) (n + 2) (b 0) := by
      intro B _ _ b hb
      obtain ⟨-, -, hΓ, hlow⟩ := ih hb
      have hXn : ⁅b 0, adIter (b 1) n (b 0)⁆ = 0 := hlow 0 n (by omega)
      have hD := hb.lie_lie_zero_two_adIter n (fun l hl => hlow 0 l (by omega))
      refine eq_of_natCast_smul_eq (R := R) (n := 2) two_ne_zero ?_
      rw [show adIter (b 0) (n + 2) (b (n + 2)) = ⁅b 0, adIter (b 0) (n + 1) (b (n + 2))⁆ from rfl, ← lie_smul,
        show ((2 : ℕ) : R) = 2 by norm_num, hΓ, lie_smul, leibniz_lie (b 0) (b 2), hXn, lie_zero, add_zero, mul_smul,
        hD]
      module
    intro B _ _ b hb
    obtain ⟨hB0, hB1, hΓ, hlow⟩ := ih hb
    -- `[a₀, F_{n+1}] = 0`, hence all brackets of weight `n + 1` vanish
    have hX := hb.lie_adIter_succ_of n hB0 hB1 hlow
    have hlow' : ∀ i j, i + j ≤ n + 1 → ⁅adIter (b 1) i (b 0), adIter (b 1) j (b 0)⁆ = 0 := by
      refine adIter_comm_of_odd_le (n + 1) (fun k hk => ?_)
      rcases Nat.lt_or_ge (2 * k + 1) (n + 1) with hlt | hge
      · exact hlow 1 (2 * k) (by omega)
      · obtain rfl : n = 2 * k := by omega
        rw [adIter_succ_lie_of (b 1) (b 0) 0 (2 * k) (hlow 0 (2 * k) (by omega))]
        exact neg_eq_zero.mpr hX
    refine ⟨hB1, hB2 hb, ?_, hlow'⟩
    -- the derivative of `θ^{n+2} a_{n+2} = (-1)^{n+2} F_{n+2}`: the stage `n + 1` on the dual sequence
    have hd := hB2 hb.dual
    simp only [adIter_dualNum, dualNum_smul] at hd
    have hs := snd_eq_of_dualNum_eq hd
    have hQ := hb.two_adIterD_zero (n + 1) (n + 2)
    have hR := hb.two_adIterD_one (n + 1)
    -- `θ^{n+2} a_{n+3} + φ θ^{n+1} a_{n+2} = (-1)^{n+2} [a₂, F_{n+1}]`
    have hstep : adIter (b 0) (n + 2) (b (n + 3)) + ⁅b 1, adIter (b 0) (n + 1) (b (n + 2))⁆ =
        (-1 : R) ^ (n + 2) • ⁅b 2, adIter (b 1) (n + 1) (b 0)⁆ := by
      refine eq_of_natCast_smul_eq (R := R) (n := n + 3) (by omega) ?_
      have e : ((n + 3 : ℕ) : R) = ((n + 1 : ℕ) : R) + 2 := by push_cast; ring
      rw [e, ← hQ, hs, smul_smul, mul_comm, ← smul_smul, hR]
      module
    have hφ := hb.lie_one_lie_two_adIter n
    have e2 : (2 : R) • adIter (b 0) (n + 2) (b (n + 3)) =
        (2 : R) • ((-1 : R) ^ (n + 2) • ⁅b 2, adIter (b 1) (n + 1) (b 0)⁆) -
          ⁅b 1, (2 : R) • adIter (b 0) (n + 1) (b (n + 2))⁆ := by
      rw [← hstep, lie_smul]
      module
    rw [show n + 1 + 1 = n + 2 from rfl, show n + 1 + 2 = n + 3 from rfl, e2, hΓ, lie_smul, mul_smul, hφ]
    push_cast
    module

/-- **The brackets of odd weight**: `[F₁, F_{2n}] = 0` for `F_m = ad_{a₁}^m a₀` and a sequence with the Serre
relations; it is part of the stage `2n + 1` of the induction `IsSerre.serreStage`. Together with `adIter_comm_of_odd`
this gives all the brackets `[F_i, F_j] = 0`. -/
theorem IsSerre.lie_odd (h : IsSerre R a) (n : ℕ) :
    ⁅adIter (a 1) 1 (a 0), adIter (a 1) (2 * n) (a 0)⁆ = 0 :=
  (h.serreStage (2 * n + 1)).2.2.2 1 (2 * n) (by omega)

/-- **The iterated commutators `F_m = ad_{a₁}^m a₀` of a sequence with the Serre relations commute with each
other.** -/
theorem IsSerre.adIter_comm (h : IsSerre R a) (i j : ℕ) :
    ⁅adIter (a 1) i (a 0), adIter (a 1) j (a 0)⁆ = 0 :=
  adIter_comm_of_odd h.lie_odd i j

/-- **`[a₀, ad_{a₁}^m a₀] = 0`** for every `m`, if `a₀, a₁, …` satisfy the Serre relations. -/
theorem IsSerre.lie_adIter (h : IsSerre R a) (m : ℕ) : ⁅a 0, adIter (a 1) m (a 0)⁆ = 0 :=
  h.adIter_comm 0 m

end W1Infinity.Yangian.Shifted
