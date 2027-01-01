module

public import W1Infinity.Boxes.Model.BoxModel

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# States from an upper bound for the dimensions

Let `B` be a box model (`Yangian.BoxModel`), for example the one of the plane partitions with given asymptotic Young
diagrams. Its configurations `Λ` are finite multisets of numbers, the weights of the boxes. A joint eigenvector for the
configuration `Λ` is a vector `x ≠ 0` with `ψ(u)x = χ(u) ∏_{h ∈ Λ} φ(u - h) x`, where `χ(u)` is the function of the
empty configuration. Let `M` be a module of the affine Yangian of `gl₁` that contains a joint eigenvector `v` for the
empty configuration. This file shows that `M` contains a joint eigenvector for every configuration, if

* the eigenspace of `ψ₂ = 2L₀` that contains `v` is annihilated by `f₀`,
* the dimension of the eigenspace of `ψ₂` that belongs to the configurations with `n` boxes is at most the number of
  these configurations, for every `n` (by `boxPsi_low` the eigenvalue of `ψ₂` grows by two with every box),
* joint eigenvectors are known for the few configurations that cannot be reached by adding a box with a residue
  different from zero.

The statements, for `σ₃ ≠ 0` in characteristic zero, are:

* `functional_polyOp`: let `x` be a joint eigenvector of the `ψ_n` with the function `χ'(u)`, and let `ξ` be a
  functional that is a joint eigenvector with the function `η(u)`. Then `ξ(∑ⱼ pⱼ e_j x) = 0` for all polynomials `p`,
  or `η(u) = χ'(u) φ(u - κ)` for a number `κ`, and `ξ(∑ⱼ pⱼ e_j x) = p(κ) ξ(e₀x)`.
* `exists_functional_eq_zero`: **multiplicity one.** Let `Λ` be a configuration from which only one box can be removed.
  Consider a set of joint eigenvectors `x`, and suppose that those with the function of `Λ` without this box are
  multiples of one vector. Then the function of `Λ` occurs at most once in the span of the vectors `∑ⱼ pⱼ e_j x`.
* `exists_state_of_finrank`: **the states exist, if the dimensions are not too large.**

*Proof of the last statement.* We use induction on the number `n` of the boxes. Suppose that there are joint
eigenvectors `x_Λ` for all configurations `Λ` with at most `n` boxes. By the bound for the dimensions those with exactly
`m` boxes are a basis of the eigenspace of `ψ₂` for `m` boxes, for every `m ≤ n`. Let `Λ + s` be a configuration with
`n + 1` boxes and with a residue `r_Λ(s) ≠ 0`. For a polynomial `p` put `E(p) = ∑ⱼ pⱼ e_j`. If `E((X - s)p) x_Λ = 0`,
then `E(p) x_Λ` is zero or a joint eigenvector for `Λ + s` (`Relations.psi_polyOp_E`). Suppose that there is no joint
eigenvector for `Λ + s`. Since the vectors `E(p) x_Λ` lie in a space of finite dimension, there is a polynomial `D ≠ 0`
with `E(D) x_Λ = 0`. One may divide it by `X - s` as long as `D(s) = 0`, so we can assume `D(s) ≠ 0`. Then
`E(qD) x_Λ = 0` for all polynomials `q`. Let `ℓ_s` be the Lagrange polynomial that is one at `s` and zero at the weights
of the other boxes that can be added to `Λ` or removed from `Λ`. The eigenvalue of `ψ_j` on `x_Λ` is the sum of the
numbers `r_Λ(t) tʲ` over the weights `t` of all these boxes. Apply `f₀` to `E(ℓ_s D) x_Λ = 0` (`exists_add_box`):

    0 = E(ℓ_s D) f₀ x_Λ - ∑ⱼ (ℓ_s D)ⱼ ψ_j x_Λ = E(ℓ_s D) f₀ x_Λ - D(s) r_Λ(s) x_Λ.

The vector `f₀ x_Λ` is a combination of the vectors `x_{Λ'}` for configurations `Λ'` with `n - 1` boxes (for `n = 0` it
is zero). By `functional_polyOp` the coordinate of `E(p) x_{Λ'}` at `x_Λ` is zero, or `Λ = Λ' + κ` and it is a multiple
of `p(κ)`. In the second case `κ` is the weight of a box that can be removed from `Λ`, so `ℓ_s(κ) = 0`. Therefore the
coordinate of the right-hand side at `x_Λ` is `-D(s) r_Λ(s) ≠ 0`, a contradiction.
-/

@[expose] public section

namespace W1Infinity.Yangian

open VertexAlgebraTools GeneratingFunctions Polynomial

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K M : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M] {ε₁ ε₂ : K} {χ : ℕ → K}
  {E F Ψ : ℕ → Module.End K M}

/-- **A component of the vectors `E(p)x = ∑ⱼ pⱼ e_j x`.** Let `x` be a joint eigenvector of the `ψ_n` with the
eigenvalues `χ'_n`. Let `L` be a space that contains the vectors `E(p)x` for all polynomials `p`, and let `ξ` be a
functional with `ξ(ψ_n z) = η_n ξ(z)` for all `z ∈ L`. Then `ξ(E(p)x) = 0` for all `p`, or `η(u) = χ'(u) φ(u - κ)` for a
number `κ`, and `ξ(E(p)x) = p(κ) ξ(e₀x)` for all `p`. -/
theorem functional_polyOp (hY : Relations (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) E F Ψ) (hσ : sigma₃ ε₁ ε₂ ≠ 0) {x : M}
    {χ' η : ℕ → K} (hx : ∀ n, Ψ n x = χ' n • x) {L : Submodule K M} (hL : ∀ p, polyOp E p x ∈ L) {ξ : M →ₗ[K] K}
    (hξ : ∀ z ∈ L, ∀ n, ξ (Ψ n z) = η n * ξ z) : (∀ p, ξ (polyOp E p x) = 0) ∨
      ∃ κ, η = boxPsi ε₁ ε₂ χ' {κ} ∧ ∀ p, ξ (polyOp E p x) = p.eval κ * ξ (polyOp E 1 x) := by
  obtain ⟨κ, hκ⟩ : ∃ κ, 6 * κ = η 3 - (χ' 3 + 2 * sigma₃ ε₁ ε₂ * χ' 0) := ⟨_, mul_div_cancel₀ _ (by norm_num)⟩
  have h1 : ∀ p, ξ (polyOp E (X * p) x) = κ * ξ (polyOp E p x) := fun p => by
    have h := congrArg ξ (hY.polyOp_X_mul hx p)
    rw [map_smul, map_sub, map_smul, hξ _ (hL p), smul_eq_mul, smul_eq_mul, ← sub_mul, ← hκ, mul_assoc] at h
    exact mul_left_cancel₀ (by norm_num) h
  have h2 : ∀ k : ℕ, ∀ p, ξ (polyOp E (X ^ k * p) x) = κ ^ k * ξ (polyOp E p x) := fun k p => by
    induction k with
    | zero => rw [pow_zero, one_mul, pow_zero, one_mul]
    | succ k ih => rw [pow_succ', mul_assoc, h1, ih, pow_succ']; ring
  have h3 : ∀ p : K[X], ξ (polyOp E p x) = p.eval κ * ξ (polyOp E 1 x) := fun p => by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, LinearMap.add_apply, map_add, hp, hq, eval_add, add_mul]
    | monomial k c =>
      have h := h2 k 1
      rw [mul_one] at h
      rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, LinearMap.smul_apply, map_smul, h, eval_smul, eval_pow,
        eval_X, smul_eq_mul, smul_eq_mul, mul_assoc]
  by_cases h0 : ξ (polyOp E 1 x) = 0
  · exact .inl fun p => by rw [h3, h0, mul_zero]
  refine .inr ⟨κ, funext fun n => ?_, h3⟩
  obtain ⟨b0, b1, b2, b3⟩ := boxPsi_singleton hσ (χ := χ') (h := κ) rfl
  -- the same recursion for both sides
  have key : ∀ (n : ℕ) (c τ : K), (∀ j, ⁅Ψ n, E j⁆ = c • E j) → χ' n = τ → η n = τ + c := fun n c τ hc hτ => by
    have h := congrArg ξ (apply_polyOp_of_lie hc (hx n) 1)
    rw [hξ _ (hL 1), map_smul, smul_eq_mul, hτ] at h
    exact mul_right_cancel₀ h0 h
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => rw [b0, key 0 0 _ (fun j => by rw [hY.psi0_e, zero_smul]) rfl, add_zero]
    | 1 => rw [b1, key 1 0 _ (fun j => by rw [hY.psi1_e, zero_smul]) rfl, add_zero]
    | 2 => rw [b2, key 2 2 _ hY.psi2_e rfl]
    | i + 3 =>
      have h4 := congrArg ξ (LinearMap.congr_fun (hY.psie_polyOp i 1) x)
      have hX : ξ (polyOp E (X * 1) x) = κ * ξ (polyOp E 1 x) := h1 1
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.zero_apply, anti,
        mul_apply_eq_comp, lie_apply_of_eigenvector (hx _), hx, map_smul, map_add, map_sub, map_zero, hξ _ (hL _),
        smul_eq_mul, hX, h2] at h4
      have h5 : (η (i + 3) - boxPsi ε₁ ε₂ χ' {κ} (i + 3)) * ξ (polyOp E 1 x) = 0 := by
        rw [ih i (by omega), ih (i + 1) (by omega), ih (i + 2) (by omega)] at h4
        linear_combination h4 - ξ (polyOp E 1 x) * b3 i
      exact sub_eq_zero.mp ((mul_eq_zero.mp h5).resolve_right h0)

/-- **Multiplicity one.** Let `Λ` be a configuration from which only one box can be removed, and let `Λ₀` be the
configuration without this box. Let `S` be a set of joint eigenvectors of the `ψ_n` whose functions belong to
configurations, such that all elements of `S` with the function of `Λ₀` are multiples of one vector `d`. Let `ξ₀` and
`ξ₁` be two functionals that are joint eigenvectors with the function of `Λ`, on a space `L` that contains the vectors
`E(p)z = ∑ⱼ pⱼ e_j z` with `z ∈ S`. Then there is a combination `αξ₀ + βξ₁`, not with `α = β = 0`, that vanishes on
all these vectors. So the function of `Λ` occurs in the span of the vectors `E(p)z` at most once.

By `functional_polyOp` a functional of this kind vanishes on `E(p)z`, unless `z` has the function of `Λ₀`, and its
value on `E(p)d` is `p(κ)` times its value on `e₀d`. -/
theorem exists_functional_eq_zero {B : BoxModel ε₁ ε₂ χ} (hY : Relations (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) E F Ψ)
    (hσ : sigma₃ ε₁ ε₂ ≠ 0) {Λ Λ₀ : Multiset K} (hΛ : ∀ Λ' ∈ B.mem, ∀ s, Λ = s ::ₘ Λ' → Λ' = Λ₀) {S : Set M} {d : M}
    (hS : ∀ z ∈ S, ∃ Λ' ∈ B.mem, (∀ n, Ψ n z = boxPsi ε₁ ε₂ χ Λ' n • z) ∧ (Λ' = Λ₀ → z ∈ Submodule.span K {d}))
    {L : Submodule K M} (hL : ∀ z ∈ S, ∀ p, polyOp E p z ∈ L) {ξ₀ ξ₁ : M →ₗ[K] K}
    (h₀ : ∀ z ∈ L, ∀ n, ξ₀ (Ψ n z) = boxPsi ε₁ ε₂ χ Λ n * ξ₀ z)
    (h₁ : ∀ z ∈ L, ∀ n, ξ₁ (Ψ n z) = boxPsi ε₁ ε₂ χ Λ n * ξ₁ z) :
    ∃ α β : K, (α ≠ 0 ∨ β ≠ 0) ∧ ∀ z ∈ S, ∀ p, (α • ξ₀ + β • ξ₁) (polyOp E p z) = 0 := by
  -- a combination that vanishes on `e₀d`
  obtain ⟨α, β, h0, h2⟩ : ∃ α β : K, (α ≠ 0 ∨ β ≠ 0) ∧ (α • ξ₀ + β • ξ₁) (polyOp E 1 d) = 0 := by
    by_cases h : ξ₀ (polyOp E 1 d) = 0
    · exact ⟨1, 0, .inl one_ne_zero, by simp [h]⟩
    · refine ⟨ξ₁ (polyOp E 1 d), -ξ₀ (polyOp E 1 d), .inr (neg_ne_zero.mpr h), ?_⟩
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      ring
  refine ⟨α, β, h0, fun z hz => ?_⟩
  obtain ⟨Λ', hΛ', hz1, hz2⟩ := hS z hz
  rcases functional_polyOp hY hσ hz1 (hL z hz) (ξ := α • ξ₀ + β • ξ₁) (η := boxPsi ε₁ ε₂ χ Λ) (fun y hy n => by
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h₀ y hy, h₁ y hy]
      ring) with h | ⟨κ, h, h'⟩
  · exact h
  · -- `Λ = Λ' + κ`, so `Λ' = Λ₀`, and `z` is a multiple of `d`
    rw [← boxPsi_cons hσ] at h
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hz2 (hΛ Λ' hΛ' κ (boxPsi_injective hσ χ h)))
    intro p
    rw [h', map_smul, map_smul, h2, smul_zero, mul_zero]

open Classical in
/-- **Adding a box with a residue different from zero.** Let `y` be a joint eigenvector for the configuration `Λ`, and
let `s` be the weight of a box that can be added to `Λ`, with the residue `r_Λ(s) ≠ 0`. Suppose that the vectors
`E(p)y = ∑ⱼ pⱼ e_j y` lie in a finite dimensional space, and that there is a functional `ξ` with `ξ(y) ≠ 0` and
`ξ(E(p)f₀y) = 0` for all polynomials `p` that vanish at the weights of the boxes that can be removed from `Λ`. Then
there is a joint eigenvector for the configuration `Λ + s`. -/
theorem exists_add_box {B : BoxModel ε₁ ε₂ χ} (hY : Relations (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) E F Ψ)
    (hσ : sigma₃ ε₁ ε₂ ≠ 0) {Λ : Multiset K} (hΛ : Λ ∈ B.mem) {s : K} (hs : s ∈ B.add Λ) (hres : B.res Λ s ≠ 0) {y : M}
    (hy : ∀ n, Ψ n y = boxPsi ε₁ ε₂ χ Λ n • y) {L : Submodule K M} [FiniteDimensional K L]
    (hL : ∀ p, polyOp E p y ∈ L) {ξ : M →ₗ[K] K} (hξ : ξ y ≠ 0)
    (hξ' : ∀ p : K[X], (∀ t ∈ B.rem Λ, p.eval t = 0) → ξ (polyOp E p (F 0 y)) = 0) :
    ∃ z, z ≠ 0 ∧ ∀ n, Ψ n z = boxPsi ε₁ ε₂ χ (s ::ₘ Λ) n • z := by
  by_contra hcon
  have key : ∀ p, polyOp E ((X - C s) * p) y = 0 → polyOp E p y = 0 := fun p hp => by_contra fun h0 =>
    hcon ⟨_, h0, fun n => by rw [boxPsi_cons hσ]; exact hY.psi_polyOp_E hσ hy hp n⟩
  -- a polynomial `D₀ ≠ 0` with `E(D₀)y = 0`
  obtain ⟨D₀, hD₀, h1⟩ : ∃ D₀ : K[X], D₀ ≠ 0 ∧ polyOp E D₀ y = 0 := by
    by_contra! h
    let f : K[X] →ₗ[K] L := ((polyOp E).flip y).codRestrict L hL
    have hf : Function.Injective f := (injective_iff_map_eq_zero f).mpr fun p hp => by_contra fun h0 =>
      h p h0 (congrArg Subtype.val hp)
    exact Polynomial.not_finite (Module.Finite.of_injective f hf)
  have hmul : ∀ D q : K[X], polyOp E D y = 0 → polyOp E (q * D) y = 0 := fun D q hD => by
    have h : ∀ k : ℕ, polyOp E (X ^ k * D) y = 0 := fun k => by
      induction k with
      | zero => rwa [pow_zero, one_mul]
      | succ k ih =>
        have h2 := hY.polyOp_X_mul hy (X ^ k * D)
        rw [ih, map_zero, smul_zero, sub_zero, ← mul_assoc, ← pow_succ'] at h2
        exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
    induction q using Polynomial.induction_on' with
    | add q r hq hr => rw [add_mul, map_add, LinearMap.add_apply, hq, hr, add_zero]
    | monomial k c =>
      rw [← C_mul_X_pow_eq_monomial, mul_assoc, ← smul_eq_C_mul, map_smul, LinearMap.smul_apply, h, smul_zero]
  -- it may be divided by the factors `X - s`
  obtain ⟨D, hD, hDs⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd D₀ hD₀ s
  have h2 : polyOp E D y = 0 := by
    have h : ∀ k : ℕ, polyOp E ((X - C s) ^ k * D) y = 0 → polyOp E D y = 0 := fun k => by
      induction k with
      | zero => intro h; rwa [pow_zero, one_mul] at h
      | succ k ih => intro h; rw [pow_succ', mul_assoc] at h; exact ih (key _ h)
    exact h _ (hD ▸ h1)
  rw [dvd_iff_isRoot] at hDs
  -- `E(p)f₀y = ∑ⱼ pⱼ ψ_j y` for `p = ℓ_s D`, where `ℓ_s` is the Lagrange polynomial
  let U := B.add Λ ∪ B.rem Λ
  let p := Lagrange.basis U id s * D
  have h3 := BoxModel.F_polyOp hY 0 p y
  rw [hmul D _ h2, map_zero, eq_comm, sub_eq_zero] at h3
  have hsU : s ∈ U := Finset.mem_union_left _ hs
  have h4 : polyOp (fun j => Ψ (j + 0)) p y = (D.eval s * B.res Λ s) • y := by
    rw [BoxModel.polyOp_apply_eq_sum (s := fun t => t) (A := U) (y := fun t => B.res Λ t • y) (fun j => by
        rw [add_zero, hy, B.boxPsi_eq Λ hΛ, ← Finset.sum_union (B.disjoint Λ hΛ), Finset.sum_smul]
        exact Finset.sum_congr rfl fun t _ => by module),
      Finset.sum_eq_single_of_mem s hsU fun t ht hne => by
        rw [eval_mul, BoxModel.eval_basis ht, ite_eq_right hne, zero_mul, zero_smul]]
    rw [eval_mul, BoxModel.eval_basis hsU, ite_eq_left rfl, one_mul, smul_smul]
  have h5 := hξ' p fun t ht => by
    have hne : t ≠ s := fun h => Finset.disjoint_left.mp (B.disjoint Λ hΛ) hs (h ▸ ht)
    rw [eval_mul, BoxModel.eval_basis (Finset.mem_union_right _ ht), ite_eq_right hne, zero_mul]
  rw [h3, h4, map_smul, smul_eq_mul] at h5
  exact mul_ne_zero (mul_ne_zero hDs hres) hξ h5

/-- **The states exist, if the dimensions are not too large.** Let `v ≠ 0` be a joint eigenvector of the `ψ_n` with the
eigenvalues `χ_n`. The eigenvalue of `ψ₂ = 2L₀` on a joint eigenvector for a configuration with `n` boxes is `χ₂ + 2n`.
Suppose that `f₀` annihilates the eigenspace of `ψ₂` for `χ₂`, and that for every `n` the number of the configurations
with `n` boxes is finite and at least the dimension of the eigenspace of `ψ₂` for `χ₂ + 2n`. Suppose also that there is
a joint eigenvector for every configuration `Λ ≠ 0` for which the residues `r_{Λ-s}(s)` vanish for all boxes `s` that
can be removed from `Λ`. Then there is a joint eigenvector for every configuration. -/
theorem exists_state_of_finrank (B : BoxModel ε₁ ε₂ χ) (hY : Relations (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) E F Ψ)
    (hσ : sigma₃ ε₁ ε₂ ≠ 0) {v : M} (hv0 : v ≠ 0) (hv : ∀ n, Ψ n v = χ n • v)
    (hlow : ∀ x, Ψ 2 x = χ 2 • x → F 0 x = 0) (hfin : ∀ n, Finite {Λ : Multiset K // Λ ∈ B.mem ∧ Multiset.card Λ = n})
    (hdim : ∀ n : ℕ, FiniteDimensional K ((Ψ 2).eigenspace (χ 2 + 2 * n)) ∧
      Module.finrank K ((Ψ 2).eigenspace (χ 2 + 2 * n)) ≤ Nat.card {Λ : Multiset K // Λ ∈ B.mem ∧ Multiset.card Λ = n})
    (hsing : ∀ Λ ∈ B.mem, Λ ≠ 0 → (∀ s Λ', Λ' ∈ B.mem → Λ = s ::ₘ Λ' → B.res Λ' s = 0) →
      ∃ x : M, x ≠ 0 ∧ ∀ n, Ψ n x = boxPsi ε₁ ε₂ χ Λ n • x) :
    ∀ Λ ∈ B.mem, ∃ x : M, x ≠ 0 ∧ ∀ n, Ψ n x = boxPsi ε₁ ε₂ χ Λ n • x := by
  classical
  suffices h : ∀ n : ℕ, ∀ Λ ∈ B.mem, Multiset.card Λ ≤ n → ∃ x : M, x ≠ 0 ∧ ∀ n, Ψ n x = boxPsi ε₁ ε₂ χ Λ n • x from
    fun Λ hΛ => h _ Λ hΛ le_rfl
  intro n
  induction n with
  | zero =>
    intro Λ _ h
    obtain rfl := Multiset.card_eq_zero.mp (Nat.le_zero.mp h)
    exact ⟨v, hv0, fun n => by rw [boxPsi_zero hσ, hv]⟩
  | succ n ih =>
    intro Λ hΛ hc
    by_cases hc' : Multiset.card Λ ≤ n
    · exact ih Λ hΛ hc'
    obtain hc : Multiset.card Λ = n + 1 := by omega
    by_cases h : ∀ s Λ', Λ' ∈ B.mem → Λ = s ::ₘ Λ' → B.res Λ' s = 0
    · exact hsing Λ hΛ (fun h0 => by rw [h0, Multiset.card_zero] at hc; omega) h
    push Not at h
    obtain ⟨s, Λ', hΛ', rfl, hres⟩ := h
    rw [Multiset.card_cons, add_left_inj] at hc
    choose! x hx0 hx using ih
    -- the states with `m ≤ n` boxes span the eigenspace of `ψ₂`
    have hmem : ∀ m ≤ n, ∀ Λ'' : {Λ : Multiset K // Λ ∈ B.mem ∧ Multiset.card Λ = m},
        x Λ'' ∈ (Ψ 2).eigenspace (χ 2 + 2 * m) := fun m hm Λ'' => by
      rw [Module.End.mem_eigenspace_iff, hx _ Λ''.2.1 (Λ''.2.2.trans_le hm), (boxPsi_low hσ _ _).2.2, Λ''.2.2]
    have hli : ∀ m ≤ n, LinearIndependent K fun Λ'' : {Λ : Multiset K // Λ ∈ B.mem ∧ Multiset.card Λ = m} => x Λ'' :=
      fun m hm => VertexAlgebraTools.linearIndepOn_of_eigenvalues (s := {Λ | Λ ∈ B.mem ∧ Multiset.card Λ = m})
        (fun Λ'' h => hx0 _ h.1 (h.2.trans_le hm)) (fun Λ'' h => hx _ h.1 (h.2.trans_le hm))
        (boxPsi_injective hσ χ).injOn
    have hspan : ∀ m ≤ n, (Ψ 2).eigenspace (χ 2 + 2 * m) ≤ Submodule.span K
        (Set.range fun Λ'' : {Λ : Multiset K // Λ ∈ B.mem ∧ Multiset.card Λ = m} => x Λ'') := fun m hm => by
      have := (hdim m).1
      have := hfin m
      let := Fintype.ofFinite {Λ : Multiset K // Λ ∈ B.mem ∧ Multiset.card Λ = m}
      let f : {Λ : Multiset K // Λ ∈ B.mem ∧ Multiset.card Λ = m} → (Ψ 2).eigenspace (χ 2 + 2 * m) :=
        fun Λ'' => ⟨x Λ'', hmem m hm Λ''⟩
      have hf : LinearIndependent K f := .of_comp (Submodule.subtype _) (hli m hm)
      have h1 := hf.span_eq_top_of_card_eq_finrank' (le_antisymm hf.fintype_card_le_finrank
        ((hdim m).2.trans_eq Nat.card_eq_fintype_card))
      have h2 := congrArg (Submodule.map (Submodule.subtype _)) h1
      rw [Submodule.map_span, Submodule.map_subtype_top, ← Set.range_comp] at h2
      exact h2.ge
    have hy := hx Λ' hΛ' hc.le
    have hY2 : ∀ {m : ℕ} {z : M}, z ∈ (Ψ 2).eigenspace (χ 2 + 2 * m) → ∀ p,
        polyOp E p z ∈ (Ψ 2).eigenspace (χ 2 + 2 * (m + 1 : ℕ)) := fun {m z} hz p => by
      rw [Module.End.mem_eigenspace_iff] at hz ⊢
      rw [apply_polyOp_of_lie hY.psi2_e hz]
      congr 1
      push_cast
      ring
    have := (hdim (n + 1)).1
    -- the coordinate of the vectors of the level `n` along `x_{Λ'}`
    obtain ⟨ξ, hξ⟩ := VertexAlgebraTools.exists_dual (hli n le_rfl) ⟨Λ', hΛ', hc⟩
    have hξy : ξ (x Λ') = 1 := by simpa using hξ ⟨Λ', hΛ', hc⟩
    have hξL : ∀ z ∈ (Ψ 2).eigenspace (χ 2 + 2 * n), ∀ k, ξ (Ψ k z) = boxPsi ε₁ ε₂ χ Λ' k * ξ z := fun z hz k => by
      have h1 : Submodule.span K (Set.range fun Λ'' : {Λ : Multiset K // Λ ∈ B.mem ∧ Multiset.card Λ = n} => x Λ'') ≤
          LinearMap.eqLocus (ξ ∘ₗ Ψ k) (boxPsi ε₁ ε₂ χ Λ' k • ξ) := Submodule.span_le.mpr (by
        rintro _ ⟨Λ'', rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_eqLocus, LinearMap.comp_apply, hx _ Λ''.2.1 Λ''.2.2.le, map_smul,
          LinearMap.smul_apply, hξ]
        split_ifs with e
        · rw [e]
        · rw [smul_zero, smul_zero])
      exact h1 (hspan n le_rfl hz)
    refine exists_add_box hY hσ hΛ' ((B.mem_add _ hΛ' s).mpr hΛ) hres hy (hY2 (hmem n le_rfl ⟨Λ', hΛ', hc⟩))
      (ξ := ξ) (by rw [hξy]; exact one_ne_zero) fun p hp => ?_
    cases n with
    | zero =>
      have h1 := hmem 0 le_rfl ⟨Λ', hΛ', hc⟩
      rw [Module.End.mem_eigenspace_iff, Nat.cast_zero, mul_zero, add_zero] at h1
      rw [hlow _ h1, map_zero, map_zero]
    | succ m =>
      -- `f₀y` is a combination of the states with `m` boxes
      have h1 : F 0 (x Λ') ∈ (Ψ 2).eigenspace (χ 2 + 2 * m) := by
        have h1 := hmem (m + 1) le_rfl ⟨Λ', hΛ', hc⟩
        have h2 := LinearMap.congr_fun (hY.psi2_f 0) (x Λ')
        rw [Module.End.mem_eigenspace_iff] at h1 ⊢
        rw [lie_apply_of_eigenvector h1, LinearMap.neg_apply, LinearMap.smul_apply] at h2
        push_cast at h2
        linear_combination (norm := module) h2
      have h2 : Submodule.span K (Set.range fun Λ'' : {Λ : Multiset K // Λ ∈ B.mem ∧ Multiset.card Λ = m} => x Λ'') ≤
          LinearMap.ker (ξ ∘ₗ polyOp E p) := Submodule.span_le.mpr (by
        rintro _ ⟨Λ'', rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply]
        rcases functional_polyOp hY hσ (hx _ Λ''.2.1 (by have := Λ''.2.2; omega))
          (hY2 (hmem m (Nat.le_succ m) Λ'')) hξL with h3 | ⟨κ, h3, h4⟩
        · exact h3 p
        · rw [← boxPsi_cons hσ] at h3
          rw [h4, hp κ ((B.mem_rem _ hΛ' κ).mpr ⟨Λ'', Λ''.2.1, boxPsi_injective hσ χ h3⟩), zero_mul])
      exact h2 (hspan m (Nat.le_succ m) h1)

end W1Infinity.Yangian
