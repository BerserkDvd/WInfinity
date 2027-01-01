module

public import W1Infinity.Spin3Miura
public import W1Infinity.Yangian.Modes.GeneratorModes
public import W1Infinity.Yangian.LowRelations
public import W1Infinity.Yangian.VertexModules.ModuleModes

import W1Infinity.Yangian.VertexModules.ModuleCurrents
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The commutator of `t` with the modes of the Miura fields

Let `M` be a module of `W1Inf R ε₁ ε₂ ψ`, and let `Jₙ`, `Lₙ`, `Vₙ`, `(t_s)ₙ` be the conformal modes of the currents and
of the Miura fields on `M` (`modeJ`, `modeL`, `modeV`, `modeMiura`). Put `a = -ε₃`, `b = ε₁ε₂`, `λ = -ε₁ε₂ψ` and
`[y]ₖ = y(y-1)⋯(y-k+1)`. This file computes the commutator of `(t_s)ₙ` with the operator

`t = (V₀ + σ₃ ∑_{m ≥ 1} m J₋ₘJₘ - σ₃ψ L₀ + (σ₃/6) J₀²)/2`

from the operator products of the field `V` of spin three with the Miura fields:

`[t, (t_s)ₙ] = -n (t_{s+1})ₙ + a n(s+(n-1)/2) (t_s)ₙ
  - b ∑_{m ≥ 1} m (J₋ₘ(t_s)ₙ₊ₘ - ∑_{k ≥ 0} C(-m,k) aᵏ [λ-s+k]ₖ (t_{s-k})ₙ₋ₘ Jₘ)`.

Together with `[J₁, (t_{s+1})ₙ] = -(λ-s) (t_s)ₙ₊₁` these are the relations `Yangian.MiuraModes` (`miuraModes`).

The computation is done for a field `x` of weight `s` whose products with `V` have the form `Spin3Products x y c s`, if
`bε₃[Jₘ, xₙ] = cε₃[Jₘ, (t_s)ₙ]` for all integers `m` (`Spin3Products.lie_yangianT`). The case `x = u_s`, `y = u_{s+1}`,
`c = 1`, `s ≥ 1`, gives the commutators with the modes of the generators (`generatorModes`), which are used for the
affine Yangian. The relations of the Miura fields `t_s = b u_s` follow from them (`Yangian.GeneratorModes.miuraModes`).

For all integers `m` let `Φₘ = 2t_s + ∑_{k ≥ 1} C(m,k) aᵏ [λ-s+k]ₖ t_{s-k}`. The four parts of `t` contribute as
follows.

* `Spin3Products.lie_modeV_zero`:
  `[V₀, xₙ] = -2n yₙ + a n(2s+n-1-λ) xₙ - c ∑_{m ≥ 1} m (J₋ₘ(Φₘ)ₙ₊ₘ - (Φ₋ₘ)ₙ₋ₘ Jₘ)`.
  This is normal ordering of the products `(∂ʳJ)₍₋₁₎t_{s-k}`. The terms with `r = k+1`, `k`, `k-1` combine by an
  identity between falling factorials (`ModuleMiura.descPoch_three`, `ModuleMiura.normal_three`).
* `sigma₃_smul_lie_bilocal_act`:
  `σ₃[∑ m J₋ₘJₘ, xₙ] = c ∑_{m ≥ 1} m (J₋ₘ(Φₘ - 2t_s)ₙ₊ₘ + (Φ₋ₘ - 2t_s)ₙ₋ₘ Jₘ)`, from the commutators `[Jₘ, xₙ]` for all
  integers `m`.
* `lie_modeL_zero_act`, `lie_modeJ_zero_act` (in `W1Infinity.Yangian.VertexModules.ModuleModes`): `[L₀, xₙ] = -n xₙ` and
  `[J₀, xₙ] = 0`.

In the sum the terms `J₋ₘ(t_{s-k})ₙ₊ₘ` with `k ≥ 1` cancel. All sums are finite on a given vector, and they are cut at
a common bound (`ModuleMiura.exists_bound`). The case `x = t₀`, the vacuum, is included.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Inf

open VertexAlgebraTools VertexSuperAlgebra
open Finset (range)

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### The modes of the Miura fields, and their commutators with `Jₘ` -/

section Modes

variable {R : Type*} [CommRing R] [Algebra ℚ R] (ε₁ ε₂ ψ : R) (M : Type*) [AddCommGroup M] [Module R M]
  [VertexModule R (W1Inf R ε₁ ε₂ ψ) M]

/-- `(t₀)ₙ = δ_{n,0}`. -/
theorem modeMiura_zero (n : ℤ) : modeMiura ε₁ ε₂ ψ M 0 n = if n = 0 then 1 else 0 := by
  have h : tgen ε₁ ε₂ ψ 0 = vac (𝕜 := R) := rfl
  rw [modeMiura, h, VertexModule.act_vac]
  by_cases hn : n = 0
  · rw [ite_eq_left hn, ite_eq_left (by omega)]
  · rw [ite_eq_right hn, ite_eq_right (by omega)]

/-- `[Jₘ, (t_s)ₙ] = -∑_{k ≥ 1} C(m,k) aᵏ⁻¹ [λ-s+k]ₖ (t_{s-k})ₘ₊ₙ` for all integers `m`, where `a = -ε₃`. -/
theorem lie_modeJ_modeMiura (s : ℕ) (m n : ℤ) : ⁅modeJ ε₁ ε₂ ψ M m, modeMiura ε₁ ε₂ ψ M s n⁆ =
    -∑ k ∈ range s, (genChoose (m : R) (k + 1) * (-eps₃ ε₁ ε₂) ^ k *
      descPoch (lamOf ε₁ ε₂ ψ - s + (k + 1)) (k + 1)) • modeMiura ε₁ ε₂ ψ M (s - (k + 1)) (n + m) := by
  unfold modeJ modeMiura
  rw [VertexModule.lie_act (N := s + 1) fun j hj => current_tgen_of_lt ε₁ ε₂ ψ (by omega), Finset.sum_range_succ',
    Nat.cast_zero, current_zero, map_zero, smul_zero, add_zero, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk := Finset.mem_range.mp hk
  have e : m + (n + s - 1) - ((k + 1 : ℕ) : ℤ) = n + m + ((s - (k + 1) : ℕ) : ℤ) - 1 := by omega
  rw [e, Nat.cast_add, Nat.cast_one, current_tgen ε₁ ε₂ ψ hk, map_smul]
  module

end Modes

namespace ModuleMiura

/-! ### Falling factorials -/

section Scalars

variable {R : Type*} [CommRing R]

/-- `(i+1)⋯(i+r) = (-1)ʳ [-i-1]ᵣ`. -/
theorem neg_one_pow_mul_descFactorial (i r : ℕ) :
    (-1 : R) ^ r * ((i + r).descFactorial r : R) = descPoch (-(i : R) - 1) r := by
  rw [← descPoch_natCast, descPoch_neg]
  congr 1
  push_cast
  ring

/-- `[x-1]ₖ₊₂ + (2k+3)[x-1]ₖ₊₁ + (k+1)²[x-1]ₖ = x [x]ₖ₊₁`. -/
theorem descPoch_three (x : R) (k : ℕ) :
    descPoch (x - 1) (k + 2) + (2 * ((k : R) + 1) + 1) * descPoch (x - 1) (k + 1) +
      ((k : R) + 1) ^ 2 * descPoch (x - 1) k = x * descPoch x (k + 1) := by
  rw [descPoch_succ_left x k, descPoch_succ (x - 1) (k + 1), descPoch_succ (x - 1) k]
  push_cast
  ring

end Scalars

/-! ### Normal ordering -/

section Normal

variable {R V M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V]
  [AddCommGroup M] [Module R M] [VertexModule R V M]

open VertexModule (act)

/-- Normal ordering with derivatives of the first factor, when `a₍ᵢ₎v = 0` for `i > K` and `b₍ₚ₊ᵢ₎v = 0` for `i ≥ K`:
`((∂ʳa)₍₋₁₎b)₍ₚ₊ᵣ₎v = ∑ᵢ [i]ᵣ a₍₋₁₋ᵢ₎(b₍ₚ₊ᵢ₎v) + ∑ᵢ [-i-1]ᵣ b₍ₚ₋₁₋ᵢ₎(a₍ᵢ₎v)`. -/
theorem normal_cut (r : ℕ) (a b : V) (v : M) {n p : ℤ} (hp : n = p + r) {K : ℕ}
    (ha : ∀ i : ℕ, K ≤ i → act (R := R) ((i : ℤ) + 1) a v = 0) (hb : ∀ i : ℕ, K ≤ i → act (R := R) (p + i) b v = 0) :
    act (R := R) n (prod (𝕜 := R) (-1) (((T (𝕜 := R))^[r]) a) b) v =
      ∑ i ∈ range K, descPoch (i : R) r • act (R := R) (-1 - i) a (act (R := R) (p + i) b v) +
        ∑ i ∈ range (K + 1), descPoch (-(i : R) - 1) r • act (R := R) (p - 1 - i) b (act (R := R) i a v) := by
  subst hp
  have e1 : ∀ i : ℕ, p + (r : ℤ) - r + i = p + i := fun i => by ring
  have e2 : ∀ i : ℕ, p + (r : ℤ) - 1 - r - i = p - 1 - i := fun i => by ring
  rw [VertexModule.normal_iter_T_split]
  simp only [e1, e2]
  rw [finiteSum_eq_sum_range (N := K) fun i hi => by rw [hb i hi, map_zero, smul_zero],
    finiteSum_eq_sum_range (N := K + 1) fun i hi => ?_, Finset.smul_sum]
  · simp only [descPoch_natCast, ← neg_one_pow_mul_descFactorial, mul_smul]
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [Nat.cast_add, Nat.cast_one, ha j (by omega), map_zero, smul_zero]

/-- The combination of three normally ordered products in the operator product of `V` with a Miura field:
`((∂ᵏ⁺²a)b)₍ₚ₊ₖ₊₂₎ + (2k+3)((∂ᵏ⁺¹a)b)₍ₚ₊ₖ₊₁₎ + (k+1)²((∂ᵏa)b)₍ₚ₊ₖ₎` is
`∑_{m ≥ 1} m ([m]ₖ₊₁ a₍₋ₘ₎b₍ₚ₊ₘ₋₁₎ - [-m]ₖ₊₁ b₍ₚ₋₁₋ₘ₎a₍ₘ₎)`. -/
theorem normal_three (k : ℕ) (a b : V) (v : M) (p : ℤ) {K : ℕ}
    (ha : ∀ i : ℕ, K ≤ i → act (R := R) ((i : ℤ) + 1) a v = 0) (hb : ∀ i : ℕ, K ≤ i → act (R := R) (p + i) b v = 0) :
    act (R := R) (p + ((k + 2 : ℕ) : ℤ)) (prod (𝕜 := R) (-1) (((T (𝕜 := R))^[k + 2]) a) b) v +
      (2 * ((k : R) + 1) + 1) •
        act (R := R) (p + ((k + 1 : ℕ) : ℤ)) (prod (𝕜 := R) (-1) (((T (𝕜 := R))^[k + 1]) a) b) v +
      ((k : R) + 1) ^ 2 • act (R := R) (p + (k : ℤ)) (prod (𝕜 := R) (-1) (((T (𝕜 := R))^[k]) a) b) v =
      ∑ m ∈ range K, ((m : R) + 1) •
        (descPoch ((m : R) + 1) (k + 1) • act (R := R) (-((m : ℤ) + 1)) a (act (R := R) (p + m) b v) -
          descPoch (-((m : R) + 1)) (k + 1) • act (R := R) (p - 1 - (m + 1)) b (act (R := R) ((m : ℤ) + 1) a v)) := by
  have h1 : ∀ i : ℕ, descPoch (i : R) (k + 2) + (2 * ((k : R) + 1) + 1) * descPoch (i : R) (k + 1) +
      ((k : R) + 1) ^ 2 * descPoch (i : R) k = ((i : R) + 1) * descPoch ((i : R) + 1) (k + 1) := fun i => by
    have h := descPoch_three ((i : R) + 1) k
    rwa [add_sub_cancel_right] at h
  have h2 : ∀ i : ℕ, descPoch (-(i : R) - 1) (k + 2) + (2 * ((k : R) + 1) + 1) * descPoch (-(i : R) - 1) (k + 1) +
      ((k : R) + 1) ^ 2 * descPoch (-(i : R) - 1) k = -(i : R) * descPoch (-(i : R)) (k + 1) :=
    fun i => descPoch_three _ k
  rw [normal_cut (k + 2) a b v rfl ha hb, normal_cut (k + 1) a b v rfl ha hb, normal_cut k a b v rfl ha hb]
  let A : ℕ → M := fun i => act (R := R) (-1 - i) a (act (R := R) (p + i) b v)
  let B : ℕ → M := fun i => act (R := R) (p - 1 - i) b (act (R := R) i a v)
  calc _ = ∑ i ∈ range K, (descPoch (i : R) (k + 2) + (2 * ((k : R) + 1) + 1) * descPoch (i : R) (k + 1) +
          ((k : R) + 1) ^ 2 * descPoch (i : R) k) • A i +
        ∑ i ∈ range (K + 1), (descPoch (-(i : R) - 1) (k + 2) +
          (2 * ((k : R) + 1) + 1) * descPoch (-(i : R) - 1) (k + 1) +
          ((k : R) + 1) ^ 2 * descPoch (-(i : R) - 1) k) • B i := by
        simp only [add_smul, Finset.sum_add_distrib, smul_add, Finset.smul_sum, mul_smul, A, B]
        abel
    _ = ∑ i ∈ range K, (((i : R) + 1) * descPoch ((i : R) + 1) (k + 1)) • A i +
        ∑ i ∈ range K, (-((i : R) + 1) * descPoch (-((i : R) + 1)) (k + 1)) • B (i + 1) := by
        simp only [h1, h2]
        rw [Finset.sum_range_succ' _ K, Nat.cast_zero, neg_zero, zero_mul, zero_smul, add_zero]
        simp only [Nat.cast_add, Nat.cast_one]
    _ = _ := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have e : (-1 : ℤ) - i = -((i : ℤ) + 1) := by ring
        simp only [A, B, e, Nat.cast_add, Nat.cast_one]
        module

/-- `((∂a)b)₍ₚ₊₁₎ + (ab)₍ₚ₎ = ∑_{m ≥ 1} m (a₍₋ₘ₎b₍ₚ₊ₘ₋₁₎ - b₍ₚ₋₁₋ₘ₎a₍ₘ₎)`. -/
theorem normal_two (a b : V) (v : M) (p : ℤ) {K : ℕ}
    (ha : ∀ i : ℕ, K ≤ i → act (R := R) ((i : ℤ) + 1) a v = 0) (hb : ∀ i : ℕ, K ≤ i → act (R := R) (p + i) b v = 0) :
    act (R := R) (p + 1) (prod (𝕜 := R) (-1) (T (𝕜 := R) a) b) v + act (R := R) p (prod (𝕜 := R) (-1) a b) v =
      ∑ m ∈ range K, ((m : R) + 1) • (act (R := R) (-((m : ℤ) + 1)) a (act (R := R) (p + m) b v) -
        act (R := R) (p - 1 - (m + 1)) b (act (R := R) ((m : ℤ) + 1) a v)) := by
  have h1 := normal_cut 1 a b v (n := p + 1) (p := p) (by push_cast; rfl) ha hb
  have h0 := normal_cut 0 a b v (n := p) (p := p) (by push_cast; ring) ha hb
  rw [Function.iterate_one] at h1
  rw [Function.iterate_zero_apply] at h0
  rw [h1, h0, Finset.sum_range_succ' _ K, Finset.sum_range_succ' _ K]
  simp only [descPoch_one, descPoch_zero, one_smul, Nat.cast_zero, neg_zero, zero_sub, neg_smul]
  have e : ∀ i : ℕ, (-1 : ℤ) - i = -((i : ℤ) + 1) := fun i => by ring
  rw [add_add_add_comm, add_add_add_comm (Finset.sum _ _) _ (Finset.sum _ _) _, neg_add_cancel, add_zero,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [e, Nat.cast_add, Nat.cast_one]
  module

end Normal

/-! ### The commutator with `V₀` -/

section Spin3

variable {R : Type*} [CommRing R] [Algebra ℚ R] (ε₁ ε₂ ψ : R) (M : Type*) [AddCommGroup M] [Module R M]
  [VertexModule R (W1Inf R ε₁ ε₂ ψ) M]

/-- The coefficient `C(x,k) aᵏ [λ-s+k]ₖ` with `a = -ε₃`. -/
def phiCoeff (s : ℕ) (x : R) (k : ℕ) : R :=
  genChoose x k * (-eps₃ ε₁ ε₂) ^ k * descPoch (lamOf ε₁ ε₂ ψ - s + k) k

variable {M} {s : ℕ} {n : ℤ} {v : M} {K : ℕ}

/-- The terms with `∂J` and `J` in `[V₀, (t_s)ₙ]`, when the sum may be cut at `K`. -/
theorem normal_current (hJ : ∀ i : ℕ, K ≤ i → modeJ ε₁ ε₂ ψ M (i + 1) v = 0)
    (hU : ∀ i : ℕ, K ≤ i → modeMiura ε₁ ε₂ ψ M s (n + (i + 1)) v = 0) :
    VertexModule.act (R := R) (n + s - 1 + 2) (prod (𝕜 := R) (-1) (T (𝕜 := R) (J ε₁ ε₂ ψ)) (tgen ε₁ ε₂ ψ s)) v +
      VertexModule.act (R := R) (n + s - 1 + 1) (prod (𝕜 := R) (-1) (J ε₁ ε₂ ψ) (tgen ε₁ ε₂ ψ s)) v =
      ∑ m ∈ range K, ((m : R) + 1) •
        (modeJ ε₁ ε₂ ψ M (-((m : ℤ) + 1)) (modeMiura ε₁ ε₂ ψ M s (n + (m + 1)) v) -
          modeMiura ε₁ ε₂ ψ M s (n - (m + 1)) (modeJ ε₁ ε₂ ψ M (m + 1) v)) := by
  have e1 : ∀ i : ℕ, n + ((i : ℤ) + 1) + s - 1 = n + s - 1 + 1 + i := fun i => by ring
  have e2 : ∀ i : ℕ, n - ((i : ℤ) + 1) + s - 1 = n + s - 1 + 1 - 1 - (i + 1) := fun i => by ring
  have e3 : n + (s : ℤ) - 1 + 2 = n + s - 1 + 1 + 1 := by ring
  unfold modeJ at hJ ⊢
  unfold modeMiura at hU ⊢
  simp only [e1] at hU
  simp only [e1, e2, e3]
  exact normal_two (J ε₁ ε₂ ψ) (tgen ε₁ ε₂ ψ s) v (n + s - 1 + 1) hJ hU

/-- The terms with `∂ᵏ⁺²J`, `∂ᵏ⁺¹J` and `∂ᵏJ` in `[V₀, (t_s)ₙ]`, when the sum may be cut at `K`. -/
theorem normal_derivatives {k : ℕ} (hk : k < s) (hJ : ∀ i : ℕ, K ≤ i → modeJ ε₁ ε₂ ψ M (i + 1) v = 0)
    (hU : ∀ i : ℕ, K ≤ i → modeMiura ε₁ ε₂ ψ M (s - (k + 1)) (n + (i + 1)) v = 0) {c : R}
    (hc : c = invFact R (k + 1) * (-eps₃ ε₁ ε₂) ^ (k + 1) * descPoch (lamOf ε₁ ε₂ ψ - s + (k + 1)) (k + 1)) :
    c • VertexModule.act (R := R) (n + s - 1 + 2)
        (prod (𝕜 := R) (-1) ((T (𝕜 := R))^[k + 2] (J ε₁ ε₂ ψ)) (tgen ε₁ ε₂ ψ (s - (k + 1)))) v +
      ((2 * ((k : R) + 1) + 1) * c) • VertexModule.act (R := R) (n + s - 1 + 1)
        (prod (𝕜 := R) (-1) ((T (𝕜 := R))^[k + 1] (J ε₁ ε₂ ψ)) (tgen ε₁ ε₂ ψ (s - (k + 1)))) v +
      (((k : R) + 1) ^ 2 * c) • VertexModule.act (R := R) (n + s - 1)
        (prod (𝕜 := R) (-1) ((T (𝕜 := R))^[k] (J ε₁ ε₂ ψ)) (tgen ε₁ ε₂ ψ (s - (k + 1)))) v =
      ∑ m ∈ range K, ((m : R) + 1) • (phiCoeff ε₁ ε₂ ψ s ((m : R) + 1) (k + 1) •
          modeJ ε₁ ε₂ ψ M (-((m : ℤ) + 1)) (modeMiura ε₁ ε₂ ψ M (s - (k + 1)) (n + (m + 1)) v) -
        phiCoeff ε₁ ε₂ ψ s (-((m : R) + 1)) (k + 1) •
          modeMiura ε₁ ε₂ ψ M (s - (k + 1)) (n - (m + 1)) (modeJ ε₁ ε₂ ψ M (m + 1) v)) := by
  have hs : ((s - (k + 1) : ℕ) : ℤ) = s - (k + 1) := by omega
  have e1 : ∀ i : ℕ, n + ((i : ℤ) + 1) + ((s - (k + 1) : ℕ) : ℤ) - 1 = n + s - 1 - k + i := fun i => by rw [hs]; ring
  have e2 : ∀ i : ℕ, n - ((i : ℤ) + 1) + ((s - (k + 1) : ℕ) : ℤ) - 1 = n + s - 1 - k - 1 - (i + 1) := fun i => by
    rw [hs]; ring
  have e3 : n + (s : ℤ) - 1 + 2 = n + s - 1 - k + ((k + 2 : ℕ) : ℤ) := by push_cast; ring
  have e4 : n + (s : ℤ) - 1 + 1 = n + s - 1 - k + ((k + 1 : ℕ) : ℤ) := by push_cast; ring
  have e5 : n + (s : ℤ) - 1 = n + s - 1 - k + (k : ℤ) := by ring
  unfold modeJ at hJ ⊢
  unfold modeMiura at hU ⊢
  simp only [e1] at hU
  have h := normal_three k (J ε₁ ε₂ ψ) (tgen ε₁ ε₂ ψ (s - (k + 1))) v (n + s - 1 - k) hJ hU
  rw [← e3, ← e4, ← e5] at h
  rw [mul_comm _ c, mul_comm _ c, mul_smul, mul_smul, ← smul_add, ← smul_add, h, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have c1 : ∀ x : R, phiCoeff ε₁ ε₂ ψ s x (k + 1) = c * descPoch x (k + 1) := fun x => by
    rw [hc]
    unfold phiCoeff
    rw [← invFact_mul_descPoch]
    push_cast
    ring
  rw [e1, e2, c1, c1]
  module

end Spin3

/-! ### Auxiliary commutators -/

section Bilocal

variable {R : Type*} [CommRing R] [Algebra ℚ R] (ε₁ ε₂ ψ : R) (M : Type*) [AddCommGroup M] [Module R M]
  [VertexModule R (W1Inf R ε₁ ε₂ ψ) M]

/-- `ε₃[Jₘ, (t_s)ₙ] = ∑_{k ≥ 1} C(m,k) aᵏ [λ-s+k]ₖ (t_{s-k})ₘ₊ₙ`, where `a = -ε₃`. -/
theorem eps₃_smul_lie_modeJ_modeMiura (s : ℕ) (m n : ℤ) : eps₃ ε₁ ε₂ • ⁅modeJ ε₁ ε₂ ψ M m, modeMiura ε₁ ε₂ ψ M s n⁆ =
    ∑ k ∈ range s, phiCoeff ε₁ ε₂ ψ s (m : R) (k + 1) • modeMiura ε₁ ε₂ ψ M (s - (k + 1)) (n + m) := by
  rw [lie_modeJ_modeMiura, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_smul, ← neg_smul]
  unfold phiCoeff
  congr 1
  push_cast
  ring

end Bilocal

/-- The modes of `J` and of `t₀, …, t_s` that do not annihilate a given vector have a common bound. -/
theorem exists_bound {R : Type*} [CommRing R] [Algebra ℚ R] (ε₁ ε₂ ψ : R) {M : Type*} [AddCommGroup M] [Module R M]
    [VertexModule R (W1Inf R ε₁ ε₂ ψ) M] (s : ℕ) (n : ℤ) (v : M) :
    ∃ K : ℕ, (∀ i : ℕ, K ≤ i → modeJ ε₁ ε₂ ψ M (i + 1) v = 0) ∧
      ∀ r ≤ s, ∀ i : ℕ, K ≤ i → modeMiura ε₁ ε₂ ψ M r (n + (i + 1)) v = 0 := by
  obtain ⟨N₀, h₀⟩ := smooth_modeJ ε₁ ε₂ ψ M v
  obtain ⟨N, hN⟩ := Smooth.exists_bound (smooth_modeMiura ε₁ ε₂ ψ M) (s + 1) v
  exact ⟨N₀ + n.natAbs + N, fun i hi => h₀ _ (by omega), fun r hr i hi => hN r (by omega) _ (by omega)⟩

end ModuleMiura

open ModuleMiura

/-! ### The commutator of `t` with the modes of a field -/

section General

variable {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₂ ψ : R} {M : Type*} [AddCommGroup M] [Module R M]
  [VertexModule R (W1Inf R ε₁ ε₂ ψ) M] {x y : W1Inf R ε₁ ε₂ ψ} {c : R} {s : ℕ} {n : ℤ} {v : M} {K : ℕ}

/-- The commutator formula: `[V₀, xₙ] = (V₍₀₎x)ₙ + 2(V₍₁₎x)ₙ + (V₍₂₎x)ₙ`. -/
theorem lie_modeV_zero_act : ⁅modeV ε₁ ε₂ ψ M 0, VertexModule.act (R := R) (M := M) (n + s - 1) x⁆ v =
    VertexModule.act (R := R) (n + s - 1 + 2) (prod (𝕜 := R) 0 (spin3 ε₁ ε₂ ψ) x) v +
      VertexModule.act (R := R) (n + s - 1 + 1) ((2 : R) • prod (𝕜 := R) 1 (spin3 ε₁ ε₂ ψ) x) v +
      VertexModule.act (R := R) (n + s - 1) (prod (𝕜 := R) 2 (spin3 ε₁ ε₂ ψ) x) v := by
  have h := VertexModule.lie_act_nat (R := R) (M := M) (spin3 ε₁ ε₂ ψ) x 2 (n + s - 1)
  have hc : Nat.choose 2 1 = 2 := rfl
  have e0 : (2 : ℤ) + (n + s - 1) - 0 = n + s - 1 + 2 := by ring
  have e1 : (2 : ℤ) + (n + s - 1) - 1 = n + s - 1 + 1 := by ring
  have e2 : (2 : ℤ) + (n + s - 1) - 2 = n + s - 1 := by ring
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right, Nat.choose_self, hc,
    Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, one_smul, e0, e1, e2] at h
  unfold modeV
  rw [zero_add, h, map_smul]
  rfl

/-- **The commutator `[V₀, xₙ]`** from the operator products of `V` with `x`, when the sum may be cut at `K`: it is
`-2n yₙ + a n(2s+n-1-λ) xₙ - c ∑_{m ≥ 1} m (J₋ₘ(Φₘ)ₙ₊ₘ - (Φ₋ₘ)ₙ₋ₘ Jₘ)` with `a = -ε₃` and
`Φₘ = 2t_s + ∑_{k ≥ 1} C(m,k) aᵏ [λ-s+k]ₖ t_{s-k}`. -/
theorem Spin3Products.lie_modeV_zero (h : Spin3Products x y c s)
    (hJ : ∀ i : ℕ, K ≤ i → modeJ ε₁ ε₂ ψ M (i + 1) v = 0)
    (hU : ∀ r ≤ s, ∀ i : ℕ, K ≤ i → modeMiura ε₁ ε₂ ψ M r (n + (i + 1)) v = 0) :
    ⁅modeV ε₁ ε₂ ψ M 0, VertexModule.act (R := R) (M := M) (n + s - 1) x⁆ v =
      (-(2 * (n : R))) • VertexModule.act (R := R) (n + s) y v +
      (-eps₃ ε₁ ε₂ * (n * (2 * s + n - 1 - lamOf ε₁ ε₂ ψ))) • VertexModule.act (R := R) (n + s - 1) x v -
      c • ∑ m ∈ range K, ((m : R) + 1) •
        ((2 : R) • (modeJ ε₁ ε₂ ψ M (-((m : ℤ) + 1)) (modeMiura ε₁ ε₂ ψ M s (n + (m + 1)) v) -
            modeMiura ε₁ ε₂ ψ M s (n - (m + 1)) (modeJ ε₁ ε₂ ψ M (m + 1) v)) +
          ∑ k ∈ range s, (phiCoeff ε₁ ε₂ ψ s ((m : R) + 1) (k + 1) •
              modeJ ε₁ ε₂ ψ M (-((m : ℤ) + 1)) (modeMiura ε₁ ε₂ ψ M (s - (k + 1)) (n + (m + 1)) v) -
            phiCoeff ε₁ ε₂ ψ s (-((m : R) + 1)) (k + 1) •
              modeMiura ε₁ ε₂ ψ M (s - (k + 1)) (n - (m + 1)) (modeJ ε₁ ε₂ ψ M (m + 1) v))) := by
  -- the terms with `∂J`, `J`, and those with higher derivatives of `J`
  have P1 := normal_current ε₁ ε₂ ψ hJ (hU s le_rfl)
  have P2 := Finset.sum_congr rfl fun k hk => normal_derivatives ε₁ ε₂ ψ (s := s) (n := n) (Finset.mem_range.mp hk) hJ
    (hU (s - (k + 1)) (Nat.sub_le _ _)) rfl
  rw [Finset.sum_comm, Finset.sum_add_distrib, Finset.sum_add_distrib] at P2
  simp only [← Finset.smul_sum] at P2
  -- the terms without `J`
  have e1 : n + (s : ℤ) - 1 + 2 - 1 = n + s := by ring
  have e2 : n + (s : ℤ) - 1 + 2 - 1 - 1 = n + s - 1 := by ring
  have e3 : n + (s : ℤ) - 1 + 1 = n + s := by ring
  have e4 : n + (s : ℤ) - 1 + 1 - 1 = n + s - 1 := by ring
  have Q1 : VertexModule.act (R := R) (n + s - 1 + 2) (T (𝕜 := R) y) v =
      (-((n : R) + s + 1)) • VertexModule.act (R := R) (n + s) y v := by
    rw [VertexModule.act_T, e1]; congr 1; push_cast; ring
  have Q2 : VertexModule.act (R := R) (n + s - 1 + 2) (T (𝕜 := R) (T (𝕜 := R) x)) v =
      (((n : R) + s + 1) * (n + s)) • VertexModule.act (R := R) (n + s - 1) x v := by
    rw [VertexModule.act_T, VertexModule.act_T, e2, smul_smul]; congr 1; push_cast; ring
  have Q4 : VertexModule.act (R := R) (n + s - 1 + 1) (T (𝕜 := R) x) v =
      (-((n : R) + s)) • VertexModule.act (R := R) (n + s - 1) x v := by
    rw [VertexModule.act_T, e4]; congr 1; push_cast; ring
  have Q3 : VertexModule.act (R := R) (n + s - 1 + 1) y v = VertexModule.act (R := R) (n + s) y v := by rw [e3]
  rw [lie_modeV_zero_act, h.zero, h.one, h.two]
  simp only [map_add, map_sub, map_smul, map_sum, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, Q1, Q2, Q3, Q4]
  have S : ∀ D E : ℕ → M, ∑ m ∈ range K, ((m : R) + 1) • ((2 : R) • D m + E m) =
      (2 : R) • ∑ m ∈ range K, ((m : R) + 1) • D m + ∑ m ∈ range K, ((m : R) + 1) • E m := fun D E => by
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => by rw [smul_add, smul_comm]
  rw [S, ← P1, ← P2]
  module

/-- **The commutator `σ₃[∑ m J₋ₘJₘ, xₙ]`**, when the sum may be cut at `K`. If `ε₁ε₂ε₃[Jₘ, xₙ]` is `c` times the
expression for the Miura field `t_s`, it is
`c ∑_{m ≥ 1} m ∑_{k ≥ 1} (C(m,k) aᵏ [λ-s+k]ₖ J₋ₘ(t_{s-k})ₙ₊ₘ + C(-m,k) aᵏ [λ-s+k]ₖ (t_{s-k})ₙ₋ₘ Jₘ)`. -/
theorem sigma₃_smul_lie_bilocal_act (hx : ∀ m : ℤ, (ε₁ * ε₂) • eps₃ ε₁ ε₂ •
      ⁅modeJ ε₁ ε₂ ψ M m, VertexModule.act (R := R) (M := M) (n + s - 1) x⁆ =
        c • ∑ k ∈ range s, phiCoeff ε₁ ε₂ ψ s (m : R) (k + 1) • modeMiura ε₁ ε₂ ψ M (s - (k + 1)) (n + m))
    (hJ : ∀ i : ℕ, K ≤ i → modeJ ε₁ ε₂ ψ M (i + 1) v = 0)
    (hJ' : ∀ i : ℕ, K ≤ i → modeJ ε₁ ε₂ ψ M (i + 1) (VertexModule.act (R := R) (n + s - 1) x v) = 0) :
    sigma₃ ε₁ ε₂ • ⁅Yangian.bilocal (modeJ ε₁ ε₂ ψ M) (smooth_modeJ ε₁ ε₂ ψ M),
        VertexModule.act (R := R) (M := M) (n + s - 1) x⁆ v =
      c • ∑ m ∈ range K, ((m : R) + 1) • ∑ k ∈ range s,
        (phiCoeff ε₁ ε₂ ψ s ((m : R) + 1) (k + 1) •
            modeJ ε₁ ε₂ ψ M (-((m : ℤ) + 1)) (modeMiura ε₁ ε₂ ψ M (s - (k + 1)) (n + (m + 1)) v) +
          phiCoeff ε₁ ε₂ ψ s (-((m : R) + 1)) (k + 1) •
            modeMiura ε₁ ε₂ ψ M (s - (k + 1)) (n - (m + 1)) (modeJ ε₁ ε₂ ψ M (m + 1) v)) := by
  obtain ⟨X, hX⟩ : ∃ X, X = VertexModule.act (R := R) (M := M) (n + s - 1) x := ⟨_, rfl⟩
  rw [← hX] at hJ' ⊢
  simp only [← hX] at hx
  -- one term of the sum
  have ht : ∀ m : ℕ, ⁅((m : R) + 1) • (modeJ ε₁ ε₂ ψ M (-((m : ℤ) + 1)) * modeJ ε₁ ε₂ ψ M (m + 1)), X⁆ v =
      ((m : R) + 1) • (modeJ ε₁ ε₂ ψ M (-((m : ℤ) + 1)) (⁅modeJ ε₁ ε₂ ψ M (m + 1), X⁆ v) +
          ⁅modeJ ε₁ ε₂ ψ M (-((m : ℤ) + 1)), X⁆ (modeJ ε₁ ε₂ ψ M (m + 1) v)) := fun m => by
    rw [smul_lie, VertexAlgebraTools.mul_lie_eq]
    rfl
  have h0 : ∀ m : ℕ, K ≤ m → ⁅modeJ ε₁ ε₂ ψ M (m + 1), X⁆ v = 0 := fun m hm => by
    rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, hJ' m hm, hJ m hm, map_zero, sub_zero]
  unfold Yangian.bilocal
  rw [VertexAlgebraTools.locSum_lie, VertexAlgebraTools.locSum_eq_sum _ _ (N := K) fun m hm => by
    rw [ht, h0 m hm, hJ m hm, map_zero, map_zero, add_zero, smul_zero], Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h1 := congrArg (fun f : Module.End R M => modeJ ε₁ ε₂ ψ M (-((m : ℤ) + 1)) (f v)) (hx (m + 1))
  have h2 := congrArg (fun f : Module.End R M => f (modeJ ε₁ ε₂ ψ M (m + 1) v)) (hx (-((m : ℤ) + 1)))
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum] at h1 h2
  push_cast at h1 h2
  simp only [← sub_eq_add_neg] at h2
  rw [ht, Finset.sum_add_distrib]
  unfold sigma₃
  linear_combination (norm := module) ((m : R) + 1) • h1 + ((m : R) + 1) • h2

/-- **The commutator `[t, xₙ]`** for `x` of weight `s` with `Spin3Products x y c s` and `bε₃[Jₘ, xₙ] = cε₃[Jₘ, (t_s)ₙ]`:
`[t, xₙ] = -n yₙ + a n(s+(n-1)/2) xₙ - c ∑_{m ≥ 1} m (J₋ₘ(t_s)ₙ₊ₘ - ∑_{k ≥ 0} C(-m,k) aᵏ [λ-s+k]ₖ (t_{s-k})ₙ₋ₘ Jₘ)`. -/
theorem Spin3Products.lie_yangianT (h : Spin3Products x y c s) (hw : x ∈ wt R ε₁ ε₂ ψ s)
    (hx : ∀ m : ℤ, (ε₁ * ε₂) • eps₃ ε₁ ε₂ •
      ⁅modeJ ε₁ ε₂ ψ M m, VertexModule.act (R := R) (M := M) (n + s - 1) x⁆ =
        c • ∑ k ∈ range s, phiCoeff ε₁ ε₂ ψ s (m : R) (k + 1) • modeMiura ε₁ ε₂ ψ M (s - (k + 1)) (n + m)) (v : M) :
    ⁅yangianT ε₁ ε₂ ψ M, VertexModule.act (R := R) (M := M) (n + s - 1) x⁆ v =
      (-(n : R)) • VertexModule.act (R := R) (n + s) y v +
      (-eps₃ ε₁ ε₂ * (n * (s + ratHalf R * (n - 1)))) • VertexModule.act (R := R) (n + s - 1) x v -
      c • finiteSum fun m : ℕ => ((m : R) + 1) •
        (modeJ ε₁ ε₂ ψ M (-((m : ℤ) + 1)) (modeMiura ε₁ ε₂ ψ M s (n + (m + 1)) v) -
          ∑ k ∈ Finset.range (s + 1),
            (genChoose (-((m : R) + 1)) k * (-eps₃ ε₁ ε₂) ^ k * descPoch (lamOf ε₁ ε₂ ψ - s + k) k) •
              modeMiura ε₁ ε₂ ψ M (s - k) (n - (m + 1)) (modeJ ε₁ ε₂ ψ M (m + 1) v)) := by
  obtain ⟨K₁, hJ₁, hU₁⟩ := exists_bound ε₁ ε₂ ψ s n v
  obtain ⟨K₂, hJ₂, -⟩ := exists_bound ε₁ ε₂ ψ s n (VertexModule.act (R := R) (n + s - 1) x v)
  obtain ⟨K, hK₁, hK₂⟩ : ∃ K, K₁ ≤ K ∧ K₂ ≤ K := ⟨max K₁ K₂, le_max_left _ _, le_max_right _ _⟩
  have hJ : ∀ i : ℕ, K ≤ i → modeJ ε₁ ε₂ ψ M (i + 1) v = 0 := fun i hi => hJ₁ i (hK₁.trans hi)
  have hU : ∀ r ≤ s, ∀ i : ℕ, K ≤ i → modeMiura ε₁ ε₂ ψ M r (n + (i + 1)) v = 0 :=
    fun r hr i hi => hU₁ r hr i (hK₁.trans hi)
  have hL : ⁅modeL ε₁ ε₂ ψ M 0, VertexModule.act (R := R) (M := M) (n + s - 1) x⁆ =
      (-(n : R)) • VertexModule.act (R := R) (n + s - 1) x := by
    rw [lie_modeL_zero_act M hw]
    congr 1
    push_cast
    ring
  unfold yangianT
  rw [Yangian.hamiltonian_lie _ (lie_modeJ_zero_act M _ x), hL, finiteSum_eq_sum_range (N := K)]
  · simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply]
    rw [h.lie_modeV_zero hJ hU, sigma₃_smul_lie_bilocal_act hx hJ fun i hi => hJ₂ i (hK₂.trans hi)]
    -- the terms with two operators, for one mode number `m + 1`
    let A : ℕ → M := fun m => modeJ ε₁ ε₂ ψ M (-((m : ℤ) + 1)) (modeMiura ε₁ ε₂ ψ M s (n + (m + 1)) v)
    let B : ℕ → M := fun m => modeMiura ε₁ ε₂ ψ M s (n - (m + 1)) (modeJ ε₁ ε₂ ψ M (m + 1) v)
    let P : ℕ → M := fun m => ∑ k ∈ range s, phiCoeff ε₁ ε₂ ψ s ((m : R) + 1) (k + 1) •
      modeJ ε₁ ε₂ ψ M (-((m : ℤ) + 1)) (modeMiura ε₁ ε₂ ψ M (s - (k + 1)) (n + (m + 1)) v)
    let Q : ℕ → M := fun m => ∑ k ∈ range s, phiCoeff ε₁ ε₂ ψ s (-((m : R) + 1)) (k + 1) •
      modeMiura ε₁ ε₂ ψ M (s - (k + 1)) (n - (m + 1)) (modeJ ε₁ ε₂ ψ M (m + 1) v)
    have hS : ∑ m ∈ range K, ((m : R) + 1) • ((2 : R) • (A m - B m) + (P m - Q m)) =
        ∑ m ∈ range K, ((m : R) + 1) • (P m + Q m) +
          (2 : R) • ∑ m ∈ range K, ((m : R) + 1) • (A m - (Q m + B m)) := by
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ => by module
    have hQ : ∀ m : ℕ, ∑ k ∈ range (s + 1),
        (genChoose (-((m : R) + 1)) k * (-eps₃ ε₁ ε₂) ^ k * descPoch (lamOf ε₁ ε₂ ψ - s + k) k) •
          modeMiura ε₁ ε₂ ψ M (s - k) (n - (m + 1)) (modeJ ε₁ ε₂ ψ M (m + 1) v) = Q m + B m := fun m => by
      rw [Finset.sum_range_succ', genChoose_zero_right, pow_zero, descPoch_zero, one_mul, one_mul, one_smul]
      rfl
    have h2' := two_mul_ratHalf (R := R)
    have hσ : sigma₃ ε₁ ε₂ * ψ = -eps₃ ε₁ ε₂ * lamOf ε₁ ε₂ ψ := by
      unfold sigma₃ lamOf
      ring
    simp only [hQ, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    change ratHalf R • (_ - c • ∑ m ∈ range K, ((m : R) + 1) • ((2 : R) • (A m - B m) + (P m - Q m)) +
      c • ∑ m ∈ range K, ((m : R) + 1) • (P m + Q m) - _) =
        _ - c • ∑ m ∈ range K, ((m : R) + 1) • (A m - (Q m + B m))
    rw [hS, hσ]
    linear_combination (norm := module) (-(n : R) * h2') • VertexModule.act (R := R) (n + s) y v +
      (-eps₃ ε₁ ε₂ * n * s * h2') • VertexModule.act (R := R) (n + s - 1) x v -
      (c * h2') • ∑ m ∈ range K, ((m : R) + 1) • (A m - (Q m + B m))
  · intro m hm
    rw [hU s le_rfl m hm, hJ m hm, map_zero, zero_sub, Finset.sum_eq_zero, neg_zero, smul_zero]
    intro k _
    rw [map_zero, smul_zero]

end General

/-! ### The Miura fields and the generators -/

variable {R : Type*} [CommRing R] [Algebra ℚ R] (ε₁ ε₂ ψ : R) (M : Type*) [AddCommGroup M] [Module R M]
  [VertexModule R (W1Inf R ε₁ ε₂ ψ) M]

/-- The modes of the Miura fields in terms of the modes of the generators. -/
theorem miuraOf_modeGen (s : ℕ) (n : ℤ) :
    Yangian.miuraOf (ε₁ * ε₂) (modeGen ε₁ ε₂ ψ M) s n = modeMiura ε₁ ε₂ ψ M s n := by
  cases s with
  | zero => rw [Yangian.miuraOf, modeMiura_zero]
  | succ s => rw [Yangian.miuraOf, modeMiura_succ]

/-- **The commutators of `t` and `J₁` with the modes of the generators.** On every module of `W_{1+∞}` they are the ones
of `Yangian.GeneratorModes`. -/
theorem generatorModes : Yangian.GeneratorModes (-eps₃ ε₁ ε₂) (ε₁ * ε₂) ψ (modeJ ε₁ ε₂ ψ M) (yangianT ε₁ ε₂ ψ M)
    (modeGen ε₁ ε₂ ψ M) where
  smooth := smooth_modeJ ε₁ ε₂ ψ M
  smooth_W s := VertexModule.smooth (gen ε₁ ε₂ ψ s) s
  zero := modeGen_zero ε₁ ε₂ ψ M
  lie_J_zero n := by rw [modeGen_zero, lie_modeJ_modeJ, Int.cast_one, one_mul, add_comm]
  lie_J_succ s n := by
    have h1 := current_gen ε₁ ε₂ ψ (s := s + 1) (j := 0) (Nat.succ_pos s)
    rw [currCoeff_zero, Nat.cast_zero, zero_add, Nat.add_sub_cancel] at h1
    have h := VertexModule.lie_act_nat (R := R) (M := M) (J ε₁ ε₂ ψ) (gen ε₁ ε₂ ψ (s + 1)) 1 (n + (s + 1 : ℕ))
    rw [Finset.sum_range_succ, Finset.sum_range_one, Nat.cast_zero, Nat.cast_one, current_zero, map_zero, smul_zero,
      zero_add, h1, map_smul, Nat.choose_self, Nat.cast_one, one_smul] at h
    refine h.trans ?_
    have e : (1 : ℤ) + (n + (s + 1 : ℕ)) - 1 = n + 1 + s := by push_cast; ring
    rw [e, modeGen]
    congr 1
    unfold lamOf; push_cast; ring
  lie_t s n v := by
    have e1 : n + ((s + 1 : ℕ) : ℤ) - 1 = n + s := by push_cast; ring
    have hx : ∀ m : ℤ, (ε₁ * ε₂) • eps₃ ε₁ ε₂ •
        ⁅modeJ ε₁ ε₂ ψ M m, VertexModule.act (R := R) (M := M) (n + ((s + 1 : ℕ) : ℤ) - 1) (gen ε₁ ε₂ ψ s)⁆ =
          (1 : R) • ∑ k ∈ range (s + 1), phiCoeff ε₁ ε₂ ψ (s + 1) (m : R) (k + 1) •
            modeMiura ε₁ ε₂ ψ M (s + 1 - (k + 1)) (n + m) := fun m => by
      rw [← eps₃_smul_lie_modeJ_modeMiura, modeMiura_succ, lie_smul, one_smul, smul_comm, e1]
      rfl
    have h := (spin3Products_gen ε₁ ε₂ ψ s).lie_yangianT (gen_mem_wt s) hx v
    rw [one_smul, e1] at h
    refine h.trans ?_
    have hl : ∀ k : ℕ, lamOf ε₁ ε₂ ψ - ((s + 1 : ℕ) : R) + k = -(ε₁ * ε₂ * ψ) - (s + 1) + k := fun k => by
      unfold lamOf; push_cast; ring
    simp only [miuraOf_modeGen, hl]
    push_cast
    rfl

/-- **The commutators of `t` and `J₁` with the modes of the Miura fields** `t₀ = 1`, `t_{s+1} = ε₁ε₂ u_{s+1}`: on every
module of `W_{1+∞}` they are the ones of `Yangian.MiuraModes`. -/
theorem miuraModes : Yangian.MiuraModes (-eps₃ ε₁ ε₂) (ε₁ * ε₂) (lamOf ε₁ ε₂ ψ) (modeJ ε₁ ε₂ ψ M) (yangianT ε₁ ε₂ ψ M)
    (modeMiura ε₁ ε₂ ψ M) := by
  have h := (generatorModes ε₁ ε₂ ψ M).miuraModes (β := ε₁ * ε₂) rfl
  rwa [show Yangian.miuraOf (ε₁ * ε₂) (modeGen ε₁ ε₂ ψ M) = modeMiura ε₁ ε₂ ψ M from
    funext₂ (miuraOf_modeGen ε₁ ε₂ ψ M)] at h

end W1Infinity.W1Inf
