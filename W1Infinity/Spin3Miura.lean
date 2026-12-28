module

public import W1Infinity.BosonSpin3
public import W1Infinity.Spin3

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Operator products of the field of spin three with the Miura fields

Let `a = -ε₃`, `b = ε₁ε₂`, `λ = -ε₁ε₂ψ`, let `t_s = tgen s` be the coefficients of the Miura operator and `[y]_k` the
falling factorial. For all parameters and over every base ring (`spin3Products_tgen`):

* `V₍₀₎t_s = 2∂t_{s+1} + a∂²t_s - 2b :(∂J)t_s: - b ∑_{k=1}^{s} (aᵏ/k!)[λ-s+k]_k :(∂^{k+1}J) t_{s-k}:`;
* `2V₍₁₎t_s = 2(s+1)t_{s+1} + a(λ+2)∂t_s - 2b :J t_s: - b ∑_{k=1}^{s} (2k+1)(aᵏ/k!)[λ-s+k]_k :(∂ᵏJ) t_{s-k}:`;
* `V₍₂₎t_s = a s(λ+1-s)t_s - b ∑_{k=1}^{s} k²(aᵏ/k!)[λ-s+k]_k :(∂^{k-1}J) t_{s-k}:`.

The formulas hold in `N` free bosons for all `N` (`MiuraOPE.miuraProducts_boson`), and both sides are polynomials in the
parameters.

`Spin3Products x y c s` states these formulas for a field `x` in place of `t_s`, a field `y` in place of `t_{s+1}`, and
a scalar `c` in place of the factor `b`. Since `t_s = b u_s` for `s ≥ 1`, they can be divided by `b`: they hold for
`x = u_s`, `y = u_{s+1}`, `c = 1` (`spin3Products_gen`), also if `b` is zero.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Inf

open W1Infinity.VOA W1Infinity.Fock VertexSuperAlgebra MiuraOPE
open W1Infinity.Algebra hiding invFact

/-! ### The field of spin three and the Miura fields -/

/-- The field of spin three in terms of the Miura fields. -/
theorem spin3_eq_spin3Of {R : Type*} [CommRing R] [Algebra ℚ R] (ε₁ ε₂ ψ : R) :
    spin3 ε₁ ε₂ ψ = spin3Of (-eps₃ ε₁ ε₂) (ε₁ * ε₂) (lamOf ε₁ ε₂ ψ) (J ε₁ ε₂ ψ) (gen ε₁ ε₂ ψ 1)
      (gen ε₁ ε₂ ψ 2) := by
  have hS : stress ε₁ ε₂ ψ = stressOf (-eps₃ ε₁ ε₂) (ε₁ * ε₂) (lamOf ε₁ ε₂ ψ) (J ε₁ ε₂ ψ)
      (gen ε₁ ε₂ ψ 1) := by
    unfold stress stressOf sigma₃ lamOf
    module
  unfold spin3 spin3Of
  rw [← hS]
  unfold sigma₃ lamOf
  module

/-- The image of the field of spin three in free bosons. -/
theorem toFock_spin3 {R : Type*} [CommRing R] [Algebra ℚ R] (ε₁ ε₂ : Rˣ) (N : ℕ) :
    toFock ε₁ ε₂ N (spin3 (ε₁ : R) ε₂ (N * level₃ ε₁ ε₂)) =
      bosonSpin3 (ε₁ * ε₂ : R) (eps₃ ε₁ ε₂) (level₃ ε₁ ε₂) N := by
  rw [spin3_eq_spin3Of]
  have h := map_spin3Of (isVertexHom_of_hom (toFock ε₁ ε₂ N)) (-eps₃ (ε₁ : R) ε₂) (ε₁ * ε₂ : R)
    (lamOf (ε₁ : R) ε₂ (N * level₃ ε₁ ε₂)) (J (ε₁ : R) ε₂ _) (gen (ε₁ : R) ε₂ _ 1) (gen (ε₁ : R) ε₂ _ 2)
  refine h.trans ?_
  change spin3Of (-eps₃ (ε₁ : R) ε₂) (ε₁ * ε₂ : R) (lamOf (ε₁ : R) ε₂ (N * level₃ ε₁ ε₂))
    (toFock ε₁ ε₂ N (J (ε₁ : R) ε₂ _)) (toFock ε₁ ε₂ N (gen (ε₁ : R) ε₂ _ 1))
    (toFock ε₁ ε₂ N (gen (ε₁ : R) ε₂ _ 2)) = _
  rw [toFock_J, toFock_gen, toFock_gen, lamOf_level₃]
  rfl

/-- The closed formulas over the universal parameters. -/
theorem miuraProducts_univ : MiuraProducts (-eps₃ Par.e₁ Par.e₂) (Par.e₁ * Par.e₂)
    (lamOf Par.e₁ Par.e₂ Par.ψ) (J Par.e₁ Par.e₂ Par.ψ) (spin3 Par.e₁ Par.e₂ Par.ψ)
    (tgen Par.e₁ Par.e₂ Par.ψ) := by
  have key : ∀ (a b : ℚˣ) (N s : ℕ), _ := fun a b N s => by
    let Φ : Univ →ₛₗ[paramHom (a : ℚ) b (N * level₃ a b)] MultiHeisenbergVOA ℚ N (level₃ a b) :=
      (toFock a b N).toLinearMap ∘ₛₗ ofUniv _ _ _
    have hΦ : IsVertexHom Φ := (isVertexHom_of_hom _).comp (ofUniv_isVertexHom _ _ _)
    have h1 : Φ (J Par.e₁ Par.e₂ Par.ψ) = miura (a * b : ℚ) (eps₃ (a : ℚ) b) (level₃ a b) N 1 := by
      change toFock a b N (ofUniv _ _ _ (J Par.e₁ Par.e₂ Par.ψ)) = _
      rw [map_gen, toFock_J]
    have h2 : Φ (spin3 Par.e₁ Par.e₂ Par.ψ) = bosonSpin3 (a * b : ℚ) (eps₃ (a : ℚ) b) (level₃ a b) N := by
      change toFock a b N (ofUniv _ _ _ (spin3 Par.e₁ Par.e₂ Par.ψ)) = _
      rw [map_spin3, toFock_spin3]
    have h3 : (fun s => Φ (tgen Par.e₁ Par.e₂ Par.ψ s)) =
        fockU (a * b : ℚ) (eps₃ (a : ℚ) b) (level₃ a b) N := by
      funext s
      change toFock a b N (ofUniv _ _ _ (tgen Par.e₁ Par.e₂ Par.ψ s)) = _
      rw [map_tgen, toFock_tgen]
    refine MiuraProducts.reflect hΦ (a := -eps₃ Par.e₁ Par.e₂) (b := Par.e₁ * Par.e₂)
      (lam := lamOf Par.e₁ Par.e₂ Par.ψ) (J := J Par.e₁ Par.e₂ Par.ψ) (X := spin3 Par.e₁ Par.e₂ Par.ψ)
      (t := tgen Par.e₁ Par.e₂ Par.ψ) ?_ s
    rw [h1, h2, h3, map_neg, map_eps₃, map_mul, map_lamOf, paramHom_e₁, paramHom_e₂, paramHom_ψ,
      lamOf_level₃]
    exact miuraProducts_boson (mul_level₃ a b) N
  exact ⟨fun s => eq_of_fock fun a b N => (key a b N s).1,
    fun s => eq_of_fock fun a b N => (key a b N s).2.1,
    fun s => eq_of_fock fun a b N => (key a b N s).2.2⟩

/-- **The closed formulas for the products of the field of spin three with the Miura fields**, with bilocal sums. -/
theorem miuraProducts {R : Type*} [CommRing R] [Algebra ℚ R] (ε₁ ε₂ ψ : R) :
    MiuraProducts (-eps₃ ε₁ ε₂) (ε₁ * ε₂) (lamOf ε₁ ε₂ ψ) (J ε₁ ε₂ ψ) (spin3 ε₁ ε₂ ψ)
      (tgen ε₁ ε₂ ψ) := by
  have h := miuraProducts_univ.map (ofUniv_isVertexHom ε₁ ε₂ ψ)
  have h3 : (fun s => ofUniv ε₁ ε₂ ψ (tgen Par.e₁ Par.e₂ Par.ψ s)) = tgen ε₁ ε₂ ψ :=
    funext fun s => map_tgen _ _ _ _ s
  rwa [h3, map_gen, map_spin3, map_neg, map_eps₃, map_mul, map_lamOf, paramHom_e₁, paramHom_e₂,
    paramHom_ψ] at h

/-! ### Normally ordered products -/

section Explicit

variable {R : Type*} [CommRing R] [Algebra ℚ R] (ε₁ ε₂ ψ : R)

/-- The bilocal sums of the current on the Miura fields, in terms of normally ordered products. -/
theorem bilocalSum_tgen (c : ℕ → R) (r s : ℕ) :
    bilocalSum c r (J ε₁ ε₂ ψ) (J ε₁ ε₂ ψ) (tgen ε₁ ε₂ ψ s) = -∑ k ∈ Finset.range s,
      (c k * invFact R (k + r) * ((-eps₃ ε₁ ε₂) ^ k *
        descPoch (lamOf ε₁ ε₂ ψ - s + (k + 1)) (k + 1))) •
          prod (𝕜 := R) (-1) ((T (𝕜 := R))^[k + r] (J ε₁ ε₂ ψ)) (tgen ε₁ ε₂ ψ (s - (k + 1))) := by
  rw [bilocalSum_eq_sum c r _ (N := s) fun k hk => by
    exact_mod_cast current_tgen_of_lt ε₁ ε₂ ψ (Nat.lt_succ_of_le hk), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have e : (-1 : ℤ) - ((k + r : ℕ) : ℤ) = -1 - (k : ℤ) - r := by push_cast; ring
  rw [current_tgen ε₁ ε₂ ψ (Finset.mem_range.mp hk), map_smul, prod_neg_one_iter_T, e, smul_smul, smul_smul,
    ← neg_smul]
  congr 1
  linear_combination (c k * ((-eps₃ ε₁ ε₂) ^ k * descPoch (lamOf ε₁ ε₂ ψ - s + (k + 1)) (k + 1))) *
    invFact_mul_fact (𝕜 := R) (k + r)

/-- The operator products of `V` with a field `x` of weight `s`, in terms of a field `y` of weight `s + 1`, a scalar `c`
and the Miura fields. They hold for `x = t_s`, `y = t_{s+1}`, `c = ε₁ε₂` (`spin3Products_tgen`) and for `x = u_s`,
`y = u_{s+1}`, `c = 1`, `s ≥ 1` (`spin3Products_gen`). -/
structure Spin3Products {ε₁ ε₂ ψ : R} (x y : W1Inf R ε₁ ε₂ ψ) (c : R) (s : ℕ) : Prop where
  zero : prod (𝕜 := R) 0 (spin3 ε₁ ε₂ ψ) x = (2 : R) • T (𝕜 := R) y + (-eps₃ ε₁ ε₂) • T (𝕜 := R) (T (𝕜 := R) x) -
      (2 * c) • prod (𝕜 := R) (-1) (T (𝕜 := R) (J ε₁ ε₂ ψ)) (tgen ε₁ ε₂ ψ s) -
      c • ∑ k ∈ Finset.range s, (invFact R (k + 1) * (-eps₃ ε₁ ε₂) ^ (k + 1) *
        descPoch (lamOf ε₁ ε₂ ψ - s + (k + 1)) (k + 1)) •
          prod (𝕜 := R) (-1) ((T (𝕜 := R))^[k + 2] (J ε₁ ε₂ ψ)) (tgen ε₁ ε₂ ψ (s - (k + 1)))
  one : (2 : R) • prod (𝕜 := R) 1 (spin3 ε₁ ε₂ ψ) x = (2 * ((s : R) + 1)) • y +
      (-eps₃ ε₁ ε₂ * (lamOf ε₁ ε₂ ψ + 2)) • T (𝕜 := R) x -
      (2 * c) • prod (𝕜 := R) (-1) (J ε₁ ε₂ ψ) (tgen ε₁ ε₂ ψ s) -
      c • ∑ k ∈ Finset.range s, ((2 * ((k : R) + 1) + 1) * (invFact R (k + 1) * (-eps₃ ε₁ ε₂) ^ (k + 1) *
        descPoch (lamOf ε₁ ε₂ ψ - s + (k + 1)) (k + 1))) •
          prod (𝕜 := R) (-1) ((T (𝕜 := R))^[k + 1] (J ε₁ ε₂ ψ)) (tgen ε₁ ε₂ ψ (s - (k + 1)))
  two : prod (𝕜 := R) 2 (spin3 ε₁ ε₂ ψ) x = (-eps₃ ε₁ ε₂ * (s * (lamOf ε₁ ε₂ ψ + 1 - s))) • x -
      c • ∑ k ∈ Finset.range s, (((k : R) + 1) ^ 2 * (invFact R (k + 1) * (-eps₃ ε₁ ε₂) ^ (k + 1) *
        descPoch (lamOf ε₁ ε₂ ψ - s + (k + 1)) (k + 1))) •
          prod (𝕜 := R) (-1) ((T (𝕜 := R))^[k] (J ε₁ ε₂ ψ)) (tgen ε₁ ε₂ ψ (s - (k + 1)))

/-- **The products of `V` with the Miura fields.** -/
theorem spin3Products_tgen (s : ℕ) :
    Spin3Products (tgen ε₁ ε₂ ψ s) (tgen ε₁ ε₂ ψ (s + 1)) (ε₁ * ε₂) s where
  zero := by
    have e : (-1 : ℤ) - 1 = -2 := by norm_num
    have hT : prod (𝕜 := R) (-1) (T (𝕜 := R) (J ε₁ ε₂ ψ)) (tgen ε₁ ε₂ ψ s) =
        prod (𝕜 := R) (-2) (J ε₁ ε₂ ψ) (tgen ε₁ ε₂ ψ s) := by
      rw [prod_T_left, e]; push_cast; rw [neg_neg, one_smul]
    rw [(miuraProducts ε₁ ε₂ ψ).zero, bilocalSum_tgen, hT, smul_neg, ← sub_eq_add_neg, Finset.smul_sum,
      Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul, smul_smul]
    congr 1
    have h := invFact_succ_mul (𝕜 := R) (k + 1)
    push_cast at h
    linear_combination (-eps₃ ε₁ ε₂ * (ε₁ * ε₂) * ((-eps₃ ε₁ ε₂) ^ k *
      descPoch (lamOf ε₁ ε₂ ψ - s + (k + 1)) (k + 1))) * h
  one := by
    rw [(miuraProducts ε₁ ε₂ ψ).one, bilocalSum_tgen, smul_neg, ← sub_eq_add_neg, Finset.smul_sum,
      Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul, smul_smul]
    congr 1
    ring
  two := by
    rw [(miuraProducts ε₁ ε₂ ψ).two, bilocalSum_tgen, smul_neg, ← sub_eq_add_neg, Finset.smul_sum,
      Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul, smul_smul, Nat.add_zero]
    congr 1
    have h := invFact_succ_mul (𝕜 := R) k
    push_cast at h
    linear_combination (-(-eps₃ ε₁ ε₂ * (ε₁ * ε₂) * ((k : R) + 1) * ((-eps₃ ε₁ ε₂) ^ k *
      descPoch (lamOf ε₁ ε₂ ψ - s + (k + 1)) (k + 1)))) * h

end Explicit

/-! ### The generators -/

section Generators

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Over the universal parameters the products may be divided by a scalar `r ≠ 0`. -/
theorem Spin3Products.of_smul {x y : W1Inf Par Par.e₁ Par.e₂ Par.ψ} {c r : Par} {s : ℕ} (hr : r ≠ 0)
    (h : Spin3Products (r • x) (r • y) (r * c) s) : Spin3Products x y c s := by
  have hc : ∀ z w : W1Inf Par Par.e₁ Par.e₂ Par.ψ, r • z = r • w → z = w := fun z w e =>
    sub_eq_zero.mp ((basis.smul_eq_zero.mp (by rw [smul_sub, e, sub_self] : r • (z - w) = 0)).resolve_left hr)
  refine ⟨hc _ _ ?_, hc _ _ ?_, hc _ _ ?_⟩
  · have e := h.zero
    simp only [map_smul] at e
    rw [e]; module
  · have e := h.one
    simp only [map_smul] at e
    rw [smul_comm r, e]; module
  · have e := h.two
    simp only [map_smul] at e
    rw [e]; module

/-- The products are preserved by a change of the parameters. -/
theorem Spin3Products.map {S : Type*} [CommRing S] [Algebra ℚ S] {ε₁ ε₂ ψ : R} {ε₁' ε₂' ψ' : S} (f : R →+* S)
    (h₁ : f ε₁ = ε₁') (h₂ : f ε₂ = ε₂') (h₃ : f ψ = ψ') {x y : W1Inf R ε₁ ε₂ ψ} {c : R} {s : ℕ}
    (h : Spin3Products x y c s) :
    Spin3Products (W1Inf.map f h₁ h₂ h₃ x) (W1Inf.map f h₁ h₂ h₃ y) (f c) s := by
  have hv := map_isVertexHom f h₁ h₂ h₃
  constructor
  on_goal 1 => have e := congrArg (W1Inf.map f h₁ h₂ h₃) h.zero
  on_goal 2 => have e := congrArg (W1Inf.map f h₁ h₂ h₃) h.one
  on_goal 3 => have e := congrArg (W1Inf.map f h₁ h₂ h₃) h.two
  all_goals simpa only [map_add, map_sub, map_smulₛₗ, map_sum, hv.map_prod, hv.map_T, hv.map_iter_T, map_spin3, map_gen,
    map_tgen, map_mul, map_pow, map_neg, map_eps₃, map_invFact, map_descPoch, map_lamOf, h₁, h₂, h₃, map_natCast,
    map_one, map_ofNat] using e

/-- **The products of `V` with the generators**: the formulas for `t_{s+1} = ε₁ε₂ u_{s+1}`, divided by `ε₁ε₂`. -/
theorem spin3Products_gen (ε₁ ε₂ ψ : R) (s : ℕ) :
    Spin3Products (gen ε₁ ε₂ ψ s) (gen ε₁ ε₂ ψ (s + 1)) (1 : R) (s + 1) := by
  have h : Spin3Products (gen Par.e₁ Par.e₂ Par.ψ s) (gen Par.e₁ Par.e₂ Par.ψ (s + 1)) (1 : Par) (s + 1) := by
    refine .of_smul (r := Par.e₁ * Par.e₂) (left_ne_zero_of_mul sigma₃_univ_ne_zero) ?_
    rw [mul_one]
    exact spin3Products_tgen Par.e₁ Par.e₂ Par.ψ (s + 1)
  simpa only [map_gen, map_one] using
    h.map (paramHom ε₁ ε₂ ψ) (paramHom_e₁ ε₁ ε₂ ψ) (paramHom_e₂ ε₁ ε₂ ψ) (paramHom_ψ ε₁ ε₂ ψ)

end Generators

end W1Infinity.W1Inf
