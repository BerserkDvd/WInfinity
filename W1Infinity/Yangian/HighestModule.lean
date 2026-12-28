module

public import W1Infinity.Triangular
public import W1Infinity.Yangian.Action
public import W1Infinity.Yangian.HighestWeight
public import W1Infinity.Yangian.Hankel

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Highest weight vectors in modules of `W_{1+∞}`

Let `M` be a module of the vertex algebra `W1Inf R ε₁ ε₂ ψ`. For a state `x` of weight `d` let `x_n = x₍ₙ₊d₋₁₎` be the
conformal modes on `M`, and let `(u_{s+1})_n = modeGen s n` be the ones of the generators. A vector `v` is a highest
weight vector with the weights `ω` if `(u_{s+1})_n v = 0` for `n > 0` and `(u_{s+1})₀ v = ω_s v` (`IsHighestWeight`).
This file applies the results on the affine Yangian of `gl₁` in `W1Infinity.Yangian.HighestWeight` and
`W1Infinity.Yangian.Hankel` to its action on `M` (`W1Infinity.Yangian.Action`).

## The eigenvalues of `ψ_n`

* `IsHighestWeight.mode_of_wt`: every homogeneous state `x`, not only a generator, satisfies `x_n v = 0` for `n > 0` and
  `x₀ v ∈ R v`. In particular `t v = τ v` (`IsHighestWeight.exists_yangianT`).
* `IsHighestWeight.yangianPsi_apply`: `ψ_n v = p_n v`, where `p_n = highestPsi ε₁ ε₂ ψ ω n`. The generating function
  `ψ(u) = 1 + σ₃ ∑_n p_n u^{-n-1}` of the eigenvalues is

  `ψ(u) = (u + σ₃ψ)/u · 𝒲(u - ε₃)/𝒲(u)`, where `𝒲(u) = 1 + ε₁ε₂ ∑_{s ≥ 0} ω_s / (u(u - ε₃)⋯(u - sε₃))`.

  This is `weightSeries_mul_highestPsi`, an identity of series in `y = u⁻¹`; see Procházka, arXiv:1512.07178, (5.65).

## Level one

The space of level one, `levelOne v`, is the span of the vectors `(u_{s+1})₋₁ v`. It contains `x₋₁ v` for all
homogeneous states `x` (`IsHighestWeight.mode_neg_one_mem`). Its null vectors, `levelOneNull v`, are the vectors
annihilated by all `(u_{s+1})₁`. They are the singular vectors: the positive modes of all states annihilate them
(`mem_levelOneNull_iff`, `mode_eq_zero_of_raise`). Let `v ≠ 0`, and let the base ring be a field `K`.

* `levelOneEquiv`: the space of level one modulo null vectors is `K[X] ⧸ I`, where `I` consists of the polynomials `q`
  with `∑_i q_i p_{i+n} = 0` for all `n`. The class of `e_j v` corresponds to the class of `Xʲ`.
* `levelOne_finiteDimensional_iff_rational`: it is finite dimensional if and only if the series `∑_n p_n u^{-n-1}` is a
  rational function of `u`. If this is `A(u)/B(u)` in lowest terms, then the dimension is the degree of `B`
  (`finrank_levelOne_of_rational`).

There is no condition on the parameters. If `σ₃ ≠ 0`, the same can be said with `ψ(u)`:

* `levelOne_finiteDimensional_iff`: the space of level one modulo null vectors is finite dimensional if and only if
  `ψ(u)` is a rational function.
* `finrank_levelOne`: if `ψ(u) = A(u)/B(u)` in lowest terms, then its dimension is the degree of `B`. This is the number
  of poles of `ψ(u)` in an algebraic closure of `K`, counted with multiplicity. Such polynomials exist if the dimension
  is finite (`exists_levelOne_lowest_terms`).

## The vacuum

The vacuum of the adjoint module is a highest weight vector with `ω = 0` (`isHighestWeight_vac`). So `p₀ = ψ` and
`p_n = 0` for `n ≥ 1` (`highestPsi_vac`), that is `ψ(u) = (u + σ₃ψ)/u`. The space of level one is spanned by the current
`J` (`levelOne_vac`). If `ψ ≠ 0`, then `J` is not a null vector, and the dimension is one (`finrank_levelOne_vac`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Inf

open W1Infinity.VOA W1Infinity.Fock VertexSuperAlgebra

/-! ### The eigenvalues of `ψ_n` as functions of the weights -/

section Series

variable {R : Type*} [CommRing R] (ε₁ ε₂ ψ : R) (ω : ℕ → R)

/-- The eigenvalue `p_n` of `ψ_n` on a highest weight vector with the weights `ω`. -/
def highestPsi (n : ℕ) : R := Yangian.psiWeight (-eps₃ ε₁ ε₂) (ε₁ * ε₂) ψ (lamOf ε₁ ε₂ ψ) ω n

/-- **The generating function of the eigenvalues**: `W(y)(1 + σ₃ ∑_n p_n y^{n+1}) = (1 + σ₃ψy) W⁺(y)`, where `W` is
`Yangian.weightSeries` and `W⁺` is `Yangian.weightSeriesShift`. In terms of `u = y⁻¹` and `𝒲(u) = W(u⁻¹)` this is the
formula `1 + σ₃ ∑_n p_n u^{-n-1} = (u + σ₃ψ)/u · 𝒲(u - ε₃)/𝒲(u)`. -/
theorem weightSeries_mul_highestPsi :
    Yangian.weightSeries (-eps₃ ε₁ ε₂) (ε₁ * ε₂) ω * Yangian.psiSeries (sigma₃ ε₁ ε₂) (highestPsi ε₁ ε₂ ψ ω) =
      (1 + PowerSeries.C (sigma₃ ε₁ ε₂ * ψ) * PowerSeries.X) *
        Yangian.weightSeriesShift (-eps₃ ε₁ ε₂) (ε₁ * ε₂) ω := by
  have h := Yangian.weightSeries_mul_one_sub_psiWeight (-eps₃ ε₁ ε₂) (b := ε₁ * ε₂) (ψ := ψ)
    (lam := lamOf ε₁ ε₂ ψ) rfl ω
  have e₁ : -eps₃ ε₁ ε₂ * (ε₁ * ε₂) = -sigma₃ ε₁ ε₂ := by unfold sigma₃; ring
  have e₂ : -eps₃ ε₁ ε₂ * lamOf ε₁ ε₂ ψ = sigma₃ ε₁ ε₂ * ψ := by unfold sigma₃ lamOf; ring
  rw [e₁, e₂, map_neg, neg_mul, sub_neg_eq_add] at h
  exact h

/-- The recursion for the eigenvalues, which consists of the coefficients of `W(y) ∑_n p_n y^{n+1} = N(y)`. Here `N` is
`Yangian.psiNumerator`. -/
theorem sum_weightSeries_mul_highestPsi (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), PowerSeries.coeff (n - j) (Yangian.weightSeries (-eps₃ ε₁ ε₂) (ε₁ * ε₂) ω) *
        highestPsi ε₁ ε₂ ψ ω j =
      PowerSeries.coeff (n + 1) (Yangian.psiNumerator (-eps₃ ε₁ ε₂) ψ (lamOf ε₁ ε₂ ψ) ω) := by
  rw [← Yangian.weightSeries_mul_psiWeight (-eps₃ ε₁ ε₂) (ε₁ * ε₂), mul_left_comm, PowerSeries.coeff_succ_X_mul,
    mul_comm (Yangian.weightSeries _ _ _), PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact Finset.sum_congr rfl fun j _ => by rw [PowerSeries.coeff_mk, mul_comm, highestPsi]

/-- `p₀ = ψ`. -/
theorem highestPsi_zero : highestPsi ε₁ ε₂ ψ ω 0 = ψ := by
  have h := sum_weightSeries_mul_highestPsi ε₁ ε₂ ψ ω 0
  rwa [Finset.sum_range_one, Yangian.HighestWeight.coeff_zero_weightSeries, one_mul, Yangian.psiNumerator,
    PowerSeries.coeff_mk, Finset.sum_range_one, Yangian.coeff_weightDen_of_lt _ _ (by omega), mul_zero, add_zero,
    ite_eq_left rfl] at h

/-- `p₁ = ω₀`. -/
theorem highestPsi_one : highestPsi ε₁ ε₂ ψ ω 1 = ω 0 := by
  have h := sum_weightSeries_mul_highestPsi ε₁ ε₂ ψ ω 1
  rw [Finset.sum_range_succ, Finset.sum_range_one, highestPsi_zero, Nat.sub_self, Nat.sub_zero,
    Yangian.HighestWeight.coeff_zero_weightSeries, one_mul, Yangian.weightSeries, PowerSeries.coeff_mk,
    Finset.sum_range_one, Yangian.coeff_weightDen_self, Yangian.psiNumerator, PowerSeries.coeff_mk,
    Finset.sum_range_succ, Finset.sum_range_one, Yangian.coeff_weightDen_self,
    Yangian.coeff_weightDen_of_lt _ _ (by omega), ite_eq_right one_ne_zero, ite_eq_right (by omega)] at h
  push_cast at h
  unfold lamOf at h
  linear_combination h

/-- For the weights of the vacuum, `ω = 0`, the eigenvalues are `p₀ = ψ` and `p_n = 0` for `n ≥ 1`. -/
theorem highestPsi_vac (n : ℕ) : highestPsi ε₁ ε₂ ψ 0 n = if n = 0 then ψ else 0 := by
  have h1 : Yangian.weightSeries (-eps₃ ε₁ ε₂) (ε₁ * ε₂) 0 = 1 := by
    ext k
    simp [Yangian.weightSeries, PowerSeries.coeff_one]
  have h := sum_weightSeries_mul_highestPsi ε₁ ε₂ ψ 0 n
  rw [h1, Finset.sum_eq_single n (fun j hj hjn => ?_) fun hn => absurd (Finset.self_mem_range_succ n) hn,
    Nat.sub_self, PowerSeries.coeff_zero_one, one_mul] at h
  · rw [h]
    simp [Yangian.psiNumerator]
  · have := Finset.mem_range.mp hj
    rw [PowerSeries.coeff_one, ite_eq_right (by omega), zero_mul]

end Series

/-! ### Highest weight vectors -/

section Module

variable {R : Type*} [CommRing R] [Algebra ℚ R] (ε₁ ε₂ ψ : R) (M : Type*) [AddCommGroup M] [Module R M]
  [VertexModule R (W1Inf R ε₁ ε₂ ψ) M]

/-- A highest weight vector with the weights `ω`: `(u_{s+1})_n v = 0` for `n > 0`, and `(u_{s+1})₀ v = ω_s v`. The zero
vector is allowed. -/
abbrev IsHighestWeight (ω : ℕ → R) (v : M) : Prop := Yangian.IsHighestWeight (modeGen ε₁ ε₂ ψ M) ω v

/-- The space of level one of a highest weight vector `v`: the span of the vectors `(u_{s+1})₋₁ v`. -/
abbrev levelOne (v : M) : Submodule R M := Yangian.levelOne (modeGen ε₁ ε₂ ψ M) v

/-- The null vectors of level one: the vectors that are annihilated by all `(u_{s+1})₁`. -/
def levelOneNull (v : M) : Submodule R (levelOne ε₁ ε₂ ψ M v) :=
  ⨅ s : ℕ, LinearMap.ker ((modeGen ε₁ ε₂ ψ M s 1).comp (levelOne ε₁ ε₂ ψ M v).subtype)

variable {ε₁ ε₂ ψ M} {ω : ℕ → R} {v : M}

namespace HighestModule

open VertexModule (act)

/-! #### Induction over words

Every homogeneous state is a combination of the vacuum and of states `(u_{s+1})₍₋₁₋ᵣ₎y`, where `y` has smaller weight.
The iterate formula expresses the modes of such a state on `v` by `(u_{s+1})₍ₖ₎y₍ₗ₎v` and `y₍ₗ₎(u_{s+1})₍ₖ₎v`. In a term
of the second kind with a creation operator `(u_{s+1})₍ₖ₎` one commutes the two operators. This gives modes of the
states `y₍ᵢ₎u_{s+1}`, `i ≥ 0`, which also have smaller weight. -/

/-- Induction over the words in the generators. Let `N d` be subspaces such that `N 0` contains the vacuum. Suppose that
a state `(u_{s+1})₍₋₁₋ᵣ₎y` of weight `d` lies in `N d` whenever the spaces `N f` with `f < d` contain all states of
weight `f`. Then `N d` contains all states of weight `d`, for all `d`. -/
theorem wt_le_of_words {N : ℤ → Submodule R (W1Inf R ε₁ ε₂ ψ)} (hvac : vac (𝕜 := R) ∈ N 0)
    (hword : ∀ (s r : ℕ) (e : ℤ) (y : W1Inf R ε₁ ε₂ ψ), y ∈ wt R ε₁ ε₂ ψ e →
      (∀ f < s + r + 1 + e, wt R ε₁ ε₂ ψ f ≤ N f) →
        prod (𝕜 := R) (-1 - (r : ℤ)) (gen ε₁ ε₂ ψ s) y ∈ N (s + r + 1 + e)) (d : ℤ) : wt R ε₁ ε₂ ψ d ≤ N d := by
  have neg : ∀ f < 0, wt R ε₁ ε₂ ψ f ≤ N f := fun f hf y hy => by
    rw [eq_zero_of_wt_neg hf hy]
    exact zero_mem _
  have key : ∀ d : ℕ, wt R ε₁ ε₂ ψ d ≤ N d := fun d => by
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      refine fun x hx => wt_induction (p := (· ∈ N d)) (zero_mem _) (fun _ _ => add_mem)
        (fun c _ => Submodule.smul_mem _ c) (fun m hm => ?_) hx
      have hw : (listWt (wMonList m) : ℤ) = d := by rw [listWt_wMonList, hm]
      rw [basis_eq_derivWord, derivWord_eq, ← hw]
      refine Submodule.smul_mem _ _ ?_
      generalize wMonList m = l at hw
      cases l with
      | nil => exact hvac
      | cons p l =>
        have e : (listWt (p :: l) : ℤ) = p.1 + p.2 + 1 + listWt l := by rw [listWt_cons]; push_cast; rfl
        rw [e]
        refine hword p.1 p.2 _ _ (modeWord_mem_wt gen_mem_wt l) fun f hf => ?_
        rcases lt_or_ge f 0 with h | h
        · exact neg f h
        · obtain ⟨f, rfl⟩ := Int.eq_ofNat_of_zero_le h
          exact ih f (by omega)
  rcases lt_or_ge d 0 with h | h
  · exact neg d h
  · obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le h
    exact key d

variable (ε₁ ε₂ ψ) in
/-- The states `x` such that `x₍ₚ₎v` lies in `S` for all integers `p` with the property `P`. -/
def statesInto (v : M) (S : Submodule R M) (P : ℤ → Prop) : Submodule R (W1Inf R ε₁ ε₂ ψ) :=
  ⨅ p : {p // P p}, S.comap ((act (R := R) (M := M) p).flip v)

variable {S : Submodule R M}

/-- `x ∈ statesInto v S P` means that `x₍ₚ₎v` lies in `S` for all `p` with the property `P`. -/
theorem mem_statesInto {P : ℤ → Prop} {x : W1Inf R ε₁ ε₂ ψ} :
    x ∈ statesInto ε₁ ε₂ ψ v S P ↔ ∀ p, P p → act (R := R) p x v ∈ S := by
  simp only [statesInto, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.flip_apply, Subtype.forall]

/-- To show that `(a₍ₖ₎y)₍ₚ₎v` lies in `S`, it is enough to consider the terms of the iterate formula. -/
theorem word_mem {a y : W1Inf R ε₁ ε₂ ψ} {p k : ℤ}
    (h1 : ∀ j : ℕ, act (R := R) (k - j) a (act (R := R) (p + j) y v) ∈ S)
    (h2 : ∀ j : ℕ, act (R := R) (p + k - j) y (act (R := R) j a v) ∈ S) :
    act (R := R) p (prod (𝕜 := R) k a y) v ∈ S := by
  rw [VertexModule.iterate_formula]
  exact finiteSum_mem _ fun j => Submodule.smul_mem _ _ (sub_mem (h1 j) (Submodule.smul_mem _ _ (h2 j)))

/-- To show that `y₍ₚ₎a₍q₎v` lies in `S`, it is enough to consider `a₍q₎y₍ₚ₎v` and the terms of the commutator
formula. -/
theorem swap_mem {a y : W1Inf R ε₁ ε₂ ψ} {p q : ℤ} (h1 : act (R := R) q a (act (R := R) p y v) ∈ S)
    (h2 : ∀ i : ℕ, act (R := R) (p + q - i) (prod (𝕜 := R) (i : ℤ) y a) v ∈ S) :
    act (R := R) p y (act (R := R) q a v) ∈ S := by
  rw [VertexModule.comm_formula]
  exact add_mem h1 (finiteSum_mem _ fun i => Submodule.smul_mem _ _ (h2 i))

/-- The modes map the zero vector into every subspace. -/
theorem act_mem_of_eq_zero {w : M} (hw : w = 0) (p : ℤ) (x : W1Inf R ε₁ ε₂ ψ) : act (R := R) p x w ∈ S := by
  rw [hw, map_zero]
  exact zero_mem _

/-- The positive modes of the generators annihilate `v`. -/
theorem act_gen_eq_zero (hv : ∀ (s : ℕ) (n : ℤ), 0 < n → modeGen ε₁ ε₂ ψ M s n v = 0) {s : ℕ} {p : ℤ} (hp : s < p) :
    act (R := R) p (gen ε₁ ε₂ ψ s) v = 0 := by
  have h := hv s (p - s) (by omega)
  rwa [modeGen, sub_add_cancel] at h

/-- If the positive modes of the generators annihilate `v`, then so do the positive modes of all states. -/
theorem act_eq_zero (hv : ∀ (s : ℕ) (n : ℤ), 0 < n → modeGen ε₁ ε₂ ψ M s n v = 0) {d : ℤ} {x : W1Inf R ε₁ ε₂ ψ}
    (hx : x ∈ wt R ε₁ ε₂ ψ d) {p : ℤ} (hp : d ≤ p) : act (R := R) p x v = 0 := by
  refine (Submodule.mem_bot R).mp (mem_statesInto.mp (wt_le_of_words (N := fun d => statesInto ε₁ ε₂ ψ v ⊥ (d ≤ ·))
    (mem_statesInto.mpr fun p hp => ?_) (fun s r e y hy ih => mem_statesInto.mpr fun p hp => ?_) d hx) p hp)
  · exact VertexModule.vac_ne _ _ (by omega)
  · have h0 : ∀ q, e ≤ q → act (R := R) q y v = 0 := fun q hq =>
      (Submodule.mem_bot R).mp (mem_statesInto.mp (ih e (by omega) hy) q hq)
    refine word_mem (fun j => act_mem_of_eq_zero (h0 _ (by omega)) _ _) fun j => ?_
    rcases lt_or_ge (s : ℤ) j with hj | hj
    · exact act_mem_of_eq_zero (act_gen_eq_zero hv hj) _ _
    · exact swap_mem (act_mem_of_eq_zero (h0 _ (by omega)) _ _) fun i =>
        mem_statesInto.mp (ih _ (by omega) (prod_mem_wt hy (gen_mem_wt s) i)) _ (by omega)

/-- The zero modes of all states map a highest weight vector to its multiples. -/
theorem act_mem_span (hv : IsHighestWeight ε₁ ε₂ ψ M ω v) {d : ℤ} {x : W1Inf R ε₁ ε₂ ψ} (hx : x ∈ wt R ε₁ ε₂ ψ d) :
    act (R := R) (d - 1) x v ∈ Submodule.span R {v} := by
  refine mem_statesInto.mp (wt_le_of_words (N := fun d => statesInto ε₁ ε₂ ψ v (Submodule.span R {v}) (· = d - 1))
    (mem_statesInto.mpr fun p hp => ?_) (fun s r e y hy ih => mem_statesInto.mpr fun p hp => ?_) d hx) _ rfl
  · rw [hp, zero_sub, VertexModule.vac_neg_one]
    exact Submodule.mem_span_singleton_self v
  · refine word_mem (fun j => act_mem_of_eq_zero (act_eq_zero hv.raise hy (by omega)) _ _) fun j => ?_
    rcases lt_trichotomy j s with hj | rfl | hj
    · exact swap_mem (act_mem_of_eq_zero (act_eq_zero hv.raise hy (by omega)) _ _) fun i =>
        mem_statesInto.mp (ih _ (by omega) (prod_mem_wt hy (gen_mem_wt s) i)) _ (by omega)
    · have h := hv.weight j
      rw [modeGen, zero_add] at h
      rw [h, map_smul]
      exact Submodule.smul_mem _ _ (mem_statesInto.mp (ih e (by omega) hy) _ (by omega))
    · exact act_mem_of_eq_zero (act_gen_eq_zero hv.raise (by omega)) _ _

/-- The modes `x₋₁` of all states map a highest weight vector to the space of level one. -/
theorem act_mem_levelOne (hv : IsHighestWeight ε₁ ε₂ ψ M ω v) {d : ℤ} {x : W1Inf R ε₁ ε₂ ψ}
    (hx : x ∈ wt R ε₁ ε₂ ψ d) : act (R := R) (d - 2) x v ∈ levelOne ε₁ ε₂ ψ M v := by
  refine mem_statesInto.mp (wt_le_of_words (N := fun d => statesInto ε₁ ε₂ ψ v (levelOne ε₁ ε₂ ψ M v) (· = d - 2))
    (mem_statesInto.mpr fun p hp => ?_) (fun s r e y hy ih => mem_statesInto.mpr fun p hp => ?_) d hx) _ rfl
  · rw [VertexModule.vac_ne _ _ (by omega)]
    exact zero_mem _
  · -- a generator acts on `y₍ₖ₎v`, which is a multiple of `v`
    have h0 : ∀ k q : ℤ, e - 1 ≤ k → (k = e - 1 → q = -1 + s) →
        act (R := R) q (gen ε₁ ε₂ ψ s) (act (R := R) k y v) ∈ levelOne ε₁ ε₂ ψ M v := fun k q hk hq => by
      rcases hk.eq_or_lt with rfl | hk
      · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (act_mem_span hv hy)
        rw [← hc, map_smul, hq rfl]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
      · exact act_mem_of_eq_zero (act_eq_zero hv.raise hy (by omega)) _ _
    refine word_mem (fun j => h0 _ _ (by omega) (by omega)) fun j => ?_
    rcases lt_trichotomy j s with hj | rfl | hj
    · exact swap_mem (h0 _ _ (by omega) (by omega)) fun i =>
        mem_statesInto.mp (ih _ (by omega) (prod_mem_wt hy (gen_mem_wt s) i)) _ (by omega)
    · have h := hv.weight j
      rw [modeGen, zero_add] at h
      rw [h, map_smul]
      exact Submodule.smul_mem _ _ (mem_statesInto.mp (ih e (by omega) hy) _ (by omega))
    · exact act_mem_of_eq_zero (act_gen_eq_zero hv.raise (by omega)) _ _

end HighestModule

/-- **Singular vectors.** If all modes `(u_{s+1})_n` with `n > 0` annihilate `v`, then so do the modes `x_n` with
`n > 0` of all homogeneous states `x`. -/
theorem mode_eq_zero_of_raise (hv : ∀ (s : ℕ) (n : ℤ), 0 < n → modeGen ε₁ ε₂ ψ M s n v = 0) {d : ℤ}
    {x : W1Inf R ε₁ ε₂ ψ} (hx : x ∈ wt R ε₁ ε₂ ψ d) {n : ℤ} (hn : 0 < n) :
    VertexModule.act (R := R) (n + d - 1) x v = 0 := HighestModule.act_eq_zero hv hx (by omega)

/-- **All states act on a highest weight vector by weights.** Let `x` be a state of weight `d`. Then `x_n v = 0` for
`n > 0`, and `x₀ v` is a multiple of `v`. -/
theorem IsHighestWeight.mode_of_wt (hv : IsHighestWeight ε₁ ε₂ ψ M ω v) {d : ℤ} {x : W1Inf R ε₁ ε₂ ψ}
    (hx : x ∈ wt R ε₁ ε₂ ψ d) :
    (∀ n : ℤ, 0 < n → VertexModule.act (R := R) (n + d - 1) x v = 0) ∧
      ∃ c : R, VertexModule.act (R := R) (d - 1) x v = c • v := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (HighestModule.act_mem_span hv hx)
  exact ⟨fun n hn => mode_eq_zero_of_raise hv.raise hx hn, c, hc.symm⟩

/-- `J_n v = 0` for `n > 0`. -/
theorem IsHighestWeight.modeJ_of_pos (hv : IsHighestWeight ε₁ ε₂ ψ M ω v) {n : ℤ} (hn : 0 < n) :
    modeJ ε₁ ε₂ ψ M n v = 0 := modeGen_zero ε₁ ε₂ ψ M n ▸ hv.raise 0 n hn

/-- `J₀ v = ω₀ v`. -/
theorem IsHighestWeight.modeJ_zero (hv : IsHighestWeight ε₁ ε₂ ψ M ω v) : modeJ ε₁ ε₂ ψ M 0 v = ω 0 • v :=
  modeGen_zero ε₁ ε₂ ψ M 0 ▸ hv.weight 0

/-- A highest weight vector is an eigenvector of the operator `t`. -/
theorem IsHighestWeight.exists_yangianT (hv : IsHighestWeight ε₁ ε₂ ψ M ω v) :
    ∃ τ : R, yangianT ε₁ ε₂ ψ M v = τ • v := by
  obtain ⟨l, hl⟩ := (hv.mode_of_wt (stress_mem_wt ε₁ ε₂ ψ)).2
  obtain ⟨w, hw⟩ := (hv.mode_of_wt (spin3_mem_wt ε₁ ε₂ ψ)).2
  have hL : modeL ε₁ ε₂ ψ M 0 v = l • v := hl
  have hV : modeV ε₁ ε₂ ψ M 0 v = w • v := hw
  have hB : Yangian.bilocal (modeJ ε₁ ε₂ ψ M) (smooth_modeJ ε₁ ε₂ ψ M) v = 0 := by
    rw [Yangian.bilocal, Yangian.locSum_apply]
    refine finiteSum_eq_zero fun m => ?_
    rw [LinearMap.smul_apply, mul_apply_eq_comp, hv.modeJ_of_pos (by omega), map_zero, smul_zero]
  refine ⟨half R * (w - sigma₃ ε₁ ε₂ * ψ * l + ratInv R 6 * sigma₃ ε₁ ε₂ * (ω 0 * ω 0)), ?_⟩
  rw [yangianT, Yangian.hamiltonian]
  simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, mul_apply_eq_comp, hL, hV, hB,
    hv.modeJ_zero, map_smul]
  module

/-- **The eigenvalues of `ψ_n`** on a highest weight vector. -/
theorem IsHighestWeight.yangianPsi_apply (hv : IsHighestWeight ε₁ ε₂ ψ M ω v) (n : ℕ) :
    yangianPsi ε₁ ε₂ ψ M n v = highestPsi ε₁ ε₂ ψ ω n • v := by
  obtain ⟨τ, hτ⟩ := hv.exists_yangianT
  exact Yangian.highest_psiMode (generatorModes ε₁ ε₂ ψ M) hv hτ n

/-! ### Level one -/

/-- The space of level one contains the vectors `x₋₁ v` for all homogeneous states `x`. -/
theorem IsHighestWeight.mode_neg_one_mem (hv : IsHighestWeight ε₁ ε₂ ψ M ω v) {d : ℤ} {x : W1Inf R ε₁ ε₂ ψ}
    (hx : x ∈ wt R ε₁ ε₂ ψ d) : VertexModule.act (R := R) (-1 + d - 1) x v ∈ levelOne ε₁ ε₂ ψ M v := by
  rw [show -1 + d - 1 = d - 2 by ring]
  exact HighestModule.act_mem_levelOne hv hx

/-- A vector of level one is a null vector if and only if all `(u_{s+1})₁` annihilate it. -/
theorem mem_levelOneNull {x : levelOne ε₁ ε₂ ψ M v} :
    x ∈ levelOneNull ε₁ ε₂ ψ M v ↔ ∀ s, modeGen ε₁ ε₂ ψ M s 1 (x : M) = 0 := by
  simp only [levelOneNull, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply]

/-- The modes `x_n` with `n ≥ 2` of all states annihilate the vectors of level one. -/
theorem IsHighestWeight.mode_levelOne (hv : IsHighestWeight ε₁ ε₂ ψ M ω v) {d : ℤ} {x : W1Inf R ε₁ ε₂ ψ}
    (hx : x ∈ wt R ε₁ ε₂ ψ d) {n : ℤ} (hn : 1 < n) {w : M} (hw : w ∈ levelOne ε₁ ε₂ ψ M v) :
    VertexModule.act (R := R) (n + d - 1) x w = 0 := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨s, rfl⟩ := hw
    change VertexModule.act (R := R) (n + d - 1) x (VertexModule.act (R := R) (-1 + s) (gen ε₁ ε₂ ψ s) v) = 0
    rw [VertexModule.comm_formula, mode_eq_zero_of_raise hv.raise hx (by omega), map_zero, zero_add]
    refine finiteSum_eq_zero fun j => ?_
    have h := mode_eq_zero_of_raise hv.raise (prod_mem_wt hx (gen_mem_wt s) j) (n := n - 1) (by omega)
    have e : n - 1 + (d + (s + 1) - j - 1) - 1 = n + d - 1 + (-1 + s) - j := by ring
    rw [← e, h, smul_zero]
  | zero => rw [map_zero]
  | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
  | smul c y _ hy => rw [map_smul, hy, smul_zero]

/-- The modes `(u_{s+1})_n` with `n ≥ 2` annihilate the vectors of level one. -/
theorem IsHighestWeight.modeGen_levelOne (hv : IsHighestWeight ε₁ ε₂ ψ M ω v) (s : ℕ) (n : ℤ) (hn : 2 ≤ n) :
    ∀ w ∈ levelOne ε₁ ε₂ ψ M v, modeGen ε₁ ε₂ ψ M s n w = 0 := fun w hw => by
  have h := hv.mode_levelOne (gen_mem_wt s) (show 1 < n by omega) hw
  rwa [← add_assoc, add_sub_cancel_right] at h

/-- **The null vectors of level one are the singular vectors**: the vectors of level one that are annihilated by all
modes `(u_{s+1})_n` with `n > 0`. By `mode_eq_zero_of_raise` the positive modes of all states annihilate them. -/
theorem mem_levelOneNull_iff (hv : IsHighestWeight ε₁ ε₂ ψ M ω v) {x : levelOne ε₁ ε₂ ψ M v} :
    x ∈ levelOneNull ε₁ ε₂ ψ M v ↔ ∀ (s : ℕ) (n : ℤ), 0 < n → modeGen ε₁ ε₂ ψ M s n (x : M) = 0 := by
  rw [mem_levelOneNull]
  refine ⟨fun h s n hn => ?_, fun h s => h s 1 one_pos⟩
  obtain rfl | hn : n = 1 ∨ 2 ≤ n := by omega
  · exact h s
  · exact hv.modeGen_levelOne s n hn _ x.2

/-- The vectors `e_j v` span the space of level one. -/
theorem IsHighestWeight.span_yangianE (hv : IsHighestWeight ε₁ ε₂ ψ M ω v) :
    Submodule.span R (Set.range fun j => yangianE ε₁ ε₂ ψ M j v) = levelOne ε₁ ε₂ ψ M v := by
  obtain ⟨τ, hτ⟩ := hv.exists_yangianT
  exact Yangian.span_eMode_eq (generatorModes ε₁ ε₂ ψ M) hv hτ

/-- The null vectors of level one are the vectors annihilated by all `f_j`. -/
theorem IsHighestWeight.mem_levelOneNull_iff_yangianF (hv : IsHighestWeight ε₁ ε₂ ψ M ω v)
    {x : levelOne ε₁ ε₂ ψ M v} :
    x ∈ levelOneNull ε₁ ε₂ ψ M v ↔ ∀ j, yangianF ε₁ ε₂ ψ M j (x : M) = 0 := by
  obtain ⟨τ, hτ⟩ := hv.exists_yangianT
  rw [mem_levelOneNull]
  exact Yangian.annihilated_iff (generatorModes ε₁ ε₂ ψ M) hv hτ hv.modeGen_levelOne x.2

/-- **The pairing on level one**: `f_i e_j v = -p_{i+j} v`. -/
theorem IsHighestWeight.yangianF_yangianE (hv : IsHighestWeight ε₁ ε₂ ψ M ω v) (i j : ℕ) :
    yangianF ε₁ ε₂ ψ M i (yangianE ε₁ ε₂ ψ M j v) = -(highestPsi ε₁ ε₂ ψ ω (i + j) • v) := by
  obtain ⟨τ, hτ⟩ := hv.exists_yangianT
  exact Yangian.fMode_eMode_highest (generatorModes ε₁ ε₂ ψ M) hv hτ i j (yangian_relations ε₁ ε₂ ψ M).ef

end Module

/-! ### The dimension of level one -/

section Field

open Polynomial

variable {K : Type*} [Field K] [Algebra ℚ K] {ε₁ ε₂ ψ : K} {M : Type*} [AddCommGroup M] [Module K M]
  [VertexModule K (W1Inf K ε₁ ε₂ ψ) M] {ω : ℕ → K} {v : M}

/-- **Level one modulo null vectors** is `K[X] ⧸ I`, where `I = Yangian.hankelIdeal p` consists of the polynomials `q`
with `∑_i q_i p_{i+n} = 0` for all `n`, and `p_n` are the eigenvalues of `ψ_n`. The class of `e_j v` corresponds to the
class of `Xʲ` (`levelOneEquiv_mk`). -/
def levelOneEquiv (hv0 : v ≠ 0) (hv : IsHighestWeight ε₁ ε₂ ψ M ω v) :
    (levelOne ε₁ ε₂ ψ M v ⧸ levelOneNull ε₁ ε₂ ψ M v) ≃ₗ[K] K[X] ⧸ Yangian.hankelIdeal (highestPsi ε₁ ε₂ ψ ω) :=
  (Submodule.Quotient.equiv _ (Yangian.spanNull (fun j => yangianE ε₁ ε₂ ψ M j v) (yangianF ε₁ ε₂ ψ M))
    (LinearEquiv.ofEq _ _ hv.span_yangianE.symm) (by
      ext x
      rw [Submodule.mem_map_equiv, hv.mem_levelOneNull_iff_yangianF, Yangian.mem_spanNull]
      rfl)).trans
    (Yangian.quotientEquiv (neg_ne_zero.mpr hv0) fun i j => by rw [hv.yangianF_yangianE, smul_neg])

/-- The equivalence `levelOneEquiv` sends the class of `e_j v` to the class of `Xʲ`. -/
theorem levelOneEquiv_mk (hv0 : v ≠ 0) (hv : IsHighestWeight ε₁ ε₂ ψ M ω v) (j : ℕ)
    (hj : yangianE ε₁ ε₂ ψ M j v ∈ levelOne ε₁ ε₂ ψ M v) :
    levelOneEquiv hv0 hv (Submodule.Quotient.mk ⟨yangianE ε₁ ε₂ ψ M j v, hj⟩) = Ideal.Quotient.mk _ (X ^ j) :=
  Yangian.quotientEquiv_mk (neg_ne_zero.mpr hv0) (fun i j => by rw [hv.yangianF_yangianE, smul_neg]) j

/-- **Level one is finite dimensional if and only if the generating function of the `p_n` is rational.** Let `v ≠ 0` be
a highest weight vector. For all parameters, the space of level one modulo null vectors is finite dimensional if and
only if the generating function `∑_n p_n yⁿ` of the eigenvalues of `ψ_n` is a rational function of `y`. -/
theorem levelOne_finiteDimensional_iff_rational (hv0 : v ≠ 0) (hv : IsHighestWeight ε₁ ε₂ ψ M ω v) :
    FiniteDimensional K (levelOne ε₁ ε₂ ψ M v ⧸ levelOneNull ε₁ ε₂ ψ M v) ↔
      Yangian.IsRational (PowerSeries.mk (highestPsi ε₁ ε₂ ψ ω)) := by
  rw [← Yangian.hankelIdeal_ne_bot_iff_rational, ← Yangian.finiteDimensional_quotient_iff]
  exact Module.Finite.equiv_iff (levelOneEquiv hv0 hv)

/-- **The dimension of level one.** Let `v ≠ 0` be a highest weight vector. Suppose that `∑_n p_n u^{-n-1}` is
`A(u)/B(u)` with coprime polynomials `A` and `B`. Then the dimension of the space of level one modulo null vectors is
the degree of `B`. -/
theorem finrank_levelOne_of_rational (hv0 : v ≠ 0) (hv : IsHighestWeight ε₁ ε₂ ψ M ω v) {A B : K[X]}
    (h : Yangian.atInfinity B * Yangian.momentSeries (highestPsi ε₁ ε₂ ψ ω) = Yangian.atInfinity A)
    (hAB : IsCoprime A B) : Module.finrank K (levelOne ε₁ ε₂ ψ M v ⧸ levelOneNull ε₁ ε₂ ψ M v) = B.natDegree := by
  rw [(levelOneEquiv hv0 hv).finrank_eq,
    Yangian.finrank_quotient (Yangian.hankelIdeal_eq_span_of_isCoprime h hAB)]

/-- **Level one is finite dimensional if and only if `ψ(u)` is rational.** Let `v ≠ 0` be a highest weight vector and
`σ₃ ≠ 0`. The space of level one modulo null vectors is finite dimensional if and only if the generating function
`1 + σ₃ ∑_n p_n y^{n+1}` of the eigenvalues of `ψ_n` is a rational function of `y`. -/
theorem levelOne_finiteDimensional_iff (hσ : sigma₃ ε₁ ε₂ ≠ 0) (hv0 : v ≠ 0) (hv : IsHighestWeight ε₁ ε₂ ψ M ω v) :
    FiniteDimensional K (levelOne ε₁ ε₂ ψ M v ⧸ levelOneNull ε₁ ε₂ ψ M v) ↔
      Yangian.IsRational (Yangian.psiSeries (sigma₃ ε₁ ε₂) (highestPsi ε₁ ε₂ ψ ω)) := by
  rw [← Yangian.hankelIdeal_ne_bot_iff_rational_one_add hσ, ← Yangian.finiteDimensional_quotient_iff]
  exact Module.Finite.equiv_iff (levelOneEquiv hv0 hv)

/-- **The dimension of level one is the number of poles of `ψ(u)`.** Let `v ≠ 0` be a highest weight vector and
`σ₃ ≠ 0`. Suppose that `ψ(u) = 1 + σ₃ ∑_n p_n u^{-n-1}` is `A(u)/B(u)` with coprime polynomials `A` and `B`. Then the
dimension of the space of level one modulo null vectors is the degree of `B`. -/
theorem finrank_levelOne (hσ : sigma₃ ε₁ ε₂ ≠ 0) (hv0 : v ≠ 0) (hv : IsHighestWeight ε₁ ε₂ ψ M ω v) {A B : K[X]}
    (h : Yangian.atInfinity B * (1 + HahnSeries.C (sigma₃ ε₁ ε₂) * Yangian.momentSeries (highestPsi ε₁ ε₂ ψ ω)) =
      Yangian.atInfinity A) (hAB : IsCoprime A B) :
    Module.finrank K (levelOne ε₁ ε₂ ψ M v ⧸ levelOneNull ε₁ ε₂ ψ M v) = B.natDegree := by
  rw [(levelOneEquiv hv0 hv).finrank_eq,
    Yangian.finrank_quotient (Yangian.hankelIdeal_eq_span_of_isCoprime_one_add hσ h hAB)]

/-- If the space of level one modulo null vectors is finite dimensional, then `ψ(u) = A(u)/B(u)` with coprime
polynomials `A` and `B`, where `B` is monic. So `finrank_levelOne` applies, and the dimension is the degree of `B`. -/
theorem exists_levelOne_lowest_terms (hσ : sigma₃ ε₁ ε₂ ≠ 0) (hv0 : v ≠ 0) (hv : IsHighestWeight ε₁ ε₂ ψ M ω v)
    (hfin : FiniteDimensional K (levelOne ε₁ ε₂ ψ M v ⧸ levelOneNull ε₁ ε₂ ψ M v)) :
    ∃ A B : K[X], B.Monic ∧ IsCoprime A B ∧
      Yangian.atInfinity B * (1 + HahnSeries.C (sigma₃ ε₁ ε₂) * Yangian.momentSeries (highestPsi ε₁ ε₂ ψ ω)) =
        Yangian.atInfinity A := by
  obtain ⟨D, hD, -, h1, -, h2, -⟩ := Yangian.exists_lowest_terms
    (Yangian.finiteDimensional_quotient_iff.mp ((Module.Finite.equiv_iff (levelOneEquiv hv0 hv)).mp hfin))
  refine ⟨C (sigma₃ ε₁ ε₂) * Yangian.hankelNumerator (highestPsi ε₁ ε₂ ψ ω) D + 1 * D, D, hD, ?_, ?_⟩
  · exact ((isCoprime_mul_unit_left_left (isUnit_C.mpr hσ.isUnit) _ _).mpr h2).add_mul_right_left 1
  · have h3 : Yangian.atInfinity (C (sigma₃ ε₁ ε₂)) = HahnSeries.C (sigma₃ ε₁ ε₂) := eval₂_C _ _
    rw [map_add, map_mul, map_mul, map_one, h3, ← h1]
    ring

end Field

/-! ### The vacuum -/

section Vacuum

/-- **The vacuum is a highest weight vector** of the adjoint module, with all weights zero. -/
theorem isHighestWeight_vac {R : Type*} [CommRing R] [Algebra ℚ R] (ε₁ ε₂ ψ : R) :
    letI := VertexModule.adjoint R (W1Inf R ε₁ ε₂ ψ)
    IsHighestWeight ε₁ ε₂ ψ (W1Inf R ε₁ ε₂ ψ) 0 (vac (𝕜 := R)) := by
  let := VertexModule.adjoint R (W1Inf R ε₁ ε₂ ψ)
  have h : ∀ (s : ℕ) (n : ℤ), 0 ≤ n → modeGen ε₁ ε₂ ψ (W1Inf R ε₁ ε₂ ψ) s n (vac (𝕜 := R)) = 0 :=
    fun s n hn => prod_vac_nonneg (n + s) _ (by omega)
  exact ⟨fun s n hn => h s n hn.le, fun s => by rw [h s 0 le_rfl, Pi.zero_apply, zero_smul]⟩

/-- The space of level one of the vacuum is spanned by `J₋₁|0⟩ = J`. -/
theorem levelOne_vac {R : Type*} [CommRing R] [Algebra ℚ R] (ε₁ ε₂ ψ : R) :
    letI := VertexModule.adjoint R (W1Inf R ε₁ ε₂ ψ)
    levelOne ε₁ ε₂ ψ (W1Inf R ε₁ ε₂ ψ) (vac (𝕜 := R)) = Submodule.span R {J ε₁ ε₂ ψ} := by
  let := VertexModule.adjoint R (W1Inf R ε₁ ε₂ ψ)
  have h0 : modeGen ε₁ ε₂ ψ (W1Inf R ε₁ ε₂ ψ) 0 (-1) (vac (𝕜 := R)) = J ε₁ ε₂ ψ := prod_vac_neg_one _
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨s, rfl⟩
    cases s with
    | zero =>
      change modeGen ε₁ ε₂ ψ (W1Inf R ε₁ ε₂ ψ) 0 (-1) (vac (𝕜 := R)) ∈ _
      rw [h0]
      exact Submodule.mem_span_singleton_self _
    | succ s =>
      have h : modeGen ε₁ ε₂ ψ (W1Inf R ε₁ ε₂ ψ) (s + 1) (-1) (vac (𝕜 := R)) = 0 := prod_vac_nonneg _ _ (by omega)
      change modeGen ε₁ ε₂ ψ (W1Inf R ε₁ ε₂ ψ) (s + 1) (-1) (vac (𝕜 := R)) ∈ _
      rw [h]
      exact zero_mem _
  · rw [Set.singleton_subset_iff, ← h0]
    exact Submodule.subset_span ⟨0, rfl⟩

/-- **Level one of the vacuum.** For the vacuum of the adjoint module over a field, and for all `ε₁`, `ε₂` and `ψ ≠ 0`,
the space of level one modulo null vectors has dimension one. -/
theorem finrank_levelOne_vac {K : Type*} [Field K] [Algebra ℚ K] (ε₁ ε₂ : K) {ψ : K} (hψ : ψ ≠ 0) :
    letI := VertexModule.adjoint K (W1Inf K ε₁ ε₂ ψ)
    Module.finrank K (levelOne ε₁ ε₂ ψ (W1Inf K ε₁ ε₂ ψ) (vac (𝕜 := K)) ⧸
      levelOneNull ε₁ ε₂ ψ (W1Inf K ε₁ ε₂ ψ) (vac (𝕜 := K))) = 1 := by
  let := VertexModule.adjoint K (W1Inf K ε₁ ε₂ ψ)
  have hJ : J ε₁ ε₂ ψ ∈ levelOne ε₁ ε₂ ψ (W1Inf K ε₁ ε₂ ψ) (vac (𝕜 := K)) := by
    rw [levelOne_vac]
    exact Submodule.mem_span_singleton_self _
  refine finrank_eq_one (Submodule.Quotient.mk ⟨J ε₁ ε₂ ψ, hJ⟩) (fun h => ?_) fun w => ?_
  · -- `J₁J = ψ|0⟩` is not zero
    rw [Submodule.Quotient.mk_eq_zero, mem_levelOneNull] at h
    have h1 : prod (𝕜 := K) 1 (J ε₁ ε₂ ψ) (J ε₁ ε₂ ψ) = 0 := h 0
    rw [current_one, smul_eq_zero] at h1
    have h2 := congrArg (vacCoeff K ε₁ ε₂ ψ) (h1.resolve_left hψ)
    rw [vacCoeff_vac, map_zero] at h2
    exact one_ne_zero h2
  · obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    have hx' := hx
    rw [levelOne_vac] at hx'
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx'
    exact ⟨c, rfl⟩

end Vacuum

end W1Infinity.W1Inf
