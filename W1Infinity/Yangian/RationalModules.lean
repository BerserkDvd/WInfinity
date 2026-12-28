module

public import W1Infinity.Yangian.HighestModule
public import W1Infinity.Yangian.SpectralShift
public import W1Infinity.Yangian.TensorAction
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Highest weights with a finite dimensional level one

Let `v ≠ 0` be a highest weight vector with the weights `ω` in a module of `W_{1+∞}` of level `ψ` over a field `K` of
characteristic zero, and let `σ₃ ≠ 0`. The generators `ψ_n` of the affine Yangian of `gl₁` act on `v` by numbers `p_n`.
By `levelOne_finiteDimensional_iff` the space of level one modulo null vectors is finite dimensional if and only if the
function `ψ(u) = 1 + σ₃ ∑_n p_n u^{-n-1}` is rational. This file finds the highest weights with this property.

**Theorem.** Let `K` be algebraically closed. The space of level one modulo null vectors is finite dimensional if and
only if `ψ` and `ω` are the level and the weights of a finite tensor product of vacuum modules with shifted momentum
(`levelOne_finiteDimensional_iff_exists_vacuumTensor`, `levelOne_finiteDimensional_iff_isVacuumTensor`).

In the first form of the theorem the tensor products are given by lists of zeros and poles of `ψ(u)`. The dimension is
the smallest length of a list for `ψ` and `ω` (`exists_vacuumTensor_length_eq_finrank`, `finrank_levelOne_le_length`).

## Modules with a highest weight vector

* A highest weight vector of `M` is also a highest weight vector of the module shifted by the current `pJ`
  (`IsHighestWeight.shift`). If `v` and `w` are highest weight vectors of `M` and `N`, then `v ⊗ w` is a highest weight
  vector of `M ⊗ N` (`IsHighestWeight.tensor`).
* A `PointedModule` of level `ψ` is a module of level `ψ` with a nonzero highest weight vector. The vacuum module
  `vacuum ε₁ ε₂ χ` of level `χ`, the shifted module `P.shift p` and the tensor product `P.tensor Q` have the functions
  `(u + σ₃χ)/u`, `ψ_P(u - p)` and `ψ_P(u) ψ_Q(u + σ₃ψ)`, where `ψ` is the level of `P` (`psi_vacuum`, `psi_shift`,
  `psi_tensor`).
* For a list `l` of pairs `(aᵢ, bᵢ)` the module `vacuumTensor ε₁ ε₂ s l` is a tensor product of shifted vacuum modules
  with the function `ψ(u) = ∏ᵢ (u - aᵢ - s)/(u - bᵢ - s)` (`prod_mul_psi_vacuumTensor`).

## The proof

The function `ψ(u)` is one at infinity. So if it is rational, then it has the form `∏ᵢ (u - aᵢ)/(u - bᵢ)`, since `K` is
algebraically closed. This is the function of `vacuumTensor ε₁ ε₂ 0 l` (`exists_vacuumTensor_of_rational`). The numbers
`p_n` determine the level and the weights (`highestPsi_inj`): `p₀` is the level, and `p_{n+1}` is `(n+1) ω_n` up to an
expression in the `ω_i` with `i < n` (`highestPsi_succ_sub`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Inf

open W1Infinity.VOA VertexSuperAlgebra
open scoped TensorProduct
open Finset (range)

/-! ### The eigenvalues of the `ψ_n` determine the weights -/

namespace RationalModules

section Weights

variable {R : Type*} [CommRing R]

/-- The coefficient of `yⁿ` in `W(y)` depends only on the weights `ω_i` with `i < n`. -/
theorem coeff_weightSeries_congr (a b : R) {ω θ : ℕ → R} {n : ℕ} (h : ∀ i < n, ω i = θ i) :
    PowerSeries.coeff n (Yangian.weightSeries a b ω) = PowerSeries.coeff n (Yangian.weightSeries a b θ) := by
  rw [Yangian.weightSeries, Yangian.weightSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  congr 2
  exact Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.mp hi)]

/-- The coefficient of `y^{n+1}` in `W(y)` is `b ω_n` up to an expression in the `ω_i` with `i < n`. -/
theorem coeff_succ_weightSeries_sub (a b : R) {ω θ : ℕ → R} {n : ℕ} (h : ∀ i < n, ω i = θ i) :
    PowerSeries.coeff (n + 1) (Yangian.weightSeries a b ω) - PowerSeries.coeff (n + 1) (Yangian.weightSeries a b θ) =
      b * (ω n - θ n) := by
  rw [Yangian.weightSeries, Yangian.weightSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk, Finset.sum_range_succ,
    Finset.sum_range_succ, Yangian.coeff_weightDen_self,
    Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.mp hi)]]
  ring

/-- The coefficient of `y^{n+2}` in `N(y)` is `(n + 1 - λ) ω_n` up to an expression in the `ω_i` with `i < n`. -/
theorem coeff_psiNumerator_sub (a ψ lam : R) {ω θ : ℕ → R} {n : ℕ} (h : ∀ i < n, ω i = θ i) :
    PowerSeries.coeff (n + 2) (Yangian.psiNumerator a ψ lam ω) -
      PowerSeries.coeff (n + 2) (Yangian.psiNumerator a ψ lam θ) = (n + 1 - lam) * (ω n - θ n) := by
  rw [Yangian.psiNumerator, Yangian.psiNumerator, PowerSeries.coeff_mk, PowerSeries.coeff_mk, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ _ (n + 1), Finset.sum_range_succ _ n, Yangian.coeff_weightDen_self,
    Yangian.coeff_weightDen_of_lt _ _ (by omega), Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.mp hi)]]
  ring

end Weights

end RationalModules

open RationalModules

section Injective

variable {R : Type*} [CommRing R] (ε₁ ε₂ ψ : R)

/-- The number `p_{n+1}` is `(n+1) ω_n` up to an expression in the `ω_i` with `i < n`. -/
theorem highestPsi_succ_sub {ω θ : ℕ → R} (n : ℕ) (h : ∀ i < n, ω i = θ i) :
    highestPsi ε₁ ε₂ ψ ω (n + 1) - highestPsi ε₁ ε₂ ψ θ (n + 1) = (n + 1) * (ω n - θ n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have e₁ := sum_weightSeries_mul_highestPsi ε₁ ε₂ ψ ω (n + 1)
    have e₂ := sum_weightSeries_mul_highestPsi ε₁ ε₂ ψ θ (n + 1)
    have e₃ := coeff_psiNumerator_sub (-eps₃ ε₁ ε₂) ψ (lamOf ε₁ ε₂ ψ) h
    have e₄ := coeff_succ_weightSeries_sub (-eps₃ ε₁ ε₂) (ε₁ * ε₂) h
    rw [Finset.sum_range_succ', highestPsi_zero, Nat.sub_zero, Finset.sum_range_succ, Nat.sub_self,
      Yangian.HighestWeight.coeff_zero_weightSeries, one_mul] at e₁ e₂
    have e₅ : ∑ j ∈ range n, PowerSeries.coeff (n + 1 - (j + 1))
          (Yangian.weightSeries (-eps₃ ε₁ ε₂) (ε₁ * ε₂) ω) * highestPsi ε₁ ε₂ ψ ω (j + 1) =
        ∑ j ∈ range n, PowerSeries.coeff (n + 1 - (j + 1))
          (Yangian.weightSeries (-eps₃ ε₁ ε₂) (ε₁ * ε₂) θ) * highestPsi ε₁ ε₂ ψ θ (j + 1) :=
      Finset.sum_congr rfl fun j hj => by
        have hj := Finset.mem_range.mp hj
        have e := ih j hj fun i hi => h i (hi.trans hj)
        rw [h j hj, sub_self, mul_zero, sub_eq_zero] at e
        rw [e, coeff_weightSeries_congr _ _ fun i hi => h i (by omega)]
    unfold lamOf at e₁ e₂ e₃
    linear_combination e₁ - e₂ - e₅ - ψ * e₄ + e₃

variable [Algebra ℚ R]

variable {ε₁ ε₂ ψ} in
/-- If the first `m` eigenvalues `p_n` agree, then so do the first `m - 1` weights. -/
theorem weights_congr {ω θ : ℕ → R} {m : ℕ} (h : ∀ n < m, highestPsi ε₁ ε₂ ψ ω n = highestPsi ε₁ ε₂ ψ θ n) (i : ℕ) :
    i + 1 < m → ω i = θ i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    have h1 := highestPsi_succ_sub ε₁ ε₂ ψ i fun j hj => ih j hj (by omega)
    rw [h _ hi, sub_self, ← Nat.cast_succ] at h1
    exact sub_eq_zero.mp ((isUnit_natCast_of_pos (R := R) i.succ_pos).mul_right_eq_zero.mp h1.symm)

/-- **The eigenvalues of the `ψ_n` determine the weights.** -/
theorem highestPsi_injective : Function.Injective (highestPsi ε₁ ε₂ ψ) := fun _ _ h =>
  funext fun i => weights_congr (fun n _ => congrFun h n) i (Nat.lt_succ_self _)

variable {ε₁ ε₂ ψ} in
/-- The eigenvalues of the `ψ_n` determine the level and the weights. -/
theorem highestPsi_inj {χ : R} {ω θ : ℕ → R} :
    highestPsi ε₁ ε₂ ψ ω = highestPsi ε₁ ε₂ χ θ ↔ ψ = χ ∧ ω = θ := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have h0 := congrFun h 0
  rw [highestPsi_zero, highestPsi_zero] at h0
  subst h0
  exact ⟨rfl, highestPsi_injective ε₁ ε₂ ψ h⟩

end Injective

/-! ### Highest weight vectors of shifted modules and of tensor products -/

section Constructions

variable {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₂ ψ χ : R} {M N : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [VertexModule R (W1Inf R ε₁ ε₂ ψ) M] [VertexModule R (W1Inf R ε₁ ε₂ χ) N]
  {ω ω' : ℕ → R} {v : M} {w : N}

namespace RationalModules

/-- `Tʳ` raises the conformal weight by `r`. -/
theorem iter_T_mem_wt (r : ℕ) {d : ℤ} {x : W1Inf R ε₁ ε₂ ψ} (hx : x ∈ wt R ε₁ ε₂ ψ d) :
    ((T (𝕜 := R))^[r]) x ∈ wt R ε₁ ε₂ ψ (d + r) := by
  induction r with
  | zero => simpa using hx
  | succ r ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ, ← add_assoc]
    exact T_mem_wt ih

/-- If the positive modes of the generators annihilate `v` and the zero modes map `v` to multiples of `v`, then `v` is a
highest weight vector. -/
theorem exists_isHighestWeight (h : ∀ s : ℕ, (∀ n : ℤ, 0 < n → modeGen ε₁ ε₂ ψ M s n v = 0) ∧
    ∃ c : R, modeGen ε₁ ε₂ ψ M s 0 v = c • v) : ∃ ω, IsHighestWeight ε₁ ε₂ ψ M ω v := by
  choose h1 c h2 using h
  exact ⟨c, h1, h2⟩

/-- The states `z` of `W(ψ) ⊗ W(χ)` that act on `u ∈ M ⊗ N` like a state of weight `d` on a highest weight vector:
`z₍ₙ₊d₋₁₎u = 0` for `n > 0`, and `z₍d₋₁₎u` is a multiple of `u`. -/
def highestStates (d : ℤ) (u : M ⊗[R] N) : Submodule R (W1Inf R ε₁ ε₂ ψ ⊗[R] W1Inf R ε₁ ε₂ χ) where
  carrier := {z | (∀ n : ℤ, 0 < n → VertexModule.tensor.act (R := R) (n + d - 1) z u = 0) ∧
    ∃ c : R, VertexModule.tensor.act (R := R) (d - 1) z u = c • u}
  add_mem' := by
    rintro x y ⟨hx, c, hc⟩ ⟨hy, c', hc'⟩
    refine ⟨fun n hn => ?_, c + c', ?_⟩
    · rw [map_add, LinearMap.add_apply, hx n hn, hy n hn, add_zero]
    · rw [map_add, LinearMap.add_apply, hc, hc', add_smul]
  zero_mem' := ⟨fun n _ => by rw [map_zero, LinearMap.zero_apply], 0, by rw [map_zero, LinearMap.zero_apply, zero_smul]⟩
  smul_mem' := by
    rintro a x ⟨hx, c, hc⟩
    refine ⟨fun n hn => ?_, a * c, ?_⟩
    · rw [map_smul, LinearMap.smul_apply, hx n hn, smul_zero]
    · rw [map_smul, LinearMap.smul_apply, hc, smul_smul]

/-- Let `a` and `b` be states of the weights `i` and `j`. For highest weight vectors `v` and `w` the mode
`(a ⊗ b)₍ₙ₊ᵢ₊ⱼ₋₁₎` maps `v ⊗ w` to zero if `n > 0`, and to `a₍ᵢ₋₁₎v ⊗ b₍ⱼ₋₁₎w` if `n = 0`. -/
theorem tmul_mem_highestStates (hv : IsHighestWeight ε₁ ε₂ ψ M ω v) (hw : IsHighestWeight ε₁ ε₂ χ N ω' w) {i j d : ℤ}
    {a : W1Inf R ε₁ ε₂ ψ} {b : W1Inf R ε₁ ε₂ χ} (ha : a ∈ wt R ε₁ ε₂ ψ i) (hb : b ∈ wt R ε₁ ε₂ χ j) (hd : i + j = d) :
    a ⊗ₜ[R] b ∈ highestStates (R := R) d (v ⊗ₜ[R] w) := by
  obtain ⟨ha0, c, hc⟩ := hv.mode_of_wt ha
  obtain ⟨hb0, c', hc'⟩ := hw.mode_of_wt hb
  have hA : ∀ k, i - 1 < k → VertexModule.act (R := R) k a v = 0 := fun k hk => by
    have h := ha0 (k - i + 1) (by omega)
    rwa [show k - i + 1 + i - 1 = k by ring] at h
  have hB : ∀ k, j - 1 < k → VertexModule.act (R := R) k b w = 0 := fun k hk => by
    have h := hb0 (k - j + 1) (by omega)
    rwa [show k - j + 1 + j - 1 = k by ring] at h
  refine ⟨fun n hn => ?_, c * c', ?_⟩
  · rw [VertexModule.tensor_act_tmul _ a b v w (A := n + i - 1) (B := i - 1) (fun k hk => hB _ (by omega)) hA,
      Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  · rw [VertexModule.tensor_act_tmul _ a b v w (A := i - 1) (B := i - 1) (fun k hk => hB _ (by omega)) hA,
      Finset.Icc_self, Finset.sum_singleton, show d - 1 - (i - 1) - 1 = j - 1 by omega, hc, hc',
      TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, mul_comm]

/-- The image of the generator `u_{s+1}` under the coproduct acts on `v ⊗ w` like a state of weight `s + 1`. -/
theorem deltaGen_mem_highestStates (hv : IsHighestWeight ε₁ ε₂ ψ M ω v) (hw : IsHighestWeight ε₁ ε₂ χ N ω' w) (s : ℕ) :
    deltaGen ε₁ ε₂ ψ χ s ∈ highestStates (R := R) (s + 1) (v ⊗ₜ[R] w) := by
  unfold deltaGen
  refine add_mem (add_mem ?_ (sum_mem fun r hr => Submodule.smul_mem _ _ ?_))
    (sum_mem fun a ha => sum_mem fun r hr => Submodule.smul_mem _ _ ?_)
  · exact tmul_mem_highestStates hv hw (gen_mem_wt s) vac_mem_wt (add_zero _)
  · have := Finset.mem_range.mp hr
    exact tmul_mem_highestStates hv hw vac_mem_wt (iter_T_mem_wt r (gen_mem_wt _)) (by omega)
  · have := Finset.mem_range.mp ha
    have := Finset.mem_range.mp hr
    exact tmul_mem_highestStates hv hw (gen_mem_wt a) (iter_T_mem_wt r (gen_mem_wt _)) (by omega)

end RationalModules

/-- **A highest weight vector is also a highest weight vector of the shifted module**, in general with other weights. -/
theorem IsHighestWeight.shift (hv : IsHighestWeight ε₁ ε₂ ψ M ω v) (p : R) :
    letI := shiftModule ε₁ ε₂ ψ M p
    ∃ ω' : ℕ → R, IsHighestWeight ε₁ ε₂ ψ M ω' v := by
  have h (s : ℕ) := shift_highest ε₁ ε₂ ψ p (fun d x hx => hv.mode_of_wt hx) _ _ (gen_mem_wt s)
  simp only [← add_assoc, add_sub_cancel_right] at h
  let := shiftModule ε₁ ε₂ ψ M p
  refine exists_isHighestWeight fun s => ⟨(h s).1, ?_⟩
  rw [modeGen, zero_add]
  exact (h s).2

/-- **The tensor product of two highest weight vectors is a highest weight vector** of the module `M ⊗ N` of level
`ψ + χ`, on which the algebra acts through its coproduct. -/
theorem IsHighestWeight.tensor (hv : IsHighestWeight ε₁ ε₂ ψ M ω v) (hw : IsHighestWeight ε₁ ε₂ χ N ω' w) :
    letI := tensorModule ε₁ ε₂ ψ χ M N
    ∃ ω'' : ℕ → R, IsHighestWeight ε₁ ε₂ (ψ + χ) (M ⊗[R] N) ω'' (v ⊗ₜ[R] w) := by
  let := tensorModule ε₁ ε₂ ψ χ M N
  refine exists_isHighestWeight fun s => ?_
  have h (n : ℤ) : modeGen ε₁ ε₂ (ψ + χ) (M ⊗[R] N) s n (v ⊗ₜ w) =
      VertexModule.tensor.act (R := R) (n + (s + 1) - 1) (deltaGen ε₁ ε₂ ψ χ s) (v ⊗ₜ[R] w) := by
    rw [← coprod_gen, ← add_assoc, add_sub_cancel_right]
    rfl
  obtain ⟨h1, c, hc⟩ := deltaGen_mem_highestStates hv hw s
  exact ⟨fun n hn => (h n).trans (h1 n hn), c, by rw [h, zero_add]; exact hc⟩

end Constructions

/-! ### Products of linear factors -/

namespace RationalModules

section Products

open PowerSeries (C X)

variable {R : Type*} [CommRing R] {c : R} {p q : ℕ → R} {l l' : List (R × R)}

/-- The function `ψ(u) = 1 + c ∑_n p_n u^{-n-1}` is `∏ᵢ (u - aᵢ)/(u - bᵢ)`, where `l` is the list of the pairs
`(aᵢ, bᵢ)`. In terms of `y = u⁻¹` the factors are `1 - aᵢy` and `1 - bᵢy`. A zero may cancel a pole. -/
def HasZerosPoles (c : R) (p : ℕ → R) (l : List (R × R)) : Prop :=
  (l.map fun x => 1 - C x.2 * X).prod * Yangian.psiSeries c p = (l.map fun x => 1 - C x.1 * X).prod

/-- The function `(u + cχ)/u`. -/
theorem hasZerosPoles_ite (c χ : R) : HasZerosPoles c (fun n => if n = 0 then χ else 0) [(-(c * χ), 0)] := by
  have h : PowerSeries.mk (fun n => if n = 0 then χ else 0) = C χ := by
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_C]
  rw [HasZerosPoles, Yangian.psiSeries, h, List.map_singleton, List.map_singleton, List.prod_singleton,
    List.prod_singleton, map_zero, map_neg, map_mul]
  ring

/-- The product of two functions. -/
theorem HasZerosPoles.mulSeq (hp : HasZerosPoles c p l) (hq : HasZerosPoles c q l') :
    HasZerosPoles c (Yangian.mulSeq c p q) (l ++ l') := by
  rw [HasZerosPoles, Yangian.series_mulSeq, List.map_append, List.map_append, List.prod_append, List.prod_append, ← hp,
    ← hq]
  ring

/-- The function `ψ(u - a)`. This is `one_add_shift_series_of_prod` for lists. -/
theorem HasZerosPoles.shiftSeq (h : HasZerosPoles c p l) (a : R) :
    HasZerosPoles c (Yangian.shiftSeq a p) (l.map fun x => (x.1 + a, x.2 + a)) := by
  rw [HasZerosPoles, ← Fin.prod_univ_fun_getElem, ← Fin.prod_univ_fun_getElem, mul_comm] at h
  rw [HasZerosPoles, List.map_map, List.map_map, ← Fin.prod_univ_fun_getElem, ← Fin.prod_univ_fun_getElem, mul_comm]
  exact one_add_shift_series_of_prod a Finset.univ (fun i : Fin l.length => l[i.1].2) (fun i => l[i.1].1) c p h

end Products

section Field

open Polynomial
open scoped PowerSeries

variable {K : Type*} [Field K] {c : K} {p q : ℕ → K} {l : List (K × K)}

/-- Let `c ≠ 0`. The function `ψ(u)` determines the sequence `p`. -/
theorem HasZerosPoles.unique (hc : c ≠ 0) (hp : HasZerosPoles c p l) (hq : HasZerosPoles c q l) : p = q := by
  have h0 : (l.map fun x => 1 - PowerSeries.C x.2 * PowerSeries.X).prod ≠ 0 := by
    refine List.prod_ne_zero fun h => ?_
    obtain ⟨x, -, hx⟩ := List.mem_map.mp h
    have h1 := congrArg (PowerSeries.coeff 0) hx
    simp at h1
  have h1 := add_left_cancel (mul_left_cancel₀ h0 (hp.trans hq.symm))
  have h2 : PowerSeries.C c ≠ (0 : K⟦X⟧) := by simpa using hc
  funext n
  simpa using congrArg (PowerSeries.coeff (n + 1)) (mul_left_cancel₀ h2 h1)

/-- `∏ᵢ (u - aᵢ) = uⁿ ∏ᵢ (1 - aᵢy)` for `u = y⁻¹`, where `n` is the number of factors. -/
theorem atInfinity_prod {ι : Type*} (l : List ι) (a : ι → K) :
    Yangian.atInfinity (l.map fun i => X - C (a i)).prod = HahnSeries.single (-1) 1 ^ l.length *
      HahnSeries.ofPowerSeries ℤ K (l.map fun i => 1 - PowerSeries.C (a i) * PowerSeries.X).prod := by
  have h1 : HahnSeries.single (-1) 1 * HahnSeries.single 1 1 = (1 : HahnSeries ℤ K) := by
    rw [HahnSeries.single_mul_single, neg_add_cancel, one_mul]
    rfl
  have h2 : ∀ a : K, Yangian.atInfinity (X - C a) = HahnSeries.single (-1) 1 *
      HahnSeries.ofPowerSeries ℤ K (1 - PowerSeries.C a * PowerSeries.X) := fun a => by
    have hX : Yangian.atInfinity (X : K[X]) = HahnSeries.single (-1) 1 := eval₂_X _ _
    have hC : Yangian.atInfinity (C a) = HahnSeries.C a := eval₂_C _ _
    rw [map_sub, hX, hC, map_sub, map_one (HahnSeries.ofPowerSeries ℤ K), map_mul, HahnSeries.ofPowerSeries_C,
      HahnSeries.ofPowerSeries_X]
    linear_combination HahnSeries.C a * h1
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, map_mul, map_mul, ih, h2, List.length_cons,
      pow_succ]
    ring

/-- In terms of polynomials in `u` the definition says `∏ᵢ (u - bᵢ) ψ(u) = ∏ᵢ (u - aᵢ)`. -/
theorem hasZerosPoles_iff : HasZerosPoles c p l ↔ Yangian.atInfinity (l.map fun x => X - C x.2).prod *
    (1 + HahnSeries.C c * Yangian.momentSeries p) = Yangian.atInfinity (l.map fun x => X - C x.1).prod := by
  have h : (HahnSeries.single (-1) 1 : HahnSeries ℤ K) ^ l.length ≠ 0 :=
    pow_ne_zero _ (HahnSeries.single_ne_zero one_ne_zero)
  rw [atInfinity_prod, atInfinity_prod, Yangian.one_add_momentSeries, mul_assoc, mul_right_inj' h, ← map_mul,
    HahnSeries.ofPowerSeries_injective.eq_iff, HasZerosPoles]

/-- A product of `n` factors `u - bᵢ` is a monic polynomial of degree `n`. -/
theorem monic_prod_and_natDegree {ι : Type*} (l : List ι) (b : ι → K) :
    (l.map fun i => X - C (b i)).prod.Monic ∧ (l.map fun i => X - C (b i)).prod.natDegree = l.length := by
  have h1 := monic_multisetProd_X_sub_C (l.map b : Multiset K)
  have h2 := natDegree_multiset_prod_X_sub_C_eq_card (l.map b : Multiset K)
  rw [Multiset.map_coe, Multiset.prod_coe, List.map_map] at h1 h2
  exact ⟨h1, h2.trans (by simp)⟩

/-- Let `c ≠ 0`. If `ψ(u)` is a product of `n` factors `(u - aᵢ)/(u - bᵢ)`, then the radical of the Hankel form of `p`
is not zero, and the quotient of `K[X]` by it has dimension at most `n`. -/
theorem HasZerosPoles.finrank_le (hc : c ≠ 0) (h : HasZerosPoles c p l) : Yangian.hankelIdeal p ≠ ⊥ ∧
    Module.finrank K (K[X] ⧸ Yangian.hankelIdeal p) ≤ l.length := by
  obtain ⟨hB, hn⟩ := monic_prod_and_natDegree l Prod.snd
  have h1 : (l.map fun x => X - C x.2).prod ∈ Yangian.hankelIdeal p := by
    refine Yangian.mem_hankelIdeal_iff_exists.mpr
      ⟨C c⁻¹ * ((l.map fun x => X - C x.1).prod - (l.map fun x => X - C x.2).prod), ?_⟩
    have h2 : Yangian.atInfinity (C c⁻¹) = HahnSeries.C c⁻¹ := eval₂_C _ _
    have h3 : HahnSeries.C c⁻¹ * HahnSeries.C c = (1 : HahnSeries ℤ K) := by
      rw [← map_mul, inv_mul_cancel₀ hc, map_one]
    rw [map_mul, map_sub, ← hasZerosPoles_iff.mp h, h2]
    linear_combination (-(Yangian.atInfinity (l.map fun x => X - C x.2).prod * Yangian.momentSeries p)) * h3
  have h4 : Yangian.hankelIdeal p ≠ ⊥ := fun h0 => hB.ne_zero (by rwa [h0, Ideal.mem_bot] at h1)
  obtain ⟨D, -, hD⟩ := Yangian.exists_monic_hankelIdeal_eq_span h4
  rw [hD, Ideal.mem_span_singleton] at h1
  exact ⟨h4, by rw [Yangian.finrank_quotient hD, ← hn]; exact natDegree_le_of_dvd h1 hB.ne_zero⟩

/-- Two monic polynomials of the same degree over an algebraically closed field, as products of linear factors. -/
theorem exists_list_prod [IsAlgClosed K] {A B : K[X]} (hA : A.Monic) (hB : B.Monic) (h : A.natDegree = B.natDegree) :
    ∃ l : List (K × K), (l.map fun x => X - C x.1).prod = A ∧ (l.map fun x => X - C x.2).prod = B := by
  have h1 : ∀ {P : K[X]}, P.Monic → (P.roots.toList.map fun a => X - C a).prod = P := fun {P} hP => by
    rw [Multiset.prod_map_toList, ← (IsAlgClosed.splits P).eq_prod_roots_of_monic hP]
  have e : A.roots.toList.length = B.roots.toList.length := by
    rw [Multiset.length_toList, Multiset.length_toList, ← (IsAlgClosed.splits A).natDegree_eq_card_roots, h,
      (IsAlgClosed.splits B).natDegree_eq_card_roots]
  refine ⟨A.roots.toList.zip B.roots.toList, ?_, ?_⟩
  · conv_rhs => rw [← h1 hA, ← List.map_fst_zip e.le, List.map_map]
    rfl
  · conv_rhs => rw [← h1 hB, ← List.map_snd_zip e.ge, List.map_map]
    rfl

/-- Let `K` be algebraically closed and `c ≠ 0`. If the Hankel form of `p` has a nonzero radical, that is if
`ψ(u) = 1 + c ∑_n p_n u^{-n-1}` is rational, then `ψ(u) = ∏ᵢ (u - aᵢ)/(u - bᵢ)` in lowest terms. -/
theorem exists_hasZerosPoles [IsAlgClosed K] (hc : c ≠ 0) (h : Yangian.hankelIdeal p ≠ ⊥) :
    ∃ l : List (K × K), HasZerosPoles c p l ∧
      IsCoprime (l.map fun x => X - C x.1).prod (l.map fun x => X - C x.2).prod := by
  obtain ⟨D, hD, -, h1, h2, h3, -⟩ := Yangian.exists_lowest_terms h
  have hN : (C c * Yangian.hankelNumerator p D).degree < D.degree := (degree_C_mul hc).trans_lt h2
  obtain ⟨l, hA, hB⟩ := exists_list_prod (hD.add_of_left hN) hD (natDegree_add_eq_left_of_degree_lt hN)
  refine ⟨l, hasZerosPoles_iff.mpr ?_, ?_⟩
  · have h4 : Yangian.atInfinity (C c) = HahnSeries.C c := eval₂_C _ _
    rw [hA, hB, map_add, map_mul, h4, ← h1]
    ring
  · rw [hA, hB]
    simpa using ((isCoprime_mul_unit_left_left (isUnit_C.mpr hc.isUnit) _ _).mpr h3).mul_add_left_left 1

end Field

/-- Over a field the tensor product of two nonzero vectors is not zero. -/
theorem tmul_ne_zero {K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] {v : M}
    {w : N} (hv : v ≠ 0) (hw : w ≠ 0) : v ⊗ₜ[K] w ≠ 0 := by
  have h1 : LinearIndependent K fun _ : Unit => v := linearIndependent_unique_iff.mpr hv
  have h2 : LinearIndependent K fun _ : Unit => w := linearIndependent_unique_iff.mpr hw
  exact (h1.tmul_of_flat_left h2).ne_zero ((), ())

end RationalModules

/-! ### Modules with a highest weight vector -/

universe u

variable {K : Type u} [Field K] [Algebra ℚ K]

/-- A module of `W_{1+∞}` of level `ψ` over a field `K`, together with a nonzero highest weight vector and its weights.
The vector need not generate the module. -/
structure PointedModule (ε₁ ε₂ ψ : K) where
  /-- The space of the module. -/
  carrier : Type u
  [isAddCommGroup : AddCommGroup carrier]
  [isModule : Module K carrier]
  [isVertexModule : VertexModule K (W1Inf K ε₁ ε₂ ψ) carrier]
  /-- The highest weight vector. -/
  vector : carrier
  /-- The weights of the highest weight vector. -/
  weights : ℕ → K
  vector_ne_zero : vector ≠ 0
  isHighestWeight : IsHighestWeight ε₁ ε₂ ψ carrier weights vector

namespace PointedModule

attribute [instance] isAddCommGroup isModule isVertexModule

variable {ε₁ ε₂ ψ χ : K}

/-- The eigenvalues `p_n` of the generators `ψ_n` of the affine Yangian on the highest weight vector
(`yangianPsi_vector`). They determine the function `ψ(u) = 1 + σ₃ ∑_n p_n u^{-n-1}`. -/
def psi (P : PointedModule ε₁ ε₂ ψ) : ℕ → K := highestPsi ε₁ ε₂ ψ P.weights

/-- `ψ_n v = p_n v` for the highest weight vector `v`. -/
theorem yangianPsi_vector (P : PointedModule ε₁ ε₂ ψ) (n : ℕ) :
    yangianPsi ε₁ ε₂ ψ P.carrier n P.vector = P.psi n • P.vector :=
  P.isHighestWeight.yangianPsi_apply n

/-- The weights are determined by the highest weight vector `v`, because `v ≠ 0`. -/
theorem weights_eq (P : PointedModule ε₁ ε₂ ψ) {ω : ℕ → K}
    (h : IsHighestWeight ε₁ ε₂ ψ P.carrier ω P.vector) : P.weights = ω :=
  P.isHighestWeight.weights_unique h P.vector_ne_zero

/-- The equations `ψ_n v = p_n v` determine the numbers `p_n`, because `v ≠ 0`. -/
theorem psi_eq (P : PointedModule ε₁ ε₂ ψ) {p : ℕ → K}
    (h : ∀ n, yangianPsi ε₁ ε₂ ψ P.carrier n P.vector = p n • P.vector) : P.psi = p :=
  funext fun n => smul_left_injective K P.vector_ne_zero ((P.yangianPsi_vector n).symm.trans (h n))

variable (ε₁ ε₂ χ) in
/-- **The vacuum module of level `χ`**: the vertex algebra as a module over itself, with the vacuum. -/
def vacuum : PointedModule ε₁ ε₂ χ where
  carrier := W1Inf K ε₁ ε₂ χ
  isVertexModule := VertexModule.adjoint K (W1Inf K ε₁ ε₂ χ)
  vector := vac (𝕜 := K)
  weights := 0
  vector_ne_zero h := by
    have h1 := congrArg (vacCoeff K ε₁ ε₂ χ) h
    rw [vacCoeff_vac, map_zero] at h1
    exact one_ne_zero h1
  isHighestWeight := isHighestWeight_vac ε₁ ε₂ χ

/-- **The shifted module**: the same space with the action `shiftModule`, and the same vector. -/
def shift (P : PointedModule ε₁ ε₂ ψ) (p : K) : PointedModule ε₁ ε₂ ψ where
  carrier := P.carrier
  isVertexModule := shiftModule ε₁ ε₂ ψ P.carrier p
  vector := P.vector
  weights := (P.isHighestWeight.shift p).choose
  vector_ne_zero := P.vector_ne_zero
  isHighestWeight := (P.isHighestWeight.shift p).choose_spec

/-- **The tensor product** with the action `tensorModule`, and with the tensor product of the two vectors. -/
def tensor (P : PointedModule ε₁ ε₂ ψ) (Q : PointedModule ε₁ ε₂ χ) : PointedModule ε₁ ε₂ (ψ + χ) where
  carrier := P.carrier ⊗[K] Q.carrier
  isVertexModule := tensorModule ε₁ ε₂ ψ χ P.carrier Q.carrier
  vector := P.vector ⊗ₜ Q.vector
  weights := (P.isHighestWeight.tensor Q.isHighestWeight).choose
  vector_ne_zero := tmul_ne_zero P.vector_ne_zero Q.vector_ne_zero
  isHighestWeight := (P.isHighestWeight.tensor Q.isHighestWeight).choose_spec

/-- The function of the vacuum module of level `χ` is `ψ(u) = (u + σ₃χ)/u`: the eigenvalues are `p₀ = χ` and `p_n = 0`
for `n ≥ 1`. -/
theorem psi_vacuum (n : ℕ) : (vacuum ε₁ ε₂ χ).psi n = if n = 0 then χ else 0 := highestPsi_vac ε₁ ε₂ χ n

/-- The function of the shifted module is `ψ_P(u - p)`. -/
theorem psi_shift (P : PointedModule ε₁ ε₂ ψ) (p : K) : (P.shift p).psi = Yangian.shiftSeq p P.psi :=
  psi_eq _ fun n => shift_yangianPsi_apply ε₁ ε₂ ψ p P.yangianPsi_vector n

/-- The function of the tensor product is `ψ_P(u) ψ_Q(u + σ₃ψ)`, where `ψ` is the level of `P`. -/
theorem psi_tensor (P : PointedModule ε₁ ε₂ ψ) (Q : PointedModule ε₁ ε₂ χ) :
    (P.tensor Q).psi = Yangian.mulSeq (sigma₃ ε₁ ε₂) P.psi (Yangian.shiftSeq (-(sigma₃ ε₁ ε₂ * ψ)) Q.psi) := by
  obtain ⟨τ, hτ⟩ := P.isHighestWeight.exists_yangianT
  obtain ⟨τ', hτ'⟩ := Q.isHighestWeight.exists_yangianT
  obtain ⟨h, hh⟩ := (Q.isHighestWeight.mode_of_wt (stress_mem_wt ε₁ ε₂ χ)).2
  exact psi_eq _ fun n => yangianPsi_tmul (fun m => P.isHighestWeight.modeJ_of_pos (by omega))
    P.isHighestWeight.modeJ_zero hτ P.yangianPsi_vector (fun m => Q.isHighestWeight.modeJ_of_pos (by omega))
    Q.isHighestWeight.modeJ_zero hτ' hh Q.yangianPsi_vector n

/-! ### Tensor products of shifted vacuum modules -/

/-- The level `∑ᵢ (bᵢ - aᵢ)/σ₃` of the module `vacuumTensor ε₁ ε₂ s l` for the list `l` of the pairs `(aᵢ, bᵢ)`. -/
def vacuumTensorLevel (ε₁ ε₂ : K) (l : List (K × K)) : K := (l.map fun x => (x.2 - x.1) / sigma₃ ε₁ ε₂).sum

/-- **The tensor product of shifted vacuum modules with given zeros and poles of `ψ(u)`.** Let `l` be the list of the
pairs `(a₁, b₁), …, (aₙ, bₙ)`. The module is `V₁ ⊗ (V₂ ⊗ (⋯ ⊗ (Vₙ ⊗ V₀)))`, where `Vᵢ` is the vacuum module of level
`(bᵢ - aᵢ)/σ₃`, shifted by `bᵢ + s + ∑_{j<i} (bⱼ - aⱼ)`, and `V₀` is the vacuum module of level zero. The highest weight
vector is the tensor product of the vacua. The function of this module is `ψ(u) = ∏ᵢ (u - aᵢ - s)/(u - bᵢ - s)`
(`prod_mul_psi_vacuumTensor`). The sums in the shifts compensate for the shift of the second factor in `psi_tensor`. If
`σ₃ ≠ 0`, then every choice of the levels and of the shifts of `V₁, …, Vₙ` comes from a list `l`. -/
def vacuumTensor (ε₁ ε₂ : K) : (s : K) → (l : List (K × K)) → PointedModule ε₁ ε₂ (vacuumTensorLevel ε₁ ε₂ l)
  | _, [] => vacuum ε₁ ε₂ 0
  | s, x :: l => ((vacuum ε₁ ε₂ ((x.2 - x.1) / sigma₃ ε₁ ε₂)).shift (x.2 + s)).tensor
      (vacuumTensor ε₁ ε₂ (s + (x.2 - x.1)) l)

/-- **Finite tensor products of shifted vacuum modules**, with any bracketing: the smallest class of modules with a
highest weight vector that contains the vacuum modules of all levels and is closed under shifts and tensor products. -/
inductive IsVacuumTensor : {ψ : K} → PointedModule ε₁ ε₂ ψ → Prop
  | vacuum (χ : K) : IsVacuumTensor (vacuum ε₁ ε₂ χ)
  | shift {ψ : K} {P : PointedModule ε₁ ε₂ ψ} (hP : IsVacuumTensor P) (p : K) : IsVacuumTensor (P.shift p)
  | tensor {ψ χ : K} {P : PointedModule ε₁ ε₂ ψ} {Q : PointedModule ε₁ ε₂ χ} (hP : IsVacuumTensor P)
      (hQ : IsVacuumTensor Q) : IsVacuumTensor (P.tensor Q)

/-- The modules `vacuumTensor ε₁ ε₂ s l` are finite tensor products of shifted vacuum modules. -/
theorem isVacuumTensor_vacuumTensor (s : K) (l : List (K × K)) : (vacuumTensor ε₁ ε₂ s l).IsVacuumTensor := by
  induction l generalizing s with
  | nil => exact .vacuum 0
  | cons x l ih => exact .tensor (.shift (.vacuum _) _) (ih _)

end PointedModule

open PointedModule

namespace RationalModules

variable {ε₁ ε₂ ψ : K}

/-- The eigenvalues for a list with one pair more. -/
theorem psi_vacuumTensor_cons (s : K) (x : K × K) (l : List (K × K)) :
    (vacuumTensor ε₁ ε₂ s (x :: l)).psi = Yangian.mulSeq (sigma₃ ε₁ ε₂)
      (Yangian.shiftSeq (x.2 + s) (vacuum ε₁ ε₂ ((x.2 - x.1) / sigma₃ ε₁ ε₂)).psi)
      (Yangian.shiftSeq (-(sigma₃ ε₁ ε₂ * ((x.2 - x.1) / sigma₃ ε₁ ε₂)))
        (vacuumTensor ε₁ ε₂ (s + (x.2 - x.1)) l).psi) := by
  rw [← psi_shift]
  exact psi_tensor _ _

/-- The zeros and the poles of the function of `vacuumTensor ε₁ ε₂ s l`. -/
theorem hasZerosPoles_vacuumTensor (hσ : sigma₃ ε₁ ε₂ ≠ 0) (s : K) (l : List (K × K)) :
    HasZerosPoles (sigma₃ ε₁ ε₂) (vacuumTensor ε₁ ε₂ s l).psi (l.map fun x => (x.1 + s, x.2 + s)) := by
  induction l generalizing s with
  | nil =>
    have h : (vacuumTensor ε₁ ε₂ s []).psi = 0 := funext fun n => (psi_vacuum n).trans (ite_self _)
    have h0 : PowerSeries.mk (0 : ℕ → K) = 0 := rfl
    rw [h, HasZerosPoles, Yangian.psiSeries, h0, mul_zero, mul_zero, add_zero, mul_one]
    rfl
  | cons x l ih =>
    have e : sigma₃ ε₁ ε₂ * ((x.2 - x.1) / sigma₃ ε₁ ε₂) = x.2 - x.1 := mul_div_cancel₀ _ hσ
    have h1 := (hasZerosPoles_ite (sigma₃ ε₁ ε₂) ((x.2 - x.1) / sigma₃ ε₁ ε₂)).shiftSeq (x.2 + s)
    have h2 := (ih (s + (x.2 - x.1))).shiftSeq (-(sigma₃ ε₁ ε₂ * ((x.2 - x.1) / sigma₃ ε₁ ε₂)))
    rw [psi_vacuumTensor_cons, funext psi_vacuum]
    convert h1.mulSeq h2 using 1
    rw [e, List.map_singleton, List.singleton_append, List.map_cons, List.map_map]
    congr 1
    · ext <;> dsimp only <;> ring
    · refine List.map_congr_left fun y _ => ?_
      ext <;> dsimp only [Function.comp_apply] <;> ring

/-- For every finite tensor product of shifted vacuum modules `ψ(u)` is a product of factors `(u - aᵢ)/(u - bᵢ)`. -/
theorem exists_hasZerosPoles_of_isVacuumTensor {P : PointedModule ε₁ ε₂ ψ} (hP : P.IsVacuumTensor) :
    ∃ l, HasZerosPoles (sigma₃ ε₁ ε₂) P.psi l := by
  induction hP with
  | vacuum χ => exact ⟨_, by rw [funext psi_vacuum]; exact hasZerosPoles_ite _ _⟩
  | shift _ p ih =>
    obtain ⟨l, hl⟩ := ih
    exact ⟨_, by rw [psi_shift]; exact hl.shiftSeq p⟩
  | tensor _ _ ihP ihQ =>
    obtain ⟨l, hl⟩ := ihP
    obtain ⟨l', hl'⟩ := ihQ
    exact ⟨_, by rw [psi_tensor]; exact hl.mulSeq (hl'.shiftSeq _)⟩

end RationalModules

open PowerSeries (C X) in
/-- **The zeros and the poles of `ψ(u)`** for the module `vacuumTensor ε₁ ε₂ s l` are the numbers `aᵢ + s` and `bᵢ + s`:
`ψ(u) = ∏ᵢ (u - aᵢ - s)/(u - bᵢ - s)`. The statement is an identity of power series in `y = u⁻¹`. -/
theorem PointedModule.prod_mul_psi_vacuumTensor {ε₁ ε₂ : K} (hσ : sigma₃ ε₁ ε₂ ≠ 0) (s : K) (l : List (K × K)) :
    (l.map fun x => 1 - C (x.2 + s) * X).prod * Yangian.psiSeries (sigma₃ ε₁ ε₂) (vacuumTensor ε₁ ε₂ s l).psi =
      (l.map fun x => 1 - C (x.1 + s) * X).prod := by
  have h := hasZerosPoles_vacuumTensor hσ s l
  rwa [HasZerosPoles, List.map_map, List.map_map] at h

/-! ### The highest weights with a finite dimensional level one -/

section Classification

open Polynomial
open scoped PowerSeries

variable {ε₁ ε₂ ψ : K} {ω : ℕ → K}

/-- **Rational functions belong to tensor products of shifted vacuum modules.** Let `K` be algebraically closed and
`σ₃ ≠ 0`. Let `ψ` be a level and `ω` weights such that `ψ(u) = 1 + σ₃ ∑_n p_n u^{-n-1}` is a rational function, where
`p_n = highestPsi ε₁ ε₂ ψ ω n`. Then there is a list `l` such that the tensor product `vacuumTensor ε₁ ε₂ 0 l` of
shifted vacuum modules has the level `ψ` and the weights `ω`. The number of pairs in `l` can be chosen as the degree of
the denominator `B` of `ψ(u) = A(u)/B(u)` in lowest terms. -/
theorem exists_vacuumTensor_of_rational [IsAlgClosed K] (hσ : sigma₃ ε₁ ε₂ ≠ 0)
    (h : Yangian.IsRational (Yangian.psiSeries (sigma₃ ε₁ ε₂) (highestPsi ε₁ ε₂ ψ ω))) :
    ∃ l : List (K × K), vacuumTensorLevel ε₁ ε₂ l = ψ ∧ (vacuumTensor ε₁ ε₂ 0 l).weights = ω ∧
      ∃ A B : K[X], l.length = B.natDegree ∧ IsCoprime A B ∧ Yangian.atInfinity B *
        (1 + HahnSeries.C (sigma₃ ε₁ ε₂) * Yangian.momentSeries (highestPsi ε₁ ε₂ ψ ω)) = Yangian.atInfinity A := by
  obtain ⟨l, hl, hAB⟩ := exists_hasZerosPoles hσ ((Yangian.hankelIdeal_ne_bot_iff_rational_one_add hσ).mpr h)
  have h1 := hasZerosPoles_vacuumTensor hσ 0 l
  simp only [add_zero, List.map_id'] at h1
  obtain ⟨h2, h3⟩ := highestPsi_inj.mp (h1.unique hσ hl)
  exact ⟨l, h2, h3, _, _, (monic_prod_and_natDegree l Prod.snd).2.symm, hAB, hasZerosPoles_iff.mp hl⟩

variable {M : Type*} [AddCommGroup M] [Module K M] [VertexModule K (W1Inf K ε₁ ε₂ ψ) M] {v : M}

/-- If the function `ψ(u)` of a highest weight vector is a product of `n` factors `(u - aᵢ)/(u - bᵢ)`, then the space of
level one modulo null vectors has dimension at most `n`. -/
theorem RationalModules.HasZerosPoles.levelOne_bound (hσ : sigma₃ ε₁ ε₂ ≠ 0) (hv0 : v ≠ 0)
    (hv : IsHighestWeight ε₁ ε₂ ψ M ω v) {l : List (K × K)}
    (h : HasZerosPoles (sigma₃ ε₁ ε₂) (highestPsi ε₁ ε₂ ψ ω) l) :
    FiniteDimensional K (levelOne ε₁ ε₂ ψ M v ⧸ levelOneNull ε₁ ε₂ ψ M v) ∧
      Module.finrank K (levelOne ε₁ ε₂ ψ M v ⧸ levelOneNull ε₁ ε₂ ψ M v) ≤ l.length := by
  obtain ⟨h1, h2⟩ := h.finrank_le hσ
  exact ⟨(Module.Finite.equiv_iff (levelOneEquiv hv0 hv)).mpr (Yangian.finiteDimensional_quotient_iff.mpr h1),
    (levelOneEquiv hv0 hv).finrank_eq.trans_le h2⟩

/-- **The number of factors.** Let `K` be algebraically closed, `σ₃ ≠ 0`, and let `v ≠ 0` be a highest weight vector of
level `ψ` with the weights `ω`. If the space of level one modulo null vectors has finite dimension `n`, then there is a
tensor product `vacuumTensor ε₁ ε₂ 0 l` of shifted vacuum modules of level `ψ` with the weights `ω`, where the list `l`
has length `n`. By `finrank_levelOne_le_length` there is no shorter list. -/
theorem exists_vacuumTensor_length_eq_finrank [IsAlgClosed K] (hσ : sigma₃ ε₁ ε₂ ≠ 0) (hv0 : v ≠ 0)
    (hv : IsHighestWeight ε₁ ε₂ ψ M ω v)
    (hfin : FiniteDimensional K (levelOne ε₁ ε₂ ψ M v ⧸ levelOneNull ε₁ ε₂ ψ M v)) :
    ∃ l : List (K × K), vacuumTensorLevel ε₁ ε₂ l = ψ ∧ (vacuumTensor ε₁ ε₂ 0 l).weights = ω ∧
      l.length = Module.finrank K (levelOne ε₁ ε₂ ψ M v ⧸ levelOneNull ε₁ ε₂ ψ M v) := by
  obtain ⟨l, h1, h2, A, B, h3, hAB, h4⟩ :=
    exists_vacuumTensor_of_rational hσ ((levelOne_finiteDimensional_iff hσ hv0 hv).mp hfin)
  exact ⟨l, h1, h2, h3.trans (finrank_levelOne hσ hv0 hv h4 hAB).symm⟩

/-- If a tensor product `vacuumTensor ε₁ ε₂ 0 l` of shifted vacuum modules has the level `ψ` and the weights `ω` of `v`,
then the length of the list `l` is at least the dimension of the space of level one of `v` modulo null vectors. -/
theorem finrank_levelOne_le_length (hσ : sigma₃ ε₁ ε₂ ≠ 0) (hv0 : v ≠ 0) (hv : IsHighestWeight ε₁ ε₂ ψ M ω v)
    {l : List (K × K)} (h1 : vacuumTensorLevel ε₁ ε₂ l = ψ) (h2 : (vacuumTensor ε₁ ε₂ 0 l).weights = ω) :
    Module.finrank K (levelOne ε₁ ε₂ ψ M v ⧸ levelOneNull ε₁ ε₂ ψ M v) ≤ l.length := by
  subst h1 h2
  exact ((hasZerosPoles_vacuumTensor hσ 0 l).levelOne_bound hσ hv0 hv).2.trans_eq (List.length_map _)

/-- **The highest weights with a finite dimensional level one.** Let `K` be algebraically closed of characteristic zero,
`σ₃ ≠ 0`, and let `v ≠ 0` be a highest weight vector of level `ψ` with the weights `ω`. The space of level one modulo
null vectors is finite dimensional if and only if there is a list `l` such that the tensor product
`vacuumTensor ε₁ ε₂ 0 l` of vacuum modules with shifted momentum has the level `ψ` and the weights `ω`. -/
theorem levelOne_finiteDimensional_iff_exists_vacuumTensor [IsAlgClosed K] (hσ : sigma₃ ε₁ ε₂ ≠ 0) (hv0 : v ≠ 0)
    (hv : IsHighestWeight ε₁ ε₂ ψ M ω v) :
    FiniteDimensional K (levelOne ε₁ ε₂ ψ M v ⧸ levelOneNull ε₁ ε₂ ψ M v) ↔
      ∃ l : List (K × K), vacuumTensorLevel ε₁ ε₂ l = ψ ∧ (vacuumTensor ε₁ ε₂ 0 l).weights = ω := by
  refine ⟨fun hfin => ?_, ?_⟩
  · obtain ⟨l, h1, h2, -⟩ := exists_vacuumTensor_length_eq_finrank hσ hv0 hv hfin
    exact ⟨l, h1, h2⟩
  · rintro ⟨l, rfl, rfl⟩
    exact ((hasZerosPoles_vacuumTensor hσ 0 l).levelOne_bound hσ hv0 hv).1

/-- The same theorem for arbitrary finite tensor products of shifted vacuum modules: the space of level one modulo null
vectors is finite dimensional if and only if `ω` are the weights of a module of level `ψ` that is obtained from vacuum
modules by shifts and tensor products. -/
theorem levelOne_finiteDimensional_iff_isVacuumTensor [IsAlgClosed K] (hσ : sigma₃ ε₁ ε₂ ≠ 0) (hv0 : v ≠ 0)
    (hv : IsHighestWeight ε₁ ε₂ ψ M ω v) :
    FiniteDimensional K (levelOne ε₁ ε₂ ψ M v ⧸ levelOneNull ε₁ ε₂ ψ M v) ↔
      ∃ P : PointedModule ε₁ ε₂ ψ, P.IsVacuumTensor ∧ P.weights = ω := by
  rw [levelOne_finiteDimensional_iff_exists_vacuumTensor hσ hv0 hv]
  refine ⟨?_, ?_⟩
  · rintro ⟨l, rfl, h⟩
    exact ⟨_, isVacuumTensor_vacuumTensor 0 l, h⟩
  · rintro ⟨P, hP, rfl⟩
    obtain ⟨l, hl⟩ := exists_hasZerosPoles_of_isVacuumTensor hP
    exact (levelOne_finiteDimensional_iff_exists_vacuumTensor hσ hv0 hv).mp (hl.levelOne_bound hσ hv0 hv).1

end Classification

end W1Infinity.W1Inf
