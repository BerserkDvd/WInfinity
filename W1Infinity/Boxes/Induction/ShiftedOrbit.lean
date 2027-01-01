module

public import W1Infinity.Boxes.Model.BoxModel
import Mathlib.Tactic.Ring

/-!
# A cyclic subspace in a translated box model

Translate all positions by t and remove the raising mode of index zero.
The new raising amplitudes are multiplied by the translated positions.
Interpolation separates the allowed additions, so the cyclic space
consists exactly of configurations avoiding the old position -t.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.BoxModel

open VertexAlgebraTools GeneratingFunctions Finset

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M] {a b : K} {χ : ℕ → K}
  {B : BoxModel a b χ} {E F Ψ : ℕ → Module.End K M} {x : Multiset K → M}
  {A C : Multiset K → K → K}

/-- Translate the mode sequence by the scalar t. -/
def translated (E : ℕ → Module.End K M) (t : K) (j : ℕ) :=
  ∑ k ∈ range (j+1), ((j.choose k : K) * t^(j-k)) • E k

/-- Span of configurations with no translated position zero. -/
def allowedSpan (B : BoxModel a b χ) (x : Multiset K → M) (t : K) : Submodule K M :=
  Submodule.span K (x '' {Λ | Λ ∈ B.mem ∧ -t ∉ Λ})

private theorem translated_apply {w : M} {S : Finset K} {y : K → M}
    (h : ∀ k, E k w = ∑ s ∈ S, s^k • y s) (t : K) (j : ℕ) :
    translated E t j w = ∑ s ∈ S, (s+t)^j • y s := by
  simp only [translated, LinearMap.sum_apply, LinearMap.smul_apply, h, Finset.smul_sum, smul_smul]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [add_pow, Finset.sum_smul]
  exact sum_congr rfl fun k _ => by rw [show (j.choose k : K) * t^(j-k) * s^k =
    s^k * t^(j-k) * (j.choose k : K) by ring]

variable (h : B.IsStates E F Ψ x A C) (t : K)

include h

/-- Translation shifts the spectral factors in the raising formula. -/
theorem IsStates.translated_e {Λ : Multiset K} (hΛ : Λ ∈ B.mem) (j : ℕ) :
    translated E t (j+1) (x Λ) =
      ∑ s ∈ B.add Λ, (s+t)^j • (((s+t) * A Λ s) • x (s ::ₘ Λ)) := by
  have he (k : ℕ) : E k (x Λ) = ∑ s ∈ B.add Λ, s^k • (A Λ s • x (s ::ₘ Λ)) := by
    simp only [h.e _ hΛ, mul_smul]
  rw [translated_apply he]
  simp only [pow_succ, mul_smul]

/-- The allowed span is preserved by all shifted raising generators. -/
theorem IsStates.raising_stable (j : ℕ) :
    allowedSpan B x t ≤ (allowedSpan B x t).comap (translated E t (j+1)) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨Λ, ⟨hΛ, h₀⟩, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, h.translated_e t hΛ]
  refine Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ ?_
  by_cases he : s + t = 0
  · rw [he, zero_mul, zero_smul]
    exact Submodule.zero_mem _
  have hne : -t ≠ s := fun e => he (by rw [← e, neg_add_cancel])
  exact Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨_, ⟨cons_mem hΛ hs, by simp [hne, h₀]⟩, rfl⟩)

/-- Lowering preserves the span avoiding the forbidden boxes. -/
theorem IsStates.lowering_stable (j : ℕ) :
    allowedSpan B x t ≤ (allowedSpan B x t).comap (translated F t j) := by
  classical
  apply Submodule.span_le.mpr
  rintro _ ⟨Λ, ⟨hΛ, h₀⟩, rfl⟩
  simp only [SetLike.mem_coe, Submodule.mem_comap, translated, LinearMap.sum_apply, LinearMap.smul_apply,
    h.f Λ hΛ]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun s hs =>
    Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨_, ⟨erase_mem hΛ hs, fun hm => h₀ (Multiset.mem_of_mem_erase hm)⟩, rfl⟩))

/-- The allowed span is preserved by the Cartan modes. -/
theorem IsStates.cartan_stable (j : ℕ) :
    allowedSpan B x t ≤ (allowedSpan B x t).comap (translated Ψ t j) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨Λ, hΛ, rfl⟩
  simp only [SetLike.mem_coe, Submodule.mem_comap, translated, LinearMap.sum_apply, LinearMap.smul_apply,
    h.psi Λ hΛ.1]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.smul_mem _ _
    (Submodule.subset_span ⟨Λ, hΛ, rfl⟩))

open Polynomial in
/-- The shifted raising operators reach every allowed configuration from the empty one. -/
theorem IsStates.allowedSpan_le {U : Submodule K M} (hv : x 0 ∈ U)
    (he : ∀ j, U ≤ U.comap (translated E t (j+1))) : allowedSpan B x t ≤ U := by
  classical
  let G := fun j => translated E t (j+1)
  have hp (p : K[X]) {v : M} (hw : v ∈ U) : polyOp G p v ∈ U := by
    induction p using Polynomial.induction_on' with
    | add p q ih ik => rw [map_add, LinearMap.add_apply]; exact U.add_mem ih ik
    | monomial n c =>
      rw [polyOp_monomial, LinearMap.smul_apply]
      exact U.smul_mem _ (he n hw)
  apply Submodule.span_le.mpr
  rintro _ ⟨Λ, ⟨hΛ, h₀⟩, rfl⟩
  change x Λ ∈ U
  induction hn : Λ.card using Nat.strong_induction_on generalizing Λ with
  | ind n ih =>
    by_cases hz : Λ = 0
    · rwa [hz]
    obtain ⟨s, hs⟩ := B.exists_rem Λ hΛ hz
    obtain ⟨Γ, hΓ, rfl⟩ := (B.mem_rem Λ hΛ s).mp hs
    rw [Multiset.mem_cons, not_or] at h₀
    have hw := ih Γ.card (by rw [Multiset.card_cons] at hn; omega) Γ hΓ h₀.2 rfl
    have hst : s + t ≠ 0 := fun hh => h₀.1 (eq_neg_of_add_eq_zero_left hh).symm
    have ha := (B.mem_add Γ hΓ s).mpr hΛ
    let f := fun k : K => k+t
    have hf : Set.InjOn f (↑(B.add Γ) : Set K) := fun _ _ _ _ h => add_right_cancel h
    let p := Lagrange.basis (B.add Γ) f s
    have heq := polyOp_apply_eq_sum (h.translated_e t hΓ) p
    rw [Finset.sum_eq_single_of_mem s ha (fun u hu hne => by
      rw [show p.eval (u+t) = 0 from Lagrange.eval_basis_of_ne (v := f) hne.symm hu, zero_smul]),
      show p.eval (s+t) = 1 from Lagrange.eval_basis_self hf ha, one_smul] at heq
    have hm := hp p hw
    unfold G at hm
    rw [heq] at hm
    exact (Submodule.smul_mem_iff _ (mul_ne_zero hst (h.a_ne_zero Γ hΓ s ha))).mp hm

end W1Infinity.Yangian.BoxModel
