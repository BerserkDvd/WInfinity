module

public import W1Infinity.VertexAlgebra.Submodule
public import W1Infinity.Yangian.RationalModules

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import W1Infinity.Yangian.LevelTwo

/-!
# Zeros and poles of the function of a highest weight vector

Let `ψ(u) = 1 + c ∑ₙ pₙ u^{-n-1}` with numbers `c` and `pₙ`. For a highest weight vector `c = σ₃`, and the `pₙ` are the
eigenvalues of the `ψ_n`. `HasDivisor c p Z Q` says that `ψ(u) = ∏_{z ∈ Z} (u - z)/∏_{q ∈ Q} (u - q)` for two finite
multisets `Z` and `Q` with the same number of elements. We call the elements of `Z` the zeros and those of `Q` the
poles, although an element of `Z` and one of `Q` can cancel. Unlike in `HasZerosPoles` the zeros and the poles are not
combined to pairs.

* `hasDivisor_add_right`, `hasDivisor_cons`: common elements of `Z` and `Q` can be cancelled.
* `HasDivisor.iff_add_eq_add`: let `Z` and `Q` be the zeros and the poles of `ψ(u)`. Then `Z'` and `Q'` are the zeros
  and the poles of the same function if and only if `Z + Q' = Z' + Q`.
* `HasDivisor.mul_zero_eq`: `c p₀ = ∑ Q - ∑ Z`. For a highest weight vector `p₀` is the level.
* `HasDivisor.mem_hankelIdeal_iff_dvd`: let `c ≠ 0`. For a polynomial `r(u)` the function `r(u)ψ(u)` is a polynomial if
  and only if `∏_{q ∈ Q} (u - q)` divides `r(u) ∏_{z ∈ Z} (u - z)`.
* `exists_hasDivisor`: let `c ≠ 0`. If `ψ(u)` is a rational function over an algebraically closed field, then it has
  this form.
* `exists_pointedModule`: let `σ₃ ≠ 0`. For all `Z` and `Q` with the same number of elements there is an irreducible
  module with a highest weight vector and with this function. Its level is given by `σ₃ψ = ∑ Q - ∑ Z`.

The zeros and the poles can be combined to pairs (`HasDivisor.exists_list`), so some of the statements follow from those
for `HasZerosPoles`. In particular the irreducible module of `exists_pointedModule` is a quotient of a submodule of a
tensor product of vacuum modules with shifted momentum (see the proof of `exists_irreducible_of_zeros_poles`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Inf

namespace RationalModules

section Ring

open PowerSeries (C X)

variable {R : Type*} [CommRing R] {c : R} {p q : ℕ → R} {Z Q Z' Q' : Multiset R} {l : List (R × R)}

/-- The function `ψ(u) = 1 + c ∑ₙ pₙ u^{-n-1}` is `∏_{z ∈ Z} (u - z)/∏_{q ∈ Q} (u - q)`, where `Z` and `Q` are finite
multisets with the same number of elements. In terms of `y = u⁻¹` the factors are `1 - zy` and `1 - qy`. -/
@[mk_iff] structure HasDivisor (c : R) (p : ℕ → R) (Z Q : Multiset R) : Prop where
  card_eq : Multiset.card Z = Multiset.card Q
  prod_eq : (Q.map fun a => 1 - C a * X).prod * Yangian.psiSeries c p = (Z.map fun a => 1 - C a * X).prod

/-- For the zeros and the poles in a list of pairs, `HasDivisor` says the same as `HasZerosPoles`. -/
theorem hasDivisor_coe_iff : HasDivisor c p (l.map Prod.fst) (l.map Prod.snd) ↔ HasZerosPoles c p l := by
  simp [hasDivisor_iff, HasZerosPoles, Function.comp_def]

/-- A list of pairs of zeros and poles gives the multisets of the zeros and of the poles. -/
theorem HasZerosPoles.hasDivisor (h : HasZerosPoles c p l) : HasDivisor c p (l.map Prod.fst) (l.map Prod.snd) :=
  hasDivisor_coe_iff.mpr h

/-- The elements of two multisets with the same number of elements can be combined to pairs. -/
theorem exists_list_of_card_eq {α β : Type*} {A : Multiset α} {B : Multiset β} (h : Multiset.card A = Multiset.card B) :
    ∃ l : List (α × β), (l.map Prod.fst : Multiset α) = A ∧ (l.map Prod.snd : Multiset β) = B := by
  have e : A.toList.length = B.toList.length := by simpa using h
  exact ⟨A.toList.zip B.toList, by rw [List.map_fst_zip e.le, Multiset.coe_toList],
    by rw [List.map_snd_zip e.ge, Multiset.coe_toList]⟩

/-- The zeros and the poles can be combined to pairs. -/
theorem HasDivisor.exists_list (h : HasDivisor c p Z Q) :
    ∃ l : List (R × R), HasZerosPoles c p l ∧ (l.map Prod.fst : Multiset R) = Z ∧
      (l.map Prod.snd : Multiset R) = Q := by
  obtain ⟨l, rfl, rfl⟩ := exists_list_of_card_eq h.card_eq
  exact ⟨l, hasDivisor_coe_iff.mp h, rfl, rfl⟩

/-- The zeros and the poles of a product of two functions. -/
theorem HasDivisor.mulSeq (hp : HasDivisor c p Z Q) (hq : HasDivisor c q Z' Q') :
    HasDivisor c (Yangian.mulSeq c p q) (Z + Z') (Q + Q') := by
  refine ⟨by rw [Multiset.card_add, Multiset.card_add, hp.card_eq, hq.card_eq], ?_⟩
  rw [Yangian.series_mulSeq, Multiset.map_add, Multiset.map_add, Multiset.prod_add, Multiset.prod_add, ← hp.prod_eq,
    ← hq.prod_eq]
  ring

/-- The function `ψ(u - a)` has the zeros `z + a` and the poles `q + a`. -/
theorem HasDivisor.shiftSeq (h : HasDivisor c p Z Q) (a : R) :
    HasDivisor c (Yangian.shiftSeq a p) (Z.map (· + a)) (Q.map (· + a)) := by
  obtain ⟨l, hl, rfl, rfl⟩ := h.exists_list
  simpa [Function.comp_def] using (hl.shiftSeq a).hasDivisor

/-- The coefficient of `u⁻¹`: `c p₀ = ∑ Q - ∑ Z`. -/
theorem HasDivisor.mul_zero_eq (h : HasDivisor c p Z Q) : c * p 0 = Q.sum - Z.sum := by
  -- `∏_{a ∈ S} (1 - ay) = 1 - (∑ S) y + O(y²)`
  have key : ∀ S : Multiset R, PowerSeries.constantCoeff (S.map fun a => 1 - C a * X).prod = 1 ∧
      PowerSeries.coeff 1 (S.map fun a => 1 - C a * X).prod = -S.sum := fun S => by
    induction S using Multiset.induction_on with
    | empty => simp [PowerSeries.coeff_one]
    | cons a S ih => simp [PowerSeries.coeff_one_mul, PowerSeries.coeff_one, ih.1, ih.2, add_comm]
  have h1 := congrArg (PowerSeries.coeff 1) h.prod_eq
  rw [PowerSeries.coeff_one_mul, (key Q).1, (key Q).2, (key Z).2] at h1
  simp [Yangian.psiSeries, PowerSeries.coeff_one] at h1
  linear_combination h1

end Ring

section Field

open Polynomial

variable {K : Type*} [Field K] {c : K} {p q : ℕ → K} {Z Q Z' Q' S : Multiset K}

/-- **Common zeros and poles cancel.** -/
theorem hasDivisor_add_right : HasDivisor c p (Z + S) (Q + S) ↔ HasDivisor c p Z Q := by
  have h0 : (S.map fun a => 1 - PowerSeries.C a * PowerSeries.X).prod ≠ 0 := fun h => by
    simpa [map_multiset_prod] using congrArg PowerSeries.constantCoeff h
  simp only [hasDivisor_iff, Multiset.card_add, add_left_inj, Multiset.map_add, Multiset.prod_add,
    mul_right_comm _ (S.map _).prod, mul_left_inj' h0]

/-- A common zero and pole cancels. -/
theorem hasDivisor_cons {a : K} : HasDivisor c p (a ::ₘ Z) (a ::ₘ Q) ↔ HasDivisor c p Z Q := by
  rw [← Multiset.singleton_add, ← Multiset.singleton_add, add_comm, add_comm _ Q, hasDivisor_add_right]

/-- Let `c ≠ 0`. The zeros and the poles determine the sequence `p`. -/
theorem HasDivisor.unique (hc : c ≠ 0) (hp : HasDivisor c p Z Q) (hq : HasDivisor c q Z Q) : p = q := by
  obtain ⟨l, hl, rfl, rfl⟩ := hp.exists_list
  exact hl.unique hc (hasDivisor_coe_iff.mp hq)

/-- `B(u)ψ(u) = A(u)` for `A(u) = ∏_{z ∈ Z} (u - z)` and `B(u) = ∏_{q ∈ Q} (u - q)`, as Laurent series in `u⁻¹`. -/
theorem HasDivisor.atInfinity (h : HasDivisor c p Z Q) :
    Yangian.atInfinity (Q.map fun a => X - C a).prod * (1 + HahnSeries.C c * Yangian.momentSeries p) =
      Yangian.atInfinity (Z.map fun a => X - C a).prod := by
  obtain ⟨l, hl, rfl, rfl⟩ := h.exists_list
  simpa [Function.comp_def] using hasZerosPoles_iff.mp hl

/-- **The function determines the zeros and the poles up to cancellation.** Let `ψ(u)` have the zeros `Z` and the poles
`Q`. Then it has the zeros `Z'` and the poles `Q'` as well if and only if `Z + Q' = Z' + Q`. -/
theorem HasDivisor.iff_add_eq_add (h : HasDivisor c p Z Q) : HasDivisor c p Z' Q' ↔ Z + Q' = Z' + Q := by
  refine ⟨fun h' => ?_, fun h' => ?_⟩
  · -- compare the zeros of the two sides of `A(u)B'(u) = A'(u)B(u)`
    have h1 : (Z.map fun a => X - C a).prod * (Q'.map fun a => X - C a).prod =
        (Z'.map fun a => X - C a).prod * (Q.map fun a => X - C a).prod :=
      Yangian.atInfinity_injective (by rw [map_mul, map_mul, ← h.atInfinity, ← h'.atInfinity]; ring)
    simpa only [← Multiset.prod_add, ← Multiset.map_add, roots_multiset_prod_X_sub_C] using congrArg roots h1
  · have h1 := (hasDivisor_add_right (S := Q')).mpr h
    rw [h', add_comm Q] at h1
    exact hasDivisor_add_right.mp h1

/-- Let `ψ(u) = A(u)/B(u)` with `A(u) = ∏_{z ∈ Z} (u - z)` and `B(u) = ∏_{q ∈ Q} (u - q)`, and let `c ≠ 0`. For a
polynomial `r` the function `r(u)ψ(u)` is a polynomial if and only if `B` divides `rA`. The polynomials `r` with this
property form the ideal `Yangian.hankelIdeal p`. -/
theorem HasDivisor.mem_hankelIdeal_iff_dvd (hc : c ≠ 0) (h : HasDivisor c p Z Q) {r : K[X]} :
    r ∈ Yangian.hankelIdeal p ↔ (Q.map fun a => X - C a).prod ∣ r * (Z.map fun a => X - C a).prod := by
  constructor
  · intro hr
    obtain ⟨N, hN⟩ := Yangian.mem_hankelIdeal_iff_exists.mp hr
    have hC : Yangian.atInfinity (C c) = HahnSeries.C c := eval₂_C _ _
    refine ⟨r + C c * N, Yangian.atInfinity_injective ?_⟩
    rw [map_mul, map_mul, map_add, map_mul, hC, ← h.atInfinity, ← hN]
    ring
  · rintro ⟨N, hN⟩
    refine Yangian.mem_hankelIdeal_of_atInfinity hc (A := N) (mul_left_cancel₀
      ((map_ne_zero_iff _ Yangian.atInfinity_injective).mpr (monic_multisetProd_X_sub_C Q).ne_zero) ?_)
    rw [← map_mul _ _ N, ← hN, map_mul, ← h.atInfinity]
    ring

/-- Let `K` be algebraically closed, and let `c ≠ 0`. If `ψ(u)` is a rational function, that is, if there is a
polynomial `r ≠ 0` for which `r(u)ψ(u)` is a polynomial, then it has the form `∏_{z ∈ Z} (u - z)/∏_{q ∈ Q} (u - q)`. -/
theorem exists_hasDivisor [IsAlgClosed K] (hc : c ≠ 0) (h : Yangian.hankelIdeal p ≠ ⊥) : ∃ Z Q, HasDivisor c p Z Q :=
  let ⟨_, hl, _⟩ := exists_hasZerosPoles hc h
  ⟨_, _, hl.hasDivisor⟩

end Field

end RationalModules

open W1Infinity.VOA RationalModules
open VertexModule (IsIrreducible)

universe u

/-- **Existence.** Let `σ₃ ≠ 0`. For all finite multisets `Z` and `Q` with the same number of elements there is an
irreducible module with a highest weight vector and with the function `∏_{z ∈ Z} (u - z)/∏_{q ∈ Q} (u - q)`. Its level
is given by `σ₃ψ = ∑ Q - ∑ Z`. -/
theorem exists_pointedModule {K : Type u} [Field K] [Algebra ℚ K] {ε₁ ε₂ ψ : K} (hσ : sigma₃ ε₁ ε₂ ≠ 0)
    {Z Q : Multiset K} (hc : Multiset.card Z = Multiset.card Q) (hψ : sigma₃ ε₁ ε₂ * ψ = Q.sum - Z.sum) :
    ∃ P : PointedModule ε₁ ε₂ ψ, IsIrreducible K (W1Inf K ε₁ ε₂ ψ) P.carrier ∧ HasDivisor (sigma₃ ε₁ ε₂) P.psi Z Q := by
  obtain ⟨l, rfl, rfl⟩ := exists_list_of_card_eq hc
  obtain ⟨L, _, _, _, ω, w, hL, hw0, hw, h⟩ := exists_irreducible_of_zeros_poles hσ l (by
    rw [hψ, ← Multiset.map_coe, ← Multiset.map_coe, ← Multiset.sum_map_sub, Multiset.map_coe, Multiset.sum_coe])
  exact ⟨⟨L, w, ω, hw0, hw⟩, hL, (hasZerosPoles_iff.mpr h).hasDivisor⟩

end W1Infinity.W1Inf
