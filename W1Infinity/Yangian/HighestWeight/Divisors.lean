module

public import W1Infinity.Yangian.HighestWeight.RationalModules

import Mathlib.Tactic.Ring
import W1Infinity.Yangian.Level.LevelTwo

/-!
# Zeros and poles of the function of a highest weight vector

Let `ψ(u) = 1 + c ∑ₙ pₙ u^{-n-1}` with numbers `c` and `pₙ`. For a highest weight vector `c = σ₃`, and the `pₙ` are the
eigenvalues of the `ψ_n`. `HasDivisor c p Z Q` says that `ψ(u) = ∏_{z ∈ Z} (u - z)/∏_{q ∈ Q} (u - q)` for two finite
multisets `Z` and `Q` with the same number of elements. This notion, products, shifts, and the uniqueness of the zeros
and the poles up to cancellation are in `VertexAlgebraTools.Series.GeneratingFunctions`. This file contains the relation
to rational functions and to modules. For a highest weight vector `p₀` is the level, so `HasDivisor.mul_zero_eq` says
that `σ₃ψ = ∑ Q - ∑ Z`.

* `HasDivisor.exists_list`: the zeros and the poles can be combined to pairs, as in `HasZerosPoles`.
* `HasDivisor.mem_hankelIdeal_iff_dvd`: let `c ≠ 0`. For a polynomial `r(u)` the function `r(u)ψ(u)` is a polynomial if
  and only if `∏_{q ∈ Q} (u - q)` divides `r(u) ∏_{z ∈ Z} (u - z)`.
* `exists_hasDivisor`: let `c ≠ 0`. If `ψ(u)` is a rational function over an algebraically closed field, then it has
  this form.
* `exists_pointedModule`: let `σ₃ ≠ 0`. For all `Z` and `Q` with the same number of elements there is an irreducible
  module with a highest weight vector and with this function. Its level is given by `σ₃ψ = ∑ Q - ∑ Z`.

The irreducible module of `exists_pointedModule` is a quotient of a submodule of a tensor product of vacuum modules with
shifted momentum (see the proof of `exists_irreducible_of_zeros_poles`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Inf

open VertexAlgebraTools GeneratingFunctions

namespace RationalModules

section Ring

variable {R : Type*} [CommRing R] {c : R} {p : ℕ → R} {Z Q : Multiset R}

/-- The elements of two multisets with the same number of elements can be combined to pairs. -/
theorem exists_list_of_card_eq {α β : Type*} {A : Multiset α} {B : Multiset β} (h : Multiset.card A = Multiset.card B) :
    ∃ l : List (α × β), (l.map Prod.fst : Multiset α) = A ∧ (l.map Prod.snd : Multiset β) = B := by
  have e : A.toList.length = B.toList.length := by simpa using h
  exact ⟨A.toList.zip B.toList, by rw [List.map_fst_zip e.le, Multiset.coe_toList],
    by rw [List.map_snd_zip e.ge, Multiset.coe_toList]⟩

/-- The zeros and the poles can be combined to pairs. -/
theorem _root_.VertexAlgebraTools.GeneratingFunctions.HasDivisor.exists_list (h : HasDivisor c p Z Q) :
    ∃ l : List (R × R), HasZerosPoles c p l ∧ (l.map Prod.fst : Multiset R) = Z ∧
      (l.map Prod.snd : Multiset R) = Q := by
  obtain ⟨l, rfl, rfl⟩ := exists_list_of_card_eq h.card_eq
  exact ⟨l, hasDivisor_coe_iff.mp h, rfl, rfl⟩

end Ring

section Field

open Polynomial

variable {K : Type*} [Field K] {c : K} {p : ℕ → K} {Z Q : Multiset K}

/-- `B(u)ψ(u) = A(u)` for `A(u) = ∏_{z ∈ Z} (u - z)` and `B(u) = ∏_{q ∈ Q} (u - q)`, as Laurent series in `u⁻¹`. -/
theorem _root_.VertexAlgebraTools.GeneratingFunctions.HasDivisor.atInfinity (h : HasDivisor c p Z Q) :
    GeneratingFunctions.atInfinity (Q.map fun a => X - C a).prod *
      (1 + HahnSeries.C c * GeneratingFunctions.momentSeries p) =
      GeneratingFunctions.atInfinity (Z.map fun a => X - C a).prod := by
  obtain ⟨l, hl, rfl, rfl⟩ := h.exists_list
  simpa [Function.comp_def] using hasZerosPoles_iff.mp hl

/-- Let `ψ(u) = A(u)/B(u)` with `A(u) = ∏_{z ∈ Z} (u - z)` and `B(u) = ∏_{q ∈ Q} (u - q)`, and let `c ≠ 0`. For a
polynomial `r` the function `r(u)ψ(u)` is a polynomial if and only if `B` divides `rA`. The polynomials `r` with this
property form the ideal `GeneratingFunctions.hankelIdeal p`. -/
theorem _root_.VertexAlgebraTools.GeneratingFunctions.HasDivisor.mem_hankelIdeal_iff_dvd (hc : c ≠ 0)
    (h : HasDivisor c p Z Q) {r : K[X]} :
    r ∈ GeneratingFunctions.hankelIdeal p ↔ (Q.map fun a => X - C a).prod ∣ r * (Z.map fun a => X - C a).prod := by
  constructor
  · intro hr
    obtain ⟨N, hN⟩ := GeneratingFunctions.mem_hankelIdeal_iff_exists.mp hr
    have hC : GeneratingFunctions.atInfinity (C c) = HahnSeries.C c := eval₂_C _ _
    refine ⟨r + C c * N, GeneratingFunctions.atInfinity_injective ?_⟩
    rw [map_mul, map_mul, map_add, map_mul, hC, ← h.atInfinity, ← hN]
    ring
  · rintro ⟨N, hN⟩
    refine GeneratingFunctions.mem_hankelIdeal_of_atInfinity hc (A := N) (mul_left_cancel₀
      ((map_ne_zero_iff _ GeneratingFunctions.atInfinity_injective).mpr (monic_multisetProd_X_sub_C Q).ne_zero) ?_)
    rw [← map_mul _ _ N, ← hN, map_mul, ← h.atInfinity]
    ring

/-- If `(u - y)r(u)ψ(u)` is a polynomial, and `y` is not a pole of `ψ(u)`, then `r(u)ψ(u)` is a polynomial. -/
theorem _root_.VertexAlgebraTools.GeneratingFunctions.HasDivisor.mem_hankelIdeal_of_X_sub_C_mul (hc : c ≠ 0)
    (h : HasDivisor c p Z Q) {y : K} (hy : y ∉ Q)
    {r : K[X]} (hr : (X - C y) * r ∈ GeneratingFunctions.hankelIdeal p) : r ∈ GeneratingFunctions.hankelIdeal p := by
  have h1 := (h.mem_hankelIdeal_iff_dvd hc).mp hr
  rw [mul_assoc] at h1
  refine (h.mem_hankelIdeal_iff_dvd hc).mpr (IsCoprime.dvd_of_dvd_mul_left
    ((irreducible_X_sub_C y).coprime_iff_not_dvd.mpr fun h2 => hy ?_).symm h1)
  rwa [dvd_iff_isRoot, ← mem_roots (monic_multisetProd_X_sub_C _).ne_zero, roots_multiset_prod_X_sub_C] at h2

/-- Let `K` be algebraically closed, and let `c ≠ 0`. If `ψ(u)` is a rational function, that is, if there is a
polynomial `r ≠ 0` for which `r(u)ψ(u)` is a polynomial, then it has the form `∏_{z ∈ Z} (u - z)/∏_{q ∈ Q} (u - q)`. -/
theorem exists_hasDivisor [IsAlgClosed K] (hc : c ≠ 0) (h : GeneratingFunctions.hankelIdeal p ≠ ⊥) :
    ∃ Z Q, HasDivisor c p Z Q :=
  let ⟨_, hl, _⟩ := exists_hasZerosPoles hc h
  ⟨_, _, hl.hasDivisor⟩

end Field

end RationalModules

open RationalModules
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
