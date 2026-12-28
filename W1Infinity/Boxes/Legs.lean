module

public import Mathlib.Combinatorics.Young.YoungDiagram
public import W1Infinity.Boxes.Asymptotics
public import W1Infinity.Boxes.SkewModel

import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Sets of boxes with three asymptotic Young diagrams

Let `ε₁`, `ε₂` be linearly independent over `ℚ`, and let `S` be a set of boxes that contains with a box all smaller ones
(`BoxSet`). Then exactly one rational function belongs to `S`, up to the factor `u + σ₃ψ`.

* `BoxSet.exists_hasBoxDivisor`: there are finite multisets `Z`, `P` of boxes such that `P` has one element more than
  `Z` and such that the order of the pole `S.pole b` is the number of the elements of `P` on the line of `b` minus the
  number of the elements of `Z` on this line. So the function `(u + σ₃ψ) ∏_{z ∈ Z} (u - h_z)/∏_{p ∈ P} (u - h_p)`
  belongs to `S`. The theorem and the other statements without weights are in `W1Infinity.Boxes.Asymptotics`.
* `BoxSet.HasDivisor.divisorSeq_eq`: two functions that belong to `S` are equal. So the function of `S` can be computed
  from any description of the zeros and poles.

*Proof.* The order of the pole is additive: `pole(S ∩ S') + pole(S ∪ S') = pole(S) + pole(S')`
(`BoxSet.pole_inf_add_pole_sup`), because the depth of a box with respect to `S ∩ S'` and to `S ∪ S'` is the minimum and
the maximum of the depths with respect to `S` and `S'`. Let `avoiding a` be the largest set of boxes that does not
contain the box `a`, that is the set of all boxes `b` except those with `b ≥ a`. Its function has a single pole at `h_a`
(`BoxSet.pole_avoiding`), and `avoiding a ∪ avoiding c = avoiding (max a c)`. Every `S` is the intersection of the sets
`avoiding a` for the boxes `a` that can be added to `S`, and there are finitely many of them. The statement follows by
induction on their number.

The row in the direction `i` with the first box `c` is the set of the boxes `c, c + eᵢ, c + 2eᵢ, …` (`BoxSet.row`).

* `BoxSet.IsUnionOfRows.hasDivisor`: if `S` is the disjoint union of finitely many rows, then its function is

      (u + σ₃ψ)/u ∏ Rᵢ(u - h_c),      Rᵢ(z) = z(z + εᵢ)/((z - εⱼ)(z - εₖ)),   {i, j, k} = {1, 2, 3},

  with one factor for every row. The factors `φ(u - h_b)` of the boxes `b` of the row telescope. In the proof the depth
  is the number of the rows that meet the line of a box, up to a term that does not depend on `S`
  (`BoxSet.IsUnionOfRows.depth_eq`).
* `legs Λ` is the smallest set of boxes with the asymptotic Young diagrams `Λ 0`, `Λ 1`, `Λ 2` in the three directions.
  The sets with these asymptotic Young diagrams are the finite extensions of `legs Λ` (`hasAsymptotics_iff`).
* `isUnionOfRows_legs`: the set `legs Λ` is the disjoint union of rows, which are given explicitly by `legsRows`: the
  rows of the first leg, then what is left of the rows of the second leg, then of the third one. Their number is
  `|Λ 0| + |Λ 1| + |Λ 2|` (`card_legsRows`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity

section Divisor

open BoxSet Yangian
open PowerSeries (C X)

variable {K : Type*} [Field K]

/-- Two functions `(u + σ₃ψ) ∏_{z ∈ Z} (u - z)/∏_{p ∈ P} (u - p)`, where `P` has one element more than `Z`, are equal if
and only if their zeros and poles agree up to common elements of `Z` and `P`. -/
theorem divisorSeq_eq_iff {ε₁ ε₂ : K} (hσ : sigma₃ ε₁ ε₂ ≠ 0) (ψ : K) {Z P Z' P' : Multiset K}
    (hc : Multiset.card P = Multiset.card Z + 1) (hc' : Multiset.card P' = Multiset.card Z' + 1) :
    divisorSeq ε₁ ε₂ ψ Z P = divisorSeq ε₁ ε₂ ψ Z' P' ↔ P + Z' = P' + Z := by
  let F : Multiset K → PowerSeries K := fun M => (M.map fun a => 1 - C a * X).prod
  let G : Multiset K → PowerSeries K := fun M => (M.map invOneSub).prod
  have hF : ∀ M N, F (M + N) = F M * F N := fun M N => by simp [F]
  have h1 : F P * G P = 1 := prod_one_sub_mul_prod_invOneSub P
  have h2 : F P' * G P' = 1 := prod_one_sub_mul_prod_invOneSub P'
  -- both sides say that `∏_Z (1 - zy)/∏_P (1 - py) = ∏_Z' (1 - zy)/∏_P' (1 - py)`
  have h3 : P + Z' = P' + Z ↔ F Z * G P = F Z' * G P' := by
    refine ⟨fun h => ?_, fun h => eq_of_prod_one_sub_eq (by simp [hc, hc']; ring) ?_⟩
    · have h4 : F P * F Z' = F P' * F Z := by rw [← hF, h, hF]
      linear_combination F Z' * G P' * h1 - F Z * G P * h2 - G P * G P' * h4
    · refine (hF _ _).trans (Eq.trans ?_ (hF _ _).symm)
      linear_combination F Z * F P' * h1 - F Z' * F P * h2 - F P * F P' * h
  rw [h3]
  refine ⟨fun h => ?_, fun h => funext fun n => by rw [divisorSeq, divisorSeq]; exact congrArg _ (by rw [h])⟩
  have h4 := congrArg (psiSeries (sigma₃ ε₁ ε₂)) h
  rw [psiSeries_divisorSeq hσ, psiSeries_divisorSeq hσ] at h4
  exact mul_left_cancel₀ (fun h0 => by simpa using congrArg PowerSeries.constantCoeff h0) h4

variable [Algebra ℚ K] {ε₁ ε₂ : K} (hε : LinearIndependent ℚ ![ε₁, ε₂])

include hε in
/-- For `ε₁`, `ε₂` linearly independent over `ℚ`, as many elements of `M` have the weight of `b` as lie on its line. -/
theorem count_map_boxWeight [DecidableEq K] (M : Multiset Box) (b : Box) :
    (M.map (boxWeight ε₁ ε₂)).count (boxWeight ε₁ ε₂ b) = M.countP (SameLine b) := by
  rw [Multiset.count_map, Multiset.countP_eq_card_filter]
  exact congrArg _ (Multiset.filter_congr fun c _ => eq_comm.trans (boxWeight_eq_iff_sameLine hε))

include hε in
/-- For `Z`, `P` as in `HasBoxDivisor` the weights of the boxes are the zeros and the poles of the function of `S`. -/
theorem BoxSet.HasBoxDivisor.hasDivisor {S : BoxSet} {Z P : Multiset Box} (h : S.HasBoxDivisor Z P) :
    S.HasDivisor ε₁ ε₂ (Z.map (boxWeight ε₁ ε₂)) (P.map (boxWeight ε₁ ε₂)) := by
  classical
  refine ⟨by simp [h.card_eq], fun b => ?_, fun s hs => ?_⟩
  · rw [h.pole_eq, count_map_boxWeight hε, count_map_boxWeight hε]
  · rw [Multiset.count_eq_zero.mpr fun h => (Multiset.mem_map.mp h).elim fun b hb => hs b hb.2]
    exact Nat.zero_le _

include hε in
/-- **The function of a set of boxes is unique.** If the zeros and poles `Z`, `P` as well as `Z'`, `P'` belong to `S`,
then `∏_{z ∈ Z} (u - z)/∏_{p ∈ P} (u - p) = ∏_{z ∈ Z'} (u - z)/∏_{p ∈ P'} (u - p)`. -/
theorem BoxSet.HasDivisor.divisorSeq_eq {S : BoxSet} {Z P Z' P' : Multiset K} (h : S.HasDivisor ε₁ ε₂ Z P)
    (h' : S.HasDivisor ε₁ ε₂ Z' P') (ψ : K) : divisorSeq ε₁ ε₂ ψ Z P = divisorSeq ε₁ ε₂ ψ Z' P' := by
  classical
  have hσ := sigma₃_ne_zero_of_independent hε
  -- compare both with zeros and poles that are weights of boxes
  obtain ⟨Z₀, P₀, h₀⟩ := S.exists_hasBoxDivisor
  have h₀' := h₀.hasDivisor hε
  have key : ∀ {Z P : Multiset K}, S.HasDivisor ε₁ ε₂ Z P →
      divisorSeq ε₁ ε₂ ψ Z P = divisorSeq ε₁ ε₂ ψ (Z₀.map (boxWeight ε₁ ε₂)) (P₀.map (boxWeight ε₁ ε₂)) := by
    intro Z P h
    refine (divisorSeq_eq_iff hσ ψ h.card_eq h₀'.card_eq).mpr (Multiset.eq_of_le_of_card_le
      (Multiset.le_iff_count.mpr fun s => ?_) ?_)
    · rw [Multiset.count_add, Multiset.count_add]
      by_cases hs : ∃ b, boxWeight ε₁ ε₂ b = s
      · obtain ⟨b, rfl⟩ := hs
        have h1 := h.count_boxWeight b
        have h2 := h₀'.count_boxWeight b
        omega
      · rw [Multiset.count_eq_zero.mpr fun h => (Multiset.mem_map.mp h).elim fun b hb => hs ⟨b, hb.2⟩, add_zero]
        exact (h.count_le s (not_exists.mp hs)).trans (Nat.le_add_left _ _)
    · rw [Multiset.card_add, Multiset.card_add, h.card_eq, h₀'.card_eq]
      omega
  rw [key h, key h']

omit [Algebra ℚ K] in
/-- If two sets of boxes have the same function, then the orders of the poles are the same. -/
theorem BoxSet.HasDivisor.pole_eq (hσ : sigma₃ ε₁ ε₂ ≠ 0) {S S' : BoxSet} {Z P Z' P' : Multiset K}
    (h : S.HasDivisor ε₁ ε₂ Z P) (h' : S'.HasDivisor ε₁ ε₂ Z' P') {ψ : K}
    (e : divisorSeq ε₁ ε₂ ψ Z P = divisorSeq ε₁ ε₂ ψ Z' P') : S.pole = S'.pole := by
  classical
  funext b
  have h1 := congrArg (Multiset.count (boxWeight ε₁ ε₂ b)) ((divisorSeq_eq_iff hσ ψ h.card_eq h'.card_eq).mp e)
  rw [Multiset.count_add, Multiset.count_add] at h1
  rw [← h.count_boxWeight, ← h'.count_boxWeight]
  omega

end Divisor

namespace BoxSet

variable {S : BoxSet} {r : Multiset (Fin 3 × Box)}

/-- **The function of a union of rows** is `(u + σ₃ψ)/u ∏ Rᵢ(u - h_c)` with `Rᵢ(z) = z(z + εᵢ)/((z - εⱼ)(z - εₖ))`, if
`ε₁`, `ε₂` are linearly independent over `ℚ`. The product is over the rows; `i` is the direction, `c` the first box. -/
theorem IsUnionOfRows.hasDivisor {K : Type*} [Field K] [Algebra ℚ K] {ε₁ ε₂ : K}
    (hε : LinearIndependent ℚ ![ε₁, ε₂]) (h : S.IsUnionOfRows r) :
    S.HasDivisor ε₁ ε₂ ((rowZeros r).map (boxWeight ε₁ ε₂)) ((rowPoles r).map (boxWeight ε₁ ε₂)) :=
  h.hasBoxDivisor.hasDivisor hε

end BoxSet

end W1Infinity
