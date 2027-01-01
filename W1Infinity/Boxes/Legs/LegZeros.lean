module

public import W1Infinity.Boxes.Modules.DegenerateModules
public import W1Infinity.Boxes.Legs.LegCuts

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import W1Infinity.Boxes.Modules.BoxExtension

/-!
# The function of the legs that are cut at a box

Let `ε₁`, `ε₂` be linearly independent over `ℚ`, and let `h_b` be the weight of the box `b`. To every set `S` of boxes
belongs a rational function `ψ_S(u) = (u + σ₃ψ) ∏_{z ∈ Z} (u - z)/∏_{p ∈ P} (u - p)` (`BoxSet.HasDivisor`), where `ψ` is
the level. Let `Λ` be a triple of Young diagrams. A box `a` cuts `legs Λ` into the outer legs and the missing boxes on
the one hand, and the inner legs, moved by `a`, on the other hand (`W1Infinity.Boxes.Legs.LegCuts`). In this file the
functions of these sets are compared.

**The product.**

* `BoxSet.HasDivisor.mulSeq_cut`: let `S` be a set of boxes. Let `ψ_1(u)` be the function of the set of the boxes `b` of
  `S` that are not `≥ a`, at the level `ψ` with `σ₃ψ = -h_a`. Let `ψ_2(u)` be the function of the set of the boxes `s`
  with `a + s ∈ S`, at a level `χ`. Then `ψ_1(u) ψ_2(u - h_a)` is the function of `S` at the level `ψ + χ`.
* `mulSeq_legsSeq`: for the legs `Λ` this is the equation

      ψ_outer(u) ∏_{b missing} φ(u - h_b) ψ_inner(u - h_a) = ψ_Λ(u).

  Here `ψ_outer(u)` is taken at the level `ψ`, and `ψ_inner(u)` at a level `χ`, and `ψ_Λ(u)` at the level `ψ + χ`. The
  first two factors are the function of a state of the irreducible module of the outer legs, the one that consists of
  the missing boxes. For no missing box lies on the line of `a` (`not_sameLine_of_mem_missingBoxes`), so none of them
  has the weight `-σ₃ψ`.

**The zeros.** Consider the tensor product of the irreducible modules of the outer legs and of the inner legs. Every
highest weight vector in it has the function `ψ_T(u) ψ_inner(u - h_a)` for a state `T` of the first module, that is, for
a finite extension `T` of the outer legs, and every box of `T` that can be removed lies at a zero of `ψ_inner(u - h_a)`.
This is a general theorem on tensor products (`exists_state_of_highest_tensor` in
`W1Infinity.Boxes.TensorProducts.TensorSingular`). The following statements restrict `T`.

* `BoxSet.exists_le_of_pole_neg`, `BoxSet.HasDivisor.exists_zeros`: let `S` be a set of boxes, let `χ` be the level, and
  let `ψ_S(u - h_a)` have a zero at the weight of a box `b` for which `b ≥ a` does not hold. Then `b ≤ a + s` for a box
  `s` of `S`, or the zero is the zero `h_a - σ₃χ` of the factor `u - h_a + σ₃χ`.
* `exists_zeros_innerLegs`: suppose that `σ₃χ = -h_{a'}`, and let `S` consist of the inner legs. Then the second case
  means that `b` lies on the line of `N = a + a'` in the direction `(1,1,1)`, that is, `b = N - k(1,1,1)` with `k ≥ 1`.
* `mem_missingBoxes_or_exists_le`: let `T` be a finite extension of the outer legs that does not contain the box `a`.
  Suppose that every box `b` of `T` that can be removed satisfies `b ≤ a + s` for a box `s` of the inner legs, or has a
  given property `E`. Then every box of `T` is a missing box, or it lies below a box of `T` with the property `E`. The
  reason is that every box of `T` lies below a box of `T` that can be removed. For the state `T` of a highest weight
  vector one can take for `E` the property `b = N - k(1,1,1)`, `k ≥ 1`. This is done in
  `W1Infinity.Boxes.Legs.LegTensor` (`exists_extension_of_highest_tensor`).

*Proof of the statement on zeros.* Let `d(x)` be the depth of `x` with respect to `S`. It is defined for all `x ∈ ℤ³`
by `d(x + (1,1,1)) = d(x) - 1`, and `d(x) ≥ -xᵢ`. If `x` is a box, then it belongs to `S` if and only if `d(x) > 0`.
Suppose that the function of `S` without the factor `u + σ₃χ` has a zero at the weight of `x`, that is

    1 + ∑ᵢ d(x + eⱼ + eₖ) - ∑ᵢ d(x + eᵢ) < 0,      {i, j, k} = {1, 2, 3}.

The six numbers are `d(x)` or `d(x) - 1`. So `d(x + eᵢ) = d(x)` for at least two directions `i`. We may move `x` on its
line and assume `d(x) = 1`. Then all coordinates of `x` are at least `-1`. We claim that `x + eᵢ` is a box for one of
the directions `i` with `d(x + eᵢ) = 1`. Suppose that this is not true. Then at least one coordinate of `x` is `-1`. If
`x₁` is the only one, then `d(x + e₁) = 0`, because `x + e₁` is a box, and `d(x + e₂ + e₃) = 1`, because the first
coordinate of `x + e₂ + e₃` is `-1`. If at least two coordinates of `x` are `-1`, then `d(x + eᵢ) = 1` for all `i`, and
at least two of the numbers `d(x + eⱼ + eₖ)` are `1`. In both cases the left side of the inequality is not negative, a
contradiction.

So `s = x + eᵢ` is a box for one of the directions, and it has the depth `1`. Hence it belongs to `S`. Now let `b` be a
box on the line of `a + x` for which `b ≥ a` does not hold. Then `b - a` lies on the line of `x`, and one of its
coordinates is negative. So its depth is positive, and `b - a ≤ x ≤ s`.

*Proof of the product formula.* For every set `avoiding a` of all boxes `b` except those with `b ≥ a` the order of the
pole is additive: `pole(S ∩ avoiding a) + pole(S ∪ avoiding a) = pole(S) + pole(avoiding a)`. The set `avoiding a` has
the function `(u + σ₃ψ)/(u - h_a)`. The depth of `a + c` with respect to `S ∪ avoiding a` is the depth of `c` with
respect to the set of the boxes `s` with `a + s ∈ S`. So the order of the pole of `S ∪ avoiding a` at `h_a + h_c` is the
one of this set at `h_c`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools GeneratingFunctions W1Infinity.W1Inf BoxSet
open PowerSeries (C X)

/-! ### The orders of the poles for a cut -/

namespace BoxSet

variable {S : BoxSet} {a b c : Box}

/-- **The zeros of the function of a set of boxes.** Let the function of `S`, without the factor `u + σ₃ψ`, have a zero
at the weight of `c`, and let `b = a + c + k(1,1,1)` be a box for which `b ≥ a` does not hold. Then `b ≤ a + s` for a
box `s` of `S`. -/
theorem exists_le_of_pole_neg {k : ℤ} (hc : ∀ i, (b i : ℤ) = a i + c i + k) (hp : S.pole c < 0) (hb : ¬a ≤ b) :
    ∃ s ∈ S.boxes, b ≤ a + s := by
  -- for one of the directions `i` the point `c + eᵢ + (depth(c) - 1)(1,1,1)` is a box, and it has the depth one
  obtain ⟨i, hi, h0⟩ : ∃ i, S.depth (c + Pi.single i 1) = S.depth c ∧
      ∀ l, 0 ≤ ((c + Pi.single i 1 : Box) l : ℤ) + (S.depth c - 1) := by
    have h1 := fun i j => S.depth_bounds c (i := i) (j := j)
    have h2 := fun i l => S.neg_le_depth (c + (1 - Pi.single i 1)) l
    have h3 := fun l => S.neg_le_depth c l
    by_contra! h4
    simp [pole, Fin.sum_univ_three, Fin.forall_fin_succ, Fin.exists_fin_succ] at hp h1 h2 h3 h4
    omega
  obtain ⟨s, hs⟩ := Box.exists_eq_add h0
  refine ⟨s, (S.mem_iff_lt_depth hs).mpr (by omega), Pi.le_def.mpr fun l => ?_⟩
  -- one of the coordinates of `b - a` is negative, so `k < depth(c)`
  obtain ⟨j, hj⟩ : ∃ j, b j < a j := by simpa [Pi.le_def] using hb
  have h1 := hc j; have h2 := hc l; have h3 := hs l; have h4 := S.neg_le_depth c j
  have h5 : c l ≤ (c + Pi.single i 1 : Box) l := Nat.le_add_right _ _
  rw [Pi.add_apply]
  omega

/-- The depth of `a + c` with respect to `S ∪ avoiding a` is the depth of `c` with respect to the part of `S` beyond
`a`. -/
private theorem depth_sup_avoiding_add (S : BoxSet) (a c : Box) :
    (S ⊔ avoiding a).depth (a + c) = (S.beyond a).depth c := by
  have h0 := (S.beyond a).neg_le_depth c
  refine depth_eq_of_mem_iff ?_ fun b k hb => ?_
  · obtain ⟨i, hi⟩ := c.exists_eq_minCoord
    have h1 := (a + c).minCoord_le
    obtain ⟨j, hj⟩ := (a + c).exists_eq_minCoord
    have h2 := h0 j
    rw [Pi.add_apply] at hj
    omega
  · change b ∈ S.boxes ∨ ¬a ≤ b ↔ _
    by_cases h : a ≤ b
    · obtain ⟨s, rfl⟩ := exists_add_of_le h
      rw [or_iff_left (not_not.mpr h), ← mem_beyond]
      exact (S.beyond a).mem_iff_lt_depth fun i => by
        have := hb i
        rw [Pi.add_apply, Pi.add_apply] at this
        omega
    · -- one of the coordinates of `c + k(1,1,1)` is negative
      obtain ⟨j, hj⟩ : ∃ j, b j < a j := by simpa [Pi.le_def] using h
      have h1 := hb j
      have h2 := h0 j
      rw [Pi.add_apply] at h1
      exact iff_of_true (.inr h) (by omega)

/-- The function of `S ∪ avoiding a`, without the factor `u + σ₃ψ`, is the function of the part of `S` beyond `a`, moved
by `h_a`. -/
private theorem pole_sup_avoiding_add (S : BoxSet) (a c : Box) :
    (S ⊔ avoiding a).pole (a + c) = (S.beyond a).pole c := by
  simp only [pole, add_assoc, depth_sup_avoiding_add]

/-- **The order of the pole for a cut.** The boxes of `S` that are not `≥ a` form the set `S ∩ avoiding a`, and the
other ones are the boxes `a + s` with `s` in `S.beyond a`. The orders of the poles for these two sets add up to the
order of the pole for `S`, up to an additional term one on the line of `a`. This term is the order of the pole for the
set `avoiding a`. -/
theorem pole_inf_avoiding_add_pole_beyond (S : BoxSet) (a c : Box) :
    (S ⊓ avoiding a).pole (a + c) + (S.beyond a).pole c =
      S.pole (a + c) + if SameLine (a + c) a then 1 else 0 := by
  rw [← pole_sup_avoiding_add, pole_inf_add_pole_sup, pole_avoiding]

/-- Every line in the direction `(1,1,1)` contains a box `a + c`. -/
private theorem exists_sameLine_add (a b : Box) : ∃ c, SameLine b (a + c) := by
  refine ⟨fun i => b i + ∑ j, a j - a i, sameLine_iff.mpr ⟨(∑ j, a j : ℕ), fun i => ?_⟩⟩
  have := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [Pi.add_apply]
  omega

/-- **The zeros and poles for a cut.** Let `Z`, `P` be the zeros and poles for the set of the boxes of `S` that are not
`≥ a`, and let `Z'`, `P'` be those for the part of `S` beyond `a`. Then `S` has the poles in `P` and in `a + P'`, and
the zeros in `Z`, in `a + Z'` and at `a`. -/
theorem HasBoxDivisor.cut {Z P Z' P' : Multiset Box} (h : (S ⊓ avoiding a).HasBoxDivisor Z P)
    (h' : (S.beyond a).HasBoxDivisor Z' P') :
    S.HasBoxDivisor (a ::ₘ (Z + Z'.map (a + ·))) (P + P'.map (a + ·)) := by
  refine ⟨by simp [h.card_eq, h'.card_eq]; ring, fun b => ?_⟩
  obtain ⟨c, hc⟩ := exists_sameLine_add a b
  -- the elements of `a + M` on the line of `b` are the elements of `M` on the line of `c`
  have key : ∀ M : Multiset Box, (M.map (a + ·)).countP (SameLine b) = M.countP (SameLine c) := fun M => by
    rw [Multiset.countP_map, Multiset.countP_eq_card_filter]
    refine congrArg _ (Multiset.filter_congr fun x _ => ?_)
    simp only [SameLine, Pi.add_apply] at hc ⊢
    omega
  have h1 := pole_inf_avoiding_add_pole_beyond S a c
  have e : SameLine (a + c) a ↔ SameLine b a := by
    simp only [SameLine, Pi.add_apply] at hc ⊢
    omega
  rw [← (S ⊓ avoiding a).pole_eq hc, ← S.pole_eq hc, h.pole_eq, h'.pole_eq, ite_cond_congr (propext e)] at h1
  rw [Multiset.countP_cons, Multiset.countP_add, Multiset.countP_add, key, key]
  push_cast
  linear_combination -h1

end BoxSet

/-! ### Functions with given zeros and poles -/

section Function

variable {K : Type*} [Field K] {ε₁ ε₂ : K}

/-- The common elements of the zeros `Z` and the poles `Q` can be cancelled. After that every element of `Z - Q` is a
zero of the function: it occurs in `Z` more often than in `Q`. -/
private theorem hasDivisor_sub [DecidableEq K] {c : K} {p : ℕ → K} {Z Q : Multiset K}
    (h : GeneratingFunctions.HasDivisor c p Z Q) :
    GeneratingFunctions.HasDivisor c p (Z - Q) (Q - Z) := by
  rw [← GeneratingFunctions.hasDivisor_add_right (S := Z ∩ Q), Multiset.sub_add_inter, Multiset.inter_comm,
    Multiset.sub_add_inter]
  exact h

variable [Algebra ℚ K] (hε : LinearIndependent ℚ ![ε₁, ε₂])

include hε

/-- **The function of a set of boxes that is cut at the box `a`.** Let `ψ` be the level with `σ₃ψ = -h_a`. Let `ψ_1(u)`
be the function at the level `ψ` of the set of the boxes of `S` that are not `≥ a`, and let `ψ_2(u)` be the function at
a level `χ` of the set of the boxes `s` with `a + s ∈ S`. Then `ψ_1(u) ψ_2(u - h_a)` is the function of `S` at the level
`ψ + χ`. -/
theorem BoxSet.HasDivisor.mulSeq_cut {S : BoxSet} {a : Box} {Z P Z' P' Z'' P'' : Multiset K}
    (h : (S ⊓ avoiding a).HasDivisor ε₁ ε₂ Z P) (h' : (S.beyond a).HasDivisor ε₁ ε₂ Z' P')
    (hS : S.HasDivisor ε₁ ε₂ Z'' P'') {ψ : K} (hψ : sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ a = 0) (χ : K) :
    GeneratingFunctions.mulSeq (sigma₃ ε₁ ε₂) (divisorSeq ε₁ ε₂ ψ Z P)
      (GeneratingFunctions.shiftSeq (-(sigma₃ ε₁ ε₂ * ψ)) (divisorSeq ε₁ ε₂ χ Z' P')) =
        divisorSeq ε₁ ε₂ (ψ + χ) Z'' P'' := by
  have hσ := sigma₃_ne_zero_of_independent hε
  -- the functions can be computed from zeros and poles that are weights of boxes
  obtain ⟨Y, Q, hY⟩ := (S ⊓ avoiding a).exists_hasBoxDivisor
  obtain ⟨Y', Q', hY'⟩ := (S.beyond a).exists_hasBoxDivisor
  have hc := hY.cut hY'
  rw [h.divisorSeq_eq hε (hY.hasDivisor hε), h'.divisorSeq_eq hε (hY'.hasDivisor hε),
    hS.divisorSeq_eq hε (hc.hasDivisor hε)]
  have h1 := hasDivisor_divisorSeq hσ ψ (hY.hasDivisor hε).card_eq
  have h2 := (hasDivisor_divisorSeq hσ χ (hY'.hasDivisor hε).card_eq).shiftSeq (-(sigma₃ ε₁ ε₂ * ψ))
  have h3 := hasDivisor_divisorSeq hσ (ψ + χ) (hc.hasDivisor hε).card_eq
  refine (h1.mulSeq h2).unique hσ ?_
  convert h3 using 1
  · have e : -(sigma₃ ε₁ ε₂ * χ) + -(sigma₃ ε₁ ε₂ * ψ) = -(sigma₃ ε₁ ε₂ * (ψ + χ)) := by ring
    simp only [Multiset.map_cons, Multiset.map_add, Multiset.map_map, Function.comp_def, boxWeight_add,
      eq_neg_of_add_eq_zero_left hψ, neg_neg, add_comm (boxWeight ε₁ ε₂ a)] at e ⊢
    rw [e, Multiset.cons_add, Multiset.add_cons, Multiset.cons_swap]
  · simp only [Multiset.map_add, Multiset.map_map, Function.comp_def, boxWeight_add, eq_neg_of_add_eq_zero_left hψ,
      neg_neg, add_comm (boxWeight ε₁ ε₂ a)]

/-- **The function of the legs that are cut at the box `a`.** Let `ψ` be the level with `σ₃ψ = -h_a`. Then

    ψ_outer(u) ∏_{b missing} φ(u - h_b) ψ_inner(u - h_a) = ψ_Λ(u),

where `ψ_outer(u)`, `ψ_inner(u)`, `ψ_Λ(u)` are the functions of the outer legs at the level `ψ`, of the inner legs at a
level `χ`, and of the legs `Λ` at the level `ψ + χ`. -/
theorem mulSeq_legsSeq (Λ : Fin 3 → YoungDiagram) {a : Box} {ψ : K}
    (hψ : sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ a = 0) (χ : K) :
    GeneratingFunctions.mulSeq (sigma₃ ε₁ ε₂)
      (Yangian.boxPsi ε₁ ε₂ (legsSeq ε₁ ε₂ ψ (outerLegs Λ a)) ((missingBoxes Λ a).weights ε₁ ε₂))
      (GeneratingFunctions.shiftSeq (-(sigma₃ ε₁ ε₂ * ψ)) (legsSeq ε₁ ε₂ χ (innerLegs Λ a))) =
        legsSeq ε₁ ε₂ (ψ + χ) Λ := by
  have h1 := (missingBoxes Λ a).hasDivisor hε ((isUnionOfRows_legs (outerLegs Λ a)).hasDivisor hε)
  have h2 := (isUnionOfRows_legs (innerLegs Λ a)).hasDivisor hε
  rw [toBoxSet_missingBoxes] at h1
  rw [← beyond_legs] at h2
  rw [legsSeq, boxPsi_divisorSeq (sigma₃_ne_zero_of_independent hε)]
  exact h1.mulSeq_cut hε h2 ((isUnionOfRows_legs Λ).hasDivisor hε) hψ χ

/-- **The zeros of the function of a set of boxes.** The function of `S` at the level `χ` can be written as
`∏_{z ∈ Z'} (u - z)/∏_{q ∈ Q'} (u - q)` such that the following holds for all boxes `a` and `b`. If `h_b - h_a` belongs
to `Z'` and `b ≥ a` does not hold, then `h_b - h_a` is the zero `-σ₃χ` of the factor `u + σ₃χ`, or `b ≤ a + s` for a box
`s` of `S`. -/
theorem BoxSet.HasDivisor.exists_zeros {S : BoxSet} {Z P : Multiset K} (h : S.HasDivisor ε₁ ε₂ Z P) (χ : K) :
    ∃ Z' Q', GeneratingFunctions.HasDivisor (sigma₃ ε₁ ε₂) (divisorSeq ε₁ ε₂ χ Z P) Z' Q' ∧
      ∀ a b : Box, ¬a ≤ b → boxWeight ε₁ ε₂ b - boxWeight ε₁ ε₂ a ∈ Z' →
        boxWeight ε₁ ε₂ b - boxWeight ε₁ ε₂ a = -(sigma₃ ε₁ ε₂ * χ) ∨ ∃ s ∈ S.boxes, b ≤ a + s := by
  classical
  have h1 := hasDivisor_divisorSeq (sigma₃_ne_zero_of_independent hε) χ h.card_eq
  refine ⟨_, _, hasDivisor_sub h1, fun a b hb hz => or_iff_not_imp_left.mpr fun hne => ?_⟩
  -- a box `c` with the weight `h_b - h_a`
  let c : Box := fun i => b i + ∑ j, a j - a i
  have hc : ∀ i, (b i : ℤ) = a i + c i + -(∑ j, a j : ℕ) := fun i => by
    have := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    simp only [c]
    omega
  have hw : boxWeight ε₁ ε₂ b - boxWeight ε₁ ε₂ a = boxWeight ε₁ ε₂ c := by
    rw [sub_eq_iff_eq_add', ← boxWeight_add]
    exact (boxWeight_eq_iff hε).mpr ⟨_, fun i => by rw [hc i, Pi.add_apply, Nat.cast_add]⟩
  refine exists_le_of_pole_neg hc ?_ hb
  -- it occurs in `Z` more often than in `P`
  rw [hw] at hz hne
  have h2 := Multiset.count_pos.mpr hz
  rw [Multiset.count_sub, Multiset.count_cons_of_ne hne] at h2
  rw [← h.count_boxWeight]
  omega

/-- **The zeros of the function of the inner legs.** Let `σ₃ψ = -h_a` and `σ₃χ = -h_{a'}`. The function `ψ_inner(u)` of
the inner legs at the level `χ` can be written as `∏_{z ∈ Z} (u - z)/∏_{q ∈ Q} (u - q)` such that the following holds.
Suppose that `ψ_inner(u - h_a)` has a zero at the weight of the box `b`, that is `h_b - h_a ∈ Z`, and that `b ≥ a` does
not hold. Then `b = a + a' - k(1,1,1)` for an integer `k ≥ 1`, or `b ≤ a + s` for a box `s` of the inner legs. -/
theorem exists_zeros_innerLegs (Λ : Fin 3 → YoungDiagram) {a a' : Box} {ψ χ : K}
    (hψ : sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ a = 0) (hχ : sigma₃ ε₁ ε₂ * χ + boxWeight ε₁ ε₂ a' = 0) :
    ∃ Z Q : Multiset K, GeneratingFunctions.HasDivisor (sigma₃ ε₁ ε₂) (legsSeq ε₁ ε₂ χ (innerLegs Λ a)) Z Q ∧
      ∀ b : Box, ¬a ≤ b → boxWeight ε₁ ε₂ b + sigma₃ ε₁ ε₂ * ψ ∈ Z →
        (∃ k : ℕ, ∀ i, a i + a' i = b i + (k + 1)) ∨ ∃ s ∈ (legs (innerLegs Λ a)).boxes, b ≤ a + s := by
  obtain ⟨Z, Q, h1, h2⟩ := ((isUnionOfRows_legs (innerLegs Λ a)).hasDivisor hε).exists_zeros hε χ
  refine ⟨Z, Q, h1, fun b hb hZ => ?_⟩
  rw [eq_neg_of_add_eq_zero_left hψ, ← sub_eq_add_neg] at hZ
  refine (h2 a b hb hZ).imp_left fun h => ?_
  -- the box `b` lies on the line of `a + a'`
  rw [eq_neg_of_add_eq_zero_left hχ, neg_neg, sub_eq_iff_eq_add', ← boxWeight_add] at h
  exact exists_eq_add_of_sameLine ((boxWeight_eq_iff_sameLine hε).mp h) (le_add_of_nonneg_right zero_le) hb

end Function

/-! ### Extensions of the outer legs -/

variable {Λ : Fin 3 → YoungDiagram} {a b : Box} {T : SkewPartition (legs (outerLegs Λ a))}

/-- If an extension of the outer legs does not contain the box `a`, then it contains no box `b ≥ a`. -/
theorem not_le_of_mem_added (ha : a ∉ T.added) (hb : b ∈ T.added) : ¬a ≤ b := fun h =>
  (T.isLowerSet h (.inr hb)).elim (notMem_legs_outerLegs le_rfl) ha

/-- **Extensions of the outer legs.** Let `T` be a finite extension of the outer legs that does not contain the box `a`.
Suppose that every box `c` of `T` that can be removed has a given property `E`, or that `c ≤ a + s` for a box `s` of the
inner legs. Then every box of `T` is a missing box, or it lies below a box of `T` that can be removed and that has the
property `E`. -/
theorem mem_missingBoxes_or_exists_le (ha : a ∉ T.added) {E : Box → Prop}
    (h : ∀ c ∈ T.added, T.toBoxSet.IsRemovable c → E c ∨ ∃ s ∈ (legs (innerLegs Λ a)).boxes, c ≤ a + s)
    (hb : b ∈ T.added) :
    b ∈ (missingBoxes Λ a).added ∨ ∃ c ∈ T.added, T.toBoxSet.IsRemovable c ∧ E c ∧ b ≤ c := by
  obtain ⟨c, hc, hbc, hr⟩ := SkewPartition.exists_isRemovable_ge hb
  refine (h c hc hr).elim (fun h => .inr ⟨c, hc, hr, h, hbc⟩) fun ⟨s, hs, hcs⟩ => .inl ?_
  exact mem_missingBoxes_iff.mpr ⟨not_le_of_mem_added ha hb, T.notMem b hb, s, hs, hbc.trans hcs⟩

end W1Infinity
