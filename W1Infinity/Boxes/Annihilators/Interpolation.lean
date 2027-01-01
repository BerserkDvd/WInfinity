module

public import W1Infinity.Boxes.Legs.LegValues
public import W1Infinity.Yangian.HighestWeight.Existence

import W1Infinity.Boxes.Counting.MonomialCount

/-!
# Polynomials in the weights and the modules with one leg

Let `ε₁`, `ε₂` be linearly independent over `ℚ`, and fix a level `ψ` and a direction `i`. Indices are taken modulo 3.
For a Young diagram `D` let `P_D` be the polynomial in the weights that describes the zero mode of the state with the
boxes `x` with `xᵢ = 0` and `(xᵢ₊₁, xᵢ₊₂) ∈ D` (`layerPoly`). It has at most the weight `|D|`. Let `ω_D` be the weights
of the module of level `ψ` with one leg in the direction `i` over `D` (`legWeights`).

* `eval_layerPoly_eq_zero`, `eval_layerPoly_ne_zero`: `P_D(ω_E) = 0` unless `D ⊆ E`, and `P_D(ω_D) ≠ 0`.
* `linearIndependent_layerPoly`, `weightLE_le_span`: the polynomials `P_D` are linearly independent, and those with
  `|D| ≤ n` span all polynomials of weight at most `n`.
* `exists_zeroModePoly_eq_of_forall_leg`: **interpolation.** Let `b` be a box with `bᵢ = 0`. Every polynomial that
  vanishes at the weights `ω_E` of all legs that do not contain `b` is the polynomial of the zero mode of an element of
  `boxIdeal hε ψ b`, the span of the states whose plane partition contains `b`.

*Proof.* The first statement is about the values of the box states on the modules with one leg (`boxValue_eq_zero`,
`boxValue_prism_ne_zero`).

It has the following consequence (`eq_zero_of_sum_eval`). Let `A` be a set of Young diagrams that contains with `D` all
smaller ones, and let `G = ∑ c_D P_D` be a finite sum with `G(ω_E) = 0` for all `E` in `A`. Then `c_D = 0` for all `D`
in `A`. Otherwise let `D` be a minimal element of `A` with `c_D ≠ 0`. In `G(ω_D) = ∑ c_E P_E(ω_D)` the terms with
`E ⊄ D` are zero. The terms with `E ⊂ D`, `E ≠ D` are zero as well, because `E` belongs to `A` and `D` is minimal, so
`c_E = 0`. What remains is `c_D P_D(ω_D) ≠ 0`, a contradiction.

For the set of all Young diagrams this says that the `P_D` are linearly independent. The number of the Young diagrams
with at most `n` boxes is the number of the monomials of weight at most `n` (`finrank_weightLE`), so the `P_D` with
`|D| ≤ n` are a basis of the polynomials of weight at most `n`.

For the interpolation write the polynomial as `G = ∑ c_D P_D`, and let `A` be the set of the Young diagrams that do not
contain `(bᵢ₊₁, bᵢ₊₂)`. If `G(ω_E) = 0` for all `E` in `A`, then `c_D = 0` for all `D` in `A`. For the other `D` the
plane partition of `P_D` contains `b`, because `bᵢ = 0`. So `G` is the polynomial of a combination of such states.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools GeneratingFunctions W1Infinity.W1Inf
open MvPolynomial (eval)

variable {K : Type*} [Field K] [Algebra ℚ K] {ε₁ ε₂ : K} (hε : LinearIndependent ℚ ![ε₁, ε₂])

/-- The weights `ω_D` of the modules of level `ψ` that belong to one leg in the direction `i` with the cross section
`D`. They are determined by the function of the leg (`highestPsi_legWeights`). -/
def legWeights (ε₁ ε₂ ψ : K) (i : Fin 3) (D : YoungDiagram) : ℕ → K :=
  Existence.weightsOfPsi ε₁ ε₂ ψ (legsSeq ε₁ ε₂ ψ (oneLeg i D))

include hε in
/-- The function that belongs to the weights `ω_D` is the function of the leg over `D`. -/
theorem highestPsi_legWeights (ψ : K) (i : Fin 3) (D : YoungDiagram) :
    highestPsi ε₁ ε₂ ψ (legWeights ε₁ ε₂ ψ i D) = legsSeq ε₁ ε₂ ψ (oneLeg i D) :=
  Existence.highestPsi_weightsOfPsi ε₁ ε₂ ψ (legsSeq_zero (sigma₃_ne_zero_of_independent hε) ψ _)

section Layer

variable (ψ : K) (i : Fin 3)

/-- The polynomial `P_D` of the zero mode of the state with the boxes `x` with `x i = 0` and
`(x (i+1), x (i+2)) ∈ D`. -/
def layerPoly (D : YoungDiagram) : MvPolynomial ℕ K := zeroModePoly ε₁ ε₂ ψ (boxState hε ψ (prism i 1 D))

/-- The value of the polynomial `P_D` at the weights `ω` is the value of the box state that defines it. -/
theorem eval_layerPoly (ω : ℕ → K) (D : YoungDiagram) :
    eval ω (layerPoly hε ψ i D) = boxValue hε ψ ω (prism i 1 D) := (zeroMode_apply ω _).symm

/-- The weight of the polynomial of `D` is at most the number of boxes of `D`. -/
theorem layerPoly_mem_weightLE (D : YoungDiagram) : layerPoly hε ψ i D ∈ weightLE K D.card := by
  have h := zeroModePoly_mem_weightLE (boxState_mem_wt hε ψ (prism i 1 D))
  rwa [size_prism, one_mul] at h

variable {ψ i} {D E : YoungDiagram}

/-- The polynomial of `D` vanishes at the weights of the leg with the cross section `E`, unless `D ⊆ E`. -/
theorem eval_layerPoly_eq_zero (hDE : ¬D ≤ E) : eval (legWeights ε₁ ε₂ ψ i E) (layerPoly hε ψ i D) = 0 := by
  obtain ⟨y, hy, hyE⟩ := Set.not_subset.mp hDE
  -- the box `b` over `y` with `b i = 0`
  obtain ⟨b, hb⟩ := (boxEquiv i).surjective (0, y)
  obtain ⟨hb0, rfl⟩ := Prod.ext_iff.mp hb
  rw [eval_layerPoly]
  exact boxValue_eq_zero hε (highestPsi_legWeights hε ψ i E) (mem_prism.mpr ⟨Nat.lt_one_iff.mpr hb0, hy⟩)
    fun h => hyE (mem_legs_oneLeg.mp h)

/-- The polynomial of `D` does not vanish at the weights of the leg with the cross section `D`. -/
theorem eval_layerPoly_ne_zero : eval (legWeights ε₁ ε₂ ψ i D) (layerPoly hε ψ i D) ≠ 0 := by
  rw [eval_layerPoly]
  exact boxValue_prism_ne_zero hε (highestPsi_legWeights hε ψ i D) 1

/-- **Triangularity.** Let `s` be a finite set of Young diagrams, and let `A` be a set of Young diagrams that contains
with `D` all smaller ones. If `∑_{D ∈ s} c_D P_D` vanishes at the weights of the legs with cross sections in `A`, then
`c_D = 0` for all `D ∈ s` that belong to `A`. -/
theorem eq_zero_of_sum_eval (s : Finset YoungDiagram) (c : YoungDiagram → K) (A : Set YoungDiagram) (hA : IsLowerSet A)
    (h : ∀ E ∈ A, eval (legWeights ε₁ ε₂ ψ i E) (∑ D ∈ s, c D • layerPoly hε ψ i D) = 0) :
    ∀ D ∈ s, D ∈ A → c D = 0 := by
  classical
  by_contra! hc
  -- a minimal Young diagram in `A` with a coefficient different from zero
  obtain ⟨D, hD⟩ := (s.filter fun D => D ∈ A ∧ c D ≠ 0).exists_minimal
    (by obtain ⟨D, h1, h2, h3⟩ := hc; exact ⟨D, Finset.mem_filter.mpr ⟨h1, h2, h3⟩⟩)
  obtain ⟨hDs, hDA, hDc⟩ := Finset.mem_filter.mp hD.prop
  have h1 := h D hDA
  rw [map_sum, Finset.sum_eq_single D (fun E hE hED => ?_) fun h => absurd hDs h, MvPolynomial.smul_eval] at h1
  · exact mul_ne_zero hDc (eval_layerPoly_ne_zero hε) h1
  · rw [MvPolynomial.smul_eval]
    by_cases hle : E ≤ D
    · have h2 : c E = 0 := by
        by_contra h2
        exact hED (hD.eq_of_le (Finset.mem_filter.mpr ⟨hE, hA hle hDA, h2⟩) hle)
      rw [h2, zero_mul]
    · rw [eval_layerPoly_eq_zero hε hle, mul_zero]

variable (ψ i)

/-- The polynomials `P_D` are linearly independent. -/
theorem linearIndependent_layerPoly : LinearIndependent K (layerPoly hε ψ i) :=
  linearIndependent_iff'.mpr fun s c hc D hD => eq_zero_of_sum_eval hε (ψ := ψ) (i := i) s c Set.univ isLowerSet_univ
    (fun _ _ => by rw [hc, map_zero]) D hD (Set.mem_univ D)

/-- The polynomials `P_D`, for the Young diagrams `D` with at most `n` boxes, span the polynomials of weight at most
`n`. -/
theorem weightLE_le_span (n : ℕ) :
    weightLE K n ≤ Submodule.span K (layerPoly hε ψ i '' {D | D.card ≤ n}) := by
  have := Fintype.ofFinite {D : YoungDiagram // D.card ≤ n}
  refine (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_).ge
  · rintro _ ⟨D, hD, rfl⟩
    exact weightLE_mono hD (layerPoly_mem_weightLE hε ψ i D)
  · rw [Set.image_eq_range, finrank_weightLE, Nat.card_eq_fintype_card]
    exact finrank_span_eq_card ((linearIndependent_layerPoly hε ψ i).comp _ Subtype.val_injective)

variable {ψ i}

/-- **Interpolation.** Let `b` be a box with `b i = 0`. Then every polynomial that vanishes at the weights of the legs
in the direction `i` that do not contain `b` is the polynomial of the zero mode of an element of `boxIdeal hε ψ b`, the
span of the states whose plane partition contains `b`. The level `ψ` is arbitrary. If `σ₃ψ = -h_b`, this span is an
ideal. -/
theorem exists_zeroModePoly_eq_of_forall_leg {b : Box} (hb : b i = 0) {G : MvPolynomial ℕ K}
    (hG : ∀ D, (b (i + 1), b (i + 2)) ∉ D → eval (legWeights ε₁ ε₂ ψ i D) G = 0) :
    ∃ x ∈ boxIdeal hε ψ b, zeroModePoly ε₁ ε₂ ψ x = G := by
  -- `G` is a combination of the polynomials `P_D`
  obtain ⟨n, hn⟩ : ∃ n, G ∈ weightLE K n :=
    ⟨G.support.sup (Finsupp.weight fun s : ℕ => s + 1), fun m hm =>
      Finset.le_sup (f := Finsupp.weight fun s : ℕ => s + 1) hm⟩
  obtain ⟨c, rfl⟩ : ∃ c : YoungDiagram →₀ K, (c.sum fun D x => x • layerPoly hε ψ i D) = G :=
    Finsupp.mem_span_range_iff_exists_finsupp.mp
      (Submodule.span_mono (Set.image_subset_range _ _) (weightLE_le_span hε ψ i n hn))
  -- the coefficients of the Young diagrams without the box of `b` vanish
  have h := eq_zero_of_sum_eval hε c.support c {D | (b (i + 1), b (i + 2)) ∉ D} (fun D E hED hD h => hD (hED h)) hG
  refine ⟨c.sum fun D x => x • boxState hε ψ (prism i 1 D), Submodule.sum_mem _ fun D hD => Submodule.smul_mem _ _
    ((boxState_mem_boxIdeal hε).mpr (mem_prism.mpr ⟨by omega, ?_⟩)), ?_⟩
  · by_contra hbD
    exact Finsupp.mem_support_iff.mp hD (h D hD hbD)
  · simp only [Finsupp.sum, map_sum, map_smul, layerPoly]

end Layer

end W1Infinity
