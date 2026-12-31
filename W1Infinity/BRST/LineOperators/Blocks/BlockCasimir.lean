module

public import W1Infinity.BRST.LineOperators.Blocks.PairVacuum
public import W1Infinity.BRST.Restriction.BlockTotals
public import W1Infinity.BRST.StressFormulas

import W1Infinity.BRST.Restriction.Words

/-!
# The Casimir vector of the total currents in the free fields

Let the set of indices `I` be the union of two blocks `I₁`, `I₂`, with `b, c ∈ I₁` and `i, j ∈ I₂`. The free field
realization of `W1Infinity.BRST.Restriction` maps the total currents `D_ab` of `𝔤𝔩(I)` to expressions in free pairs
`a_ib`, `s_bi` and in the currents and pairs of the two blocks. This file computes the image of the normal ordered
Casimir vector `C(D) = ∑ (-1)^{|b|} D_ab D_ba` (`blockHom_casimir`):

    C(D) ↦ C(D¹) + C(D²) + 2(Ψ-1) ∑ (-1)^{|i|+|b|} a_ib ∂s_bi + 2 ∑ (-1)^{|i|+|b|} a_ib y¹_b x²_i
             + ∂(d₂ ∑ D¹_bb - d₁ ∑ D²_ii).

Here `D¹`, `D²` are the total currents of the two blocks, and `d₁`, `d₂` are the superdimensions of the blocks. The mode
`₍₁₎` of the term with `∂s_bi` is `2(Ψ-1)` times the operator of the conformal weight of the free pairs, where `a_ib`
has the weight one and `s_bi` the weight zero (`two_pairStressX_one`). The term `a_ib y¹_b x²_i` comes from the total
current `D_bi = A_bi + y_b x_i`, whose image contains `y¹_b x²_i`. On vectors that are annihilated by the modes
`a_ib₍ₙ₎`, `n ≥ 0`, the mode `₍₁₎` of this term is not zero in general: it creates letters `a_ib`.

*Proof.* The images of the total currents are known, so one has two expressions in the free fields. The calculus for
operator products (`VertexAlgebraTools.IndexCalculus.ZeroCriterion`) shows that they are equal (`check_casimir`). The
coefficients are polynomials in `Ψ`, `d₁`, `d₂`, so one calculation is sufficient for all sets of indices.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Restriction

open VertexAlgebraTools FreePairs VertexSuperAlgebra LinearOPE IndexCalculus W1Infinity.Calc IndexCalculus.Poly
  MatterFields
open scoped TensorProduct

/-! ### The formulas and the calculation -/

section Formulas

local infixr:75 " ⊙ " => Expr.mul (-1)
local infixr:73 " ± " => Expr.sign
local prefix:max "∂" => Expr.der
local notation "a" => Expr.gen 1
local notation "s" => Expr.gen 2
local notation "y₁" => fun l => Expr.gen 5 l 0
local notation "x₂" => fun l => Expr.gen 8 0 l

/-- The total current of the first block. -/
private def total₁ (l r : ℕ) : Expr := .gen 3 l r + .gen 5 l 0 ⊙ .gen 6 0 r

/-- The total current of the second block. -/
private def total₂ (l r : ℕ) : Expr := .gen 4 l r + .gen 7 l 0 ⊙ .gen 8 0 r

/-- The image of `D_bc`. -/
private def imD₁₁ (l r : ℕ) : Expr := total₁ l r + .sum 20 2 (s l 20 ⊙ a 20 r)

/-- The image of `D_ij`. -/
private def imD₂₂ (l r : ℕ) : Expr := total₂ l r - .sum 20 1 ([(l, l), (20, 20)] ± a l 20 ⊙ s 20 r)

/-- The image of `D_ib`. -/
private def imD₂₁ (l r : ℕ) : Expr := [(l, l)] ± a l r

/-- The image of `D_bi`. -/
private def imD₁₂ (l r : ℕ) : Expr := image 2 l r + image 5 l 0 ⊙ image 8 0 r

/-- The image of `C(D)`. -/
private def casimirImage : Expr :=
  .sum 10 1 (.sum 11 1 ([(11, 11)] ± imD₁₁ 10 11 ⊙ imD₁₁ 11 10)) +
    .sum 10 1 (.sum 11 2 ([(11, 11)] ± imD₁₂ 10 11 ⊙ imD₂₁ 11 10)) +
    (.sum 10 2 (.sum 11 1 ([(11, 11)] ± imD₂₁ 10 11 ⊙ imD₁₂ 11 10)) +
      .sum 10 2 (.sum 11 2 ([(11, 11)] ± imD₂₂ 10 11 ⊙ imD₂₂ 11 10)))

/-- The right side of the formula. -/
private def casimirResult : Expr :=
  .sum 10 1 (.sum 11 1 ([(11, 11)] ± total₁ 10 11 ⊙ total₁ 11 10)) +
    .sum 10 2 (.sum 11 2 ([(11, 11)] ± total₂ 10 11 ⊙ total₂ 11 10)) +
    (2 * (pΨ - 1)) • .sum 10 2 (.sum 11 1 ([(10, 10), (11, 11)] ± a 10 11 ⊙ ∂(s 11 10))) +
    (2 : Poly) • .sum 10 2 (.sum 11 1 ([(10, 10), (11, 11)] ± a 10 11 ⊙ y₁ 11 ⊙ x₂ 10)) +
    (pd' • ∂(.sum 10 1 (total₁ 10 10)) - pd • ∂(.sum 10 2 (total₂ 10 10)))

private theorem check_casimir : (casimirImage - casimirResult).isZero freeSig [] = true := by decide +kernel

end Formulas

/-! ### The values of the formulas -/

section Values

variable {K : Type*} [CommRing K] [Algebra ℚ K] {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] [DecidableEq I₁]
  [DecidableEq I₂] {B : Type*} [AddCommGroup B] [Module K B] [VertexSuperAlgebra K B] {p₁ : I₁ → Parity}
  {p₂ : I₂ → Parity} {Ψ : K} {φ : FreeGen I₁ I₂ → B} (h : HasOPE (freeOPE p₁ p₂ Ψ) φ)

local infixr:75 " ⊙ " => prod (𝕜 := K) (V := B) (-1)

variable (K φ) in
/-- The total current `D¹_bc` of the first block. -/
private def tot₁ (b c : I₁) : B := φ (.inr (.inl (.inl (b, c)))) +
  φ (.inr (.inl (.inr (.inr b)))) ⊙ φ (.inr (.inl (.inr (.inl c))))

variable (K φ) in
/-- The total current `D²_ij` of the second block. -/
private def tot₂ (i j : I₂) : B := φ (.inr (.inr (.inl (i, j)))) +
  φ (.inr (.inr (.inr (.inr i)))) ⊙ φ (.inr (.inr (.inr (.inl j))))

variable (p₁ p₂ Ψ φ) in
/-- The image of the total current `D_bi`. -/
private def low (b : I₁) (i : I₂) : B := blockImage p₁ p₂ Ψ φ 2 (.idx (.inl b)) (.idx (.inr i)) +
  blockImage p₁ p₂ Ψ φ 5 (.idx (.inl b)) .none ⊙ blockImage p₁ p₂ Ψ φ 8 .none (.idx (.inr i))

private theorem sum_one (F : I₁ ⊕ I₂ → B) : ∑ i with (freeReal h).so i = 1, F i = ∑ b, F (.inl b) := by
  change ∑ i with blockSort i = 1, F i = _
  rw [Finset.sum_filter, Fintype.sum_sum_type]
  simp [blockSort]

private theorem sum_two (F : I₁ ⊕ I₂ → B) : ∑ i with (freeReal h).so i = 2, F i = ∑ i, F (.inr i) := by
  change ∑ i with blockSort i = 2, F i = _
  rw [Finset.sum_filter, Fintype.sum_sum_type]
  simp [blockSort]

private theorem real_val : (freeReal h).val = blockVal p₁ p₂ Ψ := rfl

private theorem real_pa : (freeReal h).pa = pab (Sum.elim p₁ p₂) := rfl

private theorem real_g : (freeReal h).g = freeField φ := rfl

omit [Algebra ℚ K] [Fintype I₁] [Fintype I₂] [DecidableEq I₁] [DecidableEq I₂] in
private theorem sg_inl (a b : I₁) : sg K (Sum.elim p₁ p₂) (.inl a) (.inl b) = sg K p₁ a b := rfl

omit [Algebra ℚ K] [Fintype I₁] [Fintype I₂] [DecidableEq I₁] [DecidableEq I₂] in
private theorem sg_inr (a b : I₂) : sg K (Sum.elim p₁ p₂) (.inr a) (.inr b) = sg K p₂ a b := rfl

section Labels

variable {ρ : ℕ → Ix (I₁ ⊕ I₂)} {l r : ℕ} (h0 : ρ 0 = .none) (hl20 : (l = 20) = False) (hr20 : (r = 20) = False)
  (hl21 : (l = 21) = False) (hr21 : (r = 21) = False)

include h0 in
private theorem val_total₁ {b c : I₁} (hb : ρ l = .idx (.inl b)) (hc : ρ r = .idx (.inl c)) :
    (total₁ l r).val (freeReal h) ρ = tot₁ K φ b c := by
  eval_formula [total₁, tot₁, h0, hb, hc, real_g, freeField, blockField]

include h0 in
private theorem val_total₂ {i j : I₂} (hi : ρ l = .idx (.inr i)) (hj : ρ r = .idx (.inr j)) :
    (total₂ l r).val (freeReal h) ρ = tot₂ K φ i j := by
  eval_formula [total₂, tot₂, h0, hi, hj, real_g, freeField, blockField]

include h0 hl20 hr20 in
private theorem val_imD₁₁ {b c : I₁} (hb : ρ l = .idx (.inl b)) (hc : ρ r = .idx (.inl c)) :
    (imD₁₁ l r).val (freeReal h) ρ =
      tot₁ K φ b c + ∑ i, φ (.inl (.inr (i, b))) ⊙ φ (.inl (.inl (i, c))) := by
  eval_formula [imD₁₁, total₁, tot₁, h0, hb, hc, hl20, hr20, sum_two, real_g, freeField, blockField]

include h0 hl20 hr20 in
private theorem val_imD₂₂ {i j : I₂} (hi : ρ l = .idx (.inr i)) (hj : ρ r = .idx (.inr j)) :
    (imD₂₂ l r).val (freeReal h) ρ = tot₂ K φ i j -
      ∑ b, (sg K p₂ i i * sg K p₁ b b) • φ (.inl (.inl (i, b))) ⊙ φ (.inl (.inr (j, b))) := by
  eval_formula [imD₂₂, total₂, tot₂, h0, hi, hj, hl20, hr20, sum_one, real_g, real_pa, sg_inl, sg_inr, freeField,
    blockField]

private theorem val_imD₂₁ {i : I₂} {b : I₁} (hi : ρ l = .idx (.inr i)) (hb : ρ r = .idx (.inl b)) :
    (imD₂₁ l r).val (freeReal h) ρ = sg K p₂ i i • φ (.inl (.inl (i, b))) := by
  eval_formula [imD₂₁, hi, hb, real_g, real_pa, sg_inr, freeField]

include h0 hl20 hr20 hl21 hr21 in
private theorem val_imD₁₂ {b : I₁} {i : I₂} (hb : ρ l = .idx (.inl b)) (hi : ρ r = .idx (.inr i)) :
    (imD₁₂ l r).val (freeReal h) ρ = low p₁ p₂ Ψ φ b i := by
  have h2 : (image 2 l r).val (freeReal h) ρ = blockImage p₁ p₂ Ψ φ 2 (.idx (.inl b)) (.idx (.inr i)) := by
    eval_formula [image, blockImage, sum_one, sum_two, real_val, real_pa, real_g, sg_inl, sg_inr, h0, hl20, hl21, hr20,
      hr21, hi, hb, freeField, blockField]
  have h5 : (image 5 l 0).val (freeReal h) ρ = blockImage p₁ p₂ Ψ φ 5 (.idx (.inl b)) .none := by
    eval_formula [image, blockImage, sum_two, real_pa, real_g, sg_inr, h0, hl20, hb, freeField, blockField]
  have h8 : (image 8 0 r).val (freeReal h) ρ = blockImage p₁ p₂ Ψ φ 8 .none (.idx (.inr i)) := by
    eval_formula [image, blockImage, sum_one, real_pa, real_g, sg_inl, h0, hr20, hi, freeField, blockField]
  rw [imD₁₂, Expr.val_add, h2, low, ← h5, ← h8]
  rfl

end Labels

/-- The values of the labels `10` and `11`, if the other labels have no values. -/
private abbrev env (a b : I₁ ⊕ I₂) : ℕ → Ix (I₁ ⊕ I₂) :=
  Function.update (Function.update noLabels 10 (.idx a)) 11 (.idx b)

private theorem val_casimirImage : casimirImage.val (freeReal h) noLabels =
    ∑ b, ∑ c, sg K p₁ c c • (tot₁ K φ b c + ∑ i, φ (.inl (.inr (i, b))) ⊙ φ (.inl (.inl (i, c)))) ⊙
        (tot₁ K φ c b + ∑ i, φ (.inl (.inr (i, c))) ⊙ φ (.inl (.inl (i, b)))) +
      ∑ b, ∑ i, sg K p₂ i i • low p₁ p₂ Ψ φ b i ⊙ (sg K p₂ i i • φ (.inl (.inl (i, b)))) +
      (∑ i, ∑ b, sg K p₁ b b • (sg K p₂ i i • φ (.inl (.inl (i, b)))) ⊙ low p₁ p₂ Ψ φ b i +
        ∑ i, ∑ j, sg K p₂ j j • (tot₂ K φ i j - ∑ b, (sg K p₂ i i * sg K p₁ b b) •
          φ (.inl (.inl (i, b))) ⊙ φ (.inl (.inr (j, b)))) ⊙ (tot₂ K φ j i - ∑ b, (sg K p₂ j j * sg K p₁ b b) •
            φ (.inl (.inl (j, b))) ⊙ φ (.inl (.inr (i, b))))) := by
  have hs : ∀ a b, IndexCalculus.signValue (freeReal h).pa K (env a b) [(11, 11)] = sg K (Sum.elim p₁ p₂) b b :=
    fun a b => by
    eval_formula [env, real_pa]
  have n10 : ((10 : ℕ) = 20) = False := by simp
  have n11 : ((11 : ℕ) = 20) = False := by simp
  have m10 : ((10 : ℕ) = 21) = False := by simp
  have m11 : ((11 : ℕ) = 21) = False := by simp
  rw [casimirImage, Expr.val_add, Expr.val_add, Expr.val_add]
  refine congrArg₂ _ (congrArg₂ _ ?_ ?_) (congrArg₂ _ ?_ ?_)
  · refine (sum_one h _).trans (Finset.sum_congr rfl fun b _ => (sum_one h _).trans
      (Finset.sum_congr rfl fun c _ => ?_))
    exact congrArg₂ (· • ·) (hs _ _) (congrArg₂ (fun u v => u ⊙ v)
      (val_imD₁₁ h (l := 10) (r := 11) rfl n10 n11 rfl rfl) (val_imD₁₁ h (l := 11) (r := 10) rfl n11 n10 rfl rfl))
  · refine (sum_one h _).trans (Finset.sum_congr rfl fun b _ => (sum_two h _).trans
      (Finset.sum_congr rfl fun i _ => ?_))
    exact congrArg₂ (· • ·) (hs _ _) (congrArg₂ (fun u v => u ⊙ v)
      (val_imD₁₂ h (l := 10) (r := 11) rfl n10 n11 m10 m11 rfl rfl) (val_imD₂₁ h (l := 11) (r := 10) rfl rfl))
  · refine (sum_two h _).trans (Finset.sum_congr rfl fun i _ => (sum_one h _).trans
      (Finset.sum_congr rfl fun b _ => ?_))
    exact congrArg₂ (· • ·) (hs _ _) (congrArg₂ (fun u v => u ⊙ v)
      (val_imD₂₁ h (l := 10) (r := 11) rfl rfl) (val_imD₁₂ h (l := 11) (r := 10) rfl n11 n10 m11 m10 rfl rfl))
  · refine (sum_two h _).trans (Finset.sum_congr rfl fun i _ => (sum_two h _).trans
      (Finset.sum_congr rfl fun j _ => ?_))
    exact congrArg₂ (· • ·) (hs _ _) (congrArg₂ (fun u v => u ⊙ v)
      (val_imD₂₂ h (l := 10) (r := 11) rfl n10 n11 rfl rfl) (val_imD₂₂ h (l := 11) (r := 10) rfl n11 n10 rfl rfl))

private theorem val_casimirResult : casimirResult.val (freeReal h) noLabels =
    ∑ b, ∑ c, sg K p₁ c c • tot₁ K φ b c ⊙ tot₁ K φ c b + ∑ i, ∑ j, sg K p₂ j j • tot₂ K φ i j ⊙ tot₂ K φ j i +
      (2 * (Ψ - 1)) • ∑ i, ∑ b, (sg K p₂ i i * sg K p₁ b b) •
        φ (.inl (.inl (i, b))) ⊙ T (𝕜 := K) (φ (.inl (.inr (i, b)))) +
      (2 : K) • ∑ i, ∑ b, (sg K p₂ i i * sg K p₁ b b) •
        φ (.inl (.inl (i, b))) ⊙ φ (.inr (.inl (.inr (.inr b)))) ⊙ φ (.inr (.inr (.inr (.inl i)))) +
      (sdim K p₂ • T (𝕜 := K) (∑ b, tot₁ K φ b b) - sdim K p₁ • T (𝕜 := K) (∑ i, tot₂ K φ i i)) := by
  eval_formula [casimirResult, total₁, total₂, tot₁, tot₂, sum_one, sum_two, real_val, real_pa, real_g, sg_inl, sg_inr,
    freeField, blockField]

/-- The two sides agree for every system of free fields. -/
private theorem casimir_free : casimirImage.val (freeReal h) noLabels =
    casimirResult.val (freeReal h) noLabels := by
  have h1 := Expr.val_eq_zero (freeReal h) freeSig_wf (ρ := noLabels) ⟨rfl, rfl, by simp⟩ check_casimir
  rwa [Expr.val_sub, sub_eq_zero] at h1

end Values

/-! ### The image of the Casimir vector -/

section Casimir

variable {K : Type*} [Field K] [Algebra ℚ K] {I I₁ I₂ : Type*} [Fintype I] [DecidableEq I] [Fintype I₁] [DecidableEq I₁]
  [Fintype I₂] [DecidableEq I₂] {p : I → Parity} {p₁ : I₁ → Parity} {p₂ : I₂ → Parity} {Ψ : K} {C : Type*}
  [AddCommGroup C] [Module K C] [VertexSuperAlgebra K C] {τ : BlockGen I₁ I₂ → C}
  (hτ : HasOPE (blockOPE p₁ p₂ Ψ) τ) (e : I ≃ I₁ ⊕ I₂) (hp : ∀ a, p a = Sum.elim p₁ p₂ (e a))

omit [Fintype I₁] [Fintype I₂] in
/-- Products of two vectors of the second factor. -/
private theorem inr_prod (x y : C) (n : ℤ) :
    prod (𝕜 := K) n (vac (𝕜 := K) (V := FreePairs K (pairPar p₁ p₂)) ⊗ₜ[K] x) (vac (𝕜 := K) ⊗ₜ[K] y) =
      vac (𝕜 := K) ⊗ₜ[K] prod (𝕜 := K) n x y :=
  ((VertexAlgebraTools.tensorInrHom (𝕜 := K) (V := FreePairs K (pairPar p₁ p₂))).map_prod n x y).symm

omit [Fintype I₁] [Fintype I₂] in
private theorem tot₁_freeFields (b c : I₁) :
    tot₁ K (freeFields K p₁ p₂ τ) b c = vac (𝕜 := K) ⊗ₜ[K] blockTotal₁ K τ b c := by
  rw [blockTotal₁, TensorProduct.tmul_add, ← inr_prod]
  rfl

omit [Fintype I₁] [Fintype I₂] in
private theorem tot₂_freeFields (i j : I₂) :
    tot₂ K (freeFields K p₁ p₂ τ) i j = vac (𝕜 := K) ⊗ₜ[K] blockTotal₂ K τ i j := by
  rw [blockTotal₂, TensorProduct.tmul_add, ← inr_prod]
  rfl

/-- **The image of the normal ordered Casimir vector `C(D)` of the total currents in the free fields.** It is the sum of
the Casimir vectors of the total currents `D¹`, `D²` of the two blocks, of `2(Ψ-1) ∑ (-1)^{|i|+|b|} a_ib ∂s_bi`, of
`2 ∑ (-1)^{|i|+|b|} a_ib y¹_b x²_i`, and of the derivative of `d₂ ∑ D¹_bb - d₁ ∑ D²_ii`. -/
theorem blockHom_casimir : blockHom hτ e hp (casimirVector K p (totalCurrent p Ψ)) =
    vac (𝕜 := K) ⊗ₜ[K] (casimirVector K p₁ (fun x => blockTotal₁ K τ x.1 x.2) +
        casimirVector K p₂ fun x => blockTotal₂ K τ x.1 x.2) +
      (2 * (Ψ - 1)) • pairStressX K (pairPar p₁ p₂) (Voa.gen (pairOPE K (pairPar p₁ p₂))) ⊗ₜ[K] vac (𝕜 := K) +
      (2 : K) • ∑ i, ∑ b, (sg K p₂ i i * sg K p₁ b b) • Voa.gen (pairOPE K (pairPar p₁ p₂)) (.inl (i, b)) ⊗ₜ[K]
        prod (𝕜 := K) (-1) (τ (.inl (.inr (.inr b)))) (τ (.inr (.inr (.inl i)))) +
      vac (𝕜 := K) ⊗ₜ[K] T (𝕜 := K) (sdim K p₂ • ∑ b, blockTotal₁ K τ b b - sdim K p₁ • ∑ i, blockTotal₂ K τ i i) := by
  have h := freeFields_hasOPE (p₁ := p₁) (p₂ := p₂) (Ψ := Ψ) hτ
  have hl : ∀ b, p (e.symm (.inl b)) = p₁ b := fun b => by rw [hp, e.apply_symm_apply]; rfl
  have hr : ∀ i, p (e.symm (.inr i)) = p₂ i := fun i => by rw [hp, e.apply_symm_apply]; rfl
  -- the image of the total current `D_bi`
  have h12 : ∀ b i, blockHom hτ e hp (totalCurrent p Ψ (e.symm (.inl b), e.symm (.inr i))) =
      low p₁ p₂ Ψ (freeFields K p₁ p₂ τ) b i := fun b i => by
    have h1 := blockHom_gen hτ e hp (.inl (e.symm (.inl b), e.symm (.inr i)))
    have h2 := blockHom_gen hτ e hp (.inr (.inr (e.symm (.inl b))))
    have h3 := blockHom_gen hτ e hp (.inr (.inl (e.symm (.inr i))))
    simp only [splitLab, Sum.elim_inl, Sum.elim_inr, Equiv.apply_symm_apply] at h1 h2 h3
    rw [totalCurrent_eq, map_add, VertexAlgHom.map_prod, h1, h2, h3]
    rfl
  -- the left side
  have hL : blockHom hτ e hp (casimirVector K p (totalCurrent p Ψ)) =
      casimirImage.val (freeReal h) noLabels := by
    have hsl : ∀ b, sg K p (e.symm (.inl b)) (e.symm (.inl b)) = sg K p₁ b b := fun b => by rw [sg, sg, hl]
    have hsr : ∀ i, sg K p (e.symm (.inr i)) (e.symm (.inr i)) = sg K p₂ i i := fun i => by rw [sg, sg, hr]
    rw [val_casimirImage, casimirVector, ← e.symm.sum_comp, Fintype.sum_sum_type]
    simp only [← e.symm.sum_comp fun b => sg K p b b • _, Fintype.sum_sum_type, map_add, map_sum, map_smul,
      VertexAlgHom.map_prod, blockHom_total₁, blockHom_total₂, blockHom_total, h12, tot₁_freeFields, tot₂_freeFields,
      hsl, hsr, Finset.sum_add_distrib]
    rfl
  -- products with a free pair
  have hinl : ∀ (a : (I₂ × I₁) ⊕ (I₂ × I₁)) (y : C), prod (𝕜 := K) (-1)
      (Voa.gen (pairOPE K (pairPar p₁ p₂)) a ⊗ₜ[K] vac (𝕜 := K)) (vac (𝕜 := K) ⊗ₜ[K] y) = Voa.gen _ a ⊗ₜ[K] y :=
    fun a y => by rw [VertexAlgebraTools.tensor_prod_vac_right_tmul, prod_vac_neg_one]
  have hstress : pairStressX K (pairPar p₁ p₂) (Voa.gen (pairOPE K (pairPar p₁ p₂))) ⊗ₜ[K] vac (𝕜 := K) (V := C) =
      ∑ i, ∑ b, (sg K p₂ i i * sg K p₁ b b) • prod (𝕜 := K) (-1) (freeFields K p₁ p₂ τ (.inl (.inl (i, b))))
        (T (𝕜 := K) (freeFields K p₁ p₂ τ (.inl (.inr (i, b))))) := by
    refine (map_pairStressX (VertexAlgebraTools.tensorInlHom (𝕜 := K) (W := C))).trans ?_
    rw [pairStressX, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
    rw [pairPar, sgn_add, sgn_eq, sgn_eq]
    rfl
  rw [hL, casimir_free, val_casimirResult, hstress]
  simp only [tot₁_freeFields, tot₂_freeFields, inr_prod, casimirVector, TensorProduct.tmul_add, TensorProduct.tmul_sub,
    TensorProduct.tmul_sum, TensorProduct.tmul_smul, map_sub, map_smul, map_sum, T_vac_tmul]
  refine congrArg₂ _ (congrArg₂ _ rfl (congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ =>
    congrArg _ ?_))) rfl
  rw [← hinl, ← inr_prod]
  rfl

end Casimir

end W1Infinity.BRST.Restriction
