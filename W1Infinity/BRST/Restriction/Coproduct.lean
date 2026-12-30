module

public import W1Infinity.BRST.Restriction.Words

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The restriction of `J`, `T` and `V`

Let the set of indices be the union of two blocks `I₁`, `I₂`. The theorems `restrict_J`, `restrict_T`, `restrict_V`
compute the restrictions of the elements `J`, `T`, `V` of the coset to the two blocks. The results lie in the tensor
product `Matter p₁ Ψ ⊗ Matter p₂ Ψ` of the algebras for the two blocks. They are the coproduct formulas `copJ`,
`copT`, `copV` with the elements `J`, `T`, `V` of the two blocks and with the parameters `σ₃ = -Ψ(Ψ-1)` and
`ψ = -d/(Ψ(Ψ-1))`, where `d` is the superdimension of the block.

*Proof.* The formulas for `Ψ(Ψ-1) J`, `2Ψ(Ψ-1) T`, `12Ψ(Ψ-1) V` in the currents and pairs with indices in two blocks
(`splitE`) and the formulas for the coproducts (`copJFormula`, `copTFormula`, `copVFormula`) are compared with the test
of `W1Infinity.BRST.Restriction.Words`. This is a calculation with polynomial coefficients. The rest of the file
determines the values of the formulas.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Restriction

open VertexAlgebraTools FreePairs VertexSuperAlgebra LinearOPE IndexCalculus W1Infinity.Calc IndexCalculus.Poly
  MatterFields
open scoped TensorProduct

/-! ### The calculations -/

section Formulas

local infixr:75 " ⊙ " => Expr.mul (-1)
local prefix:max "∂" => Expr.der

/-- The currents and pairs with indices in `I₁ ⊕ I₂`. Their types depend on the sorts of the indices. -/
private def splitE : MatterExpr where
  A a b := .gen (currTy a.2 b.2) a.1 b.1
  y a := .gen (if a.2 = 1 then 5 else 7) a.1 0
  x a := .gen (if a.2 = 1 then 6 else 8) 0 a.1
  sum n f := .sum n 1 (f (n, 1)) + .sum n 2 (f (n, 2))

/-- The currents and pairs of the first block. -/
private def blockE₁ : MatterExpr := .gen 3 5 6 1

/-- The currents and pairs of the second block. -/
private def blockE₂ : MatterExpr := .gen 4 7 8 2

local notation "J₁" => matterJFormula blockE₁
local notation "J₂" => matterJFormula blockE₂
local notation "T₁" => matterTFormula blockE₁ pd
local notation "T₂" => matterTFormula blockE₂ pd'
local notation "V₁" => matterVFormula blockE₁ pd
local notation "V₂" => matterVFormula blockE₂ pd'

/-- The formula for `Ψ(Ψ-1)` times the coproduct of `J`. -/
private def copJFormula : Expr := J₁ + J₂

/-- The formula for `2Ψ(Ψ-1)` times the coproduct of `T`. -/
private def copTFormula : Expr := T₁ + T₂ + pd • ∂ J₂ - pd' • ∂ J₁

/-- The formula for `12Ψ(Ψ-1)` times the coproduct of `V`. -/
private def copVFormula : Expr :=
  V₁ + V₂ - (6 : Poly) • (J₁ ⊙ ∂ J₂) + (6 : Poly) • (∂ J₁ ⊙ J₂) + (3 * pd) • ∂ T₂ - (3 * pd') • ∂ T₁ +
    (pd' * (pd' - pd)) • ∂ (∂ J₁) + (pd * (pd - pd')) • ∂ (∂ J₂)

private theorem restrictOK_J : restrictOK (matterJFormula splitE) copJFormula = true := by decide +kernel

private theorem restrictOK_T : restrictOK (matterTFormula splitE (pd + pd')) copTFormula = true := by decide +kernel

private theorem restrictOK_V : restrictOK (matterVFormula splitE (pd + pd')) copVFormula = true := by decide +kernel

end Formulas

/-! ### The values of the formulas -/

section Values

variable {K : Type*} [Field K] [Algebra ℚ K] {I I₁ I₂ : Type*} [Fintype I] [DecidableEq I] [Fintype I₁] [DecidableEq I₁]
  [Fintype I₂] [DecidableEq I₂] {p : I → Parity} (p₁ : I₁ → Parity) (p₂ : I₂ → Parity) (Ψ : K)

/-- The currents and pairs of the two factors of `Matter p₁ Ψ ⊗ Matter p₂ Ψ`. -/
def twoMatter : BlockGen I₁ I₂ → Matter p₁ Ψ ⊗[K] Matter p₂ Ψ :=
  Sum.elim (fun g => Sum.elim (matterCurr p₁ Ψ) (matterPair p₁ Ψ) g ⊗ₜ vac (𝕜 := K))
    fun g => vac (𝕜 := K) ⊗ₜ Sum.elim (matterCurr p₂ Ψ) (matterPair p₂ Ψ) g

/-- The operator products of the currents and pairs of the two factors. -/
theorem twoMatter_hasOPE : HasOPE (blockOPE p₁ p₂ Ψ) (twoMatter p₁ p₂ Ψ) :=
  ((matter_hasOPE p₁ Ψ).map VertexAlgebraTools.tensorInlHom).sum
    ((matter_hasOPE p₂ Ψ).map VertexAlgebraTools.tensorInrHom)
    fun _ _ n => VertexAlgebraTools.tensor_prod_left_right_nonneg (Int.natCast_nonneg n) _ _

/-- The realization of `blockSig` in `Matter p₁ Ψ ⊗ Matter p₂ Ψ`. -/
private def twoReal : Realization blockSig K (Matter p₁ Ψ ⊗[K] Matter p₂ Ψ) (I₁ ⊕ I₂) :=
  blockReal (twoMatter_hasOPE p₁ p₂ Ψ)

private theorem sum_one (F : I₁ ⊕ I₂ → Matter p₁ Ψ ⊗[K] Matter p₂ Ψ) :
    ∑ i with (twoReal p₁ p₂ Ψ).so i = 1, F i = ∑ b, F (.inl b) := by
  change ∑ i with blockSort i = 1, F i = _
  rw [Finset.sum_filter, Fintype.sum_sum_type]
  simp [blockSort]

private theorem sum_two (F : I₁ ⊕ I₂ → Matter p₁ Ψ ⊗[K] Matter p₂ Ψ) :
    ∑ i with (twoReal p₁ p₂ Ψ).so i = 2, F i = ∑ i, F (.inr i) := by
  change ∑ i with blockSort i = 2, F i = _
  rw [Finset.sum_filter, Fintype.sum_sum_type]
  simp [blockSort]

private theorem represents₁ : blockE₁.Represents (twoReal p₁ p₂ Ψ) Sum.inl p₁
    (fun x => matterCurr p₁ Ψ x ⊗ₜ vac (𝕜 := K)) fun a => matterPair p₁ Ψ a ⊗ₜ vac (𝕜 := K) :=
  IsMatter.represents
    { sum := sum_one p₁ p₂ Ψ
      so := fun _ => rfl
      pa := fun a => (toPar_pab p₁ a).symm
      curr := fun _ _ => rfl
      y := fun _ => rfl
      x := fun _ => rfl }

private theorem represents₂ : blockE₂.Represents (twoReal p₁ p₂ Ψ) Sum.inr p₂
    (fun x => vac (𝕜 := K) ⊗ₜ matterCurr p₂ Ψ x) fun a => vac (𝕜 := K) ⊗ₜ matterPair p₂ Ψ a :=
  IsMatter.represents
    { sum := sum_two p₁ p₂ Ψ
      so := fun _ => rfl
      pa := fun a => (toPar_pab p₂ a).symm
      curr := fun _ _ => rfl
      y := fun _ => rfl
      x := fun _ => rfl }

private theorem val_J₁ : (matterJFormula blockE₁).val (twoReal p₁ p₂ Ψ) noLabels =
    matterJ' K Ψ (matterCurr p₁ Ψ) (matterPair p₁ Ψ) ⊗ₜ[K] vac (𝕜 := K) :=
  ((represents₁ p₁ p₂ Ψ).val_J (ev_pΨ _ _) rfl).trans (map_matterJ' VertexAlgebraTools.tensorInlHom Ψ _ _).symm

private theorem val_J₂ : (matterJFormula blockE₂).val (twoReal p₁ p₂ Ψ) noLabels =
    vac (𝕜 := K) ⊗ₜ[K] matterJ' K Ψ (matterCurr p₂ Ψ) (matterPair p₂ Ψ) :=
  ((represents₂ p₁ p₂ Ψ).val_J (ev_pΨ _ _) rfl).trans (map_matterJ' VertexAlgebraTools.tensorInrHom Ψ _ _).symm

private theorem val_T₁ : (matterTFormula blockE₁ pd).val (twoReal p₁ p₂ Ψ) noLabels =
    matterT' K p₁ Ψ (matterCurr p₁ Ψ) (matterPair p₁ Ψ) ⊗ₜ[K] vac (𝕜 := K) :=
  ((represents₁ p₁ p₂ Ψ).val_T (ev_pΨ _ _) rfl (ev_pd _ _)).trans
    (map_matterT' VertexAlgebraTools.tensorInlHom p₁ Ψ _ _).symm

private theorem val_T₂ : (matterTFormula blockE₂ pd').val (twoReal p₁ p₂ Ψ) noLabels =
    vac (𝕜 := K) ⊗ₜ[K] matterT' K p₂ Ψ (matterCurr p₂ Ψ) (matterPair p₂ Ψ) :=
  ((represents₂ p₁ p₂ Ψ).val_T (ev_pΨ _ _) rfl (ev_pd' _ _)).trans
    (map_matterT' VertexAlgebraTools.tensorInrHom p₂ Ψ _ _).symm

private theorem val_V₁ : (matterVFormula blockE₁ pd).val (twoReal p₁ p₂ Ψ) noLabels =
    (2 : K) • matterV' K p₁ Ψ (matterCurr p₁ Ψ) (matterPair p₁ Ψ) ⊗ₜ[K] vac (𝕜 := K) :=
  ((represents₁ p₁ p₂ Ψ).val_V (ev_pΨ _ _) rfl (ev_pd _ _)).trans
    (congrArg _ (map_matterV' VertexAlgebraTools.tensorInlHom p₁ Ψ _ _).symm)

private theorem val_V₂ : (matterVFormula blockE₂ pd').val (twoReal p₁ p₂ Ψ) noLabels =
    (2 : K) • vac (𝕜 := K) ⊗ₜ[K] matterV' K p₂ Ψ (matterCurr p₂ Ψ) (matterPair p₂ Ψ) :=
  ((represents₂ p₁ p₂ Ψ).val_V (ev_pΨ _ _) rfl (ev_pd' _ _)).trans
    (congrArg _ (map_matterV' VertexAlgebraTools.tensorInrHom p₂ Ψ _ _).symm)

private theorem ev_two : ev (twoReal p₁ p₂ Ψ).val pd = sdim K p₁ ∧ ev (twoReal p₁ p₂ Ψ).val pd' = sdim K p₂ :=
  ⟨ev_pd _ _, ev_pd' _ _⟩

variable {p₁ p₂ Ψ} (e : I ≃ I₁ ⊕ I₂) (hp : ∀ a, p a = Sum.elim p₁ p₂ (e a))

private theorem represents_split :
    splitE.Represents (splitReal (Ψ := Ψ) e hp) e p (matterCurr p Ψ) (matterPair p Ψ) where
  sum n f φ := by
    change ∑ i with blockSort i = 1, _ + ∑ i with blockSort i = 2, _ = _
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib, ← e.sum_comp]
    refine Finset.sum_congr rfl fun a _ => ?_
    change _ = (f (n, blockSort (e a))).val _ _
    rcases e a with x | x
    · exact (congrArg₂ _ (ite_eq_left rfl) (ite_eq_right (show ¬(1 : ℕ) = 2 by decide))).trans (add_zero _)
    · exact (congrArg₂ _ (ite_eq_right (show ¬(2 : ℕ) = 1 by decide)) (ite_eq_left rfl)).trans (zero_add _)
  pa a := (hp a).trans (elim_eq_toPar p₁ p₂ _)
  curr φ m n a b h1 h2 := by simp [splitE, Expr.val, h1, h2, splitReal, Realization.ofHasOPE, matterField]
  y φ m a h0 h1 := by simp [splitE, Expr.val, h0, h1, splitReal, Realization.ofHasOPE, matterField]
  x φ m a h0 h1 := by simp [splitE, Expr.val, h0, h1, splitReal, Realization.ofHasOPE, matterField]

private theorem ev_split : ev (splitReal (Ψ := Ψ) e hp).val (pd + pd') = sdim K p :=
  (ev_hAdd _ _ _).trans ((congrArg₂ _ (ev_pd _ _) (ev_pd' _ _)).trans (sdim_sum e hp).symm)

/-! ### The restriction of the elements -/

/-- **The restriction of `J`** is `J ⊗ 1 + 1 ⊗ J`. -/
theorem restrict_J : restrict (twoMatter_hasOPE p₁ p₂ Ψ) e hp (cosetJ p Ψ) = copJ K (cosetJ p₁ Ψ) (cosetJ p₂ Ψ) := by
  have h := restrict_val (twoMatter_hasOPE p₁ p₂ Ψ) e hp restrictOK_J
  rw [(represents_split e hp).val_J (ev_pΨ _ _) rfl] at h
  rw [cosetJ, map_smul, h, copJFormula, Expr.val_add]
  change _ • ((matterJFormula blockE₁).val (twoReal p₁ p₂ Ψ) _ + (matterJFormula blockE₂).val (twoReal p₁ p₂ Ψ) _) = _
  rw [val_J₁, val_J₂, cosetJ, cosetJ, copJ, smul_add, TensorProduct.tmul_smul, TensorProduct.smul_tmul']

/-- **The restriction of `T`** is the coproduct of `T`, for `Ψ ≠ 0, 1`. -/
theorem restrict_T (h0 : Ψ ≠ 0) (h1 : Ψ ≠ 1) :
    restrict (twoMatter_hasOPE p₁ p₂ Ψ) e hp (cosetT p Ψ) =
      copT (-(Ψ * (Ψ - 1))) (-(sdim K p₁) / (Ψ * (Ψ - 1))) (-(sdim K p₂) / (Ψ * (Ψ - 1))) (cosetJ p₁ Ψ) (cosetT p₁ Ψ)
        (cosetJ p₂ Ψ) (cosetT p₂ Ψ) := by
  have h := restrict_val (twoMatter_hasOPE p₁ p₂ Ψ) e hp restrictOK_T
  rw [(represents_split e hp).val_T (ev_pΨ _ _) rfl (ev_split e hp)] at h
  change _ = copTFormula.val (twoReal p₁ p₂ Ψ) _ at h
  simp only [copTFormula, Expr.val_sub, Expr.val_smul, Expr.val, val_J₁, val_J₂, val_T₁, val_T₂, ev_two,
    T_tmul_vac, T_vac_tmul] at h
  have h1 : Ψ - 1 ≠ 0 := sub_ne_zero.mpr h1
  have ho : ratHalf K = 2⁻¹ := by simp [ratHalf]
  rw [cosetT, map_smul, h, cosetT, cosetT, cosetJ, cosetJ, copT, ho]
  simp only [map_smul, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul]
  match_scalars <;> field_simp

/-- **The restriction of `V`** is the coproduct of `V`, for `Ψ ≠ 0, 1`. -/
theorem restrict_V (h0 : Ψ ≠ 0) (h1 : Ψ ≠ 1) :
    restrict (twoMatter_hasOPE p₁ p₂ Ψ) e hp (cosetV p Ψ) =
      copV (-(Ψ * (Ψ - 1))) (-(sdim K p₁) / (Ψ * (Ψ - 1))) (-(sdim K p₂) / (Ψ * (Ψ - 1))) (cosetJ p₁ Ψ) (cosetT p₁ Ψ)
        (cosetV p₁ Ψ) (cosetJ p₂ Ψ) (cosetT p₂ Ψ) (cosetV p₂ Ψ) := by
  have h := restrict_val (twoMatter_hasOPE p₁ p₂ Ψ) e hp restrictOK_V
  rw [(represents_split e hp).val_V (ev_pΨ _ _) rfl (ev_split e hp)] at h
  change _ = copVFormula.val (twoReal p₁ p₂ Ψ) _ at h
  simp only [copVFormula, Expr.val_add, Expr.val_sub, Expr.val_smul, Expr.val, val_J₁, val_J₂, val_T₁, val_T₂, val_V₁,
    val_V₂, ev_two, ev_hMul, ev_hSub, ev_ofNat, T_tmul_vac, T_vac_tmul, VertexAlgebraTools.tensor_prod_vac_right_tmul,
    prod_vac_neg_one] at h
  have h1 : Ψ - 1 ≠ 0 := sub_ne_zero.mpr h1
  have ho : ratHalf K = 2⁻¹ := by simp [ratHalf]
  have h12 : algebraMap ℚ K (1 / 12) = 12⁻¹ := by simp
  have : CharZero K := algebraRat.charZero K
  have h2 := congrArg ((2 : K)⁻¹ • ·) h
  simp only [map_smul, smul_smul, inv_mul_cancel₀ (two_ne_zero' K), one_smul] at h2
  rw [cosetV, map_smul, h2, cosetV, cosetV, cosetT, cosetT, cosetJ, cosetJ, copV, ho, h12]
  simp only [map_smul, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_add, smul_sub, smul_smul]
  match_scalars <;> field_simp <;> ring

end Values

end W1Infinity.BRST.Restriction
