module

public import W1Infinity.Operators.Symbols
public import Mathlib.RingTheory.HahnSeries.Addition
public import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pseudodifferential operators and total order
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Algebra

/-- Multivariable formal pseudodifferential operators `\Psi\mathrm{DS}_n(R)` over an arbitrary
associative `𝕜`-algebra `R` with `n` commuting derivations `D : CommDerivFamily 𝕜 n R`.
Modeled as `HahnSeries ℤ (RawSymbol n R)` where the coefficient at Hahn exponent `k : ℤ` is
homogeneous of total `\xi`-degree `-k` (representing total `\xi`-order `-k`). -/
@[ext]
structure PsiDS {𝕜 : Type*} [CommRing 𝕜] {n : ℕ} {R : Type*} [Ring R] [Algebra 𝕜 R]
    (D : CommDerivFamily 𝕜 n R) where
  toHahn : HahnSeries ℤ (RawSymbol n R)
  isHomog : ∀ k : ℤ, RawSymbol.IsHomog (-k) (toHahn.coeff k)

namespace PsiDS

section Additive

variable {𝕜 : Type*} [CommRing 𝕜] {n : ℕ} {R : Type*} [Ring R] [Algebra 𝕜 R]
  {D : CommDerivFamily 𝕜 n R}

theorem toHahn_injective : Function.Injective (toHahn : PsiDS D → HahnSeries ℤ (RawSymbol n R)) :=
  fun _ _ h => PsiDS.ext h

theorem ext_coeff {F G : PsiDS D} (h : ∀ k : ℤ, F.toHahn.coeff k = G.toHahn.coeff k) : F = G :=
  PsiDS.ext (HahnSeries.ext (funext h))

/-- Extract the total-order-`m` homogeneous symbol of `F` (Hahn coefficient at `-m`). -/
def coeffOrd (F : PsiDS D) (m : ℤ) : RawSymbol n R :=
  F.toHahn.coeff (-m)

theorem ext_coeffOrd {F G : PsiDS D} (h : ∀ m : ℤ, F.coeffOrd m = G.coeffOrd m) : F = G :=
  ext_coeff fun k => by simpa [coeffOrd] using h (-k)

/-- Extract the coefficient of the monomial `\xi^\alpha` in `F`. -/
def coeffMono (F : PsiDS D) (α : Fin n → ℤ) : R :=
  (F.toHahn.coeff (-totalDegZ α)).coeff α

theorem toHahn_coeff_apply (F : PsiDS D) (k : ℤ) (α : Fin n → ℤ) :
    (F.toHahn.coeff k).coeff α = if totalDegZ α = -k then F.coeffMono α else 0 := by
  by_cases h : totalDegZ α = -k
  · simp only [h, ↓reduceIte, coeffMono, neg_neg]
  · simp only [h, ↓reduceIte]
    exact F.isHomog k α h

theorem ext_coeffMono {F G : PsiDS D} (h : ∀ α : Fin n → ℤ, F.coeffMono α = G.coeffMono α) : F = G := by
  refine ext_coeff fun k => AddMonoidAlgebra.coeff_injective (Finsupp.ext fun α => ?_)
  rw [toHahn_coeff_apply, toHahn_coeff_apply, h α]

instance : Zero (PsiDS D) := ⟨⟨0, fun _ => RawSymbol.isHomog_zero _⟩⟩
instance : Inhabited (PsiDS D) := ⟨0⟩
instance : Add (PsiDS D) :=
  ⟨fun F G => ⟨F.toHahn + G.toHahn, fun k => by
    rw [HahnSeries.coeff_add]; exact (F.isHomog k).add (G.isHomog k)⟩⟩
instance : Neg (PsiDS D) :=
  ⟨fun F => ⟨-F.toHahn, fun k => by
    rw [HahnSeries.coeff_neg]; exact (F.isHomog k).neg⟩⟩
instance : Sub (PsiDS D) :=
  ⟨fun F G => ⟨F.toHahn - G.toHahn, fun k => by
    rw [HahnSeries.coeff_sub]; exact (F.isHomog k).sub (G.isHomog k)⟩⟩
instance : SMul ℕ (PsiDS D) :=
  ⟨fun m F => ⟨m • F.toHahn, fun k => by
    change RawSymbol.IsHomog (-k) (m • F.toHahn.coeff k)
    exact (F.isHomog k).nsmul m⟩⟩
instance : SMul ℤ (PsiDS D) :=
  ⟨fun m F => ⟨m • F.toHahn, fun k => by
    change RawSymbol.IsHomog (-k) (m • F.toHahn.coeff k)
    exact (F.isHomog k).zsmul m⟩⟩
instance : SMul 𝕜 (PsiDS D) :=
  ⟨fun c F => ⟨c • F.toHahn, fun k => by
    rw [HahnSeries.coeff_smul]
    exact (F.isHomog k).smul c⟩⟩

@[simp] theorem toHahn_zero : (0 : PsiDS D).toHahn = 0 := rfl
@[simp] theorem toHahn_add (F G : PsiDS D) : (F + G).toHahn = F.toHahn + G.toHahn := rfl
@[simp] theorem toHahn_neg (F : PsiDS D) : (-F).toHahn = -F.toHahn := rfl
@[simp] theorem toHahn_sub (F G : PsiDS D) : (F - G).toHahn = F.toHahn - G.toHahn := rfl
@[simp] theorem toHahn_smul (c : 𝕜) (F : PsiDS D) : (c • F).toHahn = c • F.toHahn := rfl

instance : AddCommGroup (PsiDS D) :=
  toHahn_injective.addCommGroup toHahn rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

instance : Module 𝕜 (PsiDS D) :=
  toHahn_injective.module 𝕜
    { toFun := toHahn, map_zero' := rfl, map_add' := fun _ _ => rfl }
    (fun _ _ => rfl)

@[simp]
theorem toHahn_sum {ι : Type*} (s : Finset ι) (f : ι → PsiDS D) :
    (∑ i ∈ s, f i).toHahn = ∑ i ∈ s, (f i).toHahn := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Construct a `PsiDS D` from a coefficient function in Hahn exponents `k : ℤ` whose support is
bounded below and whose values are homogeneous of degree `-k`. -/
def ofHahnCoeff (f : ℤ → RawSymbol n R) (hf : BddBelow (Function.support f))
    (hhom : ∀ k : ℤ, RawSymbol.IsHomog (-k) (f k)) : PsiDS D :=
  ⟨HahnSeries.ofSuppBddBelow f hf, hhom⟩

@[simp]
theorem toHahn_coeff_ofHahnCoeff (f : ℤ → RawSymbol n R) (hf : BddBelow (Function.support f))
    (hhom : ∀ k : ℤ, RawSymbol.IsHomog (-k) (f k)) (k : ℤ) :
    (ofHahnCoeff (D := D) f hf hhom).toHahn.coeff k = f k :=
  rfl

/-- Monomial operator `r * \xi^\alpha` in `PsiDS D`. -/
def singleMon (α : Fin n → ℤ) (r : R) : PsiDS D :=
  ⟨HahnSeries.single (-totalDegZ α) (AddMonoidAlgebra.single α r), fun k => by
    rw [HahnSeries.coeff_single]
    split_ifs with h
    · subst h; exact RawSymbol.isHomog_single (by simp) r
    · exact RawSymbol.isHomog_zero _⟩

/-- 0-th order multiplication operator `ofCoeff r = r * \xi^0`. -/
def ofCoeff (r : R) : PsiDS D := singleMon 0 r

/-- Pure momentum monomial `\xi^\alpha = 1 * \xi^\alpha`. -/
def xiPow (α : Fin n → ℤ) : PsiDS D := singleMon α 1

/-- Coordinate momentum `\xi_r`. -/
def xi (r : Fin n) : PsiDS D := xiPow (Pi.single r 1)

/-- Formal inverse momentum `\xi_r^{-1}`. -/
def xiInv (r : Fin n) : PsiDS D := xiPow (Pi.single r (-1))

/-- Diagonal leading-symbol monomial `L_0 = \prod_{r=1}^n \xi_r = \xi^{(1,\dots,1)}`. -/
def L0 : PsiDS D := xiPow (fun _ => 1)

/-- Integer power `L_0^k = \xi^{(k,\dots,k)}` for any `k : ℤ`. -/
def L0Pow (k : ℤ) : PsiDS D := xiPow (fun _ => k)

instance : One (PsiDS D) := ⟨ofCoeff 1⟩

@[simp]
theorem toHahn_singleMon (α : Fin n → ℤ) (r : R) :
    (singleMon (D := D) α r).toHahn =
      HahnSeries.single (-totalDegZ α) (AddMonoidAlgebra.single α r) := rfl

@[simp]
theorem toHahn_one :
    (1 : PsiDS D).toHahn = HahnSeries.single 0 (1 : RawSymbol n R) := by
  change HahnSeries.single (-totalDegZ (0 : Fin n → ℤ)) (AddMonoidAlgebra.single 0 (1 : R)) = _
  simp [AddMonoidAlgebra.one_def]

@[simp]
theorem singleMon_zero (α : Fin n → ℤ) : singleMon (D := D) α 0 = 0 := by
  refine ext_coeff fun k => ?_; simp

theorem singleMon_add (α : Fin n → ℤ) (r s : R) :
    singleMon (D := D) α (r + s) = singleMon α r + singleMon α s := by
  refine ext_coeff fun k => ?_
  simp only [toHahn_add, HahnSeries.coeff_add, toHahn_singleMon, HahnSeries.coeff_single]
  split_ifs <;> simp [AddMonoidAlgebra.single_add]

theorem singleMon_smul (α : Fin n → ℤ) (c : 𝕜) (r : R) :
    singleMon (D := D) α (c • r) = c • singleMon α r := by
  refine ext_coeff fun k => ?_
  simp only [toHahn_smul, HahnSeries.coeff_smul, toHahn_singleMon, HahnSeries.coeff_single]
  split_ifs <;> simp [AddMonoidAlgebra.smul_single]

@[simp] theorem ofCoeff_zero : ofCoeff (D := D) 0 = 0 := singleMon_zero 0
@[simp] theorem ofCoeff_one : ofCoeff (D := D) 1 = 1 := rfl
@[simp] theorem ofCoeff_add (r s : R) : ofCoeff (D := D) (r + s) = ofCoeff r + ofCoeff s := singleMon_add 0 r s
@[simp] theorem ofCoeff_smul (c : 𝕜) (r : R) : ofCoeff (D := D) (c • r) = c • ofCoeff r := singleMon_smul 0 c r

open scoped Classical in
/-- Total `\xi`-order of a multivariable pseudodifferential operator:
`⊥` if `F = 0`, and `max {m | coeffOrd F m ≠ 0}` (`-F.toHahn.order`) otherwise. -/
def ordTot (F : PsiDS D) : WithBot ℤ :=
  if F = 0 then ⊥ else ((-F.toHahn.order : ℤ) : WithBot ℤ)

/-- Leading homogeneous symbol of `F : PsiDS D` (in total `\xi`-order `ordTot F`). -/
def leadingSymbol (F : PsiDS D) : RawSymbol n R :=
  F.toHahn.leadingCoeff

@[simp]
theorem ordTot_zero : ordTot (0 : PsiDS D) = ⊥ := by
  classical exact ite_eq_left rfl

theorem ordTot_of_ne_zero {F : PsiDS D} (hF : F ≠ 0) :
    ordTot F = ((-F.toHahn.order : ℤ) : WithBot ℤ) := by
  classical exact ite_eq_right hF

@[simp]
theorem ordTot_eq_bot {F : PsiDS D} : ordTot F = ⊥ ↔ F = 0 := by
  by_cases hF : F = 0
  · simp [hF]
  · simp [ordTot_of_ne_zero hF, hF]

theorem ordTot_le_iff {F : PsiDS D} {d : ℤ} :
    ordTot F ≤ (d : WithBot ℤ) ↔ ∀ k : ℤ, k < -d → F.toHahn.coeff k = 0 := by
  by_cases hF : F = 0
  · subst hF; simp
  · rw [ordTot_of_ne_zero hF, WithBot.coe_le_coe]
    have hH : F.toHahn ≠ 0 := fun h => hF (PsiDS.ext h)
    constructor
    · intro hd k hk
      exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)
    · intro h
      have hord : -d ≤ F.toHahn.order := (HahnSeries.le_order_iff_forall hH).mpr h
      omega

theorem toHahn_coeff_eq_zero_of_ordTot_le {F : PsiDS D} {d k : ℤ}
    (hF : ordTot F ≤ (d : WithBot ℤ)) (hk : k < -d) : F.toHahn.coeff k = 0 :=
  ordTot_le_iff.mp hF k hk

theorem ordTot_le_of_toHahn_coeff_eq_zero {F : PsiDS D} {d : ℤ}
    (h : ∀ k < -d, F.toHahn.coeff k = 0) : ordTot F ≤ (d : WithBot ℤ) :=
  ordTot_le_iff.mpr h

theorem leadingSymbol_ne_zero_of_ne_zero {F : PsiDS D} (hF : F ≠ 0) :
    leadingSymbol F ≠ 0 := by
  have hH : F.toHahn ≠ 0 := fun h => hF (PsiDS.ext h)
  exact HahnSeries.leadingCoeff_ne_zero.mpr hH

theorem leadingSymbol_isHomog {F : PsiDS D} :
    RawSymbol.IsHomog (-F.toHahn.order) (leadingSymbol F) := by
  rw [leadingSymbol, HahnSeries.leadingCoeff_eq]
  exact F.isHomog F.toHahn.order

theorem ordTot_add_le (F G : PsiDS D) : ordTot (F + G) ≤ max (ordTot F) (ordTot G) := by
  cases hF : ordTot F with
  | bot =>
    have h0 : F = 0 := ordTot_eq_bot.mp hF
    simp [h0]
  | coe dF =>
    cases hG : ordTot G with
    | bot =>
      have h0 : G = 0 := ordTot_eq_bot.mp hG
      simp [h0, hF]
    | coe dG =>
      rw [← WithBot.coe_max, ordTot_le_iff]
      intro k hk
      rw [toHahn_add, HahnSeries.coeff_add,
        toHahn_coeff_eq_zero_of_ordTot_le hF.le (by have := le_max_left dF dG; omega),
        toHahn_coeff_eq_zero_of_ordTot_le hG.le (by have := le_max_right dF dG; omega),
        add_zero]

@[simp]
theorem ordTot_neg (F : PsiDS D) : ordTot (-F) = ordTot F := by
  by_cases hF : F = 0
  · simp [hF]
  · have hneg : -F ≠ 0 := neg_ne_zero.mpr hF
    rw [ordTot_of_ne_zero hF, ordTot_of_ne_zero hneg, toHahn_neg, HahnSeries.order_neg]

theorem ordTot_sub_le (F G : PsiDS D) : ordTot (F - G) ≤ max (ordTot F) (ordTot G) := by
  rw [sub_eq_add_neg, ← ordTot_neg G]; exact ordTot_add_le F (-G)

theorem ordTot_smul_le (c : 𝕜) (F : PsiDS D) : ordTot (c • F) ≤ ordTot F := by
  cases hF : ordTot F with
  | bot =>
    have h0 : F = 0 := ordTot_eq_bot.mp hF
    simp [h0]
  | coe d =>
    refine ordTot_le_of_toHahn_coeff_eq_zero fun k hk => ?_
    rw [toHahn_smul, HahnSeries.coeff_smul, toHahn_coeff_eq_zero_of_ordTot_le hF.le hk, smul_zero]

theorem ordTot_sum_le {ι : Type*} (s : Finset ι) (f : ι → PsiDS D) (d : ℤ)
    (h : ∀ i ∈ s, ordTot (f i) ≤ (d : WithBot ℤ)) :
    ordTot (∑ i ∈ s, f i) ≤ (d : WithBot ℤ) := by
  refine ordTot_le_of_toHahn_coeff_eq_zero fun k hk => ?_
  rw [toHahn_sum, HahnSeries.coeff_sum]
  exact Finset.sum_eq_zero fun i hi => toHahn_coeff_eq_zero_of_ordTot_le (h i hi) hk

theorem ordTot_singleMon_le (α : Fin n → ℤ) (r : R) :
    ordTot (singleMon (D := D) α r) ≤ (totalDegZ α : WithBot ℤ) := by
  refine ordTot_le_of_toHahn_coeff_eq_zero fun k hk => ?_
  rw [toHahn_singleMon, HahnSeries.coeff_single_of_ne (by omega)]

theorem ordTot_one_le : ordTot (1 : PsiDS D) ≤ ((0 : ℤ) : WithBot ℤ) := by
  change ordTot (singleMon (D := D) 0 1) ≤ ((0 : ℤ) : WithBot ℤ)
  simpa using ordTot_singleMon_le (D := D) 0 1

end Additive

end PsiDS

end W1Infinity.Algebra
