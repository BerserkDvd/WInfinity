module

public import W1Infinity.BRST.SpectralFlow.Modules.LoopAlgebra

import Mathlib.Tactic.Abel

/-!
# Coefficients in the loop algebra

Let `V` be a vertex superalgebra. An element of the loop algebra `V ⊗ R[t, t⁻¹]` (`LoopAlgebra`) is a finite sum
`y = ∑ₖ yₖ tᵏ` with `yₖ ∈ V`. This file contains the coefficients `yₖ` and the formulas for the coefficients of
products and derivatives.

* `loopCoeff k`: the linear map `y ↦ yₖ`. Only finitely many coefficients are different from zero
  (`exists_loopCoeff_eq_zero`), and they determine `y` (`loop_ext`).
* `loop_induction`: a property of the elements of the loop algebra that holds for all `v tⁱ` and that is stable under
  sums holds for all elements.
* `loopCoeff_prod`: **the coefficients of a product** `(a tᵖ)₍ₙ₎y`,

      ((a tᵖ)₍ₙ₎y)ⱼ = ∑_{i ≥ 0} C(p, i) a₍ₙ₊ᵢ₎y_{j-p+i}.

* `loopT`, `loopT_prod`, `loopCoeff_ddt`: let `T₁` be the translation operator of `V`, applied to the coefficients. It
  is a derivation of the products of the loop algebra. The difference of the translation operator of the loop algebra
  and of `T₁` is the derivation `d/dt`, so its coefficients are `(j + 1) y_{j+1}`.

*Proof.* All statements are linear in `y`, and for `y = v tⁱ` they follow from the formula for the products in the loop
algebra (`prod_tmul_mono`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA VertexSuperAlgebra LaurentVoa
open W1Infinity.Algebra hiding invFact
open scoped TensorProduct

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-! ### The coefficients -/

/-- **The coefficient of `tᵏ`** in an element of the loop algebra `V ⊗ R[t, t⁻¹]`. -/
def loopCoeff (k : ℤ) : V ⊗[R] LaurentVoa R →ₗ[R] V :=
  TensorProduct.lift (lin (N := V →ₗ[R] V) fun i => if i = k then LinearMap.id else 0).flip

/-- The coefficients of `v tⁱ`. -/
theorem loopCoeff_tmul (k i : ℤ) (v : V) : loopCoeff k (v ⊗ₜ[R] mono R i) = if i = k then v else 0 := by
  rw [loopCoeff, TensorProduct.lift.tmul, LinearMap.flip_apply, lin_mono]
  split_ifs <;> rfl

/-- **Induction in the loop algebra**: every element is a finite sum of elements `v tⁱ`. -/
theorem loop_induction {P : V ⊗[R] LaurentVoa R → Prop} (mono : ∀ v i, P (v ⊗ₜ[R] LaurentVoa.mono R i))
    (add : ∀ x y, P x → P y → P (x + y)) (y : V ⊗[R] LaurentVoa R) : P y := by
  induction y using TensorProduct.inductionOn with
  | add x y hx hy => exact add x y hx hy
  | tmul v f =>
    have hf : f ∈ Submodule.span R (Set.range (LaurentVoa.mono R)) := (span_mono R).ge trivial
    induction hf using Submodule.span_induction generalizing v with
    | mem f hf => obtain ⟨i, rfl⟩ := hf; exact mono v i
    | zero => rw [TensorProduct.tmul_zero, ← TensorProduct.zero_tmul V (LaurentVoa.mono R 0)]; exact mono 0 0
    | add f g _ _ hf hg => rw [TensorProduct.tmul_add]; exact add _ _ (hf v) (hg v)
    | smul c f _ hf => rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']; exact hf (c • v)

/-- An element of the loop algebra is the sum of its terms `yᵢ tⁱ` with `|i| < M`, for all large `M`. -/
private theorem exists_eq_sum (y : V ⊗[R] LaurentVoa R) :
    ∃ N : ℕ, ∀ M, N ≤ M → y = ∑ i ∈ Finset.Ioo (-(M : ℤ)) M, loopCoeff i y ⊗ₜ mono R i := by
  induction y using loop_induction with
  | mono v i =>
    refine ⟨i.natAbs + 1, fun M hM => ?_⟩
    rw [Finset.sum_eq_single i (fun j _ hj => by
      rw [loopCoeff_tmul, ite_eq_right (Ne.symm hj), TensorProduct.zero_tmul]) fun h => absurd ?_ h, loopCoeff_tmul,
      ite_eq_left rfl]
    exact Finset.mem_Ioo.mpr (by omega)
  | add x y hx hy =>
    obtain ⟨N₁, h₁⟩ := hx
    obtain ⟨N₂, h₂⟩ := hy
    refine ⟨N₁ + N₂, fun M hM => ?_⟩
    conv_lhs => rw [h₁ M (by omega), h₂ M (by omega)]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [map_add, TensorProduct.add_tmul]

/-- Only finitely many coefficients of an element of the loop algebra are different from zero. -/
theorem exists_loopCoeff_eq_zero (y : V ⊗[R] LaurentVoa R) :
    ∃ N : ℕ, ∀ i : ℤ, N ≤ i.natAbs → loopCoeff i y = 0 := by
  obtain ⟨N, hN⟩ := exists_eq_sum y
  refine ⟨N, fun i hi => ?_⟩
  rw [hN N le_rfl, map_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [loopCoeff_tmul, ite_eq_right fun h => ?_]
  have := Finset.mem_Ioo.mp hj
  omega

/-- **An element of the loop algebra is determined by its coefficients.** -/
theorem loop_ext {x y : V ⊗[R] LaurentVoa R} (h : ∀ i, loopCoeff i x = loopCoeff i y) : x = y := by
  obtain ⟨N₁, h₁⟩ := exists_eq_sum x
  obtain ⟨N₂, h₂⟩ := exists_eq_sum y
  rw [h₁ (N₁ + N₂) (by omega), h₂ (N₁ + N₂) (by omega)]
  exact Finset.sum_congr rfl fun i _ => by rw [h]

/-! ### Products and derivatives -/

variable [Algebra ℚ R] [VertexSuperAlgebra R V]

/-- **The coefficients of a product with `a tᵖ`**: `((a tᵖ)₍ₙ₎y)ⱼ = ∑ᵢ C(p,i) a₍ₙ₊ᵢ₎y_{j-p+i}`, a sum over `i ≥ 0` with
finitely many nonzero terms. -/
theorem loopCoeff_prod (a : V) (p n j : ℤ) (y : V ⊗[R] LaurentVoa R) :
    loopCoeff j (prod (𝕜 := R) n (a ⊗ₜ[R] mono R p) y) =
      finiteSum fun i => genChoose (p : R) i • prod (𝕜 := R) (n + i) a (loopCoeff (j - p + i) y) := by
  induction y using loop_induction with
  | mono b q =>
    obtain ⟨N, hN⟩ := VertexSuperAlgebra.truncation_nat (𝕜 := R) a b n
    rw [prod_tmul_mono, map_finiteSum _ ⟨N, fun i hi => by rw [hN i hi, TensorProduct.zero_tmul, smul_zero]⟩]
    refine finiteSum_congr fun i => ?_
    rw [map_smul, loopCoeff_tmul, loopCoeff_tmul]
    by_cases h : q = j - p + i
    · rw [ite_eq_left h, ite_eq_left (by omega)]
    · rw [ite_eq_right h, ite_eq_right (by omega), map_zero]
  | add x y hx hy =>
    have hs : ∀ y : V ⊗[R] LaurentVoa R, ∃ N : ℕ, ∀ i : ℕ, N ≤ i →
        genChoose (p : R) i • prod (𝕜 := R) (n + i) a (loopCoeff (j - p + i) y) = 0 := fun y => by
      obtain ⟨N, hN⟩ := exists_loopCoeff_eq_zero y
      exact ⟨N + (j - p).natAbs, fun i hi => by rw [hN _ (by omega), map_zero, smul_zero]⟩
    rw [map_add, map_add, hx, hy, ← finiteSum_add (hs x) (hs y)]
    exact finiteSum_congr fun i => by rw [map_add, map_add, smul_add]

/-- The coefficients of `(a t⁰)₍ₙ₎y`: the element `a t⁰` of the loop algebra acts on every coefficient by `a₍ₙ₎`. -/
theorem loopCoeff_prod_one (a : V) (n j : ℤ) (y : V ⊗[R] LaurentVoa R) :
    loopCoeff j (prod (𝕜 := R) n (a ⊗ₜ[R] mono R 0) y) = prod (𝕜 := R) n a (loopCoeff j y) := by
  rw [loopCoeff_prod, finiteSum_eq_single 0 fun i hi => by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    rw [Int.cast_zero, genChoose_zero_succ, zero_smul], genChoose_zero_right, one_smul, Nat.cast_zero, sub_zero,
    add_zero, add_zero]

/-- The operator `T₁` on the loop algebra: the translation operator of `V`, applied to every coefficient. -/
def loopT : V ⊗[R] LaurentVoa R →ₗ[R] V ⊗[R] LaurentVoa R := TensorProduct.map (T (𝕜 := R)) LinearMap.id

/-- The operator `T₁` is a derivation of the products of the loop algebra. -/
theorem loopT_prod (n : ℤ) (x y : V ⊗[R] LaurentVoa R) :
    loopT (prod (𝕜 := R) n x y) = prod (𝕜 := R) n (loopT x) y + prod (𝕜 := R) n x (loopT y) := by
  induction x using loop_induction with
  | mono a p =>
    induction y using loop_induction with
    | mono b q =>
      change _ = prod (𝕜 := R) n (T (𝕜 := R) a ⊗ₜ[R] mono R p) _ + prod (𝕜 := R) n _ (T (𝕜 := R) b ⊗ₜ[R] mono R q)
      have hs : ∀ a b : V, ∃ N : ℕ, ∀ i : ℕ, N ≤ i →
          genChoose (p : R) i • prod (𝕜 := R) (n + i) a b ⊗ₜ[R] mono R (p + q - i) = 0 := fun a b => by
        obtain ⟨N, hN⟩ := VertexSuperAlgebra.truncation_nat (𝕜 := R) a b n
        exact ⟨N, fun i hi => by rw [hN i hi, TensorProduct.zero_tmul, smul_zero]⟩
      rw [prod_tmul_mono, prod_tmul_mono, prod_tmul_mono, map_finiteSum _ (hs a b), ← finiteSum_add (hs _ b) (hs a _)]
      refine finiteSum_congr fun i => ?_
      rw [map_smul, ← smul_add, ← TensorProduct.add_tmul, ← T_prod]
      rfl
    | add y z hy hz => rw [map_add, map_add, hy, hz, map_add, map_add, map_add]; abel
  | add x z hx hz =>
    rw [map_add, LinearMap.add_apply, map_add, hx, hz, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply]
    abel

/-- **The derivation `d/dt`** of the loop algebra is the difference of the translation operator and of `T₁`. Its
coefficients are `(j + 1) y_{j+1}`. -/
theorem loopCoeff_ddt (j : ℤ) (y : V ⊗[R] LaurentVoa R) :
    loopCoeff j (T (𝕜 := R) y - loopT y) = ((j + 1 : ℤ) : R) • loopCoeff (j + 1) y := by
  induction y using loop_induction with
  | mono v i =>
    have h : T (𝕜 := R) (v ⊗ₜ[R] mono R i) - loopT (v ⊗ₜ[R] mono R i) = (i : R) • v ⊗ₜ[R] mono R (i - 1) := by
      change (T (𝕜 := R) v ⊗ₜ[R] mono R i + v ⊗ₜ[R] ddt (mono R i)) - T (𝕜 := R) v ⊗ₜ[R] mono R i = _
      rw [add_sub_cancel_left, ddt, lin_mono, TensorProduct.tmul_smul]
    rw [h, map_smul, loopCoeff_tmul, loopCoeff_tmul]
    by_cases hi : i = j + 1
    · rw [ite_eq_left hi, ite_eq_left (by omega), hi]
    · rw [ite_eq_right hi, ite_eq_right (by omega), smul_zero, smul_zero]
  | add x y hx hy => rw [map_add, map_add, add_sub_add_comm, map_add, hx, hy, map_add, smul_add]

end W1Infinity.BRST
