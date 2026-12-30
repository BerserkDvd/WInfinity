module

public import RectangularW.Degenerate.Modes
public import RectangularW.MiuraSequence

import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Lines with matrix indices that end on the surface or cross it

This file specializes `VertexAlgebraTools.Modules.Insertions` to modules of `W_{1+∞}` with matrix coefficients and at
least two matrix indices. The operators are the modes `J^{ab}_n`, the operator `P₍₀₎` and the operators `𝓔^{ab}`,
`a ≠ b` (`RectangularW.Degenerate.Modes`). A line has a mass `e` and constant matrices `X^{ab}` with rows and columns in
a finite set `F`. There are three sorts:

* `leftEnd`: a line that ends from the left, a column of fields `φ_f(x) = x^s ∑ᵢ φ_{f,i} xⁱ`. Functions of `x`, the
  derivative and matrices act from the left. The conditions are (`isInsertion_leftEnd_iff`)

  `[J^{ab}_n, φ] = xⁿ X^{ab} φ`,   `[P₍₀₎, φ] = ε₂ ∂φ`,

  `[𝓔^{ab}, φ] = -e X^{ab} ∂φ + ε₁ ∑_{m ≥ 0} ∑_h x^m (J^{hb}_{-1-m} X^{ah} - J^{ah}_{-1-m} X^{hb}) φ`.
* `rightEnd`: a line that ends from the right, a row of fields. Functions of `x`, the derivative and matrices act from
  the right. The conditions are (`isInsertion_rightEnd_iff`)

  `[J^{ab}_n, φ] = -xⁿ φ X^{ab}`,   `[P₍₀₎, φ] = ε₂ ∂φ`,

  `[𝓔^{ab}, φ] = -e ∂φ X^{ab} + ε₁ ∑_{m ≥ 0} ∑_h x^{-1-m} φ (X^{ah} J^{hb}_m - X^{hb} J^{ah}_m)`.
* `crossing`: a line that crosses the surface, a matrix `O = ∑_r O_r(x) (-e∂)^{λ-r}` of operators. There are actions
  from both sides. The conditions are (`isInsertion_crossing_iff`)

  `[J^{ab}_n, O] = xⁿ X^{ab} O - O X^{ab} xⁿ`,   `[P₍₀₎, O] = ε₂ (∂O - O∂)`,

  `[𝓔^{ab}, O] = -e (∂X^{ab} O - O X^{ab} ∂) + ε₁ ∑_{m ≥ 0} ∑_h (x^m (J^{hb}_{-1-m} X^{ah} - J^{ah}_{-1-m} X^{hb}) O`
  `    + O (X^{ah} J^{hb}_m - X^{hb} J^{ah}_m) x^{-1-m})`.

  These are conditions for the coefficients of the powers `(-e∂)^{λ-r}`, `r ≥ 0`. On the right side of the last equation
  there is also the power `(-e∂)^{λ+1}`, with the coefficient `X^{ab} O₀ - O₀ X^{ab}`. That this coefficient vanishes is
  not a part of the definition. It is true if `O₀` is a multiple of the identity matrix, for example for the Miura
  operators.

If `ε₂` is invertible, the second condition says that translations act by derivatives. The commutator of the last
condition with `J^{ba}_0` gives the same condition for the differences `𝓔^{aa} - 𝓔^{bb}`.

For matrices of size one there are no operators `𝓔^{ab}` with `a ≠ b`, and one needs a condition of second order, with
the field of weight three, see `W1Infinity.Degenerate.Insertions`.
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra Filter
open Finset (range)

/-! ### The data of the three sorts of lines -/

section Data

variable {R : Type*} [CommRing R] {I F : Type*} [Fintype F]

/-- **A line that ends from the left**, with the matrices `X^{ab}`, the mass `e` and the power `x^s`. The basis vector
`(f, i)` of the test functions stands for the coefficient `φ_{f,i}`. -/
def leftEnd (ε₂ e s : R) (X : I → I → Matrix F F R) : LineData R (I × I) (ChargeIndex I) (F × ℤ →₀ R) where
  left p n := Finsupp.linearCombination R fun y => ∑ g, Finsupp.single (g, y.2 - n) (X p.1 p.2 y.1 g)
  right := 0
  kinetic
    | .translation => Finsupp.linearCombination R fun y => Finsupp.single (y.1, y.2 + 1) (ε₂ * ((y.2 : R) + 1 + s))
    | .charge a b _ => Finsupp.linearCombination R fun y =>
        ∑ g, Finsupp.single (g, y.2 + 1) (-(e * ((y.2 : R) + 1 + s)) * X a b y.1 g)
  potential := 0

/-- **A line that ends from the right**, with the matrices `X^{ab}`, the mass `e` and the power `x^s`. The basis vector
`(f, i)` of the test functions stands for the coefficient `φ_{f,i}`. -/
def rightEnd (ε₂ e s : R) (X : I → I → Matrix F F R) : LineData R (I × I) (ChargeIndex I) (F × ℤ →₀ R) where
  left := 0
  right p n := Finsupp.linearCombination R fun y => ∑ g, Finsupp.single (g, y.2 - n) (X p.1 p.2 g y.1)
  kinetic
    | .translation => Finsupp.linearCombination R fun y => Finsupp.single (y.1, y.2 + 1) (ε₂ * ((y.2 : R) + 1 + s))
    | .charge a b _ => Finsupp.linearCombination R fun y =>
        ∑ g, Finsupp.single (g, y.2 + 1) (-(e * ((y.2 : R) + 1 + s)) * X a b g y.1)
  potential := 0

variable [Algebra ℚ R]

/-- **A line that crosses the surface**, with the matrices `X^{ab}`, the mass `e` and the exponent `λ`. The basis vector
`(f, g, i, r)` of the test functions stands for the coefficient of `xⁱ (-e∂)^{λ-r}` in the entry `(f, g)`. The power
`(-e∂)^{λ+1}` in the commutator with `𝓔^{ab}` does not occur in these data, see the beginning of the file. -/
def crossing (ε₂ e lam : R) (X : I → I → Matrix F F R) :
    LineData R (I × I) (ChargeIndex I) (F × F × ℤ × ℕ →₀ R) where
  left p n := Finsupp.linearCombination R fun y =>
    ∑ h, Finsupp.single (h, y.2.1, y.2.2.1 - n, y.2.2.2) (X p.1 p.2 y.1 h)
  right p n := Finsupp.linearCombination R fun y => ∑ h, ∑ k ∈ range (y.2.2.2 + 1),
    Finsupp.single (y.1, h, y.2.2.1 - n + k, y.2.2.2 - k) (X p.1 p.2 h y.2.1 * (poleNum e lam y.2.2.2 k *
      genChoose (n : R) k))
  kinetic
    | .translation => Finsupp.linearCombination R fun y =>
        Finsupp.single (y.1, y.2.1, y.2.2.1 + 1, y.2.2.2) (ε₂ * ((y.2.2.1 : R) + 1))
    | .charge a b _ => Finsupp.linearCombination R fun y => ∑ h,
        (Finsupp.single (h, y.2.1, y.2.2.1 + 1, y.2.2.2) (-(e * ((y.2.2.1 : R) + 1)) * X a b y.1 h) +
          Finsupp.single (h, y.2.1, y.2.2.1, y.2.2.2 + 1) (X a b y.1 h) -
            Finsupp.single (y.1, h, y.2.2.1, y.2.2.2 + 1) (X a b h y.2.1))
  potential := 0

end Data

/-! ### The conditions for the coefficients -/

section Coproduct

variable {R : Type*} [CommRing R] {I : Type*} [Fintype I] {ε₁ : R}

/-- The sum over the terms of the coproduct of `𝓔^{ab}`. -/
theorem sum_chargeCoproduct {G : Type*} [AddCommGroup G] [Module R G] {a b : I} (hab : a ≠ b) (m : ℕ)
    (A : I × I → I × I → G) : ∑ s, (MatW1Inf.chargeCoproduct (I := I) ε₁).coeff (.charge a b hab) m s •
      A ((MatW1Inf.chargeCoproduct (I := I) ε₁).lower (.charge a b hab) s)
        ((MatW1Inf.chargeCoproduct (I := I) ε₁).raise (.charge a b hab) s) =
          ε₁ • ∑ h, (A (a, h) (h, b) - A (h, b) (a, h)) := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp only [MatW1Inf.chargeCoproduct, ite_true, Bool.false_eq_true, ite_false]
  module

/-- The coproduct of `P₍₀₎` has no additional terms. -/
theorem sum_chargeCoproduct_translation {G : Type*} [AddCommGroup G] [Module R G] (m : ℕ) (A : Bool × I → G) :
    ∑ s, (MatW1Inf.chargeCoproduct (I := I) ε₁).coeff .translation m s • A s = 0 :=
  Finset.sum_eq_zero fun s _ => zero_smul R (A s)

omit [Fintype I] in
/-- A statement about all indices of the operators is a statement about the translation and one about the `𝓔^{ab}`. -/
theorem forall_chargeIndex {p : ChargeIndex I → Prop} :
    (∀ b, p b) ↔ p .translation ∧ ∀ a b (h : a ≠ b), p (.charge a b h) :=
  ⟨fun h => ⟨h _, fun _ _ _ => h _⟩, fun h b => match b with
    | .translation => h.1
    | .charge a b hab => h.2 a b hab⟩

end Coproduct

section Conditions

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I] [Fintype I] [Nontrivial I]
  {ε₁ ε₂ ε₃ c e s lam : R} {F : Type*} [Fintype F] {X : I → I → Matrix F F R}
  {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [VertexModule R (MatW1Inf I R ε₁ ε₃ c) M] [VertexModule R (MatW1Inf I R ε₁ ε₃ c) N]

open MatW1Inf

/-- **The conditions for a line**, for data without a potential, and on a basis of the test functions. -/
theorem isInsertion_iff {κ : Type*} {d : LineData R (I × I) (ChargeIndex I) (κ →₀ R)}
    (hd : d.potential = 0) {O : (κ →₀ R) →ₗ[R] M →ₗ[R] N} :
    IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ ε₃ c M) (modeOperators ε₁ ε₃ c N) d O ↔
      (∀ (a b : I) (n : ℤ) (x : κ) (v : M), modeJ ε₁ ε₃ c N a b n (O (Finsupp.single x 1) v) =
        O (Finsupp.single x 1) (modeJ ε₁ ε₃ c M a b n v) +
          (O (d.left (a, b) n (Finsupp.single x 1)) v - O (d.right (a, b) n (Finsupp.single x 1)) v)) ∧
      (∀ (x : κ) (v : M), VertexModule.act (R := R) 0 (preStress (I := I) ε₁ ε₃ c) (O (Finsupp.single x 1) v) =
        O (Finsupp.single x 1) (VertexModule.act (R := R) 0 (preStress (I := I) ε₁ ε₃ c) v) +
          O (d.kinetic .translation (Finsupp.single x 1)) v) ∧
      ∀ (a b : I) (h : a ≠ b) (x : κ) (v : M), ∀ᶠ k : ℕ in atTop,
        chargeOp ε₁ ε₃ c N a b (O (Finsupp.single x 1) v) =
          O (Finsupp.single x 1) (chargeOp ε₁ ε₃ c M a b v) + O (d.kinetic (.charge a b h) (Finsupp.single x 1)) v +
            ε₁ • ∑ m ∈ range k, ∑ h, ((modeJ ε₁ ε₃ c N h b (-1 - m) (O (d.left (a, h) m (Finsupp.single x 1)) v) -
              O (d.right (h, b) (-1 - m) (Finsupp.single x 1)) (modeJ ε₁ ε₃ c M a h m v)) -
                (modeJ ε₁ ε₃ c N a h (-1 - m) (O (d.left (h, b) m (Finsupp.single x 1)) v) -
                  O (d.right (a, h) (-1 - m) (Finsupp.single x 1)) (modeJ ε₁ ε₃ c M h b m v))) := by
  rw [isInsertion_iff_single, forall_chargeIndex, Prod.forall]
  refine and_congr Iff.rfl (and_congr (forall_congr' fun x => forall_congr' fun v => ?_)
    (forall_congr' fun a => forall_congr' fun b => forall_congr' fun hab => forall_congr' fun x => forall_congr'
      fun v => eventually_congr (Eventually.of_forall fun k => ?_)))
  · simp only [sum_chargeCoproduct_translation, hd, Pi.zero_apply, LinearMap.zero_apply, map_zero, add_zero,
      Finset.sum_const_zero, eventually_const]
    exact Iff.rfl
  · have e : ∀ m : ℕ, -(m : ℤ) - ((1 : ℕ) : ℤ) = -1 - m := fun m => by push_cast; ring
    have h1 : ∀ m : ℕ, _ := fun m => sum_chargeCoproduct (R := R) (ε₁ := ε₁) hab m fun p q : I × I =>
      modeJ ε₁ ε₃ c N q.1 q.2 (-1 - m) (O (d.left p m (Finsupp.single x 1)) v) -
        O (d.right q (-1 - m) (Finsupp.single x 1)) (modeJ ε₁ ε₃ c M p.1 p.2 m v)
    rw [Finset.smul_sum, ← Finset.sum_congr rfl fun m _ => h1 m]
    simp only [hd, Pi.zero_apply, LinearMap.zero_apply, map_zero, zero_add, modeOperators,
      show (chargeCoproduct (I := I) ε₁).shift = 1 from rfl, e]

/-- **The conditions for a line that ends from the left**, in terms of the coefficients `φ_{f,i}`. -/
theorem isInsertion_leftEnd_iff {φ : F × ℤ → M →ₗ[R] N} :
    IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ ε₃ c M) (modeOperators ε₁ ε₃ c N)
      (leftEnd ε₂ e s X) (fieldOp φ) ↔
      (∀ (a b : I) (n : ℤ) (f : F) (i : ℤ) (v : M), modeJ ε₁ ε₃ c N a b n (φ (f, i) v) =
        φ (f, i) (modeJ ε₁ ε₃ c M a b n v) + ∑ g, X a b f g • φ (g, i - n) v) ∧
      (∀ (f : F) (i : ℤ) (v : M), VertexModule.act (R := R) 0 (preStress (I := I) ε₁ ε₃ c) (φ (f, i) v) =
        φ (f, i) (VertexModule.act (R := R) 0 (preStress (I := I) ε₁ ε₃ c) v) +
          (ε₂ * ((i : R) + 1 + s)) • φ (f, i + 1) v) ∧
      ∀ (a b : I), a ≠ b → ∀ (f : F) (i : ℤ) (v : M), ∀ᶠ k : ℕ in atTop,
        chargeOp ε₁ ε₃ c N a b (φ (f, i) v) = φ (f, i) (chargeOp ε₁ ε₃ c M a b v) -
          (e * ((i : R) + 1 + s)) • ∑ g, X a b f g • φ (g, i + 1) v + ε₁ • ∑ m ∈ range k, ∑ h,
            (modeJ ε₁ ε₃ c N h b (-1 - m) (∑ g, X a h f g • φ (g, i - m) v) -
              modeJ ε₁ ε₃ c N a h (-1 - m) (∑ g, X h b f g • φ (g, i - m) v)) := by
  rw [isInsertion_iff rfl]
  simp only [leftEnd, Prod.forall, fieldOp_single, one_smul, Finsupp.linearCombination_single, map_sum,
    LinearMap.sum_apply, LinearMap.smul_apply, Pi.zero_apply, LinearMap.zero_apply, map_zero, sub_zero, map_smul]
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun a => forall_congr' fun b => forall_congr' fun _ =>
    forall_congr' fun f => forall_congr' fun i => forall_congr' fun v => ?_))
  rw [sub_eq_add_neg, ← neg_smul, Finset.smul_sum]
  simp only [smul_smul]

/-- **The conditions for a line that ends from the right**, in terms of the coefficients `φ_{f,i}`. -/
theorem isInsertion_rightEnd_iff {φ : F × ℤ → M →ₗ[R] N} :
    IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ ε₃ c M) (modeOperators ε₁ ε₃ c N)
      (rightEnd ε₂ e s X) (fieldOp φ) ↔
      (∀ (a b : I) (n : ℤ) (f : F) (i : ℤ) (v : M), modeJ ε₁ ε₃ c N a b n (φ (f, i) v) =
        φ (f, i) (modeJ ε₁ ε₃ c M a b n v) - ∑ g, X a b g f • φ (g, i - n) v) ∧
      (∀ (f : F) (i : ℤ) (v : M), VertexModule.act (R := R) 0 (preStress (I := I) ε₁ ε₃ c) (φ (f, i) v) =
        φ (f, i) (VertexModule.act (R := R) 0 (preStress (I := I) ε₁ ε₃ c) v) +
          (ε₂ * ((i : R) + 1 + s)) • φ (f, i + 1) v) ∧
      ∀ (a b : I), a ≠ b → ∀ (f : F) (i : ℤ) (v : M), ∀ᶠ k : ℕ in atTop,
        chargeOp ε₁ ε₃ c N a b (φ (f, i) v) = φ (f, i) (chargeOp ε₁ ε₃ c M a b v) -
          (e * ((i : R) + 1 + s)) • ∑ g, X a b g f • φ (g, i + 1) v + ε₁ • ∑ m ∈ range k, ∑ h,
            (∑ g, X a h g f • φ (g, i + 1 + m) (modeJ ε₁ ε₃ c M h b m v) -
              ∑ g, X h b g f • φ (g, i + 1 + m) (modeJ ε₁ ε₃ c M a h m v)) := by
  rw [isInsertion_iff rfl]
  simp only [rightEnd, Prod.forall, fieldOp_single, one_smul, Finsupp.linearCombination_single, map_sum,
    LinearMap.sum_apply, LinearMap.smul_apply, Pi.zero_apply, LinearMap.zero_apply, map_zero, zero_sub]
  refine and_congr (forall_congr' fun a => forall_congr' fun b => forall_congr' fun n => forall_congr' fun f =>
    forall_congr' fun i => forall_congr' fun v => by rw [← sub_eq_add_neg]) (and_congr Iff.rfl (forall_congr' fun a =>
      forall_congr' fun b => forall_congr' fun _ => forall_congr' fun f => forall_congr' fun i => forall_congr'
        fun v => eventually_congr (Eventually.of_forall fun k => ?_)))
  have e1 : ∀ m : ℕ, i - (-1 - (m : ℤ)) = i + 1 + m := fun m => by ring
  rw [sub_eq_add_neg _ ((e * _) • _), ← neg_smul, Finset.smul_sum (r := -(e * _))]
  simp only [smul_smul, e1, neg_sub_neg]

/-- **The conditions for a line that crosses the surface**, in terms of the coefficients `O_{fg,i,r}` of
`xⁱ (-e∂)^{λ-r}`. -/
theorem isInsertion_crossing_iff {O : F × F × ℤ × ℕ → M →ₗ[R] N} :
    IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ ε₃ c M) (modeOperators ε₁ ε₃ c N)
      (crossing ε₂ e lam X) (fieldOp O) ↔
      (∀ (a b : I) (n : ℤ) (f g : F) (i : ℤ) (r : ℕ) (v : M), modeJ ε₁ ε₃ c N a b n (O (f, g, i, r) v) =
        O (f, g, i, r) (modeJ ε₁ ε₃ c M a b n v) + (∑ h, X a b f h • O (h, g, i - n, r) v -
          ∑ h, ∑ k ∈ range (r + 1), (X a b h g * (poleNum e lam r k * genChoose (n : R) k)) •
            O (f, h, i - n + k, r - k) v)) ∧
      (∀ (f g : F) (i : ℤ) (r : ℕ) (v : M),
        VertexModule.act (R := R) 0 (preStress (I := I) ε₁ ε₃ c) (O (f, g, i, r) v) =
          O (f, g, i, r) (VertexModule.act (R := R) 0 (preStress (I := I) ε₁ ε₃ c) v) +
            (ε₂ * ((i : R) + 1)) • O (f, g, i + 1, r) v) ∧
      ∀ (a b : I), a ≠ b → ∀ (f g : F) (i : ℤ) (r : ℕ) (v : M), ∀ᶠ k : ℕ in atTop,
        chargeOp ε₁ ε₃ c N a b (O (f, g, i, r) v) = O (f, g, i, r) (chargeOp ε₁ ε₃ c M a b v) +
          ∑ h, ((-(e * ((i : R) + 1)) * X a b f h) • O (h, g, i + 1, r) v + X a b f h • O (h, g, i, r + 1) v -
            X a b h g • O (f, h, i, r + 1) v) +
          ε₁ • ∑ m ∈ range k, ∑ h,
            ((modeJ ε₁ ε₃ c N h b (-1 - m) (∑ g', X a h f g' • O (g', g, i - m, r) v) -
              ∑ g', ∑ l ∈ range (r + 1), (X h b g' g * (poleNum e lam r l * genChoose ((-1 - m : ℤ) : R) l)) •
                O (f, g', i + 1 + m + l, r - l) (modeJ ε₁ ε₃ c M a h m v)) -
            (modeJ ε₁ ε₃ c N a h (-1 - m) (∑ g', X h b f g' • O (g', g, i - m, r) v) -
              ∑ g', ∑ l ∈ range (r + 1), (X a h g' g * (poleNum e lam r l * genChoose ((-1 - m : ℤ) : R) l)) •
                O (f, g', i + 1 + m + l, r - l) (modeJ ε₁ ε₃ c M h b m v))) := by
  rw [isInsertion_iff rfl]
  have e1 : ∀ (i : ℤ) (m : ℕ), i - (-1 - (m : ℤ)) = i + 1 + m := fun i m => by ring
  simp only [crossing, Prod.forall, fieldOp_single, one_smul, Finsupp.linearCombination_single, map_sum, map_add,
    map_sub, map_smul, LinearMap.sum_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, e1]

end Conditions

end RectangularW
