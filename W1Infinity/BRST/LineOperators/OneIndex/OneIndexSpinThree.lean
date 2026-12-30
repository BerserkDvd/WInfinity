module

public import W1Infinity.BRST.Fields
public import VertexAlgebraTools.Modules.ZeroModes

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The field of spin three for one even index on lowest vectors

Let `a` be a current and `y`, `x` a pair of symplectic bosons in a vertex superalgebra, and consider the field `V` of
the coset for one even index, which is given by the formula `matterV'`. This file calculates its zero mode `V₍₂₎` on
vectors `Ω_c`, `c = 0, 1, 2, …`, on which `a₍₀₎` is a number `α` and the other nonnegative modes of `a` vanish.

* `spinThree_y`: let `y₍₋₁₎Ω_c = Ω_{c+1}`, `x₍₀₎Ω_c = cΩ_{c-1}`, and let the other nonnegative modes of `y` and `x`
  annihilate the vectors `Ω_c`.
* `spinThree_x`: the same with `x₍₋₁₎Ω_c = Ω_{c+1}` and `y₍₀₎Ω_c = -cΩ_{c-1}`.

*Proof.* By the rules for zero modes (`HasOnlyZeroMode.mul`) the zero mode of a normal ordered monomial in `a`, `y`, `x`
and their derivatives is a product of the operators `a₍₀₎`, `y₍₋₁₎`, `x₍₀₎` in the first case. For example the zero mode
of `y ∂x` is `-y₍₋₁₎x₍₀₎`, and the zero mode of `∂y x` is zero. On `Ω_c` such a product with `r` factors `y₍₋₁₎` and `r`
factors `x₍₀₎` is the number `c(c - 1)⋯(c - r + 1)`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open VertexAlgebraTools VertexSuperAlgebra

variable {K A : Type*} [Field K] [Algebra ℚ K] [AddCommGroup A] [Module K A] [VertexSuperAlgebra K A]
  {S : Submodule K A} {a y x : A} {k l : ℕ} {D Y X : Module.End K A}

local infixr:75 " ⊙ " => prod (𝕜 := K) (V := A) (-1)
local notation "∂" => T (𝕜 := K) (V := A)

/-- The field `6Ψ(Ψ-1)V` for one even index with the current `a` and the pair `y`, `x`. -/
def spinThree (Ψ : K) (a y x : A) : A :=
  (2 : K) • a ⊙ a ⊙ a + (6 * Ψ) • a ⊙ a ⊙ y ⊙ x + (6 * Ψ) • a ⊙ y ⊙ y ⊙ x ⊙ x +
    (6 * Ψ * (2 - Ψ)) • (a ⊙ ∂ y ⊙ x - a ⊙ y ⊙ ∂ x) + (2 * Ψ) • y ⊙ y ⊙ y ⊙ x ⊙ x ⊙ x +
    (3 * Ψ * (3 - Ψ)) • (∂ y ⊙ y ⊙ x ⊙ x - y ⊙ y ⊙ ∂ x ⊙ x) +
    (Ψ * (3 - 3 * Ψ + Ψ ^ 2)) • (∂ (∂ y) ⊙ x - (4 : K) • ∂ y ⊙ ∂ x + y ⊙ ∂ (∂ x))

/-- For one even index the field `matterV'` of the coset is `spinThree`. -/
theorem matterV'_unique {I : Type*} [Fintype I] [Unique I] {p : I → Parity} (hp : p default = Parity.even) (Ψ : K)
    (F : I × I → A) (φ : I ⊕ I → A) : matterV' K p Ψ F φ =
      spinThree Ψ (F (default, default)) (φ (.inr default)) (φ (.inl default)) := by
  have : CharZero K := algebraRat.charZero K
  have h1 : ratHalf K = 1 / 2 := by simp [ratHalf]
  have h2 : sdim K p = 1 := by simp [sdim, hp, sgn_even]
  have h3 : sg K p default default = 1 := by simp [sg, hp]
  rw [matterV', spinThree]
  simp only [Fintype.sum_unique, h1, h2, h3]
  match_scalars <;> field_simp <;> ring

/-- The zero mode of a normal ordered product of a field of the weight `h` with the zero mode `E` and of a field with
the zero mode `F`, see `HasOnlyZeroMode.mul`. -/
private abbrev top (h : ℕ) (E F : Module.End K A) : Module.End K A := if h = 0 then E * F else F * E

/-- The zero mode of `spinThree` in terms of the zero modes `D`, `Y`, `X` of `a`, `y`, `x`, where `y`, `x` have the
weights `k`, `l`. -/
private def spinThreeTop (Ψ : K) (k l : ℕ) (D Y X : Module.End K A) : Module.End K A :=
  (2 : K) • top 1 D (top 1 D D) + (6 * Ψ) • top 1 D (top 1 D (top k Y X)) +
    (6 * Ψ) • top 1 D (top k Y (top k Y (top l X X))) +
    (6 * Ψ * (2 - Ψ)) • (top 1 D (top (k + 1) ((-(k : K)) • Y) X) - top 1 D (top k Y ((-(l : K)) • X))) +
    (2 * Ψ) • top k Y (top k Y (top k Y (top l X (top l X X)))) +
    (3 * Ψ * (3 - Ψ)) • (top (k + 1) ((-(k : K)) • Y) (top k Y (top l X X)) -
      top k Y (top k Y (top (l + 1) ((-(l : K)) • X) X))) +
    (Ψ * (3 - 3 * Ψ + Ψ ^ 2)) • (top (k + 1 + 1) ((-((k + 1 : ℕ) : K)) • (-(k : K)) • Y) X -
      (4 : K) • top (k + 1) ((-(k : K)) • Y) ((-(l : K)) • X) + top k Y ((-((l + 1 : ℕ) : K)) • (-(l : K)) • X))

/-- **The zero mode of the field of spin three on lowest vectors** as an operator, for a current `a` and a pair `y`, `x`
with the weights `k`, `l`, `k + l = 1`. -/
private theorem top_spinThree (Ψ : K) (ha : HasOnlyZeroMode S a 1 D) (hy : HasOnlyZeroMode S y k Y)
    (hx : HasOnlyZeroMode S x l X)
    (h : k + l = 1) : HasZeroMode S (spinThree Ψ a y x) 3 (spinThreeTop Ψ k l D Y X) :=
  ((((((((ha.mul (ha.mul ha.hasZeroMode)).smul 2).add
    (((ha.mul (ha.mul (hy.mul hx.hasZeroMode))).cast (by omega)).smul (6 * Ψ))).add
    (((ha.mul (hy.mul (hy.mul (hx.mul hx.hasZeroMode)))).cast (by omega)).smul (6 * Ψ))).add
    ((((ha.mul (hy.derivative.mul hx.hasZeroMode)).cast (k := 3) (by omega)).sub
      ((ha.mul (hy.mul hx.derivative.hasZeroMode)).cast (by omega))).smul (6 * Ψ * (2 - Ψ)))).add
    (((hy.mul (hy.mul (hy.mul (hx.mul (hx.mul hx.hasZeroMode))))).cast (by omega)).smul (2 * Ψ))).add
    ((((hy.derivative.mul (hy.mul (hx.mul hx.hasZeroMode))).cast (k := 3) (by omega)).sub
      ((hy.mul (hy.mul (hx.derivative.mul hx.hasZeroMode))).cast (by omega))).smul (3 * Ψ * (3 - Ψ)))).add
    (((((hy.derivative.derivative.mul hx.hasZeroMode).cast (k := 3) (by omega)).sub
      (((hy.derivative.mul hx.derivative.hasZeroMode).cast (by omega)).smul 4)).add
        ((hy.mul hx.derivative.derivative.hasZeroMode).cast (by omega))).smul (Ψ * (3 - 3 * Ψ + Ψ ^ 2))))

/-- **The zero mode of the field of spin three on the vectors `Ω_c = (y₍₋₁₎)^c Ω₀`.** Let `a₍₀₎Ω_c = αΩ_c`,
`y₍₋₁₎Ω_c = Ω_{c+1}`, `x₍₀₎Ω_c = cΩ_{c-1}`, and let the other nonnegative modes of the three fields annihilate the
vectors. -/
theorem spinThree_y (Ψ : K) (ha : HasOnlyZeroMode S a 1 D) (hy : HasOnlyZeroMode S y 0 Y) (hx : HasOnlyZeroMode S x 1 X)
    {Ω : ℕ → A} (hΩ : ∀ c, Ω c ∈ S) {α : K} (hD : ∀ c, D (Ω c) = α • Ω c) (hY : ∀ c, Y (Ω c) = Ω (c + 1))
    (h0 : X (Ω 0) = 0) (hX : ∀ c : ℕ, X (Ω (c + 1)) = ((c : K) + 1) • Ω c) (c : ℕ) :
    prod (𝕜 := K) 2 (spinThree Ψ a y x) (Ω c) = (2 * α ^ 3 + 6 * Ψ * α ^ 2 * c + 6 * Ψ * α * (c * (c - 1)) +
      6 * Ψ * (2 - Ψ) * α * c + 2 * Ψ * (c * (c - 1) * (c - 2)) + 3 * Ψ * (3 - Ψ) * (c * (c - 1)) +
        2 * Ψ * (3 - 3 * Ψ + Ψ ^ 2) * c) • Ω c := by
  refine ((top_spinThree Ψ ha hy hx rfl).top (Ω c) (hΩ c)).trans ?_
  -- the products of the operators for small and for large `c`
  have h1 : X (Ω 1) = Ω 0 := by simpa using hX 0
  have h2 : X (Ω 2) = (2 : K) • Ω 1 := by have h := hX 1; push_cast at h; rw [h]; congr 1; norm_num
  rcases c with _ | _ | _ | c <;>
    simp only [spinThreeTop, top, one_ne_zero, ite_true, ite_false, Nat.add_eq_zero_iff, and_false, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, mul_apply_eq_comp, map_smul, hD, hY, h0, h1, h2, hX, map_zero,
      smul_zero, zero_add] <;>
    match_scalars <;> ring

/-- **The zero mode of the field of spin three on the vectors `Ω_c = (x₍₋₁₎)^c Ω₀`.** Let `a₍₀₎Ω_c = αΩ_c`,
`x₍₋₁₎Ω_c = Ω_{c+1}`, `y₍₀₎Ω_c = -cΩ_{c-1}`, and let the other nonnegative modes of the three fields annihilate the
vectors.
-/
theorem spinThree_x (Ψ : K) (ha : HasOnlyZeroMode S a 1 D) (hy : HasOnlyZeroMode S y 1 Y) (hx : HasOnlyZeroMode S x 0 X)
    {Ω : ℕ → A} (hΩ : ∀ c, Ω c ∈ S) {α : K} (hD : ∀ c, D (Ω c) = α • Ω c) (hX : ∀ c, X (Ω c) = Ω (c + 1))
    (h0 : Y (Ω 0) = 0) (hY : ∀ c : ℕ, Y (Ω (c + 1)) = (-((c : K) + 1)) • Ω c) (c : ℕ) :
    prod (𝕜 := K) 2 (spinThree Ψ a y x) (Ω c) = (2 * α ^ 3 - 6 * Ψ * α ^ 2 * c + 6 * Ψ * α * (c * (c - 1)) +
      6 * Ψ * (2 - Ψ) * α * c - 2 * Ψ * (c * (c - 1) * (c - 2)) - 3 * Ψ * (3 - Ψ) * (c * (c - 1)) -
        2 * Ψ * (3 - 3 * Ψ + Ψ ^ 2) * c) • Ω c := by
  refine ((top_spinThree Ψ ha hy hx rfl).top (Ω c) (hΩ c)).trans ?_
  have h1 : Y (Ω 1) = (-1 : K) • Ω 0 := by simpa using hY 0
  have h2 : Y (Ω 2) = (-2 : K) • Ω 1 := by have h := hY 1; push_cast at h; rw [h]; congr 1; norm_num
  rcases c with _ | _ | _ | c <;>
    simp only [spinThreeTop, top, one_ne_zero, ite_true, ite_false, Nat.add_eq_zero_iff, and_false, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, mul_apply_eq_comp, map_smul, hD, hX, h0, h1, h2, hY, map_zero,
      smul_zero, zero_add] <;>
    match_scalars <;> ring

end W1Infinity.BRST
