module

public import RectangularW.Degenerate.Lines
public import RectangularW.Degenerate.Multiplets
public import VertexAlgebraTools.Modules.FieldsFromVectors

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Lines that start from the vacuum module

Let `K ≥ 2` be the number of matrix indices, let `Kε₁ + ε₂ + ε₃ = 0`, and let `ε₂` be invertible. Let `M` be a module of
`W_{1+∞}` with matrix coefficients, and let `D = ε₂⁻¹P₍₀₎` be the translation operator on `M`. For arbitrary matrices
`X^{ab}` and an arbitrary mass `e` there are two notions:

* a line from the vacuum module to `M`, that is, a family of fields `φ_f(x) = ∑ᵢ φ_{f,i} xⁱ` whose coefficients are
  operators from the algebra to `M`, and which ends from the left or from the right (`leftEnd` and `rightEnd` in
  `RectangularW.Degenerate.Lines`);
* a multiplet, that is, a family of vectors `w_f` of `M` with the equations in `RectangularW.Degenerate.Multiplets`.

**Theorem** (`bijOn_leftEnd`, `bijOn_rightEnd`). Let `ε₃` be invertible as well. The map `φ ↦ φ(0)|0⟩` is a bijection
from the lines from the vacuum module to `M`, for which the powers of `x` in `φ(x)|0⟩` are bounded below, to the
multiplets in `M` with the same matrices and the same mass. Let `Y(y, x) = ∑ₙ y₍ₙ₎ x^{-n-1}` be the field of an element
`y` of the algebra on `M`. The inverse map sends the multiplet `w` to the fields (`vacuumField`)

`φ_f(x) y = e^{xD} Y(y, -x)w_f`.

So degenerate fields that start from the vacuum module and the vectors that they create are the same thing. The proof
has three parts.

* **Vectors from lines** (`isLeftMultiplet_of_insertion`, `isRightMultiplet_of_insertion`). Let `φ` be a line from any
  module `N` to `M`, and let the vector `v ∈ N` be annihilated by the modes `J^{ab}_n`, `n ≥ 0`, by `P₍₀₎` and by the
  operators `𝓔^{ab}`, `a ≠ b`. If the powers of `x` in `φ(x)v` are bounded below, then `φ(x)v` is a power series, the
  vectors `w_f = φ_f(0)v` are a multiplet, and `φ(x)v = e^{xD}w` (`leftEnd_apply_eq_exp`, `rightEnd_apply_eq_exp`).
  The equations for `w` are the coefficients of `x⁰` in the conditions for a line, applied to `v`.
* **Lines from vectors** (`IsLeftMultiplet.isInsertion`, `IsRightMultiplet.isInsertion`). We write
  `φ[w](x) = e^{xD} Y(·, -x)w` for the field of a vector `w`. If `J^{ab}_n w = 0` for all `a`, `b` and `n > 0`, then the
  general formulas of `VertexAlgebraTools.Modules.FieldsFromVectors` are

  `[J^{ab}_n, φ[w]] = xⁿ φ[J^{ab}_0 w]`,   `[(u₁^{ab})₍₀₎, φ[w]] = φ[(u₁^{ab})₍₀₎w]`.

  The relation at level one expresses `(u₁^{ab})₍₀₎w` by the vector `D J^{ab}_0 w`, whose field is a derivative, and by
  the vectors `J^{hb}_{-1} J^{ah}_0 w`, whose fields are normally ordered products. This gives the commutator of `φ[w]`
  with `𝓔^{ab}`, for every single vector `w` with the relation (`MatW1Inf.eventually_chargeOp_fieldOfVector_left`,
  `MatW1Inf.eventually_chargeOp_fieldOfVector_right`).
* **Uniqueness** (`MatW1Inf.insertion_ext`). If `ε₃` is invertible, then a line is determined by its value on a vector
  that generates the module from which it starts. This holds for lines of all sorts, also for those that cross the
  surface, because the vectors on which a line vanishes form a submodule (`MatW1Inf.isSubmodule_ker_insertion`): they
  are stable under the modes `J^{ab}_n` and under the operators `𝓔^{ab}`, `a ≠ b`, and this is enough
  (`MatW1Inf.isSubmodule_of_chargeOp`).
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra Filter
open Finset (range)

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I] [Fintype I] [Nontrivial I]

namespace MatW1Inf

/-! ### Uniqueness of lines -/

section Uniqueness

variable {ε₁ ε₃ c : R} {M : Type*} [AddCommGroup M] [Module R M] [VertexModule R (MatW1Inf I R ε₁ ε₃ c) M]

variable {N : Type*} [AddCommGroup N] [Module R N] [VertexModule R (MatW1Inf I R ε₁ ε₃ c) N] {P : Type*}
  [AddCommGroup P] [Module R P] {d : LineData R (I × I) (ChargeIndex I) P} {O O' : P →ₗ[R] M →ₗ[R] N}

/-- **The vectors on which a line vanishes form a submodule**, if `ε₃` is invertible. The data of the line are
arbitrary. -/
theorem isSubmodule_ker_insertion (hε₃ : IsUnit ε₃)
    (h : IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ ε₃ c M) (modeOperators ε₁ ε₃ c N) d O) :
    VertexModule.IsSubmodule R (MatW1Inf I R ε₁ ε₃ c) (⨅ f, LinearMap.ker (O f)) := by
  refine isSubmodule_of_chargeOp hε₃ (fun a b n x hx => ?_) fun a b hab x hx => ?_ <;>
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hx ⊢
  · exact h.current_eq_zero hx (a, b) n
  · exact h.charge_eq_zero hx (.charge a b hab)

/-- **Uniqueness of lines.** Let `ε₃` be invertible, and let the vector `v` generate the module `M`. Two lines from `M`
to `N` with the same data that agree on `v` are equal. -/
theorem insertion_ext (hε₃ : IsUnit ε₃) {v : M} (hv : VertexModule.generated R (MatW1Inf I R ε₁ ε₃ c) v = ⊤)
    (h : IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ ε₃ c M) (modeOperators ε₁ ε₃ c N) d O)
    (h' : IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ ε₃ c M) (modeOperators ε₁ ε₃ c N) d O')
    (he : ∀ f, O f v = O' f v) : O = O' := by
  have h1 : VertexModule.generated R (MatW1Inf I R ε₁ ε₃ c) v ≤ ⨅ f, LinearMap.ker ((O - O') f) :=
    VertexModule.generated_le (isSubmodule_ker_insertion hε₃ (h.sub h')) (by
      simp only [Submodule.mem_iInf, LinearMap.mem_ker]
      exact fun f => sub_eq_zero.mpr (he f))
  refine LinearMap.ext fun f => LinearMap.ext fun x => sub_eq_zero.mp ?_
  exact LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp (h1 (hv ▸ Submodule.mem_top : x ∈ _)) f)

end Uniqueness

end MatW1Inf

open MatW1Inf

/-! ### The vectors that a line creates -/

section Created

variable {ε₁ : R} {ε₂ : Rˣ} {ε₃ c : R} {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [VertexModule R (MatW1Inf I R ε₁ ε₃ c) M] [VertexModule R (MatW1Inf I R ε₁ ε₃ c) N] {F : Type*}
  {φ : F × ℤ → N →ₗ[R] M} {v : N}

/-- Translations act on the values of a line on a vector `v` with `P₍₀₎v = 0` by the derivative. -/
private theorem translationOp_coeff (h : ∀ (f : F) (i : ℤ) (v : N),
      VertexModule.act (R := R) 0 (preStress (I := I) ε₁ ε₃ c) (φ (f, i) v) =
        φ (f, i) (VertexModule.act (R := R) 0 (preStress (I := I) ε₁ ε₃ c) v) +
          ((ε₂ : R) * ((i : R) + 1 + 0)) • φ (f, i + 1) v)
    (hP : VertexModule.act (R := R) 0 (preStress (I := I) ε₁ ε₃ c) v = 0) (f : F) (i : ℤ) :
    translationOp (I := I) ε₁ ε₂ ε₃ c M (φ (f, i) v) = ((i : R) + 1) • φ (f, i + 1) v := by
  rw [translationOp, LinearMap.smul_apply, h, hP, map_zero, zero_add, add_zero, mul_smul, smul_smul, Units.inv_mul,
    one_smul]

variable [Fintype F] {e : R} {X : I → I → Matrix F F R}
  (hP : VertexModule.act (R := R) 0 (preStress (I := I) ε₁ ε₃ c) v = 0)

include hP

/-- **The values of a line on a vacuum vector**, for a line that ends from the left: if `P₍₀₎v = 0`, then
`φ_{f,i}v = Dⁱ φ_{f,0}v/i!` for `i ≥ 0`. So if `φ_f(x)v` is a power series, then it is `e^{xD} φ_f(0)v`. -/
theorem leftEnd_apply_eq_exp
    (h : IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ ε₃ c N) (modeOperators ε₁ ε₃ c M)
      (leftEnd (ε₂ : R) e 0 X) (fieldOp φ)) (f : F) (i : ℕ) :
    φ (f, i) v = invFact R i • (translationOp (I := I) ε₁ ε₂ ε₃ c M ^ i) (φ (f, 0) v) :=
  coeff_eq_exp_of_translation (f := fun i => φ (f, i) v) (translationOp_coeff (isInsertion_leftEnd_iff.mp h).2.1 hP f) i

/-- **The values of a line on a vacuum vector**, for a line that ends from the right: if `P₍₀₎v = 0`, then
`φ_{f,i}v = Dⁱ φ_{f,0}v/i!` for `i ≥ 0`. So if `φ_f(x)v` is a power series, then it is `e^{xD} φ_f(0)v`. -/
theorem rightEnd_apply_eq_exp
    (h : IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ ε₃ c N) (modeOperators ε₁ ε₃ c M)
      (rightEnd (ε₂ : R) e 0 X) (fieldOp φ)) (f : F) (i : ℕ) :
    φ (f, i) v = invFact R i • (translationOp (I := I) ε₁ ε₂ ε₃ c M ^ i) (φ (f, 0) v) :=
  coeff_eq_exp_of_translation (f := fun i => φ (f, i) v) (translationOp_coeff (isInsertion_rightEnd_iff.mp h).2.1 hP f)
    i

/-- **There are no negative powers**, for a line that ends from the left: if `P₍₀₎v = 0`, and the powers of `x` in
`φ_f(x)v` are bounded below, then `φ_f(x)v` is a power series. -/
theorem leftEnd_apply_eq_zero
    (h : IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ ε₃ c N) (modeOperators ε₁ ε₃ c M)
      (leftEnd (ε₂ : R) e 0 X) (fieldOp φ)) {f : F} (hφ : ∃ B : ℤ, ∀ i < B, φ (f, i) v = 0) {i : ℤ} (hi : i < 0) :
    φ (f, i) v = 0 :=
  coeff_eq_zero_of_translation (f := fun i => φ (f, i) v) (translationOp_coeff (isInsertion_leftEnd_iff.mp h).2.1 hP f)
    hφ hi

/-- **There are no negative powers**, for a line that ends from the right: if `P₍₀₎v = 0`, and the powers of `x` in
`φ_f(x)v` are bounded below, then `φ_f(x)v` is a power series. -/
theorem rightEnd_apply_eq_zero
    (h : IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ ε₃ c N) (modeOperators ε₁ ε₃ c M)
      (rightEnd (ε₂ : R) e 0 X) (fieldOp φ)) {f : F} (hφ : ∃ B : ℤ, ∀ i < B, φ (f, i) v = 0) {i : ℤ} (hi : i < 0) :
    φ (f, i) v = 0 :=
  coeff_eq_zero_of_translation (f := fun i => φ (f, i) v) (translationOp_coeff (isInsertion_rightEnd_iff.mp h).2.1 hP f)
    hφ hi

variable (hJ : ∀ (a b : I) (n : ℤ), 0 ≤ n → modeJ ε₁ ε₃ c N a b n v = 0)
  (hE : ∀ a b : I, a ≠ b → chargeOp ε₁ ε₃ c N a b v = 0) (hφ : ∀ f : F, ∃ B : ℤ, ∀ i < B, φ (f, i) v = 0)

include hJ hE hφ

/-- **The vectors that a line creates are a multiplet**, for a line that ends from the left. Let the vector `v` be
annihilated by the modes `J^{ab}_n`, `n ≥ 0`, by `P₍₀₎` and by the operators `𝓔^{ab}`, `a ≠ b`. If the powers of `x` in
`φ(x)v` are bounded below, then the vectors `φ_f(0)v` are a multiplet with the matrices and the mass of the line. -/
theorem isLeftMultiplet_of_insertion
    (h : IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ ε₃ c N) (modeOperators ε₁ ε₃ c M)
      (leftEnd (ε₂ : R) e 0 X) (fieldOp φ)) : IsLeftMultiplet ε₁ ε₂ ε₃ c e X fun f => φ (f, 0) v := by
  obtain ⟨h1, h2, h3⟩ := isInsertion_leftEnd_iff.mp h
  have h0 : ∀ (f : F) (i : ℤ), i < 0 → φ (f, i) v = 0 := fun f i hi => leftEnd_apply_eq_zero hP h (hφ f) hi
  have hpos : ∀ (f : F) (a b : I) (n : ℤ), 0 < n → modeJ ε₁ ε₃ c M a b n (φ (f, 0) v) = 0 := fun f a b n hn => by
    rw [h1, hJ a b n hn.le, map_zero, zero_add]
    exact Finset.sum_eq_zero fun g _ => by rw [h0 g _ (by omega), smul_zero]
  have hcharge : ∀ (a b : I) (f : F), modeJ ε₁ ε₃ c M a b 0 (φ (f, 0) v) = ∑ g, X a b f g • φ (g, 0) v :=
    fun a b f => by rw [h1, hJ a b 0 le_rfl, map_zero, zero_add, sub_zero]
  refine ⟨fun a b n hn f => hpos f a b n hn, hcharge, fun a b hab f => ?_⟩
  -- the coefficient of `x⁰` in the condition for `𝓔^{ab}`: only the term with `m = 0` contributes
  obtain ⟨k, hk, hk₀⟩ := ((h3 a b hab f 0 v).and (eventually_gt_atTop 0)).exists
  rw [hE a b hab, map_zero, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hk₀) fun m _ hm =>
    Finset.sum_eq_zero fun x _ => by
      rw [Finset.sum_eq_zero fun g _ => by rw [h0 g _ (by omega), smul_zero], Finset.sum_eq_zero fun g _ => by
        rw [h0 g _ (by omega), smul_zero], map_zero, map_zero, sub_zero],
    chargeOp_of_positive (hpos f)] at hk
  have hD : translationOp (I := I) ε₁ ε₂ ε₃ c M (modeJ ε₁ ε₃ c M a b 0 (φ (f, 0) v)) =
      ∑ g, X a b f g • φ (g, 0 + 1) v := by
    rw [hcharge, map_sum]
    exact Finset.sum_congr rfl fun g _ => by
      rw [map_smul, translationOp_coeff h2 hP, Int.cast_zero, zero_add (1 : R), one_smul]
  rw [sub_eq_iff_eq_add.mp hk, hD]
  simp only [hcharge, Nat.cast_zero, sub_zero, Finset.sum_sub_distrib, Int.cast_zero, zero_add, add_zero, mul_one]
  module

/-- **The vectors that a line creates are a multiplet**, for a line that ends from the right. Let the vector `v` be
annihilated by the modes `J^{ab}_n`, `n ≥ 0`, by `P₍₀₎` and by the operators `𝓔^{ab}`, `a ≠ b`. If the powers of `x` in
`φ(x)v` are bounded below, then the vectors `φ_f(0)v` are a multiplet with the matrices and the mass of the line. -/
theorem isRightMultiplet_of_insertion
    (h : IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ ε₃ c N) (modeOperators ε₁ ε₃ c M)
      (rightEnd (ε₂ : R) e 0 X) (fieldOp φ)) : IsRightMultiplet ε₁ ε₂ ε₃ c e X fun f => φ (f, 0) v := by
  obtain ⟨h1, h2, h3⟩ := isInsertion_rightEnd_iff.mp h
  have h0 : ∀ (f : F) (i : ℤ), i < 0 → φ (f, i) v = 0 := fun f i hi => rightEnd_apply_eq_zero hP h (hφ f) hi
  have hpos : ∀ (f : F) (a b : I) (n : ℤ), 0 < n → modeJ ε₁ ε₃ c M a b n (φ (f, 0) v) = 0 := fun f a b n hn => by
    rw [h1, hJ a b n hn.le, map_zero, zero_sub, neg_eq_zero]
    exact Finset.sum_eq_zero fun g _ => by rw [h0 g _ (by omega), smul_zero]
  have hcharge : ∀ (a b : I) (f : F), modeJ ε₁ ε₃ c M a b 0 (φ (f, 0) v) = -∑ g, X a b g f • φ (g, 0) v :=
    fun a b f => by rw [h1, hJ a b 0 le_rfl, map_zero, zero_sub, sub_zero]
  refine ⟨fun a b n hn f => hpos f a b n hn, hcharge, fun a b hab f => ?_⟩
  -- the coefficient of `x⁰` in the condition for `𝓔^{ab}`: the modes `J_m`, `m ≥ 0`, annihilate `v`
  obtain ⟨k, hk⟩ := (h3 a b hab f 0 v).exists
  rw [hE a b hab, map_zero, Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun x _ => by
      rw [hJ x b m (Int.natCast_nonneg m), hJ a x m (Int.natCast_nonneg m)]
      simp only [map_zero, smul_zero, Finset.sum_const_zero, sub_zero],
    smul_zero, add_zero, chargeOp_of_positive (hpos f)] at hk
  have hD : translationOp (I := I) ε₁ ε₂ ε₃ c M (modeJ ε₁ ε₃ c M a b 0 (φ (f, 0) v)) =
      -∑ g, X a b g f • φ (g, 0 + 1) v := by
    rw [hcharge, map_neg, map_sum]
    exact congrArg _ (Finset.sum_congr rfl fun g _ => by
      rw [map_smul, translationOp_coeff h2 hP, Int.cast_zero, zero_add (1 : R), one_smul])
  rw [sub_eq_iff_eq_add.mp hk, hD]
  simp only [Int.cast_zero, zero_add, add_zero, mul_one, zero_sub, smul_neg]

end Created

/-! ### The commutators of the fields of the vectors of a module -/

section Fields

variable {ε₁ : R} {ε₂ : Rˣ} {ε₃ c : R} {M : Type*} [AddCommGroup M] [Module R M]
  [VertexModule R (MatW1Inf I R ε₁ ε₃ c) M]

attribute [local instance] VertexModule.adjoint

/-- The algebra, which is a module over itself. -/
local notation "W" => MatW1Inf I R ε₁ ε₃ c

/-- The coefficient `Φ i w`, an operator from the algebra to `M`, of `xⁱ` in the field `φ[w](x) = e^{xD} Y(·, -x)w` of a
vector `w`. -/
local notation "Φ" => fieldOfVector (V := W) (translationOp (I := I) ε₁ ε₂ ε₃ c M)

namespace MatW1Inf

variable (hε : (Fintype.card I : R) * ε₁ + ε₂ + ε₃ = 0) {w : M}
  (hw : ∀ (a b : I) (n : ℤ), 0 < n → modeJ ε₁ ε₃ c M a b n w = 0)

include hε in
/-- **Translations** act on the field of a vector by the derivative: `[P₍₀₎, φ[w]] = ε₂ ∂φ[w]`. -/
theorem act_preStress_fieldOfVector (i : ℤ) (w : M) (y : W) :
    VertexModule.act (R := R) 0 (preStress (I := I) ε₁ ε₃ c) (Φ i w y) =
      Φ i w (VertexModule.act (R := R) 0 (preStress (I := I) ε₁ ε₃ c) y) +
        ((ε₂ : R) * ((i : R) + 1)) • Φ (i + 1) w y := by
  have hD := translationOp_act (M := M) (c := c) hε
  rw [act_zero_fieldOfVector hD, mul_smul, ← fieldOfVector_translate hD, ← LinearMap.smul_apply, ← map_smul,
    translationOp, LinearMap.smul_apply, smul_smul, Units.mul_inv, one_smul]
  rfl

include hε hw in
/-- **The commutators with the modes of weight one**: if `J^{ab}_n w = 0` for all `a`, `b` and `n > 0`, then
`[J^{ab}_n, φ[w]] = xⁿ φ[J^{ab}_0 w]` for all `n`. -/
theorem modeJ_fieldOfVector (a b : I) (n i : ℤ) (y : W) :
    modeJ ε₁ ε₃ c M a b n (Φ i w y) = Φ i w (modeJ ε₁ ε₃ c W a b n y) + Φ (i - n) (modeJ ε₁ ε₃ c M a b 0 w) y :=
  act_fieldOfVector_of_pos (translationOp_act hε) (fun j hj => hw a b j (by exact_mod_cast hj)) n i y

include hε in
/-- **The normally ordered product with a current**:
`φ[J^{ab}_{-1} w] = ∑_{m ≥ 0} (xᵐ J^{ab}_{-1-m} φ[w] + x^{-1-m} φ[w] J^{ab}_m)`. The sum is finite for every power of
`x` and on every vector: its partial sums become constant. -/
theorem eventually_fieldOfVector_modeJ (a b : I) (i : ℤ) (w : M) (y : W) : ∀ᶠ k : ℕ in atTop,
    Φ i (modeJ ε₁ ε₃ c M a b (-1) w) y = ∑ m ∈ range k, (modeJ ε₁ ε₃ c M a b (-1 - m) (Φ (i - m) w y) +
      Φ (i + 1 + m) w (modeJ ε₁ ε₃ c W a b m y)) := by
  obtain ⟨B, hB⟩ := exists_fieldOfVector_eq_zero (translationOp (I := I) ε₁ ε₂ ε₃ c M) w y
  obtain ⟨N, hN⟩ := smooth_modeJ ε₁ ε₃ c W a b y
  filter_upwards [eventually_ge_atTop (N + (i - B).toNat + 1)] with k hk
  refine (fieldOfVector_act_neg_one (translationOp_act hε) _ i w y).trans (finiteSum_eq_sum_range fun j hj => ?_)
  rw [hB _ (by omega), map_zero, zero_add]
  exact (congrArg _ (hN j (by omega))).trans (map_zero _)

include hε hw in
/-- **The commutator with `𝓔^{ab}`**: if `J^{ab}_n w = 0` for all `a`, `b` and `n > 0`, then `[𝓔^{ab}, φ[w]]` is equal
to `φ[(u₁^{ab})₍₀₎w] - ε₁ ∑_{m ≥ 0} ∑_h (xᵐ J^{ah}_{-1-m} φ[J^{hb}_0 w] + x^{-1-m} φ[J^{ah}_0 w] J^{hb}_m)`. -/
theorem eventually_chargeOp_fieldOfVector (a b : I) (i : ℤ) (y : W) : ∀ᶠ k : ℕ in atTop,
    chargeOp ε₁ ε₃ c M a b (Φ i w y) = Φ i w (chargeOp ε₁ ε₃ c W a b y) +
      Φ i (VertexModule.act (R := R) 0 (gen ε₁ ε₃ c 1 a b) w) y -
        ε₁ • ∑ m ∈ range k, ∑ h, (modeJ ε₁ ε₃ c M a h (-1 - m) (Φ (i - m) (modeJ ε₁ ε₃ c M h b 0 w) y) +
          Φ (i + 1 + m) (modeJ ε₁ ε₃ c M a h 0 w) (modeJ ε₁ ε₃ c W h b m y)) := by
  filter_upwards [eventually_chargeOp (ε₁ := ε₁) (ε₃ := ε₃) (c := c) a b (Φ i w y),
    eventually_chargeOp (ε₁ := ε₁) (ε₃ := ε₃) (c := c) a b y] with k hk hk'
  have h1 : VertexModule.act (R := R) 0 (gen ε₁ ε₃ c 1 a b) (Φ i w y) =
      Φ i w (VertexModule.act (R := R) 0 (gen ε₁ ε₃ c 1 a b) y) +
        Φ i (VertexModule.act (R := R) 0 (gen ε₁ ε₃ c 1 a b) w) y :=
    act_zero_fieldOfVector (translationOp_act hε) _ i w y
  have h2 : ∀ (m : ℕ) (h : I), modeJ ε₁ ε₃ c M a h (-1 - m) (modeJ ε₁ ε₃ c M h b m (Φ i w y)) =
      Φ i w (modeJ ε₁ ε₃ c W a h (-1 - m) (modeJ ε₁ ε₃ c W h b m y)) +
        (modeJ ε₁ ε₃ c M a h (-1 - m) (Φ (i - m) (modeJ ε₁ ε₃ c M h b 0 w) y) +
          Φ (i + 1 + m) (modeJ ε₁ ε₃ c M a h 0 w) (modeJ ε₁ ε₃ c W h b m y)) := fun m h => by
    rw [modeJ_fieldOfVector hε hw, map_add, modeJ_fieldOfVector hε hw, show i - (-1 - (m : ℤ)) = i + 1 + m by ring]
    abel
  rw [hk, hk', h1, Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun h _ => h2 m h]
  simp only [Finset.sum_add_distrib, map_sub, map_smul, map_sum]
  module

include hε hw in
/-- **The commutator with `𝓔^{ab}` for the vectors of a line that ends from the left.** Suppose that `J^{ab}_n w = 0`
for all `a`, `b` and `n > 0`, and that `(u₁^{ab})₍₀₎w = -e D J^{ab}_0 w + ε₁ ∑_h J^{hb}_{-1} J^{ah}_0 w`. Then the
commutator `[𝓔^{ab}, φ[w]]` is equal to
`-e ∂φ[J^{ab}_0 w] + ε₁ ∑_{m ≥ 0} ∑_h xᵐ (J^{hb}_{-1-m} φ[J^{ah}_0 w] - J^{ah}_{-1-m} φ[J^{hb}_0 w])`. -/
theorem eventually_chargeOp_fieldOfVector_left {e : R} {a b : I}
    (h : VertexModule.act (R := R) 0 (gen ε₁ ε₃ c 1 a b) w =
      -(e • translationOp (I := I) ε₁ ε₂ ε₃ c M (modeJ ε₁ ε₃ c M a b 0 w)) +
        ε₁ • ∑ h, modeJ ε₁ ε₃ c M h b (-1) (modeJ ε₁ ε₃ c M a h 0 w)) (i : ℤ) (y : W) : ∀ᶠ k : ℕ in atTop,
    chargeOp ε₁ ε₃ c M a b (Φ i w y) = Φ i w (chargeOp ε₁ ε₃ c W a b y) -
      (e * ((i : R) + 1)) • Φ (i + 1) (modeJ ε₁ ε₃ c M a b 0 w) y +
        ε₁ • ∑ m ∈ range k, ∑ h, (modeJ ε₁ ε₃ c M h b (-1 - m) (Φ (i - m) (modeJ ε₁ ε₃ c M a h 0 w) y) -
          modeJ ε₁ ε₃ c M a h (-1 - m) (Φ (i - m) (modeJ ε₁ ε₃ c M h b 0 w) y)) := by
  filter_upwards [eventually_chargeOp_fieldOfVector hε hw a b i y, eventually_all.mpr fun x : I =>
    eventually_fieldOfVector_modeJ (c := c) hε x b i (modeJ ε₁ ε₃ c M a x 0 w) y] with k h1 h2
  rw [h1, h]
  simp only [map_add, map_neg, map_smul, map_sum, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, fieldOfVector_translate (translationOp_act (M := M) (c := c) hε), h2]
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  module

include hε hw in
/-- **The commutator with `𝓔^{ab}` for the vectors of a line that ends from the right.** Suppose that `J^{ab}_n w = 0`
for all `a`, `b` and `n > 0`, and that `(u₁^{ab})₍₀₎w = e D J^{ab}_0 w + ε₁ ∑_h J^{ah}_{-1} J^{hb}_0 w`. Then the
commutator `[𝓔^{ab}, φ[w]]` is equal to
`e ∂φ[J^{ab}_0 w] + ε₁ ∑_{m ≥ 0} ∑_h x^{-1-m} (φ[J^{hb}_0 w] J^{ah}_m - φ[J^{ah}_0 w] J^{hb}_m)`. -/
theorem eventually_chargeOp_fieldOfVector_right {e : R} {a b : I}
    (h : VertexModule.act (R := R) 0 (gen ε₁ ε₃ c 1 a b) w =
      e • translationOp (I := I) ε₁ ε₂ ε₃ c M (modeJ ε₁ ε₃ c M a b 0 w) +
        ε₁ • ∑ h, modeJ ε₁ ε₃ c M a h (-1) (modeJ ε₁ ε₃ c M h b 0 w)) (i : ℤ) (y : W) : ∀ᶠ k : ℕ in atTop,
    chargeOp ε₁ ε₃ c M a b (Φ i w y) = Φ i w (chargeOp ε₁ ε₃ c W a b y) +
      (e * ((i : R) + 1)) • Φ (i + 1) (modeJ ε₁ ε₃ c M a b 0 w) y +
        ε₁ • ∑ m ∈ range k, ∑ h, (Φ (i + 1 + m) (modeJ ε₁ ε₃ c M h b 0 w) (modeJ ε₁ ε₃ c W a h m y) -
          Φ (i + 1 + m) (modeJ ε₁ ε₃ c M a h 0 w) (modeJ ε₁ ε₃ c W h b m y)) := by
  filter_upwards [eventually_chargeOp_fieldOfVector hε hw a b i y, eventually_all.mpr fun x : I =>
    eventually_fieldOfVector_modeJ (c := c) hε a x i (modeJ ε₁ ε₃ c M x b 0 w) y] with k h1 h2
  rw [h1, h]
  simp only [map_add, map_smul, map_sum, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    fieldOfVector_translate (translationOp_act (M := M) (c := c) hε), h2]
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  module

/-! ### The fields of a family of vectors -/

variable {F : Type*}

variable (ε₁ ε₂ ε₃ c) in
/-- **The fields of a family of vectors** `w_f` of a module: the coefficient of `xⁱ` in `φ_f(x) y = e^{xD} Y(y, -x)w_f`
is the operator with the index `(f, i)`, from the algebra to the module. -/
def vacuumField (w : F → M) (y : F × ℤ) : W →ₗ[R] M := Φ y.2 (w y.1)

/-- For every `y` in the algebra the powers of `x` in `φ_f(x)y` are bounded below. -/
theorem exists_vacuumField_eq_zero (w : F → M) (f : F) (y : W) :
    ∃ B : ℤ, ∀ i < B, vacuumField ε₁ ε₂ ε₃ c w (f, i) y = 0 := exists_fieldOfVector_eq_zero _ (w f) y

/-- `φ_f(x)|0⟩` contains no negative powers of `x`. -/
theorem vacuumField_vac_of_neg (w : F → M) (f : F) {i : ℤ} (hi : i < 0) :
    vacuumField (I := I) ε₁ ε₂ ε₃ c w (f, i) (vac (𝕜 := R)) = 0 := fieldOfVector_vac_of_neg hi (w f)

/-- **The value on the vacuum**: `φ_f(x)|0⟩ = e^{xD}w_f`. -/
theorem vacuumField_vac (w : F → M) (f : F) (i : ℕ) : vacuumField (I := I) ε₁ ε₂ ε₃ c w (f, i) (vac (𝕜 := R)) =
    invFact R i • (translationOp (I := I) ε₁ ε₂ ε₃ c M ^ i) (w f) := fieldOfVector_vac i (w f)

/-- **The fields create the vectors from the vacuum**: `φ_f(0)|0⟩ = w_f`. -/
theorem vacuumField_zero_vac (w : F → M) (f : F) :
    vacuumField (I := I) ε₁ ε₂ ε₃ c w (f, 0) (vac (𝕜 := R)) = w f := fieldOfVector_zero_vac (w f)

/-- A line from the vacuum module with the same data as the fields of `w` and with the same values on the vacuum is
equal to these fields. -/
private theorem eq_vacuumField (hε₃ : IsUnit ε₃) {d : LineData R (I × I) (ChargeIndex I) (F × ℤ →₀ R)} {w : F → M}
    {φ : F × ℤ → W →ₗ[R] M}
    (h : IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ ε₃ c W) (modeOperators ε₁ ε₃ c M) d (fieldOp φ))
    (h' : IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ ε₃ c W) (modeOperators ε₁ ε₃ c M) d
      (fieldOp (vacuumField ε₁ ε₂ ε₃ c w)))
    (h₀ : ∀ (f : F) (i : ℤ), i < 0 → φ (f, i) (vac (𝕜 := R)) = 0) (h₁ : ∀ (f : F) (i : ℕ),
      φ (f, i) (vac (𝕜 := R)) = invFact R i • (translationOp (I := I) ε₁ ε₂ ε₃ c M ^ i) (w f)) :
    φ = vacuumField ε₁ ε₂ ε₃ c w := by
  have h2 : ∀ y, φ y (vac (𝕜 := R)) = vacuumField (I := I) ε₁ ε₂ ε₃ c w y (vac (𝕜 := R)) := fun ⟨f, i⟩ => by
    rcases lt_or_ge i 0 with hi | hi
    · rw [h₀ f i hi, vacuumField_vac_of_neg _ _ hi]
    · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hi
      rw [h₁, vacuumField_vac]
  -- the vacuum generates the algebra as a module over itself
  have hv : VertexModule.generated R W (vac (𝕜 := R) : W) = ⊤ :=
    top_le_iff.mp fun a _ => Submodule.subset_span ⟨-1, a, prod_neg_one_vac (R := R) a⟩
  have h3 : (LinearMap.applyₗ (vac (𝕜 := R) : W)).comp (fieldOp φ) =
      (LinearMap.applyₗ (vac (𝕜 := R) : W)).comp (fieldOp (vacuumField (I := I) ε₁ ε₂ ε₃ c w)) :=
    Finsupp.lhom_ext fun y r => by
      simp only [LinearMap.comp_apply, LinearMap.applyₗ_apply_apply, fieldOp_single, LinearMap.smul_apply, h2]
  have h4 := insertion_ext hε₃ hv h h' fun f => LinearMap.congr_fun h3 f
  exact funext fun y => by simpa only [fieldOp_single, one_smul] using LinearMap.congr_fun h4 (Finsupp.single y 1)

end MatW1Inf

/-! ### Lines from the vacuum module and multiplets -/

variable (hε : (Fintype.card I : R) * ε₁ + ε₂ + ε₃ = 0) {F : Type*} [Fintype F] {e : R} {X : I → I → Matrix F F R}

include hε

/-- **Every multiplet defines a line from the vacuum module**, for the sort that ends from the left: the fields
`φ_f(x) y = e^{xD} Y(y, -x)w_f`, with the matrices and the mass of the multiplet. -/
theorem IsLeftMultiplet.isInsertion {w : F → M} (h : IsLeftMultiplet ε₁ ε₂ ε₃ c e X w) :
    IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ ε₃ c W) (modeOperators ε₁ ε₃ c M)
      (leftEnd (ε₂ : R) e 0 X) (fieldOp (vacuumField ε₁ ε₂ ε₃ c w)) := by
  have hw : ∀ (f : F) (a b : I) (n : ℤ), 0 < n → modeJ ε₁ ε₃ c M a b n (w f) = 0 := fun f a b n hn =>
    h.positive a b n hn f
  have hX : ∀ (a b : I) (f : F) (i : ℤ) (y : W), Φ i (modeJ ε₁ ε₃ c M a b 0 (w f)) y = ∑ g, X a b f g • Φ i (w g) y :=
    fun a b f i y => by
      rw [h.charge, map_sum, LinearMap.sum_apply]
      simp only [map_smul, LinearMap.smul_apply]
  refine isInsertion_leftEnd_iff.mpr ⟨fun a b n f i y => ?_, fun f i y => ?_, fun a b hab f i y => ?_⟩
  · exact (modeJ_fieldOfVector hε (hw f) a b n i y).trans (by rw [hX]; rfl)
  · rw [add_zero]
    exact act_preStress_fieldOfVector hε i (w f) y
  · filter_upwards [eventually_chargeOp_fieldOfVector_left hε (hw f) (h.null a b hab f) i y] with k hk
    simp only [hX] at hk
    rw [add_zero]
    exact hk

/-- **Every multiplet defines a line from the vacuum module**, for the sort that ends from the right: the fields
`φ_f(x) y = e^{xD} Y(y, -x)w_f`, with the matrices and the mass of the multiplet. -/
theorem IsRightMultiplet.isInsertion {w : F → M} (h : IsRightMultiplet ε₁ ε₂ ε₃ c e X w) :
    IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ ε₃ c W) (modeOperators ε₁ ε₃ c M)
      (rightEnd (ε₂ : R) e 0 X) (fieldOp (vacuumField ε₁ ε₂ ε₃ c w)) := by
  have hw : ∀ (f : F) (a b : I) (n : ℤ), 0 < n → modeJ ε₁ ε₃ c M a b n (w f) = 0 := fun f a b n hn =>
    h.positive a b n hn f
  have hX : ∀ (a b : I) (f : F) (i : ℤ) (y : W), Φ i (modeJ ε₁ ε₃ c M a b 0 (w f)) y = -∑ g, X a b g f • Φ i (w g) y :=
    fun a b f i y => by
      rw [h.charge, map_neg, map_sum, LinearMap.neg_apply, LinearMap.sum_apply]
      simp only [map_smul, LinearMap.smul_apply]
  refine isInsertion_rightEnd_iff.mpr ⟨fun a b n f i y => ?_, fun f i y => ?_, fun a b hab f i y => ?_⟩
  · exact (modeJ_fieldOfVector hε (hw f) a b n i y).trans (by rw [hX, ← sub_eq_add_neg]; rfl)
  · rw [add_zero]
    exact act_preStress_fieldOfVector hε i (w f) y
  · filter_upwards [eventually_chargeOp_fieldOfVector_right hε (hw f) (h.null a b hab f) i y] with k hk
    simp only [hX, smul_neg, ← sub_eq_add_neg, neg_sub_neg] at hk
    rw [add_zero]
    exact hk

variable (hε₃ : IsUnit ε₃) {φ : F × ℤ → MatW1Inf I R ε₁ ε₃ c →ₗ[R] M}
  (hφ : ∀ f : F, ∃ B : ℤ, ∀ i < B, φ (f, i) (vac (𝕜 := R)) = 0)

include hε₃ hφ

/-- **A line from the vacuum module is determined by the vectors that it creates**: if a line `φ` ends from the left,
and the powers of `x` in `φ(x)|0⟩` are bounded below, then `φ` consists of the fields of the vectors `φ_f(0)|0⟩`. -/
theorem eq_vacuumField_of_leftEnd
    (h : IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ ε₃ c W) (modeOperators ε₁ ε₃ c M)
      (leftEnd (ε₂ : R) e 0 X) (fieldOp φ)) :
        φ = vacuumField ε₁ ε₂ ε₃ c fun f => φ (f, 0) (vac (𝕜 := R)) := by
  have hP := act_preStress_vac (I := I) (ε₁ := ε₁) (ε₃ := ε₃) (c := c)
  have h1 := isLeftMultiplet_of_insertion hP modeJ_vac (fun a b _ => chargeOp_vac a b) hφ h
  exact eq_vacuumField hε₃ h (h1.isInsertion hε) (fun f _ hi => leftEnd_apply_eq_zero hP h (hφ f) hi)
    (leftEnd_apply_eq_exp hP h)

/-- **A line from the vacuum module is determined by the vectors that it creates**: if a line `φ` ends from the right,
and the powers of `x` in `φ(x)|0⟩` are bounded below, then `φ` consists of the fields of the vectors `φ_f(0)|0⟩`. -/
theorem eq_vacuumField_of_rightEnd
    (h : IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ ε₃ c W) (modeOperators ε₁ ε₃ c M)
      (rightEnd (ε₂ : R) e 0 X) (fieldOp φ)) :
        φ = vacuumField ε₁ ε₂ ε₃ c fun f => φ (f, 0) (vac (𝕜 := R)) := by
  have hP := act_preStress_vac (I := I) (ε₁ := ε₁) (ε₃ := ε₃) (c := c)
  have h1 := isRightMultiplet_of_insertion hP modeJ_vac (fun a b _ => chargeOp_vac a b) hφ h
  exact eq_vacuumField hε₃ h (h1.isInsertion hε) (fun f _ hi => rightEnd_apply_eq_zero hP h (hφ f) hi)
    (rightEnd_apply_eq_exp hP h)

omit hφ

variable (e X) (M)

/-- **Lines from the vacuum module and multiplets are the same thing**, for the sort that ends from the left. Let
`Kε₁ + ε₂ + ε₃ = 0`, and let `ε₂` and `ε₃` be invertible. The map `φ ↦ (φ_f(0)|0⟩)_f` is a bijection from the lines from
the vacuum module to `M` with the matrices `X^{ab}` and the mass `e`, for which the powers of `x` in `φ(x)|0⟩` are
bounded below, to the multiplets in `M` with the same matrices and the same mass. The inverse map is `vacuumField`. -/
theorem bijOn_leftEnd : Set.BijOn (fun (φ : F × ℤ → W →ₗ[R] M) f => φ (f, 0) (vac (𝕜 := R)))
    {φ | IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ ε₃ c W) (modeOperators ε₁ ε₃ c M)
      (leftEnd (ε₂ : R) e 0 X) (fieldOp φ) ∧ ∀ f : F, ∃ B : ℤ, ∀ i < B, φ (f, i) (vac (𝕜 := R)) = 0}
    {w | IsLeftMultiplet ε₁ ε₂ ε₃ c e X w} := by
  refine ⟨fun φ h => isLeftMultiplet_of_insertion act_preStress_vac modeJ_vac (fun a b _ => chargeOp_vac a b) h.2 h.1,
    fun φ h φ' h' he => ?_, fun w hw => ⟨vacuumField ε₁ ε₂ ε₃ c w,
      ⟨hw.isInsertion hε, fun f => exists_vacuumField_eq_zero w f _⟩, funext (vacuumField_zero_vac w)⟩⟩
  rw [eq_vacuumField_of_leftEnd hε hε₃ h.2 h.1, eq_vacuumField_of_leftEnd hε hε₃ h'.2 h'.1]
  exact congrArg _ he

/-- **Lines from the vacuum module and multiplets are the same thing**, for the sort that ends from the right. Let
`Kε₁ + ε₂ + ε₃ = 0`, and let `ε₂` and `ε₃` be invertible. The map `φ ↦ (φ_f(0)|0⟩)_f` is a bijection from the lines from
the vacuum module to `M` with the matrices `X^{ab}` and the mass `e`, for which the powers of `x` in `φ(x)|0⟩` are
bounded below, to the multiplets in `M` with the same matrices and the same mass. The inverse map is `vacuumField`. -/
theorem bijOn_rightEnd : Set.BijOn (fun (φ : F × ℤ → W →ₗ[R] M) f => φ (f, 0) (vac (𝕜 := R)))
    {φ | IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ ε₃ c W) (modeOperators ε₁ ε₃ c M)
      (rightEnd (ε₂ : R) e 0 X) (fieldOp φ) ∧ ∀ f : F, ∃ B : ℤ, ∀ i < B, φ (f, i) (vac (𝕜 := R)) = 0}
    {w | IsRightMultiplet ε₁ ε₂ ε₃ c e X w} := by
  refine ⟨fun φ h => isRightMultiplet_of_insertion act_preStress_vac modeJ_vac (fun a b _ => chargeOp_vac a b) h.2 h.1,
    fun φ h φ' h' he => ?_, fun w hw => ⟨vacuumField ε₁ ε₂ ε₃ c w,
      ⟨hw.isInsertion hε, fun f => exists_vacuumField_eq_zero w f _⟩, funext (vacuumField_zero_vac w)⟩⟩
  rw [eq_vacuumField_of_rightEnd hε hε₃ h.2 h.1, eq_vacuumField_of_rightEnd hε hε₃ h'.2 h'.1]
  exact congrArg _ he

end Fields

end RectangularW
