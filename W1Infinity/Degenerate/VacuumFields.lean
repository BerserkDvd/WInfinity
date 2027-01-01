module

public import W1Infinity.Degenerate.EndVectors
public import VertexAlgebraTools.Modules.FieldsFromVectors
public import W1Infinity.Yangian.HighestWeight.HighestModule

import W1Infinity.Degenerate.MiuraUniqueness
import W1Infinity.Degenerate.ModuleReconstruction
import W1Infinity.Yangian.EnergyModes
import W1Infinity.Yangian.Homomorphisms
import W1Infinity.Yangian.HighestWeight.IrreducibleModule
import W1Infinity.Yangian.VertexModules.M2Action
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Degenerate fields that start from the vacuum module

Let `M` be a module of `W_{1+∞}` at the level `ψ`, over any commutative `ℚ`-algebra, and let `J_n`, `L_n`, `V_n` be the
modes of the fields of spin one, two and three on `M`. Let `ε` be invertible. There are two notions:

* a degenerate field `φ⁻` or `φ⁺` from the vacuum module to `M`, that is, a series `φ(x) = ∑ᵢ φᵢ xⁱ` whose coefficients
  are operators from the algebra to `M`, and which has the commutators of a line with the parameter `ε` that ends from
  the left or from the right (`leftEnd` and `rightEnd` in `W1Infinity.Degenerate.LineEnds`);
* a vector `w` of `M` that satisfies the equations of `IsEndVector` for the charge `q = -1/ε` or `q = 1/ε`:
  `J_n w = 0` for `n > 0`, `J₀w = qw`, `V₋₂w = qε² L₋₁²w - (σ₃/ε) J₋₂w` and `L₀w = ½(1 - σ₃ψ/ε) w`.

The vector `φ^∓(0)|0⟩` of a degenerate field satisfies these equations (`W1Infinity.Degenerate.HighestWeights`). This
file proves the converse.

**Theorem** (`bijOn_leftEnd`, `bijOn_rightEnd`). The map `φ ↦ φ(0)|0⟩` is a bijection from the degenerate fields `φ^∓`
from the vacuum module to `M`, for which the powers of `x` in `φ(x)|0⟩` are bounded below, to the vectors of `M` that
satisfy the equations of `IsEndVector` for the charge `∓1/ε`. Let `Y(y, x) = ∑ₙ y₍ₙ₎ x^{-n-1}` be the field of an
element `y` of the algebra on `M`. The inverse map sends the vector `w` to the field (`vacuumField`)

`φ_w(x) y = e^{xL₋₁} Y(y, -x)w`.

There is no condition on `ε₁`, `ε₂`, on the level or on the module. The proof has three parts.

* **Fields from vectors** (`IsEndVector.isInsertion_left`, `IsEndVector.isInsertion_right`). Let `J_n w = 0` for `n > 0`
  and `J₀w = qw`. The general formulas of `VertexAlgebraTools.Modules.FieldsFromVectors` give `[J_n, φ_w] = q xⁿ φ_w`
  and `[V₋₂, φ_w] = φ_{V₋₂w}`, because `V₋₂` is the operator `a₍₀₎` for the vector `a` of spin three. The equation for
  `V₋₂w` expresses the last field by `φ_{L₋₁²w} = ∂²φ_w` and by the normally ordered product

  `φ_{J₋₂w}(x) = ∑_{m ≥ 0} (m+1) (xᵐ J₋ₘ₋₂ φ_w(x) - x^{-m-2} φ_w(x) J_m)`.

  The commutator with the second part of `E = V₋₂ + σ₃ ∑_{m ≥ 0} (m+1) J₋ₘ₋₂J_m` is `σ₃q` times the same sum with a plus
  sign. Together this is

  `[E, φ_w] = qε² ∂²φ_w + σ₃ ∑_{m ≥ 0} (m+1) ((q - 1/ε) xᵐ J₋ₘ₋₂ φ_w + (q + 1/ε) x^{-m-2} φ_w J_m)`

  (`IsEndVector.eventually_energyOp_vacuumField`). For `q = ∓1/ε` one of the two sums disappears, and what remains is
  the condition for `φ^∓`. The equation for `L₀w` is not used. It follows from the other ones.
* **Translations** (`modeL_neg_one_leftEnd`, `modeL_neg_one_rightEnd`). Every degenerate field between two modules
  satisfies `[L₋₁, φ(x)] = ∂φ(x)`. This follows from the commutators with `J₁` and `E`, because `[J₁, E] = 2L₋₁`. So if
  `L₋₁v = 0`, and the powers of `x` in `φ(x)v` are bounded below, then `φ(x)v` is the power series `e^{xL₋₁} φ(0)v`.
* **Uniqueness** (`insertion_ext`). A line is determined by its values on a vector that generates the module from which
  it starts. This holds for lines of all sorts, also for those that cross the surface, because the vectors on which a
  line vanishes form a submodule (`isSubmodule_ker_insertion`): a subspace is a submodule if it is stable under `E` and
  under the modes `J_n`, `n ≥ -1` (`isSubmodule_of_energyOp`).

**Irreducible modules.** Let the base ring be a field.

* `isInsertion_leftEnd_iff_of_isIrreducible`, `isInsertion_rightEnd_iff_of_isIrreducible`: let `M` be an irreducible
  module with a highest weight vector `v ≠ 0`. There are degenerate fields `φ^∓ ≠ 0` from the vacuum module to `M` if
  and only if `v` satisfies the equations of `IsEndVector` for the charge `∓1/ε`, and they are the multiples of `φ_v`.
* `exists_linearEquiv_of_leftEnd`, `exists_linearEquiv_of_rightEnd`: for a given `ε` and a given sort of the field, the
  irreducible module and the field are unique up to isomorphism.
* `exists_irreducible_fieldLeft`, `exists_irreducible_fieldRight`: if `ε₁`, `ε₂`, `ε₃` are not zero, then such modules
  and fields exist for `ε = ε₁, ε₂, ε₃` and at every level.

For irrational `ε₂/ε₁` the irreducible module of `φ⁻` has a basis labelled by plane partitions with one box at infinity
(`W1Infinity.Degenerate.PlanePartitions`).

The commutators of a degenerate field with `J_n` and `E` are the conditions (3.2) of Gaiotto and Rapčák,
arXiv:2012.04118, for the generators `t₀,ₙ` and `t₂,₀`. For the construction of fields from vectors see the sources in
`VertexAlgebraTools.Modules.FieldsFromVectors`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Degenerate

open VertexAlgebraTools VertexSuperAlgebra GeneratingFunctions W1Infinity.W1Inf Filter
open Finset (range)

/-! ### Submodules, and uniqueness of lines -/

section Uniqueness

variable {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₂ ψ : R} {M N : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [VertexModule R (W1Inf R ε₁ ε₂ ψ) M] [VertexModule R (W1Inf R ε₁ ε₂ ψ) N]

variable {P : Type*} [AddCommGroup P] [Module R P] {d : LineData R P} {O O' : P →ₗ[R] M →ₗ[R] N}

/-- **The vectors on which a line vanishes form a submodule.** The data of the line are arbitrary. -/
theorem isSubmodule_ker_insertion (h : IsInsertion ε₁ ε₂ ψ d O) :
    VertexModule.IsSubmodule R (W1Inf R ε₁ ε₂ ψ) (⨅ f, LinearMap.ker (O f)) := by
  refine isSubmodule_of_energyOp (fun n _ x hx => ?_) fun x hx => ?_ <;>
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hx ⊢
  · exact (isInsertion_iff_general.mp h).current_eq_zero hx () n
  · exact (isInsertion_iff_general.mp h).charge_eq_zero hx ()

variable {v : M} (hv : VertexModule.generated R (W1Inf R ε₁ ε₂ ψ) v = ⊤)

include hv

/-- **Uniqueness of lines.** Let the vector `v` generate the module `M`. Two lines from `M` to `N` with the same data
that agree on `v` are equal. -/
theorem insertion_ext (h : IsInsertion ε₁ ε₂ ψ d O) (h' : IsInsertion ε₁ ε₂ ψ d O') (he : ∀ f, O f v = O' f v) :
    O = O' := by
  have h1 : VertexModule.generated R (W1Inf R ε₁ ε₂ ψ) v ≤ ⨅ f, LinearMap.ker ((O - O') f) :=
    VertexModule.generated_le (isSubmodule_ker_insertion (h.sub h')) (by
      simp only [Submodule.mem_iInf, LinearMap.mem_ker]
      exact fun f => sub_eq_zero.mpr (he f))
  refine LinearMap.ext fun f => LinearMap.ext fun x => sub_eq_zero.mp ?_
  exact LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp (h1 (hv ▸ Submodule.mem_top : x ∈ _)) f)

/-- **Uniqueness of fields.** Let the vector `v` generate the module `M`. Two fields from `M` to `N` with the same data
whose coefficients agree on `v` are equal. -/
theorem fieldOp_ext {I : Type*} {d : LineData R (I →₀ R)} {φ φ' : I → M →ₗ[R] N}
    (h : IsInsertion ε₁ ε₂ ψ d (fieldOp φ)) (h' : IsInsertion ε₁ ε₂ ψ d (fieldOp φ')) (he : ∀ i, φ i v = φ' i v) :
    φ = φ' := by
  have h1 : (LinearMap.applyₗ v).comp (fieldOp φ) = (LinearMap.applyₗ v).comp (fieldOp φ') :=
    Finsupp.lhom_ext fun i r => by
      simp only [LinearMap.comp_apply, LinearMap.applyₗ_apply_apply, fieldOp_single, LinearMap.smul_apply, he]
  have h2 := insertion_ext hv h h' fun f => LinearMap.congr_fun h1 f
  exact funext fun i => by simpa only [fieldOp_single, one_smul] using LinearMap.congr_fun h2 (Finsupp.single i 1)

end Uniqueness

/-! ### Translations, and the vectors that a degenerate field creates -/

section Translations

variable {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₂ ψ : R} {M N : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [VertexModule R (W1Inf R ε₁ ε₂ ψ) M] [VertexModule R (W1Inf R ε₁ ε₂ ψ) N]
  {ε ε' s : R} {φ φ' : ℤ → M →ₗ[R] N}

/-- `2L₋₁ = [J₁, E]`, applied to a vector. -/
private theorem two_smul_modeL_neg_one (x : M) : (2 : R) • modeL ε₁ ε₂ ψ M (-1) x =
    modeJ ε₁ ε₂ ψ M 1 (energyOp ε₁ ε₂ ψ M x) - energyOp ε₁ ε₂ ψ M (modeJ ε₁ ε₂ ψ M 1 x) := by
  let := LieRing.ofAssociativeRing (A := Module.End R M)
  have h := LinearMap.congr_fun ((currentModes ε₁ ε₂ ψ M).energy_lie_J_pos 0) x
  have e : (currentModes ε₁ ε₂ ψ M).energy = energyOp ε₁ ε₂ ψ M := rfl
  rw [e, Ring.lie_def] at h
  simp only [Nat.cast_zero, zero_add, zero_sub, mul_one, mul_zero, zero_mul, zero_smul, add_zero, LinearMap.neg_apply,
    LinearMap.smul_apply, LinearMap.sub_apply, mul_apply_eq_comp] at h
  rw [← neg_sub, h, neg_neg]

/-- Translations act by the derivative on a field `φ(x) = x^s ∑ᵢ φᵢ xⁱ` with `[J_n, φ] = q xⁿ φ` and
`[E, φ] = q⁻¹ ∂²φ + ∑_{m ≥ 0} (m+1) (a xᵐ J₋ₘ₋₂ φ + b x^{-m-2} φ J_m)`, for all numbers `a` and `b`. In the commutator
of the second formula with `J₁` the sums cancel. -/
private theorem modeL_neg_one_field {q e a b : R} (he : q * e = 1)
    (h1 : ∀ (n i : ℤ) (v : M), modeJ ε₁ ε₂ ψ N n (φ i v) = φ i (modeJ ε₁ ε₂ ψ M n v) + q • φ (i - n) v)
    (h2 : ∀ (i : ℤ) (v : M), ∀ᶠ k : ℕ in atTop, energyOp ε₁ ε₂ ψ N (φ i v) = φ i (energyOp ε₁ ε₂ ψ M v) +
      (e * (((i : R) + 1 + s) * ((i : R) + 2 + s))) • φ (i + 2) v + ∑ m ∈ range k, ((m : R) + 1) •
        (a • modeJ ε₁ ε₂ ψ N (-(m : ℤ) - 2) (φ (i - m) v) + b • φ (i + m + 2) (modeJ ε₁ ε₂ ψ M m v)))
    (i : ℤ) (v : M) : modeL ε₁ ε₂ ψ N (-1) (φ i v) =
      φ i (modeL ε₁ ε₂ ψ M (-1) v) + ((i : R) + 1 + s) • φ (i + 1) v := by
  obtain ⟨k, hk, hk', hk''⟩ := ((h2 i v).and ((h2 i (modeJ ε₁ ε₂ ψ M 1 v)).and (h2 (i - 1) v))).exists
  -- `J₁` commutes with the modes of the current in the sums
  have c1 : ∀ m : ℕ, modeJ ε₁ ε₂ ψ N 1 (modeJ ε₁ ε₂ ψ N (-(m : ℤ) - 2) (φ (i - m) v)) =
      modeJ ε₁ ε₂ ψ N (-(m : ℤ) - 2) (φ (i - m) (modeJ ε₁ ε₂ ψ M 1 v)) +
        q • modeJ ε₁ ε₂ ψ N (-(m : ℤ) - 2) (φ (i - 1 - m) v) := fun m => by
    rw [modeJ_comm, ite_eq_right (by omega), add_zero, h1, map_add, map_smul, sub_right_comm]
  have c2 : ∀ m : ℕ, modeJ ε₁ ε₂ ψ N 1 (φ (i + m + 2) (modeJ ε₁ ε₂ ψ M m v)) =
      φ (i + m + 2) (modeJ ε₁ ε₂ ψ M m (modeJ ε₁ ε₂ ψ M 1 v)) + q • φ (i - 1 + m + 2) (modeJ ε₁ ε₂ ψ M m v) :=
    fun m => by rw [h1, modeJ_comm, ite_eq_right (by omega), add_zero, show i + m + 2 - 1 = i - 1 + m + 2 by ring]
  have c3 : modeJ ε₁ ε₂ ψ N 1 (∑ m ∈ range k, ((m : R) + 1) •
        (a • modeJ ε₁ ε₂ ψ N (-(m : ℤ) - 2) (φ (i - m) v) + b • φ (i + m + 2) (modeJ ε₁ ε₂ ψ M m v))) =
      (∑ m ∈ range k, ((m : R) + 1) • (a • modeJ ε₁ ε₂ ψ N (-(m : ℤ) - 2) (φ (i - m) (modeJ ε₁ ε₂ ψ M 1 v)) +
        b • φ (i + m + 2) (modeJ ε₁ ε₂ ψ M m (modeJ ε₁ ε₂ ψ M 1 v)))) +
      q • ∑ m ∈ range k, ((m : R) + 1) • (a • modeJ ε₁ ε₂ ψ N (-(m : ℤ) - 2) (φ (i - 1 - m) v) +
        b • φ (i - 1 + m + 2) (modeJ ε₁ ε₂ ψ M m v)) := by
    rw [map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smul, map_add, map_smul, map_smul, c1, c2]
    module
  have h3 := two_smul_modeL_neg_one (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ) (φ i v)
  have h4 := congrArg (φ i) (two_smul_modeL_neg_one (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ) v)
  rw [hk, map_add, map_add, c3, map_smul, h1, h1, h1, map_add (energyOp ε₁ ε₂ ψ N), map_smul (energyOp ε₁ ε₂ ψ N), hk',
    hk'', show i - 1 + 2 = i + 1 by ring, show i + 2 - 1 = i + 1 by ring] at h3
  rw [map_smul, map_sub] at h4
  refine (isUnit_natCast_of_pos (R := R) (n := 2) one_le_two).smul_left_cancel.mp ?_
  push_cast at h3 ⊢
  linear_combination (norm := module) h3 - h4 + (2 * ((i : R) + 1 + s) * he) • φ (i + 1) v

variable (hε : ε' * ε = 1)

include hε

/-- **Translations** act on a field `φ⁻` between two modules by the derivative: `[L₋₁, φ(x)] = ∂φ(x)`. Here
`φ(x) = x^s ∑ᵢ φᵢ xⁱ`, where the power `s` can be any number. -/
theorem modeL_neg_one_leftEnd (h : IsInsertion ε₁ ε₂ ψ (leftEnd ε ε' s) (fieldOp φ)) (i : ℤ) (v : M) :
    modeL ε₁ ε₂ ψ N (-1) (φ i v) = φ i (modeL ε₁ ε₂ ψ M (-1) v) + ((i : R) + 1 + s) • φ (i + 1) v := by
  obtain ⟨h1, h2⟩ := isInsertion_leftEnd_iff.mp h
  refine modeL_neg_one_field (q := -ε') (e := -ε) (a := -(2 * sigma₃ ε₁ ε₂ * ε')) (b := 0) (by rw [neg_mul_neg, hε])
    (fun n i v => by rw [h1, neg_smul, ← sub_eq_add_neg]) (fun i v => ?_) i v
  filter_upwards [h2 i v] with k hk
  simp only [hk, zero_smul, add_zero, smul_comm _ (-(2 * sigma₃ ε₁ ε₂ * ε')), ← Finset.smul_sum]
  module

/-- **Translations** act on a field `φ⁺` between two modules by the derivative: `[L₋₁, φ(x)] = ∂φ(x)`. Here
`φ(x) = x^s ∑ᵢ φᵢ xⁱ`, where the power `s` can be any number. -/
theorem modeL_neg_one_rightEnd (h : IsInsertion ε₁ ε₂ ψ (rightEnd ε ε' s) (fieldOp φ)) (i : ℤ) (v : M) :
    modeL ε₁ ε₂ ψ N (-1) (φ i v) = φ i (modeL ε₁ ε₂ ψ M (-1) v) + ((i : R) + 1 + s) • φ (i + 1) v := by
  obtain ⟨h1, h2⟩ := isInsertion_rightEnd_iff.mp h
  refine modeL_neg_one_field (a := 0) (b := 2 * sigma₃ ε₁ ε₂ * ε') hε h1 (fun i v => ?_) i v
  filter_upwards [h2 i v] with k hk
  simp only [hk, zero_smul, zero_add, smul_comm _ (2 * sigma₃ ε₁ ε₂ * ε'), ← Finset.smul_sum]

section Values

variable {v : M} (hv : modeL ε₁ ε₂ ψ M (-1) v = 0)

include hv

/-- The coefficients of `φ⁻(x)v` satisfy `L₋₁φᵢv = (i+1)φᵢ₊₁v`, if `L₋₁v = 0`. -/
private theorem modeL_leftEnd_apply (h : IsInsertion ε₁ ε₂ ψ (leftEnd ε ε' 0) (fieldOp φ)) (i : ℤ) :
    modeL ε₁ ε₂ ψ N (-1) (φ i v) = ((i : R) + 1) • φ (i + 1) v := by
  rw [modeL_neg_one_leftEnd hε h, hv, map_zero, zero_add, add_zero]

/-- The coefficients of `φ⁺(x)v` satisfy `L₋₁φᵢv = (i+1)φᵢ₊₁v`, if `L₋₁v = 0`. -/
private theorem modeL_rightEnd_apply (h : IsInsertion ε₁ ε₂ ψ (rightEnd ε ε' 0) (fieldOp φ)) (i : ℤ) :
    modeL ε₁ ε₂ ψ N (-1) (φ i v) = ((i : R) + 1) • φ (i + 1) v := by
  rw [modeL_neg_one_rightEnd hε h, hv, map_zero, zero_add, add_zero]

/-- **The values of a field `φ⁻` on a vacuum vector**: if `L₋₁v = 0`, then `φᵢv = L₋₁ⁱφ₀v/i!` for `i ≥ 0`. So if
`φ(x)v` is a power series, then it is `e^{xL₋₁} φ(0)v`. -/
theorem leftEnd_apply_eq_exp (h : IsInsertion ε₁ ε₂ ψ (leftEnd ε ε' 0) (fieldOp φ)) (i : ℕ) :
    φ i v = invFact R i • (modeL ε₁ ε₂ ψ N (-1) ^ i) (φ 0 v) :=
  coeff_eq_exp_of_translation (f := fun i => φ i v) (modeL_leftEnd_apply hε hv h) i

/-- **The values of a field `φ⁺` on a vacuum vector**: if `L₋₁v = 0`, then `φᵢv = L₋₁ⁱφ₀v/i!` for `i ≥ 0`. So if
`φ(x)v` is a power series, then it is `e^{xL₋₁} φ(0)v`. -/
theorem rightEnd_apply_eq_exp (h : IsInsertion ε₁ ε₂ ψ (rightEnd ε ε' 0) (fieldOp φ)) (i : ℕ) :
    φ i v = invFact R i • (modeL ε₁ ε₂ ψ N (-1) ^ i) (φ 0 v) :=
  coeff_eq_exp_of_translation (f := fun i => φ i v) (modeL_rightEnd_apply hε hv h) i

/-- **There are no negative powers**, for a field `φ⁻`: if `L₋₁v = 0`, and the powers of `x` in `φ(x)v` are bounded
below, then `φ(x)v` is a power series. -/
theorem leftEnd_apply_eq_zero (h : IsInsertion ε₁ ε₂ ψ (leftEnd ε ε' 0) (fieldOp φ))
    (hφ : ∃ B : ℤ, ∀ i < B, φ i v = 0) {i : ℤ} (hi : i < 0) : φ i v = 0 :=
  coeff_eq_zero_of_translation (f := fun i => φ i v) (modeL_leftEnd_apply hε hv h) hφ hi

/-- **There are no negative powers**, for a field `φ⁺`: if `L₋₁v = 0`, and the powers of `x` in `φ(x)v` are bounded
below, then `φ(x)v` is a power series. -/
theorem rightEnd_apply_eq_zero (h : IsInsertion ε₁ ε₂ ψ (rightEnd ε ε' 0) (fieldOp φ))
    (hφ : ∃ B : ℤ, ∀ i < B, φ i v = 0) {i : ℤ} (hi : i < 0) : φ i v = 0 :=
  coeff_eq_zero_of_translation (f := fun i => φ i v) (modeL_rightEnd_apply hε hv h) hφ hi

variable (hg : VertexModule.generated R (W1Inf R ε₁ ε₂ ψ) v = ⊤)

include hg

/-- **A field `φ⁻` is determined by the vector that it creates**: let the vector `v` generate the module `M`, and let
`L₋₁v = 0`. If `φ(0)v = φ'(0)v` for two fields with the same `ε`, and the powers of `x` in `φ(x)v` and in `φ'(x)v` are
bounded below, then `φ = φ'`. -/
theorem leftEnd_ext (h : IsInsertion ε₁ ε₂ ψ (leftEnd ε ε' 0) (fieldOp φ))
    (h' : IsInsertion ε₁ ε₂ ψ (leftEnd ε ε' 0) (fieldOp φ')) (hφ : ∃ B : ℤ, ∀ i < B, φ i v = 0)
    (hφ' : ∃ B : ℤ, ∀ i < B, φ' i v = 0) (h0 : φ 0 v = φ' 0 v) : φ = φ' :=
  fieldOp_ext hg h h'
    (coeff_ext_of_translation (modeL_leftEnd_apply hε hv h) (modeL_leftEnd_apply hε hv h') hφ hφ' h0)

/-- **A field `φ⁺` is determined by the vector that it creates**: let the vector `v` generate the module `M`, and let
`L₋₁v = 0`. If `φ(0)v = φ'(0)v` for two fields with the same `ε`, and the powers of `x` in `φ(x)v` and in `φ'(x)v` are
bounded below, then `φ = φ'`. -/
theorem rightEnd_ext (h : IsInsertion ε₁ ε₂ ψ (rightEnd ε ε' 0) (fieldOp φ))
    (h' : IsInsertion ε₁ ε₂ ψ (rightEnd ε ε' 0) (fieldOp φ')) (hφ : ∃ B : ℤ, ∀ i < B, φ i v = 0)
    (hφ' : ∃ B : ℤ, ∀ i < B, φ' i v = 0) (h0 : φ 0 v = φ' 0 v) : φ = φ' :=
  fieldOp_ext hg h h'
    (coeff_ext_of_translation (modeL_rightEnd_apply hε hv h) (modeL_rightEnd_apply hε hv h') hφ hφ' h0)

end Values

variable {v : M} (hv : IsVacuumVector ε₁ ε₂ ψ v)

include hv

/-- **The vector that a field `φ⁻` creates from a vacuum vector** `v` satisfies the equations of `IsEndVector` with the
charge `-1/ε`, if the powers of `x` in `φ(x)v` are bounded below. -/
theorem isEndVector_of_leftEnd (h : IsInsertion ε₁ ε₂ ψ (leftEnd ε ε' 0) (fieldOp φ))
    (hφ : ∃ B : ℤ, ∀ i < B, φ i v = 0) : IsEndVector ε₁ ε₂ ψ ε ε' (-ε') (φ 0 v) :=
  isEndVector_fieldLeft hε h hv fun _ => leftEnd_apply_eq_zero hε hv.translation h hφ

/-- **The vector that a field `φ⁺` creates from a vacuum vector** `v` satisfies the equations of `IsEndVector` with the
charge `1/ε`, if the powers of `x` in `φ(x)v` are bounded below. -/
theorem isEndVector_of_rightEnd (h : IsInsertion ε₁ ε₂ ψ (rightEnd ε ε' 0) (fieldOp φ))
    (hφ : ∃ B : ℤ, ∀ i < B, φ i v = 0) : IsEndVector ε₁ ε₂ ψ ε ε' ε' (φ 0 v) :=
  isEndVector_fieldRight hε h hv fun _ => rightEnd_apply_eq_zero hε hv.translation h hφ

end Translations

/-! ### The fields of the vectors of a module -/

section Fields

variable {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₂ ψ : R} {M : Type*} [AddCommGroup M] [Module R M]
  [VertexModule R (W1Inf R ε₁ ε₂ ψ) M]

attribute [local instance] VertexModule.adjoint

/-- The algebra, which is a module over itself: the vacuum module. -/
local notation "W" => W1Inf R ε₁ ε₂ ψ

/-- The commutators `[L₋₁, a₍ₙ₎] = -n a₍ₙ₋₁₎` on a module. -/
theorem modeL_neg_one_act (a : W) (n : ℤ) (x : M) : modeL ε₁ ε₂ ψ M (-1) (VertexModule.act (R := R) n a x) =
    VertexModule.act (R := R) n a (modeL ε₁ ε₂ ψ M (-1) x) - (n : R) • VertexModule.act (R := R) (n - 1) a x :=
  act_zero_act_of_translation (stress_zero ε₁ ε₂ ψ) a n x

variable (ε₁ ε₂ ψ) in
/-- **The field of a vector** `w` of a module: `φ_w(x) y = e^{xL₋₁} Y(y, -x)w = e^{xL₋₁} ∑ₙ (-x)^{-n-1} y₍ₙ₎w` for every
element `y` of the algebra. The coefficient of `xⁱ` is the operator `vacuumField ε₁ ε₂ ψ w i` from the algebra to the
module. -/
def vacuumField (w : M) (i : ℤ) : W →ₗ[R] M := fieldOfVector (modeL ε₁ ε₂ ψ M (-1)) i w

/-- For every `y` in the algebra the powers of `x` in `φ_w(x)y` are bounded below. -/
theorem exists_vacuumField_eq_zero (w : M) (y : W) : ∃ B : ℤ, ∀ i < B, vacuumField ε₁ ε₂ ψ w i y = 0 :=
  exists_fieldOfVector_eq_zero _ w y

/-- `φ_w(x)|0⟩` contains no negative powers of `x`. -/
theorem vacuumField_vac_of_neg (w : M) {i : ℤ} (hi : i < 0) : vacuumField ε₁ ε₂ ψ w i (vac (𝕜 := R)) = 0 :=
  fieldOfVector_vac_of_neg hi w

/-- **The value on the vacuum**: `φ_w(x)|0⟩ = e^{xL₋₁}w`. -/
theorem vacuumField_vac (w : M) (i : ℕ) : vacuumField ε₁ ε₂ ψ w i (vac (𝕜 := R)) =
    invFact R i • (modeL ε₁ ε₂ ψ M (-1) ^ i) w := fieldOfVector_vac i w

/-- **The field creates the vector from the vacuum**: `φ_w(0)|0⟩ = w`. -/
theorem vacuumField_zero_vac (w : M) : vacuumField ε₁ ε₂ ψ w 0 (vac (𝕜 := R)) = w := fieldOfVector_zero_vac w

/-- **The second derivative**: `φ_{L₋₁²w}(x) = ∂²φ_w(x)`. -/
theorem vacuumField_modeL_modeL (w : M) (i : ℤ) (y : W) :
    vacuumField ε₁ ε₂ ψ (modeL ε₁ ε₂ ψ M (-1) (modeL ε₁ ε₂ ψ M (-1) w)) i y =
      (((i : R) + 1) * ((i : R) + 2)) • vacuumField ε₁ ε₂ ψ w (i + 2) y := by
  rw [vacuumField, fieldOfVector_translate modeL_neg_one_act, fieldOfVector_translate modeL_neg_one_act, smul_smul,
    show i + 1 + 1 = i + 2 by ring]
  push_cast
  rw [add_assoc (i : R) 1 1, one_add_one_eq_two]
  rfl

/-- **The normally ordered product with the derivative of the current**:
`φ_{J₋₂w}(x) = ∑_{m ≥ 0} (m+1) (xᵐ J₋ₘ₋₂ φ_w(x) - x^{-m-2} φ_w(x) J_m)`. The sum is finite for every power of `x` and on
every vector: its partial sums become constant. -/
theorem eventually_vacuumField_modeJ_neg_two (w : M) (i : ℤ) (y : W) : ∀ᶠ k : ℕ in atTop,
    vacuumField ε₁ ε₂ ψ (modeJ ε₁ ε₂ ψ M (-2) w) i y = ∑ m ∈ range k, ((m : R) + 1) •
      (modeJ ε₁ ε₂ ψ M (-(m : ℤ) - 2) (vacuumField ε₁ ε₂ ψ w (i - m) y) -
        vacuumField ε₁ ε₂ ψ w (i + m + 2) (modeJ ε₁ ε₂ ψ W m y)) := by
  obtain ⟨B, hB⟩ := exists_vacuumField_eq_zero w y
  obtain ⟨K, hK⟩ := smooth_modeJ ε₁ ε₂ ψ W y
  filter_upwards [eventually_ge_atTop (K + (i - B).toNat + 1)] with k hk
  refine (fieldOfVector_act_neg_succ modeL_neg_one_act 1 (J ε₁ ε₂ ψ) i w y).trans
    ((finiteSum_congr fun j => ?_).trans (finiteSum_eq_sum_range fun j hj => ?_))
  · rw [show (-1 : ℤ) - (1 : ℕ) - j = -j - 2 by push_cast; ring,
      show i + 1 + (1 : ℕ) + j = i + j + 2 by push_cast; ring, pow_one, neg_one_smul, ← sub_eq_add_neg,
      Nat.choose_one_right, Nat.cast_add, Nat.cast_one]
    rfl
  · rw [hB _ (by omega), hK _ (by omega), map_zero, map_zero, sub_zero, smul_zero]

section Commutators

variable {q : R} {w : M} (hw : ∀ m : ℕ, modeJ ε₁ ε₂ ψ M (m + 1) w = 0) (hq : modeJ ε₁ ε₂ ψ M 0 w = q • w)

include hw hq

/-- **The commutators with the modes of the current**: if `J_n w = 0` for `n > 0` and `J₀w = qw`, then
`[J_n, φ_w(x)] = q xⁿ φ_w(x)` for all `n`. -/
theorem modeJ_vacuumField (n i : ℤ) (y : W) : modeJ ε₁ ε₂ ψ M n (vacuumField ε₁ ε₂ ψ w i y) =
    vacuumField ε₁ ε₂ ψ w i (modeJ ε₁ ε₂ ψ W n y) + q • vacuumField ε₁ ε₂ ψ w (i - n) y := by
  have h := act_fieldOfVector_of_pos modeL_neg_one_act (a := J ε₁ ε₂ ψ) (w := w) (fun j hj => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
    exact_mod_cast hw m) n i y
  rw [show VertexModule.act (R := R) 0 (J ε₁ ε₂ ψ) w = q • w from hq, map_smul, LinearMap.smul_apply] at h
  exact h

/-- **The commutator with `E`**: if `J_n w = 0` for `n > 0` and `J₀w = qw`, then `[E, φ_w(x)]` is the sum of the field
of the vector `V₋₂w` and of `σ₃q ∑_{m ≥ 0} (m+1) (xᵐ J₋ₘ₋₂ φ_w(x) + x^{-m-2} φ_w(x) J_m)`. -/
theorem eventually_energyOp_vacuumField (i : ℤ) (y : W) : ∀ᶠ k : ℕ in atTop,
    energyOp ε₁ ε₂ ψ M (vacuumField ε₁ ε₂ ψ w i y) = vacuumField ε₁ ε₂ ψ w i (energyOp ε₁ ε₂ ψ W y) +
      vacuumField ε₁ ε₂ ψ (modeV ε₁ ε₂ ψ M (-2) w) i y + (sigma₃ ε₁ ε₂ * q) • ∑ m ∈ range k, ((m : R) + 1) •
        (modeJ ε₁ ε₂ ψ M (-(m : ℤ) - 2) (vacuumField ε₁ ε₂ ψ w (i - m) y) +
          vacuumField ε₁ ε₂ ψ w (i + m + 2) (modeJ ε₁ ε₂ ψ W m y)) := by
  filter_upwards [eventually_energyOp (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ) (vacuumField ε₁ ε₂ ψ w i y),
    eventually_energyOp (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ) y] with k hk hk'
  have h1 : modeV ε₁ ε₂ ψ M (-2) (vacuumField ε₁ ε₂ ψ w i y) = vacuumField ε₁ ε₂ ψ w i (modeV ε₁ ε₂ ψ W (-2) y) +
      vacuumField ε₁ ε₂ ψ (modeV ε₁ ε₂ ψ M (-2) w) i y :=
    act_zero_fieldOfVector modeL_neg_one_act (spin3 ε₁ ε₂ ψ) i w y
  have h2 : ∀ m : ℕ, modeJ ε₁ ε₂ ψ M (-(m : ℤ) - 2) (modeJ ε₁ ε₂ ψ M m (vacuumField ε₁ ε₂ ψ w i y)) =
      vacuumField ε₁ ε₂ ψ w i (modeJ ε₁ ε₂ ψ W (-(m : ℤ) - 2) (modeJ ε₁ ε₂ ψ W m y)) +
        q • (modeJ ε₁ ε₂ ψ M (-(m : ℤ) - 2) (vacuumField ε₁ ε₂ ψ w (i - m) y) +
          vacuumField ε₁ ε₂ ψ w (i + m + 2) (modeJ ε₁ ε₂ ψ W m y)) := fun m => by
    rw [modeJ_vacuumField hw hq, map_add, map_smul, modeJ_vacuumField hw hq _ i,
      show i - (-(m : ℤ) - 2) = i + m + 2 by ring]
    module
  have h3 : ∑ m ∈ range k, ((m : R) + 1) •
      modeJ ε₁ ε₂ ψ M (-(m : ℤ) - 2) (modeJ ε₁ ε₂ ψ M m (vacuumField ε₁ ε₂ ψ w i y)) =
        vacuumField ε₁ ε₂ ψ w i (∑ m ∈ range k, ((m : R) + 1) •
          modeJ ε₁ ε₂ ψ W (-(m : ℤ) - 2) (modeJ ε₁ ε₂ ψ W m y)) + q • ∑ m ∈ range k, ((m : R) + 1) •
            (modeJ ε₁ ε₂ ψ M (-(m : ℤ) - 2) (vacuumField ε₁ ε₂ ψ w (i - m) y) +
              vacuumField ε₁ ε₂ ψ w (i + m + 2) (modeJ ε₁ ε₂ ψ W m y)) := by
    rw [map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => by
      rw [h2, map_smul]
      module
  rw [hk, hk', h1, h3, map_add, map_smul]
  module

end Commutators

/-! ### Every vector that satisfies the equations of a degenerate field defines a degenerate field -/

variable {ε ε' : R} {w : M}

/-- **The commutator with `E` for a vector that satisfies the equations of `IsEndVector`**, for any charge `q`:
`[E, φ_w(x)] = qε² ∂²φ_w(x) + σ₃ ∑_{m ≥ 0} (m+1) ((q - 1/ε) xᵐ J₋ₘ₋₂ φ_w(x) + (q + 1/ε) x^{-m-2} φ_w(x) J_m)`. -/
theorem IsEndVector.eventually_energyOp_vacuumField {q : R} (h : IsEndVector ε₁ ε₂ ψ ε ε' q w) (i : ℤ) (y : W) :
    ∀ᶠ k : ℕ in atTop, energyOp ε₁ ε₂ ψ M (vacuumField ε₁ ε₂ ψ w i y) =
      vacuumField ε₁ ε₂ ψ w i (energyOp ε₁ ε₂ ψ W y) +
        (q * ε ^ 2 * (((i : R) + 1) * ((i : R) + 2))) • vacuumField ε₁ ε₂ ψ w (i + 2) y +
          (sigma₃ ε₁ ε₂ * (q - ε')) • ∑ m ∈ range k, ((m : R) + 1) •
            modeJ ε₁ ε₂ ψ M (-(m : ℤ) - 2) (vacuumField ε₁ ε₂ ψ w (i - m) y) +
              (sigma₃ ε₁ ε₂ * (q + ε')) • ∑ m ∈ range k, ((m : R) + 1) •
                vacuumField ε₁ ε₂ ψ w (i + m + 2) (modeJ ε₁ ε₂ ψ W m y) := by
  filter_upwards [Degenerate.eventually_energyOp_vacuumField h.positive h.charge i y,
    eventually_vacuumField_modeJ_neg_two w i y] with k h1 h2
  have h3 : vacuumField ε₁ ε₂ ψ (modeV ε₁ ε₂ ψ M (-2) w) i y =
      (q * ε ^ 2) • vacuumField ε₁ ε₂ ψ (modeL ε₁ ε₂ ψ M (-1) (modeL ε₁ ε₂ ψ M (-1) w)) i y -
        (sigma₃ ε₁ ε₂ * ε') • vacuumField ε₁ ε₂ ψ (modeJ ε₁ ε₂ ψ M (-2) w) i y := by
    simp only [h.null, vacuumField, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply]
  rw [h1, h3, vacuumField_modeL_modeL, h2]
  simp only [smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  module

variable (hε : ε' * ε = 1)

include hε

/-- **Every vector that satisfies the equations of `IsEndVector` for the charge `-1/ε` defines a degenerate field `φ⁻`**
from the vacuum module, namely `φ_w(x) y = e^{xL₋₁} Y(y, -x)w`. -/
theorem IsEndVector.isInsertion_left (h : IsEndVector ε₁ ε₂ ψ ε ε' (-ε') w) :
    IsInsertion ε₁ ε₂ ψ (leftEnd ε ε' 0) (fieldOp (vacuumField ε₁ ε₂ ψ w)) := by
  refine isInsertion_leftEnd_iff.mpr ⟨fun n i y => ?_, fun i y => ?_⟩
  · rw [modeJ_vacuumField h.positive h.charge, neg_smul, ← sub_eq_add_neg]
  · filter_upwards [h.eventually_energyOp_vacuumField i y] with k hk
    rw [hk, neg_add_cancel, mul_zero, zero_smul, add_zero, add_zero, add_zero]
    linear_combination (norm := module) (-(ε * hε) * (((i : R) + 1) * ((i : R) + 2))) • vacuumField ε₁ ε₂ ψ w (i + 2) y

/-- **Every vector that satisfies the equations of `IsEndVector` for the charge `1/ε` defines a degenerate field `φ⁺`**
from the vacuum module, namely `φ_w(x) y = e^{xL₋₁} Y(y, -x)w`. -/
theorem IsEndVector.isInsertion_right (h : IsEndVector ε₁ ε₂ ψ ε ε' ε' w) :
    IsInsertion ε₁ ε₂ ψ (rightEnd ε ε' 0) (fieldOp (vacuumField ε₁ ε₂ ψ w)) := by
  refine isInsertion_rightEnd_iff.mpr ⟨fun n i y => modeJ_vacuumField h.positive h.charge n i y, fun i y => ?_⟩
  filter_upwards [h.eventually_energyOp_vacuumField i y] with k hk
  rw [hk, sub_self, mul_zero, zero_smul, add_zero, add_zero, add_zero]
  linear_combination (norm := module) ((ε * hε) * (((i : R) + 1) * ((i : R) + 2))) • vacuumField ε₁ ε₂ ψ w (i + 2) y

/-! ### Degenerate fields from the vacuum module and vectors are the same thing -/

section Inverse

variable {φ : ℤ → W1Inf R ε₁ ε₂ ψ →ₗ[R] M} (hφ : ∃ B : ℤ, ∀ i < B, φ i (vac (𝕜 := R)) = 0)

include hφ

/-- **A field `φ⁻` from the vacuum module is the field of the vector that it creates**, if the powers of `x` in
`φ(x)|0⟩` are bounded below. -/
theorem eq_vacuumField_of_leftEnd (h : IsInsertion ε₁ ε₂ ψ (leftEnd ε ε' 0) (fieldOp φ)) :
    φ = vacuumField ε₁ ε₂ ψ (φ 0 (vac (𝕜 := R))) :=
  have hv := isVacuumVector_vac ε₁ ε₂ ψ
  leftEnd_ext hε hv.translation (VertexModule.generated_vac R W) h
    ((isEndVector_of_leftEnd hε hv h hφ).isInsertion_left hε) hφ (exists_vacuumField_eq_zero _ _)
      (vacuumField_zero_vac _).symm

/-- **A field `φ⁺` from the vacuum module is the field of the vector that it creates**, if the powers of `x` in
`φ(x)|0⟩` are bounded below. -/
theorem eq_vacuumField_of_rightEnd (h : IsInsertion ε₁ ε₂ ψ (rightEnd ε ε' 0) (fieldOp φ)) :
    φ = vacuumField ε₁ ε₂ ψ (φ 0 (vac (𝕜 := R))) :=
  have hv := isVacuumVector_vac ε₁ ε₂ ψ
  rightEnd_ext hε hv.translation (VertexModule.generated_vac R W) h
    ((isEndVector_of_rightEnd hε hv h hφ).isInsertion_right hε) hφ (exists_vacuumField_eq_zero _ _)
      (vacuumField_zero_vac _).symm

end Inverse

variable (M)

/-- **Degenerate fields `φ⁻` from the vacuum module and the vectors that they create are the same thing.** Let `ε` be
invertible, with the inverse `ε'`. The map `φ ↦ φ(0)|0⟩` is a bijection from the fields `φ⁻` from the vacuum module to
`M`, for which the powers of `x` in `φ(x)|0⟩` are bounded below, to the vectors of `M` that satisfy the equations of
`IsEndVector` for the charge `-1/ε`. The inverse map is `vacuumField`. -/
theorem bijOn_leftEnd : Set.BijOn (fun φ : ℤ → W →ₗ[R] M => φ 0 (vac (𝕜 := R)))
    {φ | IsInsertion ε₁ ε₂ ψ (leftEnd ε ε' 0) (fieldOp φ) ∧ ∃ B : ℤ, ∀ i < B, φ i (vac (𝕜 := R)) = 0}
    {w | IsEndVector ε₁ ε₂ ψ ε ε' (-ε') w} := by
  refine ⟨fun φ h => isEndVector_of_leftEnd hε (isVacuumVector_vac ε₁ ε₂ ψ) h.1 h.2, fun φ h φ' h' he => ?_,
    fun w hw => ⟨vacuumField ε₁ ε₂ ψ w, ⟨hw.isInsertion_left hε, exists_vacuumField_eq_zero w _⟩,
      vacuumField_zero_vac w⟩⟩
  rw [eq_vacuumField_of_leftEnd hε h.2 h.1, eq_vacuumField_of_leftEnd hε h'.2 h'.1]
  exact congrArg _ he

/-- **Degenerate fields `φ⁺` from the vacuum module and the vectors that they create are the same thing.** Let `ε` be
invertible, with the inverse `ε'`. The map `φ ↦ φ(0)|0⟩` is a bijection from the fields `φ⁺` from the vacuum module to
`M`, for which the powers of `x` in `φ(x)|0⟩` are bounded below, to the vectors of `M` that satisfy the equations of
`IsEndVector` for the charge `1/ε`. The inverse map is `vacuumField`. -/
theorem bijOn_rightEnd : Set.BijOn (fun φ : ℤ → W →ₗ[R] M => φ 0 (vac (𝕜 := R)))
    {φ | IsInsertion ε₁ ε₂ ψ (rightEnd ε ε' 0) (fieldOp φ) ∧ ∃ B : ℤ, ∀ i < B, φ i (vac (𝕜 := R)) = 0}
    {w | IsEndVector ε₁ ε₂ ψ ε ε' ε' w} := by
  refine ⟨fun φ h => isEndVector_of_rightEnd hε (isVacuumVector_vac ε₁ ε₂ ψ) h.1 h.2, fun φ h φ' h' he => ?_,
    fun w hw => ⟨vacuumField ε₁ ε₂ ψ w, ⟨hw.isInsertion_right hε, exists_vacuumField_eq_zero w _⟩,
      vacuumField_zero_vac w⟩⟩
  rw [eq_vacuumField_of_rightEnd hε h.2 h.1, eq_vacuumField_of_rightEnd hε h'.2 h'.1]
  exact congrArg _ he

end Fields

/-! ### Irreducible modules -/

section Irreducible

universe u

open VertexModule (IsIrreducible)

attribute [local instance] VertexModule.adjoint

variable {K : Type u} [Field K] [Algebra ℚ K]

section Uniqueness

variable {ε₁ ε₂ ψ ε ε' : K} (hε : ε' * ε = 1) {M M' : Type*} [AddCommGroup M] [Module K M]
  [VertexModule K (W1Inf K ε₁ ε₂ ψ) M] [AddCommGroup M'] [Module K M'] [VertexModule K (W1Inf K ε₁ ε₂ ψ) M']
  (hM : IsIrreducible K (W1Inf K ε₁ ε₂ ψ) M) (hM' : IsIrreducible K (W1Inf K ε₁ ε₂ ψ) M') {ω : ℕ → K} {v : M}
  (hv : IsHighestWeight ε₁ ε₂ ψ M ω v) (hv0 : v ≠ 0) {φ : ℤ → W1Inf K ε₁ ε₂ ψ →ₗ[K] M}
  {φ' : ℤ → W1Inf K ε₁ ε₂ ψ →ₗ[K] M'} (h0 : φ ≠ 0) (h0' : φ' ≠ 0)

/-- The field of a multiple of a vector. -/
private theorem vacuumField_smul (c : K) (w : M) : vacuumField ε₁ ε₂ ψ (c • w) = c • vacuumField ε₁ ε₂ ψ w :=
  funext fun i => map_smul (fieldOfVector (V := W1Inf K ε₁ ε₂ ψ) (modeL ε₁ ε₂ ψ M (-1)) i) c w

/-- The field of the vector `0` vanishes. -/
private theorem vacuumField_zero : vacuumField ε₁ ε₂ ψ (0 : M) = 0 := by
  rw [← zero_smul K (0 : M), vacuumField_smul, zero_smul]

/-- If a vector satisfies the equations of `IsEndVector`, then so do its multiples. -/
private theorem IsEndVector.smul {q : K} {w : M} (h : IsEndVector ε₁ ε₂ ψ ε ε' q w) (c : K) :
    IsEndVector ε₁ ε₂ ψ ε ε' q (c • w) :=
  h.map (f := c • LinearMap.id) fun n a x => (map_smul (VertexModule.act (R := K) n a) c x).symm

include hM hv hv0 in
/-- In an irreducible module every vector `w ≠ 0` that satisfies the equations of `IsEndVector` is a multiple of the
highest weight vector. -/
private theorem IsEndVector.exists_smul {q : K} {w : M} (h : IsEndVector ε₁ ε₂ ψ ε ε' q w) (hw : w ≠ 0) :
    IsEndVector ε₁ ε₂ ψ ε ε' q v ∧ ∃ c : K, w = c • v := by
  obtain ⟨ω', hω⟩ := h.exists_isHighestWeight
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hv.unique_of_isIrreducible hv0 hω hw hM).1
  have h1 := h.smul c⁻¹
  rw [smul_smul, inv_mul_cancel₀ fun hc => hw (by rw [hc, zero_smul]), one_smul] at h1
  exact ⟨h1, c, rfl⟩

include hε hM hv hv0 h0 in
/-- **The degenerate fields `φ⁻` from the vacuum module to an irreducible module.** Let `M` be an irreducible module
with a highest weight vector `v ≠ 0`. There are fields `φ⁻ ≠ 0` from the vacuum module to `M` if and only if `v`
satisfies the equations of `IsEndVector` for the charge `-1/ε`, and they are the multiples of the field of `v`. For the
parameter `ε = εₖ` the theorem `IsHighestWeight.isEndVector_left_iff` expresses this condition on `v` by one four-point
function. -/
theorem isInsertion_leftEnd_iff_of_isIrreducible : (IsInsertion ε₁ ε₂ ψ (leftEnd ε ε' 0) (fieldOp φ) ∧
    ∃ B : ℤ, ∀ i < B, φ i (vac (𝕜 := K)) = 0) ↔
      IsEndVector ε₁ ε₂ ψ ε ε' (-ε') v ∧ ∃ c : K, φ = c • vacuumField ε₁ ε₂ ψ v := by
  refine ⟨fun ⟨h, hb⟩ => ?_, ?_⟩
  · have h1 := eq_vacuumField_of_leftEnd hε hb h
    obtain ⟨h2, c, hc⟩ := (isEndVector_of_leftEnd hε (isVacuumVector_vac ε₁ ε₂ ψ) h hb).exists_smul hM hv hv0
      fun hw => h0 (h1.trans (by rw [hw, vacuumField_zero]))
    exact ⟨h2, c, by rw [h1, hc, vacuumField_smul]⟩
  · rintro ⟨h, c, rfl⟩
    rw [← vacuumField_smul]
    exact ⟨(h.smul c).isInsertion_left hε, exists_vacuumField_eq_zero _ _⟩

include hε hM hv hv0 h0 in
/-- **The degenerate fields `φ⁺` from the vacuum module to an irreducible module.** Let `M` be an irreducible module
with a highest weight vector `v ≠ 0`. There are fields `φ⁺ ≠ 0` from the vacuum module to `M` if and only if `v`
satisfies the equations of `IsEndVector` for the charge `1/ε`, and they are the multiples of the field of `v`. For the
parameter `ε = εₖ` the theorem `IsHighestWeight.isEndVector_right_iff` expresses this condition on `v` by one four-point
function. -/
theorem isInsertion_rightEnd_iff_of_isIrreducible : (IsInsertion ε₁ ε₂ ψ (rightEnd ε ε' 0) (fieldOp φ) ∧
    ∃ B : ℤ, ∀ i < B, φ i (vac (𝕜 := K)) = 0) ↔
      IsEndVector ε₁ ε₂ ψ ε ε' ε' v ∧ ∃ c : K, φ = c • vacuumField ε₁ ε₂ ψ v := by
  refine ⟨fun ⟨h, hb⟩ => ?_, ?_⟩
  · have h1 := eq_vacuumField_of_rightEnd hε hb h
    obtain ⟨h2, c, hc⟩ := (isEndVector_of_rightEnd hε (isVacuumVector_vac ε₁ ε₂ ψ) h hb).exists_smul hM hv hv0
      fun hw => h0 (h1.trans (by rw [hw, vacuumField_zero]))
    exact ⟨h2, c, by rw [h1, hc, vacuumField_smul]⟩
  · rintro ⟨h, c, rfl⟩
    rw [← vacuumField_smul]
    exact ⟨(h.smul c).isInsertion_right hε, exists_vacuumField_eq_zero _ _⟩

include hM hM' in
/-- Let `w ≠ 0` and `w' ≠ 0` be vectors of two irreducible modules that satisfy the same equations of `IsEndVector`.
There is an isomorphism of the modules that maps the field of `w` to the field of `w'`. -/
private theorem IsEndVector.exists_linearEquiv_vacuumField {q : K} {w : M} {w' : M'}
    (h : IsEndVector ε₁ ε₂ ψ ε ε' q w) (hw : w ≠ 0) (h' : IsEndVector ε₁ ε₂ ψ ε ε' q w') (hw' : w' ≠ 0) :
    ∃ e : M ≃ₗ[K] M', VertexModule.IsHom K (W1Inf K ε₁ ε₂ ψ) (e : M →ₗ[K] M') ∧
      ∀ i y, e (vacuumField ε₁ ε₂ ψ w i y) = vacuumField ε₁ ε₂ ψ w' i y := by
  obtain ⟨e, he⟩ := h.exists_linearEquiv hw hM h' hw' hM'
  obtain ⟨ω, hω⟩ := (h.map he).exists_isHighestWeight
  obtain ⟨-, c, rfl⟩ := h'.exists_smul hM' hω (e.map_ne_zero_iff.mpr hw) hw'
  refine ⟨(LinearEquiv.smulOfNeZero K M c fun hc => hw' (by rw [hc, zero_smul])).trans e, fun n a x => ?_,
    fun i y => ?_⟩
  · exact (congrArg e (map_smul (VertexModule.act (R := K) n a) c x).symm).trans (he n a (c • x))
  · rw [vacuumField_smul]
    exact (map_smul e c _).trans (congrArg _ (map_fieldOfVector he (fun x => he _ _ x) i w y))

include hε hM hM' h0 h0'

variable (hφ : ∃ B : ℤ, ∀ i < B, φ i (vac (𝕜 := K)) = 0) (hφ' : ∃ B : ℤ, ∀ i < B, φ' i (vac (𝕜 := K)) = 0)

include hφ hφ'

/-- **Uniqueness**, for fields `φ⁻`: let `φ ≠ 0` and `φ' ≠ 0` be two such fields with the same parameter `ε`, from the
vacuum module to irreducible modules `M` and `M'`. Then there is an isomorphism `e : M → M'` with `e φ(x) = φ'(x)`. -/
theorem exists_linearEquiv_of_leftEnd (h : IsInsertion ε₁ ε₂ ψ (leftEnd ε ε' 0) (fieldOp φ))
    (h' : IsInsertion ε₁ ε₂ ψ (leftEnd ε ε' 0) (fieldOp φ')) : ∃ e : M ≃ₗ[K] M',
      VertexModule.IsHom K (W1Inf K ε₁ ε₂ ψ) (e : M →ₗ[K] M') ∧ ∀ i y, e (φ i y) = φ' i y := by
  have hv := isVacuumVector_vac ε₁ ε₂ ψ
  have h1 := eq_vacuumField_of_leftEnd hε hφ h
  have h2 := eq_vacuumField_of_leftEnd hε hφ' h'
  obtain ⟨e, he, h3⟩ := (isEndVector_of_leftEnd hε hv h hφ).exists_linearEquiv_vacuumField hM hM'
    (fun hw => h0 (h1.trans (by rw [hw, vacuumField_zero]))) (isEndVector_of_leftEnd hε hv h' hφ')
      fun hw => h0' (h2.trans (by rw [hw, vacuumField_zero]))
  exact ⟨e, he, fun i y => by rw [h1, h2, h3]⟩

/-- **Uniqueness**, for fields `φ⁺`: let `φ ≠ 0` and `φ' ≠ 0` be two such fields with the same parameter `ε`, from the
vacuum module to irreducible modules `M` and `M'`. Then there is an isomorphism `e : M → M'` with `e φ(x) = φ'(x)`. -/
theorem exists_linearEquiv_of_rightEnd (h : IsInsertion ε₁ ε₂ ψ (rightEnd ε ε' 0) (fieldOp φ))
    (h' : IsInsertion ε₁ ε₂ ψ (rightEnd ε ε' 0) (fieldOp φ')) : ∃ e : M ≃ₗ[K] M',
      VertexModule.IsHom K (W1Inf K ε₁ ε₂ ψ) (e : M →ₗ[K] M') ∧ ∀ i y, e (φ i y) = φ' i y := by
  have hv := isVacuumVector_vac ε₁ ε₂ ψ
  have h1 := eq_vacuumField_of_rightEnd hε hφ h
  have h2 := eq_vacuumField_of_rightEnd hε hφ' h'
  obtain ⟨e, he, h3⟩ := (isEndVector_of_rightEnd hε hv h hφ).exists_linearEquiv_vacuumField hM hM'
    (fun hw => h0 (h1.trans (by rw [hw, vacuumField_zero]))) (isEndVector_of_rightEnd hε hv h' hφ')
      fun hw => h0' (h2.trans (by rw [hw, vacuumField_zero]))
  exact ⟨e, he, fun i y => by rw [h1, h2, h3]⟩

end Uniqueness

section Existence

variable {ε : Fin 3 → K} (hε : ∑ i, ε i = 0) (h0 : ∀ i, ε i ≠ 0) (ψ : K) (k : Fin 3)

include hε h0

/-- **Degenerate fields `φ⁻` from the vacuum module exist for every kind and at every level.** Let `ε₁`, `ε₂`, `ε₃` be
different from zero. For every kind `k` and every level there are an irreducible module and a field `φ⁻` with the
parameter `εₖ` from the vacuum module to this module, with `φ(0)|0⟩ ≠ 0`. For every `y` the powers of `x` in `φ(x)y` are
bounded below. -/
theorem exists_irreducible_fieldLeft : ∃ (L : Type u) (_ : AddCommGroup L) (_ : Module K L)
    (_ : VertexModule K (W1Inf K (ε 0) (ε 1) ψ) L) (φ : ℤ → W1Inf K (ε 0) (ε 1) ψ →ₗ[K] L),
      IsIrreducible K (W1Inf K (ε 0) (ε 1) ψ) L ∧ IsInsertion (ε 0) (ε 1) ψ (leftEnd (ε k) (ε k)⁻¹ 0) (fieldOp φ) ∧
        (∀ y, ∃ B : ℤ, ∀ i < B, φ i y = 0) ∧ φ 0 (vac (𝕜 := K)) ≠ 0 := by
  obtain ⟨L, _, _, _, w, hL, hw0, hw⟩ := exists_irreducible_left hε h0 ψ k
  exact ⟨L, _, _, _, vacuumField (ε 0) (ε 1) ψ w, hL, hw.isInsertion_left (inv_mul_cancel₀ (h0 k)),
    exists_vacuumField_eq_zero w, by rwa [vacuumField_zero_vac]⟩

/-- **Degenerate fields `φ⁺` from the vacuum module exist for every kind and at every level.** Let `ε₁`, `ε₂`, `ε₃` be
different from zero. For every kind `k` and every level there are an irreducible module and a field `φ⁺` with the
parameter `εₖ` from the vacuum module to this module, with `φ(0)|0⟩ ≠ 0`. For every `y` the powers of `x` in `φ(x)y` are
bounded below. -/
theorem exists_irreducible_fieldRight : ∃ (L : Type u) (_ : AddCommGroup L) (_ : Module K L)
    (_ : VertexModule K (W1Inf K (ε 0) (ε 1) ψ) L) (φ : ℤ → W1Inf K (ε 0) (ε 1) ψ →ₗ[K] L),
      IsIrreducible K (W1Inf K (ε 0) (ε 1) ψ) L ∧ IsInsertion (ε 0) (ε 1) ψ (rightEnd (ε k) (ε k)⁻¹ 0) (fieldOp φ) ∧
        (∀ y, ∃ B : ℤ, ∀ i < B, φ i y = 0) ∧ φ 0 (vac (𝕜 := K)) ≠ 0 := by
  obtain ⟨L, _, _, _, w, hL, hw0, hw⟩ := exists_irreducible_right hε h0 ψ k
  exact ⟨L, _, _, _, vacuumField (ε 0) (ε 1) ψ w, hL, hw.isInsertion_right (inv_mul_cancel₀ (h0 k)),
    exists_vacuumField_eq_zero w, by rwa [vacuumField_zero_vac]⟩

end Existence

end Irreducible

end W1Infinity.Degenerate
