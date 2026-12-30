module

public import VertexAlgebraTools.Modules.InsertionProducts
public import W1Infinity.Yangian.ModeValues
public import W1Infinity.Yangian.TensorAction

import W1Infinity.Yangian.ModeTensor
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Insertions: lines that cross a surface or end on it

An *insertion* is an operator `O(x)` between two modules of `W_{1+∞}` at the same level that depends on a point `x`, on
which functions of `x` and derivatives act from the left, from the right, or from both sides. The Miura operators have
both actions. A degenerate field `φ⁻` has only the left action, a degenerate field `φ⁺` only the right action.

The operator is given by its coefficients. We write it as a linear map `O : P → Hom(M, N)`, where `P` is a space of test
functions and `O f` is the integral of `O(x)` against `f`. The actions on `O(x)` are then transposed to `P`. They are
collected in the structure `LineData`:

* `left n` and `right n` are the multiplications by `δ xⁿ` from the left and from the right, where `δ` is the inverse of
  the parameter `ε` of the line. For several points they are the sums over the points.
* `kinetic` is the part `-∑ εᵢ (∂ᵢ² O - O ∂ᵢ²)` of the commutator with the Hamiltonian.
* `potential m` is the coefficient of `m + 1` in the expansion of the potential, see below.

The operator `O` is an insertion for these data (`IsInsertion`) if

`[J_n, O] = -(left n O - right n O)`,

`[E, O] = kinetic O + ∑_{m ≥ 0} (m+1) (potential m O - 2σ₃ (J₋ₘ₋₂ (left m O) - (right (-m-2) O) J_m))`

with `E = energyOp = V₋₂ + σ₃ ∑_{m ≥ 0} (m+1) J₋ₘ₋₂ J_m`, the image of the generator `t₂,₀` of the algebra of M2
branes. For one point this is condition (3.2) of Gaiotto and Rapčák, arXiv:2012.04118, for the generators `t₀,ₙ` and
`t₂,₀`. All sums are finite on every vector and every test function.

**The main theorem** (`IsInsertion.comp`): the product `O₁(x₁)O₂(x₂)` of two insertions is an insertion for the data
`LineData.prod`. The sum of the kinetic terms and of the old potentials is completed by

`-2σ₃ ∑_{m ≥ 0} (m+1) (left₁ (-m-2) left₂ m - right₁ (-m-2) right₂ m)`.

Here `∑ (m+1) x₁^{-m-2} x₂^m = (x₁-x₂)⁻²` in the region `|x₁| > |x₂|`. So there is a pair potential between two left
actions and, with the opposite sign, between two right actions, and none between a left and a right action.

This is a case of the general theorem on operators whose commutators come from a coproduct, in
`VertexAlgebraTools.Modules.Insertions`: on tensor products `E` acts by
`E ⊗ 1 + 1 ⊗ E + 2σ₃ ∑_{m ≥ 0} (m+1) J_m ⊗ J₋ₘ₋₂` (`energyCoproduct`, `actsByCoproduct`). The translation is
`isInsertion_iff_general`.

**Correlators** (`IsInsertion.correlator`): between a vector that is annihilated by `E` and by `J_m`, `m ≥ 0`, and a
functional that vanishes on the images of `E` and of `J₋ₘ₋₂`, `m ≥ 0`, the sum of the kinetic term and of the potential
vanishes. This is the equation `H_L G = G H_R`. The level does not appear in it.

Other results: products with the identity on a second module (`IsInsertion.rTensor` for insertions without a right
action, `IsInsertion.lTensor` for insertions without a left action). They give insertions at every level.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Degenerate

open VertexAlgebraTools GeneratingFunctions W1Infinity.W1Inf Filter
open scoped TensorProduct
open Finset (range)

/-- The actions on the test functions of an insertion: multiplication by powers of the coordinates from the left and
from the right, with the factor `1/ε` of the line; the kinetic term; and the coefficients of the potential. -/
structure LineData (R P : Type*) [CommRing R] [AddCommGroup P] [Module R P] where
  /-- Multiplication by `xⁿ/ε` from the left, summed over the points. -/
  left : ℤ → Module.End R P
  /-- Multiplication by `xⁿ/ε` from the right, summed over the points. -/
  right : ℤ → Module.End R P
  /-- The kinetic term `-∑ ε (∂² O - O ∂²)`. -/
  kinetic : Module.End R P
  /-- The coefficient of `m + 1` in the expansion of the potential. -/
  potential : ℕ → Module.End R P

namespace LineData

variable {R : Type*} [CommRing R] {P Q : Type*} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]

/-- **The data of a product** `O₁(x₁)O₂(x₂)`, expanded in the region `|x₁| > |x₂|`. The potential between the two
factors is `-2σ (left₁ (-m-2) left₂ m - right₁ (-m-2) right₂ m)`. -/
def prod (σ : R) (d : LineData R P) (d' : LineData R Q) : LineData R (P ⊗[R] Q) where
  left n := (d.left n).rTensor Q + (d'.left n).lTensor P
  right n := (d.right n).rTensor Q + (d'.right n).lTensor P
  kinetic := d.kinetic.rTensor Q + d'.kinetic.lTensor P
  potential m := (d.potential m).rTensor Q + (d'.potential m).lTensor P -
    (2 * σ) • (TensorProduct.map (d.left (-(m : ℤ) - 2)) (d'.left m) -
      TensorProduct.map (d.right (-(m : ℤ) - 2)) (d'.right m))

/-- The data of the identity operator, which depends on no point. -/
def one (R : Type*) [CommRing R] : LineData R R := ⟨0, 0, 0, 0⟩

end LineData

variable {R : Type*} [CommRing R] [Algebra ℚ R] (ε₁ ε₂ ψ : R)
  {M N N' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N']
  [VertexModule R (W1Inf R ε₁ ε₂ ψ) M] [VertexModule R (W1Inf R ε₁ ε₂ ψ) N] [VertexModule R (W1Inf R ε₁ ε₂ ψ) N']
  {P Q : Type*} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]

/-- The commutators `[J_m, J_n] = mψ δ_{m+n,0}` of the modes of the current on a module. -/
theorem modeJ_comm (m n : ℤ) (v : M) : modeJ ε₁ ε₂ ψ M m (modeJ ε₁ ε₂ ψ M n v) =
    modeJ ε₁ ε₂ ψ M n (modeJ ε₁ ε₂ ψ M m v) + if m + n = 0 then ((m : R) * ψ) • v else 0 := by
  let := LieRing.ofAssociativeRing (A := Module.End R M)
  have h := LinearMap.congr_fun ((currentModes ε₁ ε₂ ψ M).JJ m n) v
  rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, sub_eq_iff_eq_add'] at h
  rw [h]
  split_ifs <;> simp

/-- **An insertion** with the data `d`: an operator `O : M → N` that depends on points, given by its integrals `O f`
against test functions `f`. The commutators with the modes of the current and with `energyOp` are those of a product of
lines that cross the surface or end on it. -/
structure IsInsertion (d : LineData R P) (O : P →ₗ[R] M →ₗ[R] N) : Prop where
  /-- `[J_n, O] = -(left n O - right n O)`. -/
  current : ∀ (n : ℤ) (f : P) (v : M), modeJ ε₁ ε₂ ψ N n (O f v) =
    O f (modeJ ε₁ ε₂ ψ M n v) - (O (d.left n f) v - O (d.right n f) v)
  /-- The commutator with `energyOp`. The sum over `m` is finite: its partial sums become constant. -/
  energy : ∀ (f : P) (v : M), ∀ᶠ k : ℕ in atTop, energyOp ε₁ ε₂ ψ N (O f v) =
    O f (energyOp ε₁ ε₂ ψ M v) + O (d.kinetic f) v + ∑ m ∈ range k, ((m : R) + 1) •
      (O (d.potential m f) v - (2 * sigma₃ ε₁ ε₂) • (modeJ ε₁ ε₂ ψ N (-(m : ℤ) - 2) (O (d.left m f) v) -
        O (d.right (-(m : ℤ) - 2) f) (modeJ ε₁ ε₂ ψ M m v)))

/-! ### The general notion -/

/-- The data of a line as data of the general notion, with one current and one operator. The signs of the actions are
those of the commutators with the current. -/
def LineData.toGeneral (d : LineData R P) : VertexAlgebraTools.LineData R Unit Unit P where
  left _ n := -d.left n
  right _ n := -d.right n
  kinetic _ := d.kinetic
  potential _ m := ((m : R) + 1) • d.potential m

omit [Algebra ℚ R] in
/-- **The coproduct of `energyOp`**: `E ⊗ 1 + 1 ⊗ E + 2σ ∑_{m ≥ 0} (m+1) J_m ⊗ J₋ₘ₋₂`. -/
def energyCoproduct (σ : R) : CoproductData R Unit Unit Unit where
  coeff _ m _ := 2 * σ * ((m : R) + 1)
  lower _ _ := ()
  raise _ _ := ()
  shift := 2

variable (M) in
/-- The modes of the current and `energyOp` on a module. -/
def modeOperators : ModeOperators R Unit Unit M where
  current _ := modeJ ε₁ ε₂ ψ M
  charge _ := energyOp ε₁ ε₂ ψ M

variable {ε₁ ε₂ ψ}

/-- The condition for the current is the one of the general notion. -/
theorem current_iff_general {d : LineData R P} {O : P →ₗ[R] M →ₗ[R] N} (n : ℤ) (f : P) (v : M) :
    modeJ ε₁ ε₂ ψ N n (O f v) = O f (modeJ ε₁ ε₂ ψ M n v) - (O (d.left n f) v - O (d.right n f) v) ↔
      modeJ ε₁ ε₂ ψ N n (O f v) =
        O f (modeJ ε₁ ε₂ ψ M n v) + (O (d.toGeneral.left () n f) v - O (d.toGeneral.right () n f) v) := by
  have h : O (d.toGeneral.left () n f) v - O (d.toGeneral.right () n f) v = -(O (d.left n f) v - O (d.right n f) v) :=
    by
    simp only [LineData.toGeneral, LinearMap.neg_apply, map_neg]
    abel
  rw [h, ← sub_eq_add_neg]

/-- The condition for `energyOp` is the one of the general notion. -/
theorem energy_iff_general {d : LineData R P} {O : P →ₗ[R] M →ₗ[R] N} (f : P) (v : M) :
    (∀ᶠ k : ℕ in atTop, energyOp ε₁ ε₂ ψ N (O f v) = O f (energyOp ε₁ ε₂ ψ M v) + O (d.kinetic f) v +
      ∑ m ∈ range k, ((m : R) + 1) • (O (d.potential m f) v - (2 * sigma₃ ε₁ ε₂) •
        (modeJ ε₁ ε₂ ψ N (-(m : ℤ) - 2) (O (d.left m f) v) - O (d.right (-(m : ℤ) - 2) f) (modeJ ε₁ ε₂ ψ M m v)))) ↔
    ∀ᶠ k : ℕ in atTop, energyOp ε₁ ε₂ ψ N (O f v) =
      O f (energyOp ε₁ ε₂ ψ M v) + O (d.toGeneral.kinetic () f) v + ∑ m ∈ range k,
        (O (d.toGeneral.potential () m f) v + ∑ s : Unit, (energyCoproduct (sigma₃ ε₁ ε₂)).coeff () m s •
          (modeJ ε₁ ε₂ ψ N (-(m : ℤ) - ((2 : ℕ) : ℤ)) (O (d.toGeneral.left () m f) v) -
            O (d.toGeneral.right () (-(m : ℤ) - ((2 : ℕ) : ℤ)) f) (modeJ ε₁ ε₂ ψ M m v))) := by
  refine eventually_congr (Eventually.of_forall fun k => iff_of_eq (congrArg _ (congrArg _
    (Finset.sum_congr rfl fun m _ => ?_))))
  simp only [LineData.toGeneral, energyCoproduct, LinearMap.smul_apply, LinearMap.neg_apply, map_smul, map_neg,
    Nat.cast_ofNat, Finset.univ_unique, Finset.sum_singleton]
  module

/-- **Insertions are insertions in the general sense**, for the coproduct of `energyOp`. -/
theorem isInsertion_iff_general {d : LineData R P} {O : P →ₗ[R] M →ₗ[R] N} : IsInsertion ε₁ ε₂ ψ d O ↔
    VertexAlgebraTools.IsInsertion (energyCoproduct (sigma₃ ε₁ ε₂)) (modeOperators ε₁ ε₂ ψ M) (modeOperators ε₁ ε₂ ψ N)
      d.toGeneral O :=
  ⟨fun h => ⟨fun _ n f v => (current_iff_general n f v).mp (h.current n f v),
    fun _ f v => (energy_iff_general f v).mp (h.energy f v)⟩,
    fun h => ⟨fun n f v => (current_iff_general n f v).mpr (h.current () n f v),
      fun f v => (energy_iff_general f v).mpr (h.charge () f v)⟩⟩

omit [Algebra ℚ R] in
/-- The data of a product of two lines agree with those of the general notion. -/
theorem LineData.toGeneral_prod (σ : R) (d : LineData R P) (d' : LineData R Q) :
    (d.prod σ d').toGeneral = d.toGeneral.prod (energyCoproduct σ) d'.toGeneral := by
  simp only [LineData.toGeneral, LineData.prod, VertexAlgebraTools.LineData.prod, energyCoproduct, Finset.univ_unique,
    Finset.sum_singleton, VertexAlgebraTools.LineData.mk.injEq]
  refine ⟨funext fun _ => funext fun n => ?_, funext fun _ => funext fun n => ?_, trivial,
    funext fun _ => funext fun m =>
    TensorProduct.ext' fun f g => ?_⟩
  · rw [neg_add, LinearMap.rTensor_neg, LinearMap.lTensor_neg]
  · rw [neg_add, LinearMap.rTensor_neg, LinearMap.lTensor_neg]
  · simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, TensorProduct.map_tmul, LinearMap.neg_apply, TensorProduct.neg_tmul,
      TensorProduct.tmul_neg, neg_neg, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', Nat.cast_ofNat]
    module

/-! ### Products and tensor products -/

/-- **Products of insertions are insertions.** The left actions of the two factors attract each other by the potential
of the Calogero Hamiltonian, and so do the right actions. There is no potential between a left and a right action. -/
theorem IsInsertion.comp {d : LineData R P} {d' : LineData R Q} {O : P →ₗ[R] N →ₗ[R] N'} {O' : Q →ₗ[R] M →ₗ[R] N}
    (h : IsInsertion ε₁ ε₂ ψ d O) (h' : IsInsertion ε₁ ε₂ ψ d' O') :
    IsInsertion ε₁ ε₂ ψ (d.prod (sigma₃ ε₁ ε₂) d') (compOp O O') := by
  rw [isInsertion_iff_general, LineData.toGeneral_prod]
  exact (isInsertion_iff_general.mp h).comp (isInsertion_iff_general.mp h')

/-- **Change of the test functions.** If a map `T : Q → P` is compatible with the data, then `O ∘ T` is an insertion. -/
theorem IsInsertion.comap {d : LineData R P} {d' : LineData R Q} {O : P →ₗ[R] M →ₗ[R] N}
    (h : IsInsertion ε₁ ε₂ ψ d O) (T : Q →ₗ[R] P) (hl : ∀ n g, T (d'.left n g) = d.left n (T g))
    (hr : ∀ n g, T (d'.right n g) = d.right n (T g)) (hk : ∀ g, T (d'.kinetic g) = d.kinetic (T g))
    (hp : ∀ m g, T (d'.potential m g) = d.potential m (T g)) : IsInsertion ε₁ ε₂ ψ d' (O.comp T) where
  current n g v := by simp only [LinearMap.comp_apply, hl, hr, h.current n (T g) v]
  energy g v := by simpa only [LinearMap.comp_apply, hl, hr, hk, hp] using h.energy (T g) v

/-- The identity is an insertion without points. -/
theorem isInsertion_one :
    IsInsertion ε₁ ε₂ ψ (LineData.one R) (LinearMap.toSpanSingleton R (M →ₗ[R] M) LinearMap.id) where
  current n f v := by simp [LineData.one]
  energy f v := by simp [LineData.one]

/-- **The equation for correlators.** Let `v` be annihilated by `energyOp` and by `J_m` for `m ≥ 0`, and let the
functional `w` vanish on the images of `energyOp` and of `J₋ₘ₋₂` for `m ≥ 0`. Then the correlator `G f = w (O f v)`
satisfies `H_L G - G H_R = 0`: the kinetic term and the potential add up to zero. -/
theorem IsInsertion.correlator {d : LineData R P} {O : P →ₗ[R] M →ₗ[R] N} (h : IsInsertion ε₁ ε₂ ψ d O) {v : M}
    {w : N →ₗ[R] R} (hv : energyOp ε₁ ε₂ ψ M v = 0) (hJ : ∀ m : ℕ, modeJ ε₁ ε₂ ψ M m v = 0)
    (hw : ∀ u, w (energyOp ε₁ ε₂ ψ N u) = 0) (hwJ : ∀ (m : ℕ) u, w (modeJ ε₁ ε₂ ψ N (-(m : ℤ) - 2) u) = 0) (f : P) :
    ∀ᶠ k : ℕ in atTop,
      w (O (d.kinetic f) v) + ∑ m ∈ range k, ((m : R) + 1) * w (O (d.potential m f) v) = 0 := by
  filter_upwards [h.energy f v] with k hk
  have := congrArg w hk
  simpa only [hw, hv, hJ, hwJ, map_add, map_sub, map_smul, map_sum, map_zero, zero_add, sub_zero, smul_zero,
    smul_eq_mul, mul_zero] using this.symm

section Tensor

variable {χ : R} {S : Type*} [AddCommGroup S] [Module R S]

attribute [local instance] tensorModule

/-- `energyOp` on a pure tensor, for all large partial sums. -/
theorem eventually_energyOp_tmul [VertexModule R (W1Inf R ε₁ ε₂ χ) S] (x : M) (y : S) : ∀ᶠ k : ℕ in atTop,
    energyOp ε₁ ε₂ (ψ + χ) (M ⊗[R] S) (x ⊗ₜ y) = energyOp ε₁ ε₂ ψ M x ⊗ₜ y + x ⊗ₜ energyOp ε₁ ε₂ χ S y +
      (2 * sigma₃ ε₁ ε₂) • ∑ m ∈ range k, ((m : R) + 1) •
        (modeJ ε₁ ε₂ ψ M m x ⊗ₜ modeJ ε₁ ε₂ χ S (-(m : ℤ) - 2) y) := by
  obtain ⟨a, ha⟩ := smooth_modeJ ε₁ ε₂ ψ M x
  obtain ⟨b, hb⟩ := smooth_modeJ ε₁ ε₂ χ S y
  filter_upwards [eventually_ge_atTop (max a b)] with k hk
  exact energyOp_tmul ε₁ ε₂ ψ χ (fun m hm => ha m (by omega)) fun m hm => hb m (by omega)

variable (M S) in
/-- The modes of the current and `energyOp` act on tensor products by the coproduct `energyCoproduct`. -/
theorem actsByCoproduct [VertexModule R (W1Inf R ε₁ ε₂ χ) S] :
    ActsByCoproduct (energyCoproduct (sigma₃ ε₁ ε₂)) (modeOperators ε₁ ε₂ ψ M) (modeOperators ε₁ ε₂ χ S)
      (modeOperators ε₁ ε₂ (ψ + χ) (M ⊗[R] S)) where
  current _ n x y := modeJ_tmul ε₁ ε₂ ψ χ x y n
  charge _ x y := by
    filter_upwards [eventually_energyOp_tmul (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ) (χ := χ) x y] with k hk
    refine hk.trans (congrArg _ ?_)
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [energyCoproduct, modeOperators, Finset.univ_unique, Finset.sum_singleton, Nat.cast_ofNat]
    rw [smul_smul]

/-- **Every level, for lines that end from the left.** If `O` is an insertion without a right action, then `O ⊗ 1` is an
insertion with the same data at the level `ψ + χ`, for every module of level `χ` in the second factor. -/
theorem IsInsertion.rTensor [VertexModule R (W1Inf R ε₁ ε₂ χ) S] {d : LineData R P} {O : P →ₗ[R] M →ₗ[R] N}
    (h : IsInsertion ε₁ ε₂ ψ d O) (hd : d.right = 0) : IsInsertion ε₁ ε₂ (ψ + χ) d (rTensorOp O S) :=
  isInsertion_iff_general.mpr ((isInsertion_iff_general.mp h).rTensor
    (funext fun _ => funext fun n => by simp [LineData.toGeneral, hd]) (actsByCoproduct M S) (actsByCoproduct N S))

/-- **Every level, for lines that end from the right.** If `O` is an insertion without a left action, then `1 ⊗ O` is an
insertion with the same data at the level `χ + ψ`, for every module of level `χ` in the first factor. -/
theorem IsInsertion.lTensor [VertexModule R (W1Inf R ε₁ ε₂ χ) S] {d : LineData R P} {O : P →ₗ[R] M →ₗ[R] N}
    (h : IsInsertion ε₁ ε₂ ψ d O) (hd : d.left = 0) : IsInsertion ε₁ ε₂ (χ + ψ) d (lTensorOp O S) :=
  isInsertion_iff_general.mpr ((isInsertion_iff_general.mp h).lTensor
    (funext fun _ => funext fun n => by simp [LineData.toGeneral, hd]) (actsByCoproduct S M) (actsByCoproduct S N))

end Tensor

end W1Infinity.Degenerate
