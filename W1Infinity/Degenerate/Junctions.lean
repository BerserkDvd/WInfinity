module

public import W1Infinity.Degenerate.InsertionProducts
public import W1Infinity.Degenerate.MiuraInsertions
public import W1Infinity.Yangian.M2Action
public import W1Infinity.Yangian.Particles.Modules
public import W1Infinity.Yangian.Particles.Symbols
public import W1Infinity.Yangian.Shifted.Transpose

import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Junctions of lines on a surface, and the whole algebra of M2 branes

A product `L₀(x₀)L₁(x₁)⋯L_{n-1}(x_{n-1})` of lines on a surface, expanded in the region `|x₀| > |x₁| > ⋯`, is an
operator between modules of `W_{1+∞}`. Each line is of one of three sorts (`SurfaceLine`): it ends on the surface from
the left (a field `φ⁻`), it ends from the right (a field `φ⁺`), or it crosses the surface (a Miura operator). The
commutators of this operator with the images `J_n` and `energyOp` of the generators `t₀,ₙ` and `t₂,₀` are known
(`IsInsertion.family`). This file treats all elements of the algebra of M2 branes.

**The two actions.** The product takes its values in a space of iterated Laurent series with values in the module on
the left (`junctionSpace`). On this space there are two commuting actions of the algebra. The first one, `leftHom`, is
the action on the module on the left and on the positions of all lines with a left action, by the mixed coproduct. The
second one, `rightHom`, is the action on the positions of all lines with a right action. Both contain the pair
potentials of the Calogero Hamiltonian, expanded in the region above.

**Theorem** (`leftHom_junction`). Let `v` be a vector that is annihilated by `energyOp` and by `J_m`, `m ≥ 0`, for
example the vacuum, and let `Ψ = L₀(x₀)⋯L_{n-1}(x_{n-1})v`. For every element `a` of the algebra of M2 branes

`leftHom a Ψ = rightHom aᵀ Ψ`,

where `aᵀ` is the transpose, with `t_{n,m}ᵀ = (-1)ⁿ t_{n,m}`. In other words, the action of `a` from the left agrees
with the action of `a` from the right. The lines can be of any of the three kinds and sorts, in any order, and the
modules can have any level.

For lines that end on the surface of one boson this is the junction (2.39)–(2.40) of Gaiotto and Rapčák,
arXiv:2012.04118. In general it is their condition (3.2) for gauge invariance, for all elements of the algebra. They
derive it from the associativity of the coproducts. For lines of all three kinds
that end on a general surface they conjecture a formula of this form, (4.28). Gaiotto, Rapčák and Zhou,
arXiv:2309.16929, Theorem 16 and Corollary 8, prove the statement for lines of one kind that cross the surface, for
every matrix rank.

**Lines that end from the left** (`leftHom_junction_of_isLeft`). If all lines end from the left, the product is linear
over the algebra on all vectors: `leftHom a (Ω v) = Ω (a v)`.

`lineCoeff_lineProduct` says that the coefficients of the product are the compositions of the coefficients of the lines.

*Proof.* A linear map `Ω` from a module to a space with two actions `E, J_n` and `E', J'_n` is called a junction
(`IsJunction`) if

`J_n Ω v = Ω (J_n v) + J'_n Ω v`, `E Ω v = Ω (E v) + E' Ω v + 2σ₃ ∑_{m ≥ 0} (m+1) J'₋ₘ₋₂ Ω (J_m v)`.

The identity of a module is a junction with `E' = J'_n = 0`. If `Ω` is a junction, then the product of `Ω` with one
more line is a junction as well, for the actions with one more particle. There is one computation for each sort of
line (`IsJunction.compLeft`, `IsJunction.compRight`, `IsJunction.compCross`). For a vector `v` that is annihilated by
`E` and by `J_m`, `m ≥ 0`, the two actions of the generators agree on `Ω v`. Since the two actions commute, they then
agree for all elements of the algebra, up to the transpose (`JunctionSpace.leftHom_eq_rightHom`). -/

@[expose] public section

noncomputable section

namespace W1Infinity.Degenerate

open FormalCalculus Yangian.Particles
open W1Infinity.VOA W1Inf Filter
open W1Infinity.Algebra hiding invFact
open Yangian.Shifted
open Finset (range)

universe u v

/-! ### Two commuting actions -/

section Spaces

variable {R : Type v} [CommRing R] [Algebra ℚ R]

/-- **The kind of a line**: a root `ε` of `ε³ + σ₂ε = σ₃`, that is one of the numbers `ε₁, ε₂, ε₃`, and its inverse. -/
structure LineKind (σ₂ σ₃ : R) where
  /-- The parameter of the line. -/
  ε : R
  /-- The inverse of the parameter. -/
  ε' : R
  inv : ε' * ε = 1
  root : ε ^ 3 + σ₂ * ε = σ₃

/-- **A space with two commuting actions** of the algebra of M2 branes, with creation operators. In a junction of lines
on a surface the first action belongs to the lines on the left and to the surface, and the second one to the lines on
the right. -/
structure JunctionSpace (σ₂ σ₃ ψ χ : R) where
  /-- The space. -/
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [module : Module R carrier]
  /-- The image of `t₂,₀` for the first action. -/
  leftEnergy : Module.End R carrier
  /-- The current of the first action. -/
  leftCurrent : ℤ → Module.End R carrier
  /-- The image of `t₂,₀` for the second action. -/
  rightEnergy : Module.End R carrier
  /-- The current of the second action. -/
  rightCurrent : ℤ → Module.End R carrier
  left : IsCurrentAction σ₂ σ₃ ψ leftEnergy leftCurrent
  right : IsCurrentAction σ₂ σ₃ χ rightEnergy rightCurrent
  energy_energy : Commute leftEnergy rightEnergy
  energy_current : ∀ n, Commute leftEnergy (rightCurrent n)
  current_energy : ∀ n, Commute (leftCurrent n) rightEnergy
  current_current : ∀ m n, Commute (leftCurrent m) (rightCurrent n)

attribute [instance] JunctionSpace.addCommGroup JunctionSpace.module

namespace JunctionSpace

variable {σ₂ σ₃ ψ χ : R}

/-- The two actions exchanged. -/
def swap (X : JunctionSpace.{u} σ₂ σ₃ ψ χ) : JunctionSpace.{u} σ₂ σ₃ χ ψ where
  carrier := X.carrier
  leftEnergy := X.rightEnergy
  leftCurrent := X.rightCurrent
  rightEnergy := X.leftEnergy
  rightCurrent := X.leftCurrent
  left := X.right
  right := X.left
  energy_energy := X.energy_energy.symm
  energy_current n := (X.current_energy n).symm
  current_energy n := (X.energy_current n).symm
  current_current m n := (X.current_current n m).symm

/-- **One more line that ends from the left**: functions `x^s ∑ᵢ Ψᵢ xⁱ` of its position with values in the space. -/
def addLeft (X : JunctionSpace.{u} σ₂ σ₃ ψ χ) (ℓ : LineKind σ₂ σ₃) (s : R) : JunctionSpace.{u} σ₂ σ₃ ψ χ where
  carrier := HahnSeries ℤ X.carrier
  leftEnergy := particleEnergy ℓ.ε (σ₃ * ℓ.ε') s X.leftEnergy X.leftCurrent
  leftCurrent := particleCurrent ℓ.ε' X.leftCurrent
  rightEnergy := mapCoeff X.rightEnergy
  rightCurrent n := mapCoeff (X.rightCurrent n)
  left := X.left.particle ℓ.inv ℓ.root s
  right := X.right.map (mapCoeffHom R X.carrier)
  energy_energy := (commute_particleEnergy _ _ _ X.energy_energy.symm fun n => (X.current_energy n).symm).symm
  energy_current n := (commute_particleEnergy _ _ _ (X.energy_current n).symm fun m =>
    (X.current_current m n).symm).symm
  current_energy n := (commute_particleCurrent _ (X.current_energy n).symm).symm
  current_current m n := (commute_particleCurrent _ (X.current_current m n).symm).symm

/-- **One more line that ends from the right**. -/
def addRight (X : JunctionSpace.{u} σ₂ σ₃ ψ χ) (ℓ : LineKind σ₂ σ₃) (s : R) : JunctionSpace.{u} σ₂ σ₃ ψ χ :=
  (X.swap.addLeft ℓ s).swap

/-- The two actions on symbols with coefficients in the space commute. -/
theorem commute_cross (X : JunctionSpace.{u} σ₂ σ₃ ψ χ) (ℓ : LineKind σ₂ σ₃) (τ lam : R) :
    Commute (crossLeftEnergy ℓ.ε ℓ.ε' τ X.leftEnergy X.leftCurrent)
        (crossRightEnergy ℓ.ε ℓ.ε' τ lam X.rightEnergy X.rightCurrent) ∧
      (∀ n, Commute (crossLeftEnergy ℓ.ε ℓ.ε' τ X.leftEnergy X.leftCurrent)
        (crossRightCurrent ℓ.ε ℓ.ε' lam X.rightCurrent n)) ∧
      (∀ n, Commute (crossLeftCurrent ℓ.ε' X.leftCurrent n)
        (crossRightEnergy ℓ.ε ℓ.ε' τ lam X.rightEnergy X.rightCurrent)) ∧
      ∀ m n, Commute (crossLeftCurrent ℓ.ε' X.leftCurrent m) (crossRightCurrent ℓ.ε ℓ.ε' lam X.rightCurrent n) :=
  commute_left_right ℓ.inv X.energy_energy X.energy_current X.current_energy X.current_current

/-- **One more line that crosses the surface**: symbols `∑ c_{i,s} xⁱ (-ε∂)^(lam-s)` with coefficients in the space. The
first action multiplies them from the left and the second one from the right. -/
def addCross (X : JunctionSpace.{u} σ₂ σ₃ ψ χ) (ℓ : LineKind σ₂ σ₃) (lam : R) : JunctionSpace.{u} σ₂ σ₃ ψ χ where
  carrier := HahnSeries ℤ (HahnSeries ℤ X.carrier)
  leftEnergy := crossLeftEnergy ℓ.ε ℓ.ε' (σ₃ * ℓ.ε') X.leftEnergy X.leftCurrent
  leftCurrent := crossLeftCurrent ℓ.ε' X.leftCurrent
  rightEnergy := crossRightEnergy ℓ.ε ℓ.ε' (σ₃ * ℓ.ε') lam X.rightEnergy X.rightCurrent
  rightCurrent := crossRightCurrent ℓ.ε ℓ.ε' lam X.rightCurrent
  left := X.left.crossLeft ℓ.inv ℓ.root
  right := X.right.crossRight ℓ.inv ℓ.root lam
  energy_energy := (X.commute_cross ℓ (σ₃ * ℓ.ε') lam).1
  energy_current := (X.commute_cross ℓ (σ₃ * ℓ.ε') lam).2.1
  current_energy := (X.commute_cross ℓ (σ₃ * ℓ.ε') lam).2.2.1
  current_current := (X.commute_cross ℓ (σ₃ * ℓ.ε') lam).2.2.2

/-- The first action, as a homomorphism from the algebra of M2 branes. -/
def leftHom (X : JunctionSpace.{u} σ₂ σ₃ ψ χ) : M2 σ₂ σ₃ →ₐ[R] Module.End R X.carrier := X.left.m2.hom

/-- The second action, as a homomorphism from the algebra of M2 branes. -/
def rightHom (X : JunctionSpace.{u} σ₂ σ₃ ψ χ) : M2 σ₂ σ₃ →ₐ[R] Module.End R X.carrier := X.right.m2.hom

/-- The two actions commute. -/
theorem commute_leftHom_rightHom (X : JunctionSpace.{u} σ₂ σ₃ ψ χ) (a b : M2 σ₂ σ₃) :
    Commute (X.leftHom a) (X.rightHom b) := by
  refine X.right.m2.commute_hom (Commute.symm ?_) (fun n => Commute.symm ?_) b
  · exact X.left.m2.commute_hom X.energy_energy.symm (fun n => (X.current_energy n).symm) a
  · exact X.left.m2.commute_hom (X.energy_current n).symm (fun m => (X.current_current m n).symm) a

/-- **The generators suffice.** If the two actions of the generators `t₂,₀` and `t₀,ₙ` agree on a vector `Ψ`, then for
every element of the algebra the first action on `Ψ` is the second action of the transposed element. -/
theorem leftHom_eq_rightHom (X : JunctionSpace.{u} σ₂ σ₃ ψ χ) {Ψ : X.carrier} (hE : X.leftEnergy Ψ = X.rightEnergy Ψ)
    (hJ : ∀ n : ℕ, X.leftCurrent n Ψ = X.rightCurrent n Ψ) (a : M2 σ₂ σ₃) :
    X.leftHom a Ψ = X.rightHom (M2.transpose σ₂ σ₃ a).unop Ψ := by
  induction a using M2.generator_induction with
  | energy =>
    rw [M2.transpose_energy, MulOpposite.unop_op, leftHom, rightHom, IsM2Action.hom_energy, IsM2Action.hom_energy, hE]
  | vertical n =>
    rw [M2.transpose_vertical, MulOpposite.unop_op, leftHom, rightHom, IsM2Action.hom_vertical,
      IsM2Action.hom_vertical, hJ]
  | algebraMap r =>
    rw [AlgHom.commutes, AlgHom.commutes, MulOpposite.algebraMap_apply, MulOpposite.unop_op, AlgHom.commutes]
  | add a b ha hb =>
    rw [map_add, map_add, MulOpposite.unop_add, map_add, LinearMap.add_apply, LinearMap.add_apply, ha, hb]
  | mul a b ha hb =>
    have hc := LinearMap.congr_fun (X.commute_leftHom_rightHom a (M2.transpose σ₂ σ₃ b).unop) Ψ
    rw [mul_apply_eq_comp, mul_apply_eq_comp] at hc
    rw [map_mul, map_mul, MulOpposite.unop_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hb, hc, ha]

end JunctionSpace

end Spaces

/-! ### Junctions -/

section Junction

variable {R : Type v} [CommRing R] [Algebra ℚ R] {ε₁ ε₂ ψ : R}

/-- **A junction.** Let `M` be a module of `W_{1+∞}` and `Y` a space with operators `E, J_n` and `E', J'_n`. A linear
map `Ω : M → Y` is a junction if

`J_n Ω v = Ω (J_n v) + J'_n Ω v` for all integers `n`, and

`E Ω v = Ω (E v) + E' Ω v + 2σ₃ ∑_{m ≥ 0} (m+1) J'₋ₘ₋₂ Ω (J_m v)`.

The operators `E, J_n` are the action of the lines on the left and of the surface, and `E', J'_n` the action of the
lines on the right. The sum is finite. -/
structure IsJunction {M Y : Type*} [AddCommGroup M] [Module R M] [VertexModule R (W1Inf R ε₁ ε₂ ψ) M] [AddCommGroup Y]
    [Module R Y] (E : Module.End R Y) (J : ℤ → Module.End R Y) (E' : Module.End R Y) (J' : ℤ → Module.End R Y)
    (Ω : M →ₗ[R] Y) : Prop where
  current : ∀ (n : ℤ) (v : M), J n (Ω v) = Ω (modeJ ε₁ ε₂ ψ M n v) + J' n (Ω v)
  energy : ∀ v : M, ∀ᶠ k : ℕ in atTop, E (Ω v) = Ω (energyOp ε₁ ε₂ ψ M v) + E' (Ω v) +
    (2 * sigma₃ ε₁ ε₂) • ∑ m ∈ range k, ((m : R) + 1) • J' (-(m : ℤ) - 2) (Ω (modeJ ε₁ ε₂ ψ M m v))

/-- A field `φ(x) = x^s ∑ᵢ φᵢ xⁱ` that is bounded below on every vector. -/
def IsBoundedField {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (φ : ℤ → M →ₗ[R] N) :
    Prop := ∀ v, ∃ K : ℤ, ∀ i < K, φ i v = 0

variable {M N Y : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup Y] [Module R Y]

/-- The map `v ↦ ∑ᵢ Ω(φᵢ v) xⁱ`: the product of a linear map with the field `φ(x)`. -/
def fieldComp (Ω : N →ₗ[R] Y) (φ : ℤ → M →ₗ[R] N) (hφ : IsBoundedField φ) : M →ₗ[R] HahnSeries ℤ Y where
  toFun v := laurentMk (fun i => Ω (φ i v)) <| by
    obtain ⟨K, hK⟩ := hφ v
    exact ⟨K, fun i hi => by rw [hK i hi, map_zero]⟩
  map_add' v w := HahnSeries.ext (funext fun i => by simp)
  map_smul' c v := HahnSeries.ext (funext fun i => by simp)

omit [Algebra ℚ R] in
/-- The coefficients of the product. -/
@[simp] theorem coeff_fieldComp (Ω : N →ₗ[R] Y) (φ : ℤ → M →ₗ[R] N) (hφ : IsBoundedField φ) (v : M) (i : ℤ) :
    (fieldComp Ω φ hφ v).coeff i = Ω (φ i v) := rfl

variable [VertexModule R (W1Inf R ε₁ ε₂ ψ) M] [VertexModule R (W1Inf R ε₁ ε₂ ψ) N]

/-- The identity of a module is a junction without lines. -/
theorem isJunction_id : IsJunction (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ) (energyOp ε₁ ε₂ ψ M) (modeJ ε₁ ε₂ ψ M) 0 (fun _ => 0)
    (LinearMap.id : M →ₗ[R] M) where
  current n v := by simp
  energy v := by simp

variable {E E' : Module.End R Y} {J J' : ℤ → Module.End R Y} {Ω : N →ₗ[R] Y}
  (h : IsJunction (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ) E J E' J' Ω) {ε ε' s : R} {φ : ℤ → M →ₗ[R] N} (hφ : IsBoundedField φ)
include h

/-- **One more line that ends from the left.** -/
theorem IsJunction.compLeft (hO : IsInsertion ε₁ ε₂ ψ (leftEnd ε ε' s) (fieldOp φ)) :
    IsJunction (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ) (particleEnergy ε (sigma₃ ε₁ ε₂ * ε') s E J) (particleCurrent ε' J)
      (mapCoeff E') (fun n => mapCoeff (J' n)) (fieldComp Ω φ hφ) := by
  rw [isInsertion_leftEnd_iff] at hO
  obtain ⟨h1, h2⟩ := hO
  constructor
  · intro n v
    refine HahnSeries.ext (funext fun i => ?_)
    have e := h.current n (φ i v)
    rw [h1, map_sub, map_smul] at e
    rw [coeff_particleCurrent, HahnSeries.coeff_add, coeff_mapCoeff, coeff_fieldComp, coeff_fieldComp, coeff_fieldComp,
      e]
    abel
  · intro v
    obtain ⟨K, hK⟩ := smooth_modeJ ε₁ ε₂ ψ M v
    obtain ⟨L, hL⟩ := hφ v
    filter_upwards [eventually_ge_atTop K] with k hk
    refine HahnSeries.ext (funext fun i => ?_)
    -- a common cutoff for all sums
    obtain ⟨c, hc1, hc2, hc3, hc4⟩ := ((h2 i v).and ((h.energy (φ i v)).and ((eventually_ge_atTop k).and
      (eventually_ge_atTop (i - L + 1).toNat)))).exists
    have e1 : ∑ m ∈ range k, ((m : R) + 1) • J' (-(m : ℤ) - 2) (Ω (φ i (modeJ ε₁ ε₂ ψ M m v))) =
        ∑ m ∈ range c, ((m : R) + 1) • J' (-(m : ℤ) - 2) (Ω (φ i (modeJ ε₁ ε₂ ψ M m v))) :=
      Finset.sum_subset (Finset.range_mono hc3) fun m _ hm => by
        rw [hK m (by have := Finset.mem_range.not.mp hm; omega), map_zero, map_zero, map_zero, smul_zero]
    have e2 : ∑ m ∈ range c, ((m : R) + 1) • J' (-(m : ℤ) - 2) (Ω (modeJ ε₁ ε₂ ψ N m (φ i v))) =
        ∑ m ∈ range c, ((m : R) + 1) • J' (-(m : ℤ) - 2) (Ω (φ i (modeJ ε₁ ε₂ ψ M m v))) -
          ε' • ∑ m ∈ range c, ((m : R) + 1) • J' (-(m : ℤ) - 2) (Ω (φ (i - m) v)) := by
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [h1, map_sub, map_sub, map_smul, map_smul]
      module
    have e3 : ∑ m ∈ range c, ((m : R) + 1) • J (-(m : ℤ) - 2) (Ω (φ (i - m) v)) =
        Ω (∑ m ∈ range c, ((m : R) + 1) • modeJ ε₁ ε₂ ψ N (-(m : ℤ) - 2) (φ (i - m) v)) +
          ∑ m ∈ range c, ((m : R) + 1) • J' (-(m : ℤ) - 2) (Ω (φ (i - m) v)) := by
      rw [map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [h.current, map_smul, smul_add]
    rw [coeff_particleEnergy _ _ _ _ _ (K := L) (fun j hj => by rw [coeff_fieldComp, hL j hj, map_zero]) (k := c)
      (by omega)]
    simp only [HahnSeries.coeff_add, HahnSeries.coeff_smul, HahnSeries.coeff_sum, coeff_mapCoeff, coeff_fieldComp]
    rw [hc2, e1, e2, e3, hc1, map_sub, map_sub, map_smul, map_smul]
    module

/-- **One more line that ends from the right.** -/
theorem IsJunction.compRight (hO : IsInsertion ε₁ ε₂ ψ (rightEnd ε ε' s) (fieldOp φ)) :
    IsJunction (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ) (mapCoeff E) (fun n => mapCoeff (J n))
      (particleEnergy ε (sigma₃ ε₁ ε₂ * ε') s E' J') (particleCurrent ε' J') (fieldComp Ω φ hφ) := by
  rw [isInsertion_rightEnd_iff] at hO
  obtain ⟨h1, h2⟩ := hO
  constructor
  · intro n v
    refine HahnSeries.ext (funext fun i => ?_)
    have e := h.current n (φ i v)
    rw [h1, map_add, map_smul] at e
    rw [coeff_mapCoeff, HahnSeries.coeff_add, coeff_particleCurrent, coeff_fieldComp, coeff_fieldComp, coeff_fieldComp,
      e]
    abel
  · intro v
    obtain ⟨K, hK⟩ := smooth_modeJ ε₁ ε₂ ψ M v
    obtain ⟨L, hL⟩ := hφ v
    filter_upwards [eventually_ge_atTop K] with k hk
    refine HahnSeries.ext (funext fun i => ?_)
    obtain ⟨c, hc1, hc2, hc3, hc4⟩ := ((h2 i v).and ((h.energy (φ i v)).and ((eventually_ge_atTop k).and
      (eventually_ge_atTop (i - L + 1).toNat)))).exists
    have z : ∀ m, m ∉ range k → modeJ ε₁ ε₂ ψ M m v = 0 := fun m hm =>
      hK m (by have := Finset.mem_range.not.mp hm; omega)
    have e1 : ∑ m ∈ range k, ((m : R) + 1) • J' (-(m : ℤ) - 2) (Ω (φ i (modeJ ε₁ ε₂ ψ M m v))) =
        ∑ m ∈ range c, ((m : R) + 1) • J' (-(m : ℤ) - 2) (Ω (φ i (modeJ ε₁ ε₂ ψ M m v))) :=
      Finset.sum_subset (Finset.range_mono hc3) fun m _ hm => by rw [z m hm, map_zero, map_zero, map_zero, smul_zero]
    have e1' : ∑ m ∈ range k, ((m : R) + 1) • Ω (φ (i + m + 2) (modeJ ε₁ ε₂ ψ M m v)) =
        ∑ m ∈ range c, ((m : R) + 1) • Ω (φ (i + m + 2) (modeJ ε₁ ε₂ ψ M m v)) :=
      Finset.sum_subset (Finset.range_mono hc3) fun m _ hm => by rw [z m hm, map_zero, map_zero, smul_zero]
    have e2 : ∑ m ∈ range c, ((m : R) + 1) • J' (-(m : ℤ) - 2) (Ω (modeJ ε₁ ε₂ ψ N m (φ i v))) =
        ∑ m ∈ range c, ((m : R) + 1) • J' (-(m : ℤ) - 2) (Ω (φ i (modeJ ε₁ ε₂ ψ M m v))) +
          ε' • ∑ m ∈ range c, ((m : R) + 1) • J' (-(m : ℤ) - 2) (Ω (φ (i - m) v)) := by
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [h1, map_add, map_add, map_smul, map_smul]
      module
    have e3 : ∑ m ∈ range k, ((m : R) + 1) • (J' (-(m : ℤ) - 2) (Ω (φ i (modeJ ε₁ ε₂ ψ M m v))) +
        ε' • Ω (φ (i - (-(m : ℤ) - 2)) (modeJ ε₁ ε₂ ψ M m v))) =
          ∑ m ∈ range k, ((m : R) + 1) • J' (-(m : ℤ) - 2) (Ω (φ i (modeJ ε₁ ε₂ ψ M m v))) +
            ε' • ∑ m ∈ range k, ((m : R) + 1) • Ω (φ (i + m + 2) (modeJ ε₁ ε₂ ψ M m v)) := by
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [show i - (-(m : ℤ) - 2) = i + m + 2 by ring]
      module
    simp only [HahnSeries.coeff_add, HahnSeries.coeff_smul, HahnSeries.coeff_sum, coeff_mapCoeff, coeff_fieldComp,
      coeff_particleCurrent]
    rw [coeff_particleEnergy _ _ _ _ _ (K := L) (fun j hj => by rw [coeff_fieldComp, hL j hj, map_zero]) (k := c)
      (by omega), hc2, e2, e3, e1, e1', hc1, map_add, map_add, map_smul, map_smul, map_sum]
    simp only [coeff_fieldComp, map_smul]
    module

omit h hφ in
/-- The map `v ↦ ∑_{i, s} Ω(c_{i,s} v) xⁱ (a∂)^(λ-s)`: the product of a linear map with a Miura operator. -/
def crossComp (Ω : N →ₗ[R] Y) (c : ℤ × ℕ → M →ₗ[R] N) (hc : ∀ s, IsBoundedField fun i => c (i, s)) :
    M →ₗ[R] HahnSeries ℤ (HahnSeries ℤ Y) where
  toFun v := laurentMk (fun s => if 0 ≤ s then fieldComp Ω (fun i => c (i, s.toNat)) (hc _) v else 0)
    ⟨0, fun s hs => ite_eq_right (not_le.mpr hs)⟩
  map_add' v w := HahnSeries.ext (funext fun s => by
    rw [HahnSeries.coeff_add, coeff_laurentMk, coeff_laurentMk, coeff_laurentMk, map_add]
    split_ifs <;> simp)
  map_smul' r v := HahnSeries.ext (funext fun s => by
    rw [HahnSeries.coeff_smul, coeff_laurentMk, coeff_laurentMk, map_smul]
    split_ifs <;> simp)

section Cross

variable {c : ℤ × ℕ → M →ₗ[R] N} (hc : ∀ s, IsBoundedField fun i => c (i, s))

omit h hφ [Algebra ℚ R] [VertexModule R (W1Inf R ε₁ ε₂ ψ) M] [VertexModule R (W1Inf R ε₁ ε₂ ψ) N] in
/-- The coefficients of the product with a Miura operator. -/
theorem coeff_crossComp (v : M) (s : ℕ) (i : ℤ) : ((crossComp Ω c hc v).coeff s).coeff i = Ω (c (i, s) v) := by
  change (if 0 ≤ (s : ℤ) then fieldComp Ω (fun i => c (i, (s : ℤ).toNat)) (hc _) v else 0).coeff i = _
  rw [ite_eq_left (Int.natCast_nonneg s)]
  rfl

omit h hφ [Algebra ℚ R] [VertexModule R (W1Inf R ε₁ ε₂ ψ) M] [VertexModule R (W1Inf R ε₁ ε₂ ψ) N] in
/-- The coefficients with a negative index vanish. -/
theorem coeff_crossComp_neg (v : M) {s : ℤ} (hs : s < 0) : (crossComp Ω c hc v).coeff s = 0 :=
  ite_eq_right (not_le.mpr hs)

/-- The coefficients of `M xⁿ` for a Miura operator `M` with the coefficients `c_{i,s}`. -/
def rightCoeff (ε lam : R) (c : ℤ × ℕ → M →ₗ[R] N) (n i : ℤ) (s : ℕ) (v : M) : N := ∑ k ∈ range (s + 1),
  ((-ε) ^ k * genChoose (lam - s + k) k * descPoch (n : R) k) • c (i - n + k, s - k) v

omit h hφ [VertexModule R (W1Inf R ε₁ ε₂ ψ) M] [VertexModule R (W1Inf R ε₁ ε₂ ψ) N] in
/-- The multiplication by `xⁿ` from the right, on the product with a Miura operator. -/
theorem coeff_symbolHom_crossComp (lam : R) (n i : ℤ) (s : ℕ) (v : M) :
    ((symbolHom (-ε) lam (derivX 0) (mulX n) (crossComp Ω c hc v)).coeff s).coeff i =
      Ω (rightCoeff ε lam c n i s v) := by
  rw [symbolHom_apply, coeff_triangularOp _ (K := 0) (fun j hj => coeff_crossComp_neg hc v hj) (k := s + 1)
    (by push_cast; omega), HahnSeries.coeff_sum, rightCoeff, map_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [symbolCoeff, adIter_derivX_mulX, LinearMap.smul_apply, LinearMap.smul_apply, HahnSeries.coeff_smul,
    HahnSeries.coeff_smul, coeff_mulX, ← Nat.cast_sub hk', coeff_crossComp, map_smul, Int.cast_natCast,
    show i - (n - (k : ℤ)) = i - n + k by ring]
  module

omit hφ in
/-- **One more line that crosses the surface.** The operator of the line is `∑ c_{i,s} xⁱ (-ε∂)^(λ-s)`, and its leading
coefficient does not depend on `x`. -/
theorem IsJunction.compCross {lam : R} (hε : ε' * ε = 1) (lead : ∀ i, i ≠ 0 → c (i, 0) = 0)
    (hO : IsInsertion ε₁ ε₂ ψ (miuraLine (-ε) ε' lam) (fieldOp c)) :
    IsJunction (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ) (crossLeftEnergy ε ε' (sigma₃ ε₁ ε₂ * ε') E J) (crossLeftCurrent ε' J)
      (crossRightEnergy ε ε' (sigma₃ ε₁ ε₂ * ε') lam E' J') (crossRightCurrent ε ε' lam J') (crossComp Ω c hc) := by
  obtain ⟨h1, h2⟩ := isInsertion_iff_single.mp hO
  have oS : ∀ x v, fieldOp c (Finsupp.single x 1) v = c x v := fun x v => by rw [fieldOp_single, one_smul]
  have oL : ∀ (n i : ℤ) (s : ℕ) v, fieldOp c ((miuraLine (-ε) ε' lam).left n (Finsupp.single (i, s) 1)) v =
      ε' • c (i - n, s) v := fun n i s v => by simp [miuraLine]
  have oR : ∀ (n i : ℤ) (s : ℕ) v, fieldOp c ((miuraLine (-ε) ε' lam).right n (Finsupp.single (i, s) 1)) v =
      ε' • rightCoeff ε lam c n i s v := fun n i s v => by
    simp [miuraLine, miuraRight, rightCoeff, LinearMap.sum_apply]
  have oK : ∀ (i : ℤ) (s : ℕ) v, fieldOp c ((miuraLine (-ε) ε' lam).kinetic (Finsupp.single (i, s) 1)) v =
      (-ε * (((i : R) + 1) * ((i : R) + 2))) • c (i + 2, s) v + (2 * ((i : R) + 1)) • c (i + 1, s + 1) v :=
    fun i s v => by simp [miuraLine, miuraKinetic]
  have oP : ∀ (m : ℕ) (x : ℤ × ℕ) v, fieldOp c ((miuraLine (-ε) ε' lam).potential m (Finsupp.single x 1)) v = 0 :=
    fun m x v => by simp [miuraLine]
  -- the coefficients of a multiplication from the right with a negative index
  have neg : ∀ (Z : Module.End R (HahnSeries ℤ Y)) (v : M) {s : ℤ}, s < 0 →
      (symbolHom (-ε) lam (derivX 0) Z (crossComp Ω c hc v)).coeff s = 0 := fun Z v {s} hs =>
    coeff_triangularOp_eq_zero _ (fun j hj => coeff_crossComp_neg hc v hj) hs
  constructor
  · intro n v
    refine HahnSeries.ext (funext fun s => HahnSeries.ext (funext fun i => ?_))
    rw [HahnSeries.coeff_add, HahnSeries.coeff_add, coeff_crossLeftCurrent, coeff_crossRightCurrent]
    rcases lt_or_ge s 0 with hs | hs
    · simp only [coeff_crossComp_neg hc _ hs, neg _ v hs, HahnSeries.coeff_zero, map_zero, smul_zero, add_zero]
    · obtain ⟨s, rfl⟩ := Int.eq_ofNat_of_zero_le hs
      have e := h.current n (c (i, s) v)
      have e1 := h1 n (i, s) v
      simp only [oS, oL, oR] at e1
      rw [coeff_crossComp, coeff_crossComp, coeff_crossComp, coeff_symbolHom_crossComp, e, e1]
      simp only [map_sub, map_smul]
      abel
  · intro v
    obtain ⟨K, hK⟩ := smooth_modeJ ε₁ ε₂ ψ M v
    filter_upwards [eventually_ge_atTop K] with k hk
    refine HahnSeries.ext (funext fun s => HahnSeries.ext (funext fun i => ?_))
    simp only [HahnSeries.coeff_add, HahnSeries.coeff_smul, HahnSeries.coeff_sum, coeff_crossRightCurrent]
    rcases lt_or_ge s 0 with hs | hs
    · -- the coefficients with a negative index
      obtain ⟨n, hn1, hn2⟩ := ((coeff_crossLeftEnergy ε ε' (sigma₃ ε₁ ε₂ * ε') E J (crossComp Ω c hc v) s i).and
        (coeff_crossRightEnergy ε ε' (sigma₃ ε₁ ε₂ * ε') lam E' J' (crossComp Ω c hc v) s i)).exists
      have e : ((i : R) + 1) • ((crossComp Ω c hc v).coeff (s + 1)).coeff (i + 1) = 0 := by
        rcases lt_or_ge (s + 1) 0 with hs' | hs'
        · rw [coeff_crossComp_neg hc v hs', HahnSeries.coeff_zero, smul_zero]
        · obtain rfl : s = -1 := by omega
          have e1 := coeff_crossComp (Ω := Ω) hc v 0 (i + 1)
          rw [Nat.cast_zero] at e1
          rw [show (-1 : ℤ) + 1 = 0 by norm_num, e1]
          by_cases hi : i + 1 = 0
          · rw [show (i : R) + 1 = ((i + 1 : ℤ) : R) by push_cast; ring, hi, Int.cast_zero, zero_smul]
          · rw [lead _ hi, LinearMap.zero_apply, map_zero, smul_zero]
      rw [hn1, hn2]
      simp only [coeff_crossComp_neg hc _ hs, neg _ _ hs, HahnSeries.coeff_zero, map_zero, smul_zero, zero_add,
        add_zero, Finset.sum_const_zero]
      linear_combination (norm := module) (-(2 * ε * ε')) • e
    · obtain ⟨s, rfl⟩ := Int.eq_ofNat_of_zero_le hs
      obtain ⟨n, hn1, hn2, hn3, hn4, hn5⟩ := ((coeff_crossLeftEnergy ε ε' (sigma₃ ε₁ ε₂ * ε') E J (crossComp Ω c hc v) s
        i).and ((coeff_crossRightEnergy ε ε' (sigma₃ ε₁ ε₂ * ε') lam E' J' (crossComp Ω c hc v) s i).and
          ((h.energy (c (i, s) v)).and ((h2 (i, s) v).and (eventually_ge_atTop k))))).exists
      have z : ∀ m, m ∉ range k → modeJ ε₁ ε₂ ψ M m v = 0 := fun m hm =>
        hK m (by have := Finset.mem_range.not.mp hm; omega)
      -- the action of the current on the coefficients
      have a1 : ∀ m : ℕ, modeJ ε₁ ε₂ ψ N m (c (i, s) v) = c (i, s) (modeJ ε₁ ε₂ ψ M m v) -
          (ε' • c (i - m, s) v - ε' • rightCoeff ε lam c m i s v) := fun m => by
        have e := h1 m (i, s) v
        simp only [oS, oL, oR] at e
        exact e
      have a2 : ∀ m : ℕ, J (-(m : ℤ) - 2) (Ω (c (i - m, s) v)) = Ω (modeJ ε₁ ε₂ ψ N (-(m : ℤ) - 2) (c (i - m, s) v)) +
          J' (-(m : ℤ) - 2) (Ω (c (i - m, s) v)) := fun m => h.current _ _
      have a3 : ∀ m : ℕ, rightCoeff ε lam c (-(m : ℤ) - 2) i s (0 : M) = 0 := fun m =>
        Finset.sum_eq_zero fun l _ => by rw [map_zero, smul_zero]
      simp only [oS, oL, oR, oK, oP, zero_sub] at hn4
      -- the sums over the modes of the current
      have t1 : Ω (∑ m ∈ range n, ((m : R) + 1) • -((2 * sigma₃ ε₁ ε₂) • (modeJ ε₁ ε₂ ψ N (-(m : ℤ) - 2)
          (ε' • c (i - m, s) v) - ε' • rightCoeff ε lam c (-(m : ℤ) - 2) i s (modeJ ε₁ ε₂ ψ M m v)))) =
          (2 * sigma₃ ε₁ ε₂ * ε') • (∑ m ∈ range n, ((m : R) + 1) •
            Ω (rightCoeff ε lam c (-(m : ℤ) - 2) i s (modeJ ε₁ ε₂ ψ M m v)) - ∑ m ∈ range n, ((m : R) + 1) •
              Ω (modeJ ε₁ ε₂ ψ N (-(m : ℤ) - 2) (c (i - m, s) v))) := by
        rw [map_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [map_smul, map_neg, map_sub]
        module
      have t2 : ∑ m ∈ range n, ((m : R) + 1) • J' (-(m : ℤ) - 2) (Ω (modeJ ε₁ ε₂ ψ N m (c (i, s) v))) =
          ∑ m ∈ range n, ((m : R) + 1) • J' (-(m : ℤ) - 2) (Ω (c (i, s) (modeJ ε₁ ε₂ ψ M m v))) -
            ε' • (∑ m ∈ range n, ((m : R) + 1) • J' (-(m : ℤ) - 2) (Ω (c (i - m, s) v)) -
              ∑ m ∈ range n, ((m : R) + 1) • J' (-(m : ℤ) - 2) (Ω (rightCoeff ε lam c m i s v))) := by
        rw [← Finset.sum_sub_distrib, Finset.smul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [a1]
        simp only [map_smul, map_sub]
        module
      have t3 : ∑ m ∈ range n, ((m : R) + 1) • J (-(m : ℤ) - 2) (((crossComp Ω c hc v).coeff s).coeff (i - m)) =
          ∑ m ∈ range n, ((m : R) + 1) • Ω (modeJ ε₁ ε₂ ψ N (-(m : ℤ) - 2) (c (i - m, s) v)) +
            ∑ m ∈ range n, ((m : R) + 1) • J' (-(m : ℤ) - 2) (Ω (c (i - m, s) v)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun m _ => by rw [coeff_crossComp, a2, smul_add]
      have t4 : ∑ m ∈ range k, ((m : R) + 1) • (J' (-(m : ℤ) - 2) (((crossComp Ω c hc (modeJ ε₁ ε₂ ψ M m v)).coeff
          s).coeff i) + ε' • ((symbolHom (-ε) lam (derivX 0) (mulX (-(m : ℤ) - 2)) (crossComp Ω c hc
            (modeJ ε₁ ε₂ ψ M m v))).coeff s).coeff i) =
          ∑ m ∈ range n, ((m : R) + 1) • J' (-(m : ℤ) - 2) (Ω (c (i, s) (modeJ ε₁ ε₂ ψ M m v))) +
            ε' • ∑ m ∈ range n, ((m : R) + 1) •
              Ω (rightCoeff ε lam c (-(m : ℤ) - 2) i s (modeJ ε₁ ε₂ ψ M m v)) := by
        rw [Finset.smul_sum, ← Finset.sum_add_distrib]
        refine (Finset.sum_congr rfl fun m _ => ?_).trans (Finset.sum_subset (Finset.range_mono hn5) fun m _ hm => ?_)
        · rw [coeff_crossComp, coeff_symbolHom_crossComp]
          module
        · rw [z m hm, a3]
          simp only [map_zero, smul_zero, add_zero]
      simp only [coeff_symbolHom_crossComp] at hn2
      rw [t4, hn1, hn2, t3, coeff_crossComp, coeff_crossComp, coeff_crossComp, ← Nat.cast_succ, coeff_crossComp, hn3,
        t2, hn4, map_add, map_add, map_add, t1, map_smul, map_smul]
      linear_combination (norm := module) (-hε * (2 * ((i : R) + 1))) • Ω (c (i + 1, s + 1) v)

end Cross

end Junction

/-! ### Products of lines -/

section Products

variable {R : Type v} [CommRing R] [Algebra ℚ R] {ε₁ ε₂ ψ χ : R}

/-- **A line on the surface**, as an operator between two modules `M` and `N` of `W_{1+∞}`: a field `φ⁻`, for a line
that ends from the left; a field `φ⁺`, for a line that ends from the right; or a Miura operator, for a line that
crosses the surface. -/
inductive SurfaceLine (ε₁ ε₂ ψ : R) (M N : Type u) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [VertexModule R (W1Inf R ε₁ ε₂ ψ) M] [VertexModule R (W1Inf R ε₁ ε₂ ψ) N] : Type (max u v)
  /-- A field `φ⁻(x) = x^s ∑ᵢ φᵢ xⁱ`. -/
  | left (ℓ : LineKind (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂)) (s : R) (φ : ℤ → M →ₗ[R] N) (bounded : IsBoundedField φ)
      (isInsertion : IsInsertion ε₁ ε₂ ψ (leftEnd ℓ.ε ℓ.ε' s) (fieldOp φ))
  /-- A field `φ⁺(x) = x^s ∑ᵢ φᵢ xⁱ`. -/
  | right (ℓ : LineKind (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂)) (s : R) (φ : ℤ → M →ₗ[R] N) (bounded : IsBoundedField φ)
      (isInsertion : IsInsertion ε₁ ε₂ ψ (rightEnd ℓ.ε ℓ.ε' s) (fieldOp φ))
  /-- An operator `∑ c_{i,s} xⁱ (-ε∂)^(lam-s)`. The coefficient of the leading power of `∂` does not depend on `x`. -/
  | cross (ℓ : LineKind (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂)) (lam : R) (c : ℤ × ℕ → M →ₗ[R] N)
      (bounded : ∀ s, IsBoundedField fun i => c (i, s)) (lead : ∀ i, i ≠ 0 → c (i, 0) = 0)
      (isInsertion : IsInsertion ε₁ ε₂ ψ (miuraLine (-ℓ.ε) ℓ.ε' lam) (fieldOp c))

namespace SurfaceLine

variable {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [VertexModule R (W1Inf R ε₁ ε₂ ψ) M] [VertexModule R (W1Inf R ε₁ ε₂ ψ) N]

/-- The indices of the coefficients of a line. -/
def Index : SurfaceLine ε₁ ε₂ ψ M N → Type
  | left _ _ _ _ _ => ℤ
  | right _ _ _ _ _ => ℤ
  | cross _ _ _ _ _ _ => ℤ × ℕ

/-- The coefficients of a line. -/
def coeff : (L : SurfaceLine ε₁ ε₂ ψ M N) → L.Index → M →ₗ[R] N
  | left _ _ φ _ _ => φ
  | right _ _ φ _ _ => φ
  | cross _ _ c _ _ _ => c

/-- The line ends from the left. -/
def IsLeft : SurfaceLine ε₁ ε₂ ψ M N → Prop
  | left _ _ _ _ _ => True
  | right _ _ _ _ _ => False
  | cross _ _ _ _ _ _ => False

end SurfaceLine

/-- **A space with two actions and one more line.** A line that ends from the left acts on the left, a line that ends
from the right acts on the right, and a line that crosses the surface acts on both sides. -/
def JunctionSpace.add (X : JunctionSpace.{u} (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) ψ χ) {M N : Type u} [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] [VertexModule R (W1Inf R ε₁ ε₂ ψ) M]
    [VertexModule R (W1Inf R ε₁ ε₂ ψ) N] :
    SurfaceLine ε₁ ε₂ ψ M N → JunctionSpace.{u} (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) ψ χ
  | .left ℓ s _ _ _ => X.addLeft ℓ s
  | .right ℓ s _ _ _ => X.addRight ℓ s
  | .cross ℓ lam _ _ _ _ => X.addCross ℓ lam

/-- The product of a linear map `Ω : N → X` with a line from `M` to `N`. -/
def SurfaceLine.comp (X : JunctionSpace.{u} (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) ψ χ) {M N : Type u} [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] [VertexModule R (W1Inf R ε₁ ε₂ ψ) M]
    [VertexModule R (W1Inf R ε₁ ε₂ ψ) N] (Ω : N →ₗ[R] X.carrier) :
    (L : SurfaceLine ε₁ ε₂ ψ M N) → M →ₗ[R] (X.add L).carrier
  | .left _ _ φ hφ _ => fieldComp Ω φ hφ
  | .right _ _ φ hφ _ => fieldComp Ω φ hφ
  | .cross _ _ c hc _ _ => crossComp Ω c hc

/-- The coefficients of an element of the space with one more line, with respect to the position of the line. -/
def SurfaceLine.firstCoeff (X : JunctionSpace.{u} (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) ψ χ) {M N : Type u} [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] [VertexModule R (W1Inf R ε₁ ε₂ ψ) M]
    [VertexModule R (W1Inf R ε₁ ε₂ ψ) N] : (L : SurfaceLine ε₁ ε₂ ψ M N) → (X.add L).carrier → L.Index → X.carrier
  | .left _ _ _ _ _, Ψ, i => HahnSeries.coeff Ψ i
  | .right _ _ _ _ _, Ψ, i => HahnSeries.coeff Ψ i
  | .cross _ _ _ _ _ _, Ψ, i => HahnSeries.coeff (HahnSeries.coeff Ψ (i.2 : ℤ)) i.1

/-- The coefficients of the product with a line. -/
theorem SurfaceLine.firstCoeff_comp (X : JunctionSpace.{u} (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) ψ χ) {M N : Type u}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [VertexModule R (W1Inf R ε₁ ε₂ ψ) M]
    [VertexModule R (W1Inf R ε₁ ε₂ ψ) N] (Ω : N →ₗ[R] X.carrier) (L : SurfaceLine ε₁ ε₂ ψ M N) (v : M) (i : L.Index) :
    L.firstCoeff X (L.comp X Ω v) i = Ω (L.coeff i v) := by
  cases L with
  | left => rfl
  | right => rfl
  | cross ℓ lam c hc => exact coeff_crossComp hc v i.2 i.1

/-- **The space of a module of `W_{1+∞}`**, without lines. The second action is zero. -/
def JunctionSpace.ofModule (ε₁ ε₂ ψ : R) (M : Type u) [AddCommGroup M] [Module R M]
    [VertexModule R (W1Inf R ε₁ ε₂ ψ) M] : JunctionSpace.{u} (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) ψ 0 where
  carrier := M
  leftEnergy := energyOp ε₁ ε₂ ψ M
  leftCurrent := modeJ ε₁ ε₂ ψ M
  rightEnergy := 0
  rightCurrent _ := 0
  left := isCurrentAction_module ε₁ ε₂ ψ M
  right := isCurrentAction_zero _ _ _
  energy_energy := Commute.zero_right _
  energy_current _ := Commute.zero_right _
  current_energy _ := Commute.zero_right _
  current_current _ _ := Commute.zero_right _

/-- A junction `M → X`, for the two actions of the space `X`. -/
abbrev JunctionSpace.IsJunction (X : JunctionSpace.{u} (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) ψ χ) {M : Type u} [AddCommGroup M]
    [Module R M] [VertexModule R (W1Inf R ε₁ ε₂ ψ) M] (Ω : M →ₗ[R] X.carrier) : Prop :=
  Degenerate.IsJunction (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ) X.leftEnergy X.leftCurrent X.rightEnergy X.rightCurrent Ω

/-- One more line gives a junction again. -/
theorem JunctionSpace.IsJunction.comp {X : JunctionSpace.{u} (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) ψ χ} {M N : Type u}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [VertexModule R (W1Inf R ε₁ ε₂ ψ) M]
    [VertexModule R (W1Inf R ε₁ ε₂ ψ) N] {Ω : N →ₗ[R] X.carrier} (h : X.IsJunction Ω)
    (L : SurfaceLine ε₁ ε₂ ψ M N) : (X.add L).IsJunction (L.comp X Ω) :=
  match L with
  | .left _ _ _ hφ hO => h.compLeft hφ hO
  | .right _ _ _ hφ hO => h.compRight hφ hO
  | .cross ℓ _ _ hc lead hO => h.compCross hc ℓ.inv lead hO

/-- **The space of a product of lines** `Lᵢ : M_{i+1} → M_i`: iterated Laurent series in the positions `x₀, x₁, …`, in
the region `|x₀| > |x₁| > ⋯`. A line that crosses the surface adds a second series, in the powers of `∂⁻¹`. -/
def JunctionSpace.addLines : (n : ℕ) → {M : Fin (n + 1) → Type u} → [∀ i, AddCommGroup (M i)] →
    [∀ i, Module R (M i)] → [∀ i, VertexModule R (W1Inf R ε₁ ε₂ ψ) (M i)] →
    (∀ i : Fin n, SurfaceLine ε₁ ε₂ ψ (M i.succ) (M i.castSucc)) →
    JunctionSpace.{u} (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) ψ χ → JunctionSpace.{u} (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) ψ χ
  | 0, _, _, _, _, _, X => X
  | n + 1, M, _, _, _, L, X => addLines n (M := fun i => M i.succ) (fun i => L i.succ) (X.add (L 0))

/-- **The product of lines** `L₀(x₀)⋯L_{n-1}(x_{n-1})`, as a map from the last module to iterated Laurent series. -/
def lineProduct : (n : ℕ) → {M : Fin (n + 1) → Type u} → [∀ i, AddCommGroup (M i)] →
    [∀ i, Module R (M i)] → [∀ i, VertexModule R (W1Inf R ε₁ ε₂ ψ) (M i)] →
    (L : ∀ i : Fin n, SurfaceLine ε₁ ε₂ ψ (M i.succ) (M i.castSucc)) →
    (X : JunctionSpace.{u} (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) ψ χ) → (M 0 →ₗ[R] X.carrier) →
    M (Fin.last n) →ₗ[R] (JunctionSpace.addLines n L X).carrier
  | 0, _, _, _, _, _, _, Ω => Ω
  | n + 1, M, _, _, _, L, X, Ω =>
    lineProduct n (M := fun i => M i.succ) (fun i => L i.succ) (X.add (L 0)) ((L 0).comp X Ω)

/-- A product of lines is a junction. -/
theorem isJunction_lineProduct : (n : ℕ) → {M : Fin (n + 1) → Type u} → [∀ i, AddCommGroup (M i)] →
    [∀ i, Module R (M i)] → [∀ i, VertexModule R (W1Inf R ε₁ ε₂ ψ) (M i)] →
    (L : ∀ i : Fin n, SurfaceLine ε₁ ε₂ ψ (M i.succ) (M i.castSucc)) →
    {X : JunctionSpace.{u} (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) ψ χ} → {Ω : M 0 →ₗ[R] X.carrier} → X.IsJunction Ω →
    (JunctionSpace.addLines n L X).IsJunction (lineProduct n L X Ω)
  | 0, _, _, _, _, _, _, _, h => h
  | n + 1, M, _, _, _, L, _, _, h =>
    isJunction_lineProduct n (M := fun i => M i.succ) (fun i => L i.succ) (h.comp (L 0))

/-! ### The coefficients of a product -/

/-- The coefficients of an element of the space with `n` lines. The indices are those of the lines. For lines that end
on the surface this is the coefficient of `x₀^{i₀} ⋯ x_{n-1}^{i_{n-1}}`. -/
def lineCoeff : (n : ℕ) → {M : Fin (n + 1) → Type u} → [∀ i, AddCommGroup (M i)] →
    [∀ i, Module R (M i)] → [∀ i, VertexModule R (W1Inf R ε₁ ε₂ ψ) (M i)] →
    (L : ∀ i : Fin n, SurfaceLine ε₁ ε₂ ψ (M i.succ) (M i.castSucc)) →
    (X : JunctionSpace.{u} (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) ψ χ) → (JunctionSpace.addLines n L X).carrier →
    (∀ i, (L i).Index) → X.carrier
  | 0, _, _, _, _, _, _, Ψ, _ => Ψ
  | n + 1, M, _, _, _, L, X, Ψ, i => (L 0).firstCoeff X
      (lineCoeff n (M := fun i => M i.succ) (fun i => L i.succ) (X.add (L 0)) Ψ fun j => i j.succ) (i 0)

/-- **The coefficients of the product of lines are the products of the coefficients of the lines.** -/
theorem lineCoeff_lineProduct : (n : ℕ) → {M : Fin (n + 1) → Type u} → [∀ i, AddCommGroup (M i)] →
    [∀ i, Module R (M i)] → [∀ i, VertexModule R (W1Inf R ε₁ ε₂ ψ) (M i)] →
    (L : ∀ i : Fin n, SurfaceLine ε₁ ε₂ ψ (M i.succ) (M i.castSucc)) →
    (X : JunctionSpace.{u} (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) ψ χ) → (Ω : M 0 →ₗ[R] X.carrier) →
    (v : M (Fin.last n)) → (i : ∀ j, (L j).Index) → lineCoeff n L X (lineProduct n L X Ω v) i =
      Ω (chainOp n (fun j => fieldOp (L j).coeff) (fun j => Finsupp.single (i j) 1) v)
  | 0, _, _, _, _, _, _, _, _, _ => rfl
  | n + 1, M, _, _, _, L, X, Ω, v, i => by
    have ih := lineCoeff_lineProduct n (M := fun i => M i.succ) (fun i => L i.succ) (X.add (L 0)) ((L 0).comp X Ω) v
      fun j => i j.succ
    have e : fieldOp (L 0).coeff (Finsupp.single (i 0) 1) = (L 0).coeff (i 0) := by rw [fieldOp_single, one_smul]
    exact (congrArg (fun Y => (L 0).firstCoeff X Y (i 0)) ih).trans ((SurfaceLine.firstCoeff_comp X Ω (L 0) _ _).trans
      (congrArg Ω (LinearMap.congr_fun e _).symm))

/-! ### The whole algebra of M2 branes -/

variable {n : ℕ} {M : Fin (n + 1) → Type u} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
  [∀ i, VertexModule R (W1Inf R ε₁ ε₂ ψ) (M i)] (L : ∀ i : Fin n, SurfaceLine ε₁ ε₂ ψ (M i.succ) (M i.castSucc))

/-- **The space on which a junction takes its values**: iterated Laurent series in the positions of the lines with
values in the module on the left. The algebra of M2 branes acts by `leftHom` and by `rightHom`. -/
abbrev junctionSpace : JunctionSpace.{u} (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) ψ 0 :=
  JunctionSpace.addLines n L (JunctionSpace.ofModule ε₁ ε₂ ψ (M 0))

/-- **The junction**: the product of the lines `L₀(x₀)⋯L_{n-1}(x_{n-1})`. -/
def junction : M (Fin.last n) →ₗ[R] (junctionSpace L).carrier :=
  lineProduct n L (JunctionSpace.ofModule ε₁ ε₂ ψ (M 0)) LinearMap.id

/-- The product of lines is a junction. -/
theorem isJunction_junction : (junctionSpace L).IsJunction (junction L) := isJunction_lineProduct n L isJunction_id

/-- **Junctions intertwine the whole algebra of M2 branes.** Take lines of any kinds and of the three sorts, in any
order, and a vector `v` that is annihilated by `energyOp` and by all `J_m`, `m ≥ 0`, for example the vacuum. For every
element `a` of the algebra the action of `a` from the left on the product of the lines, applied to `v`, agrees with
the action of `a` from the right. -/
theorem leftHom_junction {v : M (Fin.last n)} (hE : energyOp ε₁ ε₂ ψ (M (Fin.last n)) v = 0)
    (hJ : ∀ m : ℕ, modeJ ε₁ ε₂ ψ (M (Fin.last n)) m v = 0) (a : M2 (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂)) :
    (junctionSpace L).leftHom a (junction L v) =
      (junctionSpace L).rightHom (M2.transpose _ _ a).unop (junction L v) := by
  have h := isJunction_junction L
  refine JunctionSpace.leftHom_eq_rightHom _ ?_ (fun m => ?_) a
  · obtain ⟨k, hk⟩ := (h.energy v).exists
    rw [hk, hE, map_zero, zero_add, Finset.sum_eq_zero fun m _ => by rw [hJ, map_zero, map_zero, smul_zero], smul_zero,
      add_zero]
  · rw [h.current, hJ, map_zero, zero_add]

omit [∀ i, VertexModule R (W1Inf R ε₁ ε₂ ψ) (M i)] L in
/-- Lines that end from the left do not change the second action. -/
theorem JunctionSpace.right_addLines : (n : ℕ) → {M : Fin (n + 1) → Type u} → [∀ i, AddCommGroup (M i)] →
    [∀ i, Module R (M i)] → [∀ i, VertexModule R (W1Inf R ε₁ ε₂ ψ) (M i)] →
    (L : ∀ i : Fin n, SurfaceLine ε₁ ε₂ ψ (M i.succ) (M i.castSucc)) → (∀ i, (L i).IsLeft) →
    (X : JunctionSpace.{u} (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) ψ χ) → X.rightEnergy = 0 → (∀ m, X.rightCurrent m = 0) →
    (addLines n L X).rightEnergy = 0 ∧ ∀ m, (addLines n L X).rightCurrent m = 0
  | 0, _, _, _, _, _, _, _, hE, hJ => ⟨hE, hJ⟩
  | n + 1, M, _, _, _, L, hL, X, hE, hJ => by
    refine right_addLines n (M := fun i => M i.succ) (fun i => L i.succ) (fun i => hL i.succ) (X.add (L 0)) ?_ ?_
    · have h := hL 0
      cases hc : L 0 with
      | left ℓ s φ b hO =>
        change mapCoeffHom R X.carrier X.rightEnergy = 0
        rw [hE, map_zero]
      | right ℓ s φ b hO =>
        rw [hc] at h
        exact h.elim
      | cross ℓ lam c b l hO =>
        rw [hc] at h
        exact h.elim
    · intro m
      have h := hL 0
      cases hc : L 0 with
      | left ℓ s φ b hO =>
        change mapCoeffHom R X.carrier (X.rightCurrent m) = 0
        rw [hJ, map_zero]
      | right ℓ s φ b hO =>
        rw [hc] at h
        exact h.elim
      | cross ℓ lam c b l hO =>
        rw [hc] at h
        exact h.elim

/-- **Lines that end from the left**: on every vector `v` the junction is linear over the whole algebra of M2 branes. -/
theorem leftHom_junction_of_isLeft (hL : ∀ i, (L i).IsLeft) (a : M2 (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂))
    (v : M (Fin.last n)) :
    (junctionSpace L).leftHom a (junction L v) = junction L (m2Action ε₁ ε₂ ψ (M (Fin.last n)) a v) := by
  have h := isJunction_junction L
  obtain ⟨hE, hJ⟩ := JunctionSpace.right_addLines n L hL (JunctionSpace.ofModule ε₁ ε₂ ψ (M 0)) rfl fun _ => rfl
  induction a using M2.generator_induction generalizing v with
  | energy =>
    obtain ⟨k, hk⟩ := (h.energy v).exists
    rw [JunctionSpace.leftHom, IsM2Action.hom_energy, m2Action_energy, hk, hE, LinearMap.zero_apply, add_zero,
      Finset.sum_eq_zero fun m _ => by rw [hJ, LinearMap.zero_apply, smul_zero], smul_zero, add_zero]
  | vertical m =>
    rw [JunctionSpace.leftHom, IsM2Action.hom_vertical, m2Action_vertical, h.current, hJ, LinearMap.zero_apply,
      add_zero]
  | algebraMap r =>
    rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply, Module.algebraMap_end_apply, map_smul]
  | add a b ha hb => rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, ha, hb]
  | mul a b ha hb => rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hb, ha]

end Products

end W1Infinity.Degenerate
