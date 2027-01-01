module

public import W1Infinity.Yangian.Symmetric.SymmetricGeneration

/-!
# The three fields and the Yangian without roots

Only the first two raising and lowering operators and the first
four Cartan operators enter the comparison. The commutation rules
needed to recover all field modes use the same symmetric parameters.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Sym

open VertexAlgebraTools VertexModule Yangian.AffineYangian

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type*} [CommRing R] [Algebra ℚ R] {s p z : R} {M : Type*}
  [AddCommGroup M] [Module R M] [VertexModule R (W1Sym R s p z) M]

local notation "W" => W1Sym R s p z
local notation "Y" => Yangian.AffineYangian s p

section Operators

variable (s p z M)

/-- Modes of the invariant current. -/
def current (n : ℤ) : Module.End R M := act n (low s p z 0)

/-- Physics modes of the invariant stress tensor. -/
def stressMode (n : ℤ) : Module.End R M := act (n+1) (low s p z 1)

/-- Physics modes of the invariant spin-three field. -/
def thirdMode (n : ℤ) : Module.End R M := act (n+2) (low s p z 2)

/-- The positive current modes eventually vanish on each vector. -/
theorem current_smooth : VertexAlgebraTools.Smooth (current s p z M) :=
  fun v => VertexModule.truncation (low s p z 0) v

/-- The quadratic current correction and spin-three zero mode together. -/
def energy : Module.End R M :=
  Yangian.hamiltonian p z (current s p z M) (stressMode s p z M) (thirdMode s p z M) (current_smooth s p z M)

end Operators

local notation "J" => current s p z M
local notation "L" => stressMode s p z M
local notation "V" => thirdMode s p z M
local notation "H" => energy s p z M

/-- Compatibility in the invariant coordinates. -/
structure Corresponds (s p z : R) {M : Type*} [AddCommGroup M] [Module R M]
    [VertexModule R (W1Sym R s p z) M]
    (ρ : Yangian.AffineYangian s p →ₐ[R] Module.End R M) : Prop where
  /-- `e₀` acts as `J₋₁`. -/
  e_zero : ρ (e s p 0) = current s p z M (-1)
  /-- `f₀` acts as `-J₁`. -/
  f_zero : ρ (f s p 0) = -current s p z M 1
  /-- `e₁` acts as `L₋₁`. -/
  e_one : ρ (e s p 1) = stressMode s p z M (-1)
  /-- `f₁` acts as `-L₁`. -/
  f_one : ρ (f s p 1) = -stressMode s p z M 1
  /-- The level. -/
  psi_zero : ρ (psi s p 0) = z • 1
  /-- The current zero mode. -/
  psi_one : ρ (psi s p 1) = current s p z M 0
  /-- The stress tensor zero mode. -/
  psi_two : ρ (psi s p 2) = (2 : R) • stressMode s p z M 0
  /-- The third Cartan operator. -/
  psi_three : ρ (psi s p 3) = (6 : R) • energy s p z M + (2 * (p*z)) • stressMode s p z M 0
  /-- Translating current modes. -/
  LJ : ∀ m n : ℤ, ⁅stressMode s p z M m, current s p z M n⁆ = (-(n : R)) • current s p z M (m+n)
  /-- Recovering the stress tensor. -/
  JV : ∀ m : ℤ, ⁅current s p z M m, thirdMode s p z M 0⁆ = (2*(m : R)) • stressMode s p z M m
  /-- Recovering the spin-three modes. -/
  LV : ∀ m : ℤ, ⁅stressMode s p z M m, thirdMode s p z M 0⁆ = (2*(m : R)) • thirdMode s p z M m -
    (ratInv R 6 * ((m : R)^3-m) * (s+p^2*z^2)) • current s p z M m

/-- The three generator formulas determine the Yangian representation. -/
theorem Corresponds.unique {ρ τ : (Y) →ₐ[R] Module.End R M}
    (h : Corresponds s p z ρ) (k : Corresponds s p z τ) : ρ = τ :=
  hom_ext_three (h.e_zero.trans k.e_zero.symm) (h.f_zero.trans k.f_zero.symm)
    (h.psi_three.trans k.psi_three.symm)

end W1Infinity.W1Sym
