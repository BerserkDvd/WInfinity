module

public import W1Infinity.Yangian.Modes.RecoveredCurrent

/-!
# Recovering stress and spin three

The quadratic term only needs truncation of the current. The
formulas below make sense on any representation satisfying this
first test, before checking any relations between fields.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Sym.Recovery

open VertexAlgebraTools GeneratingFunctions W1Infinity.Yangian Yangian.AffineYangian

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M]
  {s p : R} (z : R) (ρ : AffineYangian s p →ₐ[R] Module.End R M)

/-- The stress tensor zero mode, obtained from the second Cartan operator. -/
def lZero : Module.End R M := ratHalf R • ρ (psi s p 2)

/-- The Hamiltonian computed with the proposed level. -/
def hZero : Module.End R M := ratInv R 6 • (ρ (psi s p 3) - (2*(p*z)) • lZero ρ)

variable (hj : Smooth (jMode ρ))

/-- Solving for the third zero mode, including the normally ordered terms. -/
def vZero : Module.End R M :=
  (2 : R) • hZero z ρ - p • bilocal (jMode ρ) hj + (p*z) • lZero ρ -
    (ratInv R 6 * p) • (jMode ρ 0 * jMode ρ 0)

/-- Reciprocal of an integer, used only off zero. -/
def reciprocal (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℤ) : R := algebraMap ℚ R ((n : ℚ)⁻¹)

/-- The other stress modes are brackets of current modes with the spin-three zero mode. -/
def lMode (n : ℤ) : Module.End R M :=
  if n = 0 then lZero ρ else reciprocal R (2*n) • ⁅jMode ρ n, vZero z ρ hj⁆

/-- Recover the third field, including the current correction at nonzero index. -/
def vMode (n : ℤ) : Module.End R M :=
  if n = 0 then vZero z ρ hj else
    reciprocal R (2*n) • (⁅lMode z ρ hj n, vZero z ρ hj⁆ +
      (ratInv R 6 * ((n : R)^3-n) * (s+p^2*z^2)) • jMode ρ n)

/-- Substituting the proposed zero modes recovers the third Cartan operator. -/
theorem cartan :
    (6 : R) • hamiltonian p z (jMode ρ) (lMode z ρ hj) (vMode z ρ hj) hj +
      (2*(p*z)) • lMode z ρ hj 0 = ρ (psi s p 3) := by
  have he : hamiltonian p z (jMode ρ) (lMode z ρ hj) (vMode z ρ hj) hj = hZero z ρ := by
    rw [hamiltonian, vMode, ite_eq_left rfl, lMode, ite_eq_left rfl, vZero]
    calc
      _ = ratHalf R • ((2 : R) • hZero z ρ) := by congr 1; abel
      _ = _ := by rw [smul_smul, ratHalf_mul_two, one_smul]
  have h6 : (6 : R) * ratInv R 6 = 1 := by exact_mod_cast mul_ratInv R (n := 6) (by omega)
  rw [he, hZero, lMode, ite_eq_left rfl, smul_smul, h6, one_smul, sub_add_cancel]

variable {z ρ} [VertexModule R (W1Sym R s p z) M]

private theorem cancel_index {n : ℤ} (hn : n ≠ 0) (x : Module.End R M) :
    reciprocal R (2*n) • ((2*(n : R)) • x) = x := by
  have h₂ : (2*(n : R)) = algebraMap ℚ R (((2*n : ℤ) : ℚ)) := by rw [map_intCast]; push_cast; rfl
  rw [smul_smul, reciprocal, h₂, ← map_mul, inv_mul_cancel₀ (by exact_mod_cast (show 2*n ≠ 0 by omega)),
    map_one, one_smul]

private theorem lZero_eq (h : Corresponds s p z ρ) : lZero ρ = stressMode s p z M 0 := by
  rw [lZero, h.psi_two, smul_smul, ratHalf_mul_two, one_smul]

private theorem vZero_eq (h : Corresponds s p z ρ) : vZero z ρ hj = thirdMode s p z M 0 := by
  have h6 : ratInv R 6 * 6 = 1 := by
    rw [mul_comm]
    exact_mod_cast mul_ratInv R (n := 6) (by omega)
  rw [vZero, hZero, lZero_eq h, h.psi_three, add_sub_cancel_right,
    smul_smul (ratInv R 6) (6 : R), h6, one_smul]
  have e : bilocal (jMode ρ) hj = bilocal (current s p z M) (current_smooth s p z M) := by
    exact (show ∀ X Y : ℤ → Module.End R M, ∀ hx hy, X = Y → bilocal X hx = bilocal Y hy by
      rintro _ _ _ _ rfl; rfl) _ _ _ _ (jMode_eq h)
  rw [e, jMode_eq h, energy, hamiltonian, smul_smul, two_mul_ratHalf, one_smul]
  abel

/-- The proposed stress field is forced on any weak module. -/
theorem lMode_eq (h : Corresponds s p z ρ) : lMode z ρ hj = stressMode s p z M := by
  funext n
  rw [lMode]
  split
  · subst n; exact lZero_eq h
  · rename_i hn
    rw [vZero_eq hj h, jMode_eq h, h.JV]
    exact cancel_index hn _

/-- The same holds for spin three, including the correction from the current. -/
theorem vMode_eq (h : Corresponds s p z ρ) : vMode z ρ hj = thirdMode s p z M := by
  funext n
  rw [vMode]
  split
  · subst n; exact vZero_eq hj h
  · rename_i hn
    rw [lMode_eq hj h, vZero_eq hj h, jMode_eq h, h.LV, sub_add_cancel]
    exact cancel_index hn _

end W1Infinity.W1Sym.Recovery
