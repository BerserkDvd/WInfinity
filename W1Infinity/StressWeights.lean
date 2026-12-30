module

public import W1Infinity.LowSpin

import VertexAlgebraTools.Conformal.Weights
import W1Infinity.WeightGrading

/-!
# Homomorphisms that preserve the stress tensor preserve the weights

The conformal weight in `W_{1+∞}` is the eigenvalue of `L₀ = T₍₁₎`. The converse of this statement holds over every
base ring: a vector `y` with `L₀y = d y` has the weight `d` (`mem_wt_of_stress_one`). So a homomorphism between two
algebras `W_{1+∞}` that maps the stress tensor to the stress tensor preserves the conformal weights
(`map_mem_wt_of_stress`) and the vacuum functional (`vacCoeff_map_of_stress`). The triality isomorphisms and the
duality have this property. For any vertex algebra with a conformal vector see `VertexAlgebraTools.Conformal.Weights`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Inf

open VertexAlgebraTools W1Infinity.Fock VertexSuperAlgebra

variable {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₂ ψ ε₁' ε₂' ψ' : R}

/-- `L₀` multiplies the coordinate of a monomial by its weight. -/
theorem coeff_stress_one (y : W1Inf R ε₁ ε₂ ψ) (m : WMonomial) :
    (prod (𝕜 := R) 1 (stress ε₁ ε₂ ψ) y).coeff m = (wMonWeight m : R) * y.coeff m := by
  induction y using homogeneous_induction with
  | h0 => simp
  | hadd x y hx hy => rw [map_add, coeff_add, Finsupp.add_apply, hx, hy, coeff_add, Finsupp.add_apply, mul_add]
  | hhom e x hx =>
    rw [stress_one ε₁ ε₂ ψ hx, coeff_smul, Finsupp.smul_apply, smul_eq_mul]
    by_cases hm : x.coeff m = 0
    · rw [hm, mul_zero, mul_zero]
    · rw [show wMonWeight m = e by exact_mod_cast mem_wt.mp hx m hm]

/-- A vector with `L₀y = d y` has the weight `d`. -/
theorem mem_wt_of_stress_one {d : ℕ} {y : W1Inf R ε₁ ε₂ ψ}
    (h : prod (𝕜 := R) 1 (stress ε₁ ε₂ ψ) y = (d : R) • y) : y ∈ wt R ε₁ ε₂ ψ d :=
  (weightGrading_isCompatible R ε₁ ε₂ ψ).mem_wt_iff.mpr (h.trans (by rw [Int.cast_natCast]))

/-- A homomorphism that maps the stress tensor to the stress tensor preserves the conformal weights. -/
theorem map_mem_wt_of_stress {φ : VertexAlgHom R (W1Inf R ε₁ ε₂ ψ) (W1Inf R ε₁' ε₂' ψ')}
    (hφ : φ (stress ε₁ ε₂ ψ) = stress ε₁' ε₂' ψ') {d : ℕ} {x : W1Inf R ε₁ ε₂ ψ} (hx : x ∈ wt R ε₁ ε₂ ψ d) :
    φ x ∈ wt R ε₁' ε₂' ψ' d :=
  (weightGrading_isCompatible R ε₁ ε₂ ψ).map_mem_wt (weightGrading_isCompatible R ε₁' ε₂' ψ')
    (φ := φ.toLinearMap) (fun n a b => VertexAlgHom.map_prod φ n a b) hφ hx

/-- A homomorphism that maps the stress tensor to the stress tensor preserves the vacuum coefficient. -/
theorem vacCoeff_map_of_stress {φ : VertexAlgHom R (W1Inf R ε₁ ε₂ ψ) (W1Inf R ε₁' ε₂' ψ')}
    (hφ : φ (stress ε₁ ε₂ ψ) = stress ε₁' ε₂' ψ') (x : W1Inf R ε₁ ε₂ ψ) :
    vacCoeff R ε₁' ε₂' ψ' (φ x) = vacCoeff R ε₁ ε₂ ψ x := by
  induction x using homogeneous_induction with
  | h0 => rw [map_zero, map_zero, map_zero]
  | hadd x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | hhom e x hx =>
    by_cases he : e = 0
    · subst he
      conv_lhs => rw [eq_smul_vac hx]
      rw [map_smul, VertexAlgHom.map_vac, map_smul, vacCoeff_vac, smul_eq_mul, mul_one]
    · rw [vacCoeff_of_wt (by exact_mod_cast he) hx,
        vacCoeff_of_wt (by exact_mod_cast he) (map_mem_wt_of_stress hφ hx)]

end W1Infinity.W1Inf
