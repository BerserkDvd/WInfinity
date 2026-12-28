module

public import W1Infinity.VertexAlgebra.BosonScaling
public import W1Infinity.VertexAlgebra.Transfer

/-!
# Changing the normalization of free bosons

The substitution `Jᵢ ↦ u Jᵢ` has inverse `Jᵢ ↦ u⁻¹ Jᵢ` for a unit `u`. It identifies
the vertex algebras of levels `u² κ` and `κ`, including when `κ` vanishes.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.Fock

variable {R : Type*} [CommRing R] {L : ℕ} {κ κ' : R}

/-- Successive inverse rescalings of the creation variables cancel. -/
theorem scaleBoson_cancel {u v : R} (huv : u * v = 1) (x : MultiHeisenbergVOA R L κ) :
    scaleBoson v κ' κ (scaleBoson u κ κ' x) = x := by
  have hc : (scalePoly L v).comp (scalePoly L u) = AlgHom.id R _ := by
    apply MvPolynomial.algHom_ext
    intro p
    simp only [scalePoly, AlgHom.comp_apply, MvPolynomial.aeval_X, map_mul, AlgHom.id_apply]
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq, ← mul_assoc,
      ← map_mul, huv, map_one, one_mul]
  apply MultiHeisenbergVOA.ext
  exact AlgHom.congr_fun hc x.val

variable [Algebra ℚ R]

/-- An invertible change of current normalization, over any commutative rational algebra. -/
def bosonRescaleEquiv (L : ℕ) (u : Rˣ) (hκ : κ = (u : R) ^ 2 * κ') :
    VertexAlgEquiv R (MultiHeisenbergVOA R L κ) (MultiHeisenbergVOA R L κ') where
  toLinearEquiv := {
    toLinearMap := scaleBoson (u : R) κ κ'
    invFun := scaleBoson ((u⁻¹ : Rˣ) : R) κ' κ
    left_inv := scaleBoson_cancel (Units.mul_inv u)
    right_inv := scaleBoson_cancel (Units.inv_mul u) }
  map_vac' := (scaleBoson_isVertexHom hκ).map_vac
  map_prod' := (scaleBoson_isVertexHom hκ).map_prod

/-- The equivalence acts on each generator by the specified unit. -/
@[simp] theorem bosonRescaleEquiv_J (u : Rˣ) (hκ : κ = (u : R) ^ 2 * κ') (i : Fin L) :
    bosonRescaleEquiv L u hκ (MultiHeisenbergVOA.J i) = (u : R) • MultiHeisenbergVOA.J i := by
  change scaleBoson (u : R) κ κ' _ = _
  apply MultiHeisenbergVOA.ext
  rw [scaleBoson_val, MultiHeisenbergVOA.smul_val, MultiHeisenbergVOA.J_val,
    MultiHeisenbergVOA.J_val, MvPolynomial.smul_eq_C_mul]
  exact MvPolynomial.aeval_X _ _

end W1Infinity
