module

public import VertexAlgebraTools.FreeBosons.Rescaling
public import VertexAlgebraTools.Constructions.Transfer

/-!
# Changing the normalization of free bosons

The substitution `Jᵢ ↦ u Jᵢ` has inverse `Jᵢ ↦ u⁻¹ Jᵢ` for a unit `u`. It identifies
the vertex algebras of levels `u² κ` and `κ`, including when `κ` vanishes.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools


variable {R : Type*} [CommRing R] {L : ℕ} {κ κ' : R}

/-- Successive inverse rescalings of the creation variables cancel. -/
theorem scaleBoson_cancel {u v : R} (huv : u * v = 1) (x : FreeBosons R L κ) :
    scaleBoson v κ' κ (scaleBoson u κ κ' x) = x := by
  have hc : (scalePoly L v).comp (scalePoly L u) = AlgHom.id R _ := by
    apply MvPolynomial.algHom_ext
    intro p
    simp only [scalePoly, AlgHom.comp_apply, MvPolynomial.aeval_X, map_mul, AlgHom.id_apply]
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq, ← mul_assoc,
      ← map_mul, huv, map_one, one_mul]
  apply FreeBosons.ext
  exact AlgHom.congr_fun hc x.val

variable [Algebra ℚ R]

/-- An invertible change of current normalization, over any commutative rational algebra. -/
def bosonRescaleEquiv (L : ℕ) (u : Rˣ) (hκ : κ = (u : R) ^ 2 * κ') :
    VertexAlgEquiv R (FreeBosons R L κ) (FreeBosons R L κ') where
  toLinearEquiv := {
    toLinearMap := scaleBoson (u : R) κ κ'
    invFun := scaleBoson ((u⁻¹ : Rˣ) : R) κ' κ
    left_inv := scaleBoson_cancel (Units.mul_inv u)
    right_inv := scaleBoson_cancel (Units.inv_mul u) }
  map_vac' := (scaleBoson_isVertexHom hκ).map_vac
  map_prod' := (scaleBoson_isVertexHom hκ).map_prod

/-- The equivalence acts on each generator by the specified unit. -/
@[simp] theorem bosonRescaleEquiv_J (u : Rˣ) (hκ : κ = (u : R) ^ 2 * κ') (i : Fin L) :
    bosonRescaleEquiv L u hκ (FreeBosons.J i) = (u : R) • FreeBosons.J i := by
  change scaleBoson (u : R) κ κ' _ = _
  apply FreeBosons.ext
  rw [scaleBoson_val, FreeBosons.smul_val, FreeBosons.J_val,
    FreeBosons.J_val, MvPolynomial.smul_eq_C_mul]
  exact MvPolynomial.aeval_X _ _

end VertexAlgebraTools
