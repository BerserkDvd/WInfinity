module

public import W1Infinity.OldName
public import VertexAlgebraTools.FreeBosons.Definition

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.FreeBosons.Definition`. This file declares
the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.Fock.MultiHeisenbergVOA
export VertexAlgebraTools.FreeBosons (J J_prod_ge_two J_prod_one J_prod_zero J_val T T_aMode T_dualHom T_eq T_poly
  T_poly_C T_poly_X T_poly_mul T_poly_one T_vac T_val aField aMode aMode_comm aMode_neg_val
  aMode_nonneg_of_kappa_zero aMode_pos_val aMode_trunc aMode_vac_nonneg aMode_zero add_val counit counit_apply
  counit_vac embedSucc embedSucc_apply ext ext_iff instVertexAlgebra iter_T_J_val joinLinear joinLinear_tmul
  liftPolyEnd liftPolyEnd_val mk monoNorm monoNorm_zero monoWeight monoWeight_add monoWeight_single monoWeight_zero
  neg_val prod_J prod_of_kappa_zero renameBosons renameBosonsHom renameBosonsHom_apply renameBosons_J renameBosons_T
  renameBosons_aMode_of_inj renameBosons_vac renameBosons_val shapovalov shapovalov_self_pos_of_ne_zero
  shapovalov_symm smul_val strongGeneratorsData sub_val toPolyEquiv toPolyEquiv_apply toPolyEquiv_symm_apply vac
  vac_eq vac_val val zero_val)
end W1Infinity.Fock.MultiHeisenbergVOA

namespace W1Infinity.Fock
end W1Infinity.Fock

old_name W1Infinity.Fock.MultiHeisenbergVOA := VertexAlgebraTools.FreeBosons
