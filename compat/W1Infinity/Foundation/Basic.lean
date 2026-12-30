module

public import VertexAlgebraTools.Algebra.SignsAndSums
public import VertexAlgebraTools.Basic.Definition

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Algebra.SignsAndSums` and
`VertexAlgebraTools.Basic.Definition`. This file declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.VOA
export VertexAlgebraTools (Parity VertexAlgebra VertexSuperAlgebra fact_mul_invFact finiteSum finiteSum_add
  finiteSum_congr finiteSum_eq_single finiteSum_eq_sum_range finiteSum_eq_zero finiteSum_shift finiteSum_smul
  finiteSum_sub finiteSum_zero genChoose_neg_one genChoose_succ_mul intSign intSign_add intSign_mul_self
  intSign_natCast intSign_neg intSign_neg_one intSign_one intSign_sub intSign_zero invFact invFact_mul_fact
  invFact_one invFact_succ_mul invFact_zero inv_natSucc_mul_invFact inv_natSucc_mul_natSucc map_finiteSum
  skew_binom_sum_pos weak_assoc_binom_sum)
end W1Infinity.VOA

namespace W1Infinity.VOA.Parity
export VertexAlgebraTools.Parity (add add_assoc add_comm add_even add_self even even_add koszulSign
  koszulSign_add_left koszulSign_add_right koszulSign_comm koszulSign_even_left koszulSign_even_right
  koszulSign_mul_self koszulSign_odd_odd odd odd_add_odd ofNat ofNat_ctorIdx zero_eq_even)
end W1Infinity.VOA.Parity

namespace W1Infinity.VOA.Parity.even
export VertexAlgebraTools.Parity.even (elim)
end W1Infinity.VOA.Parity.even

namespace W1Infinity.VOA.Parity.odd
export VertexAlgebraTools.Parity.odd (elim)
end W1Infinity.VOA.Parity.odd

namespace W1Infinity.VOA.VertexAlgebra
export VertexAlgebraTools.VertexAlgebra (mk odd_eq_zero proj_even_eq toVertexSuperAlgebra)
end W1Infinity.VOA.VertexAlgebra

namespace W1Infinity.VOA.VertexSuperAlgebra
export VertexAlgebraTools.VertexSuperAlgebra (T T_prod T_vac borcherds borcherds_comm borcherds_iterate
  borcherds_normal_order isHomog_T isHomog_prod locality mk prod prod_T_left prod_iter_T_left prod_neg_succ_vac
  prod_neg_two_vac prod_vac_neg_one prod_vac_nonneg prod_zero_deriv proj proj_T proj_add proj_comp
  proj_eq_zero_of_homog proj_ne proj_odd_vac proj_prod proj_self proj_vac skew_symmetry truncation truncation_nat vac
  vac_neg_one vac_prod_ne)
end W1Infinity.VOA.VertexSuperAlgebra
