module

public import W1Infinity.OldName
public import VertexAlgebraTools.Algebra.Eigenvectors
public import VertexAlgebraTools.ModeLocalization.Coinvariants
public import VertexAlgebraTools.ModeLocalization.Towers

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Algebra.Eigenvectors`,
`VertexAlgebraTools.ModeLocalization.Coinvariants` and `VertexAlgebraTools.ModeLocalization.Towers`. This file declares
the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.Twisting
export VertexAlgebraTools.ModeLocalization (IsCoinvFree IsFiltOp coinv_linearIndependent coinv_span
  commute_pow_towerPow isFiltOp_one isFiltOp_prod mem_span_of_unitriangular ofFn_prod_apply_mem span_of_unitriangular
  span_towerWordBasis_mono towerAd_zero towerCreationSpan towerDiv_eq_zero towerDiv_towerPow towerPow_zero
  towerWordBasis twistStepActLin twistStepDiv_pow twistStepDiv_pow_add twistStepDiv_zero wordFiltration
  wordFiltration_mono wordIdx wordOp wordOp_cons wordOp_mem_adNil wordOp_mem_span_twistStep
  wordOp_mem_span_twistTower wordOp_mem_wordFiltration wordOp_nil wordOp_twistStep)
end W1Infinity.BRST.Twisting

namespace W1Infinity.BRST.Twisting.IsCoinvFree
export VertexAlgebraTools.ModeLocalization.IsCoinvFree (act_mem_span act_mem_wordFiltration act_towerDiv_sub_mem
  adOp_act_mem comm creation empty filt isFiltOp_towerE isFiltOp_towerPow letters li linearIndependent_coinv
  linearIndependent_powFirst linearIndependent_towerWordBasis linearIndependent_ufirst mem mem_wordFiltration_zero mk
  powFirst_sub_mem span span_coinv span_na span_powFirst span_powFirst' span_towerWordBasis span_ufirst stable
  towerAd_act_mem towerCreationSpan_eq towerDiv_mem_span towerE_mem_wordFiltration ufirst_sub_mem uw_u₀
  wordFiltration_le_span wordFiltration_le_span_powFirst wordOp_mem_wordFiltration_add wordOp_towerDiv_sub_mem)
end W1Infinity.BRST.Twisting.IsCoinvFree

namespace W1Infinity.BRST.Twisting.IsFiltOp
export VertexAlgebraTools.ModeLocalization.IsFiltOp (mul pow)
end W1Infinity.BRST.Twisting.IsFiltOp

old_name W1Infinity.BRST.Twisting.linearIndependent_of_unitriangular := VertexAlgebraTools.linearIndependent_of_sub_mem
