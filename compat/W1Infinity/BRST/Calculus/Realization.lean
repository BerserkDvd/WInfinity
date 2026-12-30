module

public import VertexAlgebraTools.IndexCalculus.Realization

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.IndexCalculus.Realization`. This file
declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.Calc
export VertexAlgebraTools.IndexCalculus (Env EnvSet Env_congr Fits GoodIx LabOK Realization args env_zero_one
  finite_EnvSet koszul_toPar labOK_iff mem_Env nodup_unique srtOf_append srtOf_mem toPar toPar_xor value_of_srtOf)
end W1Infinity.Calc

namespace W1Infinity.Calc.Fits
export VertexAlgebraTools.IndexCalculus.Fits (update)
end W1Infinity.Calc.Fits

namespace W1Infinity.Calc.Realization
export VertexAlgebraTools.IndexCalculus.Realization (Good args_comp comm cv dims g getLast_sound good_of_okOp mk
  ope0 ope1 ope_ge opv pa parOf_parl parity so swapT_sound tv tv0 tv0_congr tvs tvs_append tvs_cons tvs_nil val wv
  wv_append wv_cons wv_nil wv_subO)
end W1Infinity.Calc.Realization
