module

public import VertexAlgebraTools.Modules.Submodules

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Modules.Submodules`. This file declares the
old names of the definitions and theorems.
-/

public section

namespace W1Infinity.VertexModule
export VertexAlgebraTools.VertexModule (IsHom IsIrreducible IsSubmodule act_act_mem_generated act_mem_generated
  coe_ofSubmodule_act exists_linearEquiv_of_ker_eq generated generated_le isHom_fst isHom_inl isHom_inr isHom_mkQ
  isHom_snd isHom_subtype isIrreducible_generated isIrreducible_iff isIrreducible_quotient isLeast_generated
  isSubmodule_generated ofSubmodule product product_act quotient quotient_act_mkQ self_mem_generated)
end W1Infinity.VertexModule

namespace W1Infinity.VertexModule.IsHom
export VertexAlgebraTools.VertexModule.IsHom (comap comp eqLocus ext_of_generated id ker map map_generated range
  symm)
end W1Infinity.VertexModule.IsHom

namespace W1Infinity.VertexModule.IsIrreducible
export VertexAlgebraTools.VertexModule.IsIrreducible (bijective eq_bot_or_eq_top exists_isHom generated_eq_top
  injective mk nontrivial surjective)
end W1Infinity.VertexModule.IsIrreducible

namespace W1Infinity.VertexModule.IsSubmodule
export VertexAlgebraTools.VertexModule.IsSubmodule (bot iSup inf sSup top)
end W1Infinity.VertexModule.IsSubmodule

namespace W1Infinity.VertexModule.SubmoduleAux
export VertexAlgebraTools.VertexModule.SubmoduleAux (borcherds_left_support borcherds_right_support finiteSum_prodMk)
end W1Infinity.VertexModule.SubmoduleAux
