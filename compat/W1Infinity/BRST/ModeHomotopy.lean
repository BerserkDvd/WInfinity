module

public import VertexAlgebraTools.LeadingTerms.ModeHomotopies

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.LeadingTerms.ModeHomotopies`. This file
declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.LinearOPE
export VertexAlgebraTools.LinearOPE (IsPairHomotopy IsPaired ModePairing exists_modeDerivation of_pairingInv
  pairedCount pairingInv)
end W1Infinity.BRST.LinearOPE

namespace W1Infinity.BRST.LinearOPE.IsPairHomotopy
export VertexAlgebraTools.LinearOPE.IsPairHomotopy (d_d d_op d_vac exists_eq_of_closed mk word κ_op κ_vac)
end W1Infinity.BRST.LinearOPE.IsPairHomotopy

namespace W1Infinity.BRST.LinearOPE.ModePairing
export VertexAlgebraTools.LinearOPE.ModePairing (exists_homotopy mk neg pairingInv_eq par partner_none)
end W1Infinity.BRST.LinearOPE.ModePairing
