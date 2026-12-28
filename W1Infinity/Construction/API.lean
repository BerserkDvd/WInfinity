module

public import W1Infinity.Construction.Subalgebra
public import W1Infinity.Construction.Monomials

/-!
# The interface between the W algebra and its construction

This file checks that the names for the monomials of the PBW basis and for two
constructions of subalgebras exist. The umbrella file `W1Infinity.lean` imports it.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.VOA W1Infinity.Fock

example := @VertexSubalgebra.top
example := @VertexSubalgebra.map
example := @WMonomial
example := @wMonWeight
example := @wMonWeight_zero
example := @wMonWeight_single
example := @wMonWeight_add
example := @mem_support_wMonWeight_le
example (w : ℕ) : Fintype (WMonomialOfWeight w) := inferInstance

end W1Infinity
