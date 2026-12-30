module

public import VertexAlgebraTools.GeneralLinear.ReductionWithCoefficients
public import VertexAlgebraTools.MultiplicitySpaces.ModuleReductionTheorem
public import VertexAlgebraTools.MultiplicitySpaces.WeylCoefficients

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.GeneralLinear.ReductionWithCoefficients`,
`VertexAlgebraTools.MultiplicitySpaces.ModuleReductionTheorem` and
`VertexAlgebraTools.MultiplicitySpaces.WeylCoefficients`. This file declares the old names of the definitions and
theorems.
-/

public section

namespace W1Infinity.BRST
export VertexAlgebraTools (gaugeCoeffEquivOfIntegrable gaugeCoeffEquivOfIntegrable_apply
  gaugeCoeffEquiv_eq_ofIntegrable gaugeModuleEquivOfIntegrable gaugeModuleEquivOfIntegrable_apply
  gaugeModuleEquiv_eq_ofIntegrable gauge_brst_coefficients_of_integrable isHom_gaugeCoeffEquivOfIntegrable
  isHom_gaugeCoeffEquivOfIntegrable_gaugeHom isHom_gaugeModuleEquivOfIntegrable
  subsingleton_gaugeCoeffH_of_integrable subsingleton_gaugeModuleH_of_integrable)
end W1Infinity.BRST

namespace W1Infinity.BRST.Cohomology.GlSuper
export VertexAlgebraTools.GeneralLinear (brst_coefficients_of_integrable)
end W1Infinity.BRST.Cohomology.GlSuper
