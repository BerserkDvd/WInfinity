module

public import RectangularW.Blocks
public import RectangularW.Calogero.CalogeroCorrelators
public import RectangularW.Calogero.FamilyOperators
public import RectangularW.Calogero.FamilyProducts
public import RectangularW.Calogero.KindFamilies
public import RectangularW.Calogero.MiuraFamilies
public import RectangularW.Calogero.SpinPairCorrelators
public import RectangularW.Calogero.TransposedFamilies
public import RectangularW.Character
public import RectangularW.Closure
public import RectangularW.Coincidences
public import RectangularW.Conjugation
public import RectangularW.Construction.GenericPoint
public import RectangularW.Construction.OrderedWords
public import RectangularW.Construction.Sequences
public import RectangularW.Coproduct
public import RectangularW.Correlators.Currents
public import RectangularW.Correlators.Cycles
public import RectangularW.Correlators.Miura
public import RectangularW.Correlators.MiuraPower
public import RectangularW.Correlators.RankOneFormula
public import RectangularW.Correlators.SphereOperator
public import RectangularW.Correlators.Universal
public import RectangularW.Counit
public import RectangularW.Currents
public import RectangularW.Decoupling
public import RectangularW.Definition
public import RectangularW.Degenerate.CurrentFields
public import RectangularW.Degenerate.ExchangeLines
public import RectangularW.Degenerate.Existence
public import RectangularW.Degenerate.FermionFields
public import RectangularW.Degenerate.Fusion
public import RectangularW.Degenerate.IrreducibleModules
public import RectangularW.Degenerate.IrreducibleSpin
public import RectangularW.Degenerate.KernelFactorization
public import RectangularW.Degenerate.LevelOneTranslation
public import RectangularW.Degenerate.LineComposition
public import RectangularW.Degenerate.LineCorrelators
public import RectangularW.Degenerate.Lines
public import RectangularW.Degenerate.MiuraInsertions
public import RectangularW.Degenerate.MiuraUniqueness
public import RectangularW.Degenerate.Modes
public import RectangularW.Degenerate.Multiplets
public import RectangularW.Degenerate.PairExistence
public import RectangularW.Degenerate.PairKernel
public import RectangularW.Degenerate.VacuumFields
public import RectangularW.Degenerate.Weights
public import RectangularW.Degenerate.ZeroModes
public import RectangularW.Duality
public import RectangularW.FermionQuotient
public import RectangularW.FreeFermions
public import RectangularW.Generation
public import RectangularW.IndexMap
public import RectangularW.LargeCharge
public import RectangularW.Linear
public import RectangularW.MatrixOPE
public import RectangularW.MatrixWords
public import RectangularW.Miura.Algebra
public import RectangularW.Miura.BaseChange
public import RectangularW.Miura.Classical
public import RectangularW.Miura.Copies
public import RectangularW.Miura.CurrentProducts
public import RectangularW.Miura.DualFactor
public import RectangularW.Miura.DualRealization
public import RectangularW.Miura.Filtration
public import RectangularW.Miura.Independence
public import RectangularW.Miura.Operator
public import RectangularW.Miura.Product
public import RectangularW.Miura.Rows
public import RectangularW.Miura.SpinTwo
public import RectangularW.Miura.SpinTwoAll
public import RectangularW.Miura.SpinTwoDouble
public import RectangularW.Miura.Stress
public import RectangularW.Miura.Sugawara
public import RectangularW.Miura.Vacuum
public import RectangularW.MiuraSequence
public import RectangularW.NullVectors
public import RectangularW.ParameterChange
public import RectangularW.Points
public import RectangularW.Presentation
public import RectangularW.Quadratic
public import RectangularW.RankOne
public import RectangularW.Reduction.Basic
public import RectangularW.Reduction.ClosedBasis
public import RectangularW.Reduction.ClosedLifts
public import RectangularW.Reduction.ComplexRank
public import RectangularW.Reduction.Elimination
public import RectangularW.Reduction.ExtAlgebra
public import RectangularW.Reduction.ExtDifferential
public import RectangularW.Reduction.ExtRank
public import RectangularW.Reduction.GhostEnergy
public import RectangularW.Reduction.Hat
public import RectangularW.Reduction.HatCharge
public import RectangularW.Reduction.HatLie
public import RectangularW.Reduction.Homotopy
public import RectangularW.Reduction.Main
public import RectangularW.Reduction.Representative
public import RectangularW.Reduction.Stress
public import RectangularW.Reduction.StressRepresentative
public import RectangularW.Reduction.Structure
public import RectangularW.Reduction.Universal
public import RectangularW.Reduction.Vanishing
public import RectangularW.RightCoefficients
public import RectangularW.SecondRow
public import RectangularW.SimpleQuotient
public import RectangularW.Sphere.Coproduct
public import RectangularW.Sphere.Correlators
public import RectangularW.Sphere.FirstKind
public import RectangularW.Sphere.FourPoint
public import RectangularW.Sphere.MiuraOperators
public import RectangularW.Sphere.PairCorrelators
public import RectangularW.Sphere.PairReconstruction
public import RectangularW.Sphere.Powers
public import RectangularW.Sphere.Reconstruction
public import RectangularW.Sphere.TwoPoint
public import RectangularW.Stress
public import RectangularW.Symmetries
public import RectangularW.Truncation
public import RectangularW.TruncationWeights
public import RectangularW.Vacuum
public import RectangularW.VacuumWeights
public import RectangularW.Weights

/-!
# Rectangular W-algebras and `W_{1+∞}` with matrix coefficients

`RectangularW.MatW1Inf I R ε₁ ε₃ c` is the vertex algebra `W_{1+∞}` with matrices of generating fields, with rows and
columns in a finite set `I` with at least two elements, over a commutative `ℚ`-algebra `R`. `RectangularW.miuraW I α L`
is the vertex algebra that is generated by the coefficients of the matrix Miura operator with `L` factors. Over a field
it is the rectangular W-algebra of length `L`, that is, the quantum Drinfeld–Sokolov reduction for a nilpotent matrix
with Jordan blocks of equal size `L` (`RectangularW.Reduction.rectReduction_main`).

The guides on matrices of fields and on matrices on the sphere of this package have the conventions, the main results,
and what is not proved. The second one is about the directories `Calogero`, `Sphere` and `Degenerate`. The general
statements about vertex algebras that the proofs use are in the library `VertexAlgebraTools`.
-/
