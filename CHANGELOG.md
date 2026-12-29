# Changes

## 0.2.0 (2026-12-29)

New are the [Calogero Hamiltonians](Guides/Calogero.md) and the
[degenerate fields](Guides/DegenerateFields.md), each with a guide.

* `W1Infinity.Calogero` contains the three Miura operators and their vacuum
  correlators, for any combination of the three kinds. A correlator is the only
  normalized operator with its exponents that commutes with a Calogero
  Hamiltonian (`Calogero.eq_miuraCorrelator_iff`). Correlators compose when the
  levels are added (`Calogero.miuraCorrelator_add`), and the coproduct commutes
  with triality (`Calogero.triality_coprod`). Fields whose correlators are
  normalized and commute with the Hamiltonian for equal particles generate
  $W_{1+\infty}$ up to null vectors, if the coupling is $\beta(\beta-1)$ with units
  $\beta$ and $\beta-1$ (`Calogero.HasCalogeroCorrelators.generatesSimpleQuotient`).
* `Calogero.PairCorrelators` treats the correlators of pairs of degenerate fields in
  the channel of the vacuum, if $1+\lambda$, twice the weight of the fields, is not one of
  the numbers $0,1,2,\ldots$ For any number of pairs of any kinds the correlator is the
  only normalized function $G(x,x')$ with $H_xG=H_{x'}G$ (`Calogero.eq_pairCorrelator_iff`).
  For two pairs it is a hypergeometric function of the cross ratio or a linear one
  (`Calogero.pairCorrelator_two_same`, `Calogero.pairCorrelator_two_ne`). The expansion of
  one pair gives the correlators of the currents with the other one. Conversely, the
  equation and the normalization determine the algebra up to null vectors
  (`Calogero.HasPairCorrelators.generatesSimpleQuotient`).
* `W1Infinity.Degenerate` contains the degenerate fields as operators between modules, at
  every level. They and the Miura operators satisfy one condition, and so do their
  products (`Degenerate.IsInsertion.family`). The product of two degenerate fields of one
  kind, in the channel of the vacuum, is the kernel of a Miura operator
  (`Degenerate.fusion_eq_pairField`), and the correlators of such products are the
  functions above (`Degenerate.coeff_expand_pairCorrelator`). Products of fields and
  operators, applied to the vacuum, intertwine two actions of the algebra of M2 branes
  (`Degenerate.leftHom_junction`), which acts on functions of any number of points with
  values in a module (`W1Infinity.Yangian.Particles`).
* The correlators also determine the modules that degenerate fields generate, up to null
  vectors. A degenerate field creates a highest weight vector from the vacuum
  (`Degenerate.IsEndVector.exists_isHighestWeight`), and its weights for the currents of
  another kind are given in closed form (`Degenerate.IsEndVector.act_miuraField_left`,
  `Degenerate.IsEndVector.act_miuraField_right`). An irreducible highest weight module is
  determined by one four-point function with a pair for which $1+\lambda$ is not one of the
  numbers $0,1,2,\ldots$ (`W1Inf.IsHighestWeight.exists_linearEquiv_of_fourPoint`). It is the
  module of a degenerate field of another kind if and only if this function is the linear
  function of the cross ratio that belongs to two pairs of these kinds
  (`W1Inf.IsHighestWeight.isEndVector_left_iff`,
  `W1Inf.IsHighestWeight.isEndVector_right_iff`). For irrational
  $\varepsilon_2/\varepsilon_1$ the irreducible module of $\varphi^-$ has a basis labelled by
  plane partitions with one box at infinity (`Degenerate.IsEndVector.exists_basis`).
* New general tools are the vertex operators of a current (`VertexAlgebra.VertexOperators`),
  the null vectors of a module and its reconstruction from matrix elements, for every vertex
  algebra (`VertexAlgebra.ModuleRadical`), Laurent series with coefficients in a module and
  symbols of differential operators (`W1Infinity.FormalCalculus`), Taylor expansions as
  homomorphisms of rings (`Correlators.Taylor`) and the hypergeometric series over a
  commutative $\mathbb Q$-algebra (`Foundation.Hypergeometric`).
* `W1Infinity.Correlators.Rational` proves that vacuum correlators in a graded
  vertex algebra are polynomials in the $1/(x_i-x_j)$, if no vector has negative
  weight and only the vacuum has weight zero. `Correlators.Insertion` moves a
  contour integral from one point to the others.
* Four statements on $L_0$ and on homomorphisms that preserve the stress tensor have
  moved from `KacDeterminant.Factorization` to the new module `StressWeights`. The
  definitions `coeffFam` and `NonPos` and the theorem `NonPos.ext` have moved from
  `Correlators.Pseudo` to `Operators.NonPositive`. The theorem
  `VertexModule.exists_linearEquiv_of_ker_eq` has moved from `Boxes.LegType` to
  `VertexAlgebra.Submodule`, and `oneLeg` and `mem_legs_oneLeg` have moved from
  `Boxes.LegValues` to `Boxes.Asymptotics`. Their names and hypotheses are the same, and
  the old modules import the new ones.
* Eight general facts on iterated commutators have moved from the shifted Yangian to
  `Yangian.Commutator`. These names have changed: they no longer contain `Shifted`, for
  example `Yangian.adIter_mul`.

## 0.1.0 (2026-12-28)

This is the first public version. The library contains

* the vertex algebra $W_{1+\infty}$ over commutative $\mathbb Q$-algebras,
  constructed from Miura operators by interpolation in the rank, with its
  integral form, coproduct, triality and vacuum correlators,
* the commutant $W_\infty$ of its current, uniqueness theorems for both
  algebras and the comparison with Linshaw's parameters,
* modules of $W_{1+\infty}$ as modules of the affine Yangian of
  $\mathfrak{gl}_1$, the map from the algebra of M2 branes to this Yangian, and
  the classification of the irreducible highest weight modules,
* the factors of the vacuum determinant and the weights with null vectors,
* at irrational parameters, the basis of plane partitions, the ideals of
  $W_{1+\infty}$, the corner algebras in free fields and their modules,
* the corner algebras as Drinfeld–Sokolov and BRST reductions, their
  comparison with the free fields, triality, and modules from line operators
  and spectral flow.

The documentation consists of the following parts.

* Five [guides](README.md#choose-a-starting-point) and a note on
  [zero modes](Guides/ZeroModes.md) introduce the notation and the focused
  imports. The [companion](Companion.md) follows the argument from free fields
  to corners. The [worked examples](WorkedExamples.md) also build as a
  separate Lake client.
* The [reference](Reference.md) has a dictionary of parameters, an index from
  papers to theorems and the
  [sources of the results](Reference.md#where-the-results-come-from).
* [Imports.html](Imports.html) supports searches by mathematical topic,
  selected declarations and module names. Its edges record direct imports.

## Reproducing a result

Record the commit or the release tag along with `lean-toolchain` and
`lake-manifest.json`. This version uses Lean and Mathlib v4.36.0.
Future entries should identify changes to imports, declaration names,
hypotheses, normalizations and dependency versions, with migration
examples when existing proofs need edits.
