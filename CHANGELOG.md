# Changes

## 0.1.0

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
