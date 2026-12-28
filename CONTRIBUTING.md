# Contributing to WInfinity

## Reporting an error or a missing credit

This needs no Lean. Please open an
[issue](https://github.com/DGaiotto/WInfinity/issues) if a Lean statement does not
say what its comment or a guide says, if a definition differs from the literature,
or if a result is credited to the wrong people or to nobody. Name the passage
and, if you can, the paper.

## Proposing a change

A useful change can be a smaller import, a clearer hypothesis, a proof
of a special case or an example that explains how two constructions meet.
Describe the mathematical question and the declarations it affects.

## Writing a theorem

* Use the weakest hypotheses the proof needs. State when a parameter
  must be a unit, when you need a field and when its algebraic closure
  matters. Define a conjecture as a documented proposition and name any
  conditional result accordingly. Leave open problems explicit.
* Use Mathlib naming conventions. Match the namespace and parameter
  order of neighboring theorems. Mark local helper lemmas `private`.
  A change to a public name or import should explain how callers migrate.
* Put a mathematical summary and proof idea in the module docstring.
  Document public definitions and main results. Give authors, an arXiv
  identifier and a section or theorem for a comparison with the literature.
  Explain the change of notation, including mode indices and signs. Add
  a new source to the [table of sources](Reference.md#where-the-results-come-from).
* Import the smallest module providing the result. Use `public import`
  for the interface and ordinary `import` for proof tools. Follow the
  module layout of [Current](W1Infinity/VertexAlgebra/Current.lean).
  Add each library module to [the umbrella](W1Infinity.lean).
* Use `W1Inf.gen`, `W1Inf.map` and `W1Inf.toFock` for applications.
  Keep interpolation and normalization details in the construction.
  A result about configurations alone should remain usable without
  importing the vertex action or the reductions.

## Checking a change

First build the affected module, for example
`lake build --wfail W1Infinity.VertexAlgebra.Current`. Then run the
[full checks](README.md#check-the-full-library) with the pinned toolchain and lockfile.
Avoid `sorry`, extra axioms, `native_decide` and options that suppress
warnings. Add a focused example when a public interface changes. Start
each Lean block with its own import and use a lowercase `lean` fence.
[The checker](check_examples.py) sends each block to a separate Lean process.

For a new link to a declaration in the [reference](Reference.md), link the
same declaration and source line in the [companion](Companion.md). The checker
verifies both links and asks Lean to resolve the name. The downstream
check reads the [client configuration and proof](README.md#use-winfinity-in-another-project)
directly from the README.

The [import explorer](Imports.html) is a generated file. The script that
makes it is not part of this package, so leave the file unchanged in a
contribution. Its graph can lag behind the sources.

Contributions are covered by the [Apache License 2.0](LICENSE).
