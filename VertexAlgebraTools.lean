module

public import VertexAlgebraTools.AffineAlgebras
public import VertexAlgebraTools.Algebra
public import VertexAlgebraTools.BRST
public import VertexAlgebraTools.Basic
public import VertexAlgebraTools.CommutingTriples
public import VertexAlgebraTools.Conformal
public import VertexAlgebraTools.Constructions
public import VertexAlgebraTools.Correlators
public import VertexAlgebraTools.DifferentialOperators
public import VertexAlgebraTools.FreeBosons
public import VertexAlgebraTools.FreePairs
public import VertexAlgebraTools.GeneralLinear
public import VertexAlgebraTools.IndexCalculus
public import VertexAlgebraTools.Induction
public import VertexAlgebraTools.LeadingTerms
public import VertexAlgebraTools.LinearAlgebra
public import VertexAlgebraTools.ModeLocalization
public import VertexAlgebraTools.Modules
public import VertexAlgebraTools.MultiplicitySpaces
public import VertexAlgebraTools.OperatorProducts
public import VertexAlgebraTools.PlanePartitions
public import VertexAlgebraTools.Representations
public import VertexAlgebraTools.Series
public import VertexAlgebraTools.SimpleQuotients
public import VertexAlgebraTools.WeylModules

/-!
# General tools for vertex algebras

This library contains definitions and theorems on vertex algebras and vertex superalgebras that do not belong to one
particular algebra: constructions, algebras that are given by operator products, simple quotients, correlators, affine
algebras, free fields, modules, BRST cohomology, and the representations of `𝔤𝔩(M|L)` that occur in these subjects.

**The definition** (`Basic.Definition`). `VertexSuperAlgebra 𝕜 V` is the structure of a vertex superalgebra on a
module `V` over a commutative `ℚ`-algebra `𝕜`: products `a₍ₙ₎b` for all `n ∈ ℤ`, a vacuum `|0⟩`, a translation
operator `T`, and an even and an odd part of `V`. For given `a` and `b` the products vanish for large `n`, and the
Borcherds identity holds. `VertexAlgebra 𝕜 V` is the case without odd vectors. A grading and a conformal vector are
not part of the definition; they are additional data (`Conformal`).

**Conventions.**
* *Modes.* `prod n a b` is `a₍ₙ₎b`, the coefficient of `z^{-n-1}` in `Y(a,z)b`. The number `n` is not shifted by the
  conformal weight of `a`.
* *Base ring.* It can be a field of characteristic zero, or a ring of parameters such as `ℚ[t]`. Often it is written
  as a named argument, `prod (𝕜 := R) n a b`. The guides say for which theorems it has to be a field. For a field write
  `[Field K] [CharZero K]` in your own files. Mathlib then finds `Algebra ℚ K`, which the theorems need. From
  `[Field K] [Algebra ℚ K]`, the form in this library, Lean does not conclude `2 ≠ 0`; in a proof the line
  `have : CharZero K := algebraRat.charZero K` helps.
* *Parities.* A `VertexAlgebra` is a `VertexSuperAlgebra`, so the statements for vertex superalgebras hold for both. If
  odd vectors change a formula, there are two versions. The one for vertex algebras contains no parities. The one for
  vertex superalgebras has signs such as `(-1)^{|a||b|}`, and often it is for even or odd vectors. The names of these
  versions usually contain "super" or end with "of_homogeneous", and many of their files are called `Super…`. The class
  `AllEven R V` says that a vertex superalgebra has no odd vectors.
* *Operator products.* `Voa D` is the vertex superalgebra of a list `D` of operator products that are linear in the
  generators (`OperatorProducts`). Currents, free fermions, symplectic bosons and ghosts are examples.
* *Names.* The guides write names as they are after `open VertexAlgebraTools VertexSuperAlgebra LinearOPE`. Some
  subjects have in addition a namespace of their own, such as `Calogero`, `IndexCalculus`, `ModeLocalization`.

**The directories** form three groups, and every directory uses only earlier ones. Without vertex algebras: `Algebra`,
`Series`, `LinearAlgebra`, `Induction`, `CommutingTriples`, `PlanePartitions`, `DifferentialOperators`. Vertex algebras and their constructions: from `Basic` to `AffineAlgebras`. Modules,
cohomology and representations: from `Modules` to `MultiplicitySpaces`.

**Import** one file with `import VertexAlgebraTools.OperatorProducts.Basis`, a directory with
`import VertexAlgebraTools.OperatorProducts`, everything with `import VertexAlgebraTools`. The documentation of the
module of a directory is a guide to its files. Begin with the guides of `Basic` and `OperatorProducts`.

* `Algebra`. Algebra and combinatorics: signs, sums, binomials, eigenvectors, tensors, Young diagrams.
* `Series`. Laurent series, rational functions of several points, and generating functions.
* `LinearAlgebra`. Linear tests for words and representations.
* `Induction`. Induction and balanced tensor products.
* `CommutingTriples`. Commuting triples over finite fields.
* `PlanePartitions`. Reverse plane partitions and hooks.
* `DifferentialOperators`. Pseudo-differential operators and Calogero Hamiltonians.
* `Basic`. Vertex superalgebras, fields, homomorphisms, words.
* `Constructions`. Subalgebras, products, tensor products, quotients, change of the base ring.
* `Conformal`. Gradings, energy operators, conformal vectors.
* `FreeBosons`. Free bosons, and a U(1) current in any vertex algebra.
* `OperatorProducts`. The vertex algebra of a list of linear operator products.
* `SimpleQuotients`. Null vectors, ideals and simple quotients.
* `Correlators`. Correlators, Ward identities and reconstruction.
* `LeadingTerms`. Leading terms with respect to a rank.
* `IndexCalculus`. Operator products with sums over matrix indices, checked by computation.
* `AffineAlgebras`. Affine vertex algebras of Lie algebras and superalgebras, and ghosts.
* `Modules`. Modules, spectral flow and vertex operators.
* `WeylModules`. Weyl modules: modules induced from the zero modes.
* `ModeLocalization`. Modules in which a mode is inverted.
* `FreePairs`. Symplectic bosons and free fermions.
* `BRST`. BRST complexes and their cohomology.
* `GeneralLinear`. Currents of gl(M|L) at irrational level.
* `Representations`. Representations of gl(M|L) labelled by Young diagrams.
* `MultiplicitySpaces`. Multiplicity spaces, and BRST reductions by gl(M|L) with coefficients.
-/
