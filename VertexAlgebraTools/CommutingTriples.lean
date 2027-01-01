module

public import VertexAlgebraTools.CommutingTriples.FiniteCharacters
public import VertexAlgebraTools.CommutingTriples.NilpotentTriple
public import VertexAlgebraTools.CommutingTriples.PairedNullity
public import VertexAlgebraTools.CommutingTriples.TripleArrays
public import VertexAlgebraTools.CommutingTriples.TripleBlocks
public import VertexAlgebraTools.CommutingTriples.TripleCounts
public import VertexAlgebraTools.CommutingTriples.TripleCurl
public import VertexAlgebraTools.CommutingTriples.TripleDuality
public import VertexAlgebraTools.CommutingTriples.TripleFrame
public import VertexAlgebraTools.CommutingTriples.TripleGrading
public import VertexAlgebraTools.CommutingTriples.TripleLocalization
public import VertexAlgebraTools.CommutingTriples.TripleOrbits
public import VertexAlgebraTools.CommutingTriples.TriplePower
public import VertexAlgebraTools.CommutingTriples.TripleRows
public import VertexAlgebraTools.CommutingTriples.TripleSubspaces
public import VertexAlgebraTools.CommutingTriples.TripleSystem
public import VertexAlgebraTools.CommutingTriples.TripleTranspose
public import VertexAlgebraTools.CommutingTriples.UpperCounts
public import VertexAlgebraTools.CommutingTriples.WeightProjection

/-!
# Commuting triples over finite fields

Take a square matrix whose entries are numbers times monomials in `x`, `y`, `z`. It presents a module over
`K[x, y, z]`, and so does its transpose. Over a finite field `K` the two modules have the same number of quotients of
dimension `n` on which `x`, `y`, `z` are nilpotent. In the files a quotient is described by its dual space, a space of
linear forms that is stable under three commuting nilpotent operators. No vertex algebra occurs in this directory.

**Definitions.**
* `Triples.Rep K V` (`NilpotentTriple`): three commuting nilpotent endomorphisms of `V`. `Rep.dual` is the transposed
  triple on the dual space. `Triples.Maps X Y`: the linear maps that intertwine two triples of operators.
* `Triples.Spaces Y n` (`TripleSubspaces`): the subspaces of dimension `n` that are stable under the triple `Y`.
* `Triples.System K G H` (`TripleSystem`): a matrix with the rows `H` and the columns `G` whose entries are numbers
  `c_ij` times monomials with the exponents `p_ij ∈ ℕ³`. `System.trans` is the transposed matrix.
* `System.arrays D m` (`TripleArrays`): the families of functions `a_j : ℕ³ → K`, `j ∈ G`, that vanish outside the
  cube `{0, …, m - 1}³` and satisfy `∑_j c_ij a_j(u + p_ij) = 0` for all rows `i` and all `u ∈ ℕ³`. These are the
  linear forms on the module with the generators `G` and the relations `H` that vanish on the multiples of `xᵐ`, `yᵐ`
  and `zᵐ`. The three shifts act on them as a commuting nilpotent triple (`System.target`).

**Theorem** (`System.count_transpose` in `TripleTranspose`). Let `K` be finite and let the matrix be square. For
`n ≤ m` the arrays of the matrix and those of its transpose have the same number of stable subspaces of dimension `n`.

**The steps.**
* `TripleTranspose`: the intertwiners from a triple `T` of dimension at most `m` to the arrays are the solutions of
  the system in the linear forms on the space of `T` (`System.originEquiv`). So there are as many of them as
  intertwiners from the transpose of `T` to the arrays of the transposed matrix (`System.dual_counts`, by rank and
  nullity: `System.eval_nullity` in `TripleSystem`, `paired_nullity` in `PairedNullity`).
* `TripleCounts`: two triples with this property (`DualCounts`) have the same number of stable subspaces of dimension
  `n` (`DualCounts.spaces`). For the proof one counts injective intertwiners (`TripleSubspaces`). An intertwiner is
  injective if no vector except zero is annihilated by it and by the three operators of its source (`TripleFrame`).
  The intertwiners that annihilate a given subspace together with these operators are counted in block form
  (`TripleBlocks`, `TripleRows`, `TripleDuality`). Here one uses that the equations for the upper right blocks have as
  many solutions for the transposed triple (`curl_dual` in `TripleCurl`). Counts above each element of a finite
  partially ordered set determine the counts at the elements (`UpperCounts`).
* `TriplePower`: monomials in the three operators.

**Graded subspaces** (`TripleGrading`, `TripleLocalization`). Let the rows and columns have degrees in `ℤ^I` for which
all equations are homogeneous (`System.Grading`). If the finite field `K` contains a root of unity of prime order `p`,
and if `p` is larger than the differences of the degrees in the cubes, the numbers of graded stable subspaces of
dimension `n ≤ m` for the matrix and for its transpose are congruent modulo `p` (`Grading.transpose_mod`). Tools:
`TripleOrbits` (fixed points of a `p`-group), `FiniteCharacters` and `WeightProjection` (the graded subspaces are
those that are stable under diagonal operators). That the graded numbers are equal is not proved here.

**Sources.** For a torsion free sheaf `F` of rank `r` and homological dimension at most one on a smooth projective
threefold A. Gholampour and M. Kool, arXiv:1706.05246, Theorem 1.1, compare the Euler characteristics of the Quot
schemes of `F` and of `Ext¹(F, O)`; for ideal sheaves of curves this is due to J. Stoppa and R. P. Thomas,
arXiv:0903.1444. A presentation of `F` by `a + r` generators and `a` relations gives a square matrix if one adds `r`
rows of zeros. The arrays are Macaulay's inverse systems; for modules see J. Jelisiejew and K. Šivic,
arXiv:2106.13137, Section 4.1, and Sections 3.2 and 3.5 there for commuting matrices with a basis and for transposes.
-/
