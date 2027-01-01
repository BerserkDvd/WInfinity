module

public import VertexAlgebraTools.Algebra.BasisDescent
public import VertexAlgebraTools.Algebra.Binomials
public import VertexAlgebraTools.Algebra.ConstantMatrices
public import VertexAlgebraTools.Algebra.CurrentWords
public import VertexAlgebraTools.Algebra.Derivations
public import VertexAlgebraTools.Algebra.Determinants
public import VertexAlgebraTools.Algebra.DiamondLemma
public import VertexAlgebraTools.Algebra.DirectFamilies
public import VertexAlgebraTools.Algebra.DoubleCommutant
public import VertexAlgebraTools.Algebra.DualNumbers
public import VertexAlgebraTools.Algebra.Eigenvectors
public import VertexAlgebraTools.Algebra.FiniteSums
public import VertexAlgebraTools.Algebra.FiniteTotal
public import VertexAlgebraTools.Algebra.IndexSigns
public import VertexAlgebraTools.Algebra.IndexedBasis
public import VertexAlgebraTools.Algebra.IteratedCommutators
public import VertexAlgebraTools.Algebra.JointEigenbases
public import VertexAlgebraTools.Algebra.LocallyFiniteOperators
public import VertexAlgebraTools.Algebra.LocallyFiniteSums
public import VertexAlgebraTools.Algebra.MatrixActions
public import VertexAlgebraTools.Algebra.MonicDivision
public import VertexAlgebraTools.Algebra.MultiIndices
public import VertexAlgebraTools.Algebra.Multisets
public import VertexAlgebraTools.Algebra.OperatorFamilies
public import VertexAlgebraTools.Algebra.PassingSigns
public import VertexAlgebraTools.Algebra.PolynomialDerivatives
public import VertexAlgebraTools.Algebra.PolynomialFamily
public import VertexAlgebraTools.Algebra.PolynomialFunctions
public import VertexAlgebraTools.Algebra.RationalScalars
public import VertexAlgebraTools.Algebra.ScalarCopies
public import VertexAlgebraTools.Algebra.SignsAndSums
public import VertexAlgebraTools.Algebra.SpanDescent
public import VertexAlgebraTools.Algebra.StableRange
public import VertexAlgebraTools.Algebra.SumsAndBinomials
public import VertexAlgebraTools.Algebra.Supertraces
public import VertexAlgebraTools.Algebra.TensorCoordinates
public import VertexAlgebraTools.Algebra.TensorFamilies
public import VertexAlgebraTools.Algebra.UnipotentPowers
public import VertexAlgebraTools.Algebra.WeightSeries
public import VertexAlgebraTools.Algebra.YoungDiagrams

/-!
# Algebra and combinatorics: signs, sums, binomials, eigenvectors, tensors, Young diagrams

How does the library write signs, finite sums and binomials, and which statements on operators, polynomials, tensors
and Young diagrams does it have? No vertex algebra occurs in this directory. Almost every file can be read alone.

**The notation in the axioms of a vertex algebra.** The base ring `𝕜` is a commutative `ℚ`-algebra.
* `SignsAndSums`: the parities `Parity`, the sign `(-1)^{pq}` for two parities (`Parity.koszulSign 𝕜 p q`), the sign
  `(-1)ᵏ` of an integer (`intSign 𝕜 k`), and the sum `finiteSum f = f(0) + f(1) + ⋯` of a sequence that vanishes from
  some index on. For every other sequence it is zero, so rules such as `finiteSum_add` have this condition.
* `IndexSigns`: for a set of even and odd indices, the sign `(-1)^{|a|}` of an index (`sgn`), the sign of three
  indices in the operator products of matrices of fields (`triSign`) and the sign of the transposition of such matrices
  (`transposeSign`), the superdimension (`sdim`), and the numbers of the even and odd indices.
* `Supertraces`: matrices with even and odd indices, with entries in a ring or a module: contracted indices, supertraces
  (`supertrace`, `supertrace_swap`), and the product with a constant matrix with signs (`superMulConst`).
* `PassingSigns`: signs for a line of even and odd objects at the points `0, …, n-1`: for an operator that passes the
  objects at the points after `i` (`passSign`) or those between two points (`betweenSign`), and for the tensor product
  of `n` matrices (`orderSign`).
* `Binomials`: the binomial coefficient `a(a-1)⋯(a-r+1)/r!` of an element `a ∈ 𝕜` (`genChoose a r`) and of an operator
  (`genChooseR a r`), the number `1/r!` (`invFact 𝕜 r`), and the identity of Chu and Vandermonde (`genChoose_add`).
* `SumsAndBinomials`: further rules, sums over the pairs with `i + j = n` (`sum_antidiagonal_assoc`), and the falling
  factorials `[x]ₖ = x(x-1)⋯(x-k+1)` (`descPoch`). `MultiIndices`: binomial coefficients in several variables.
  `RationalScalars`: the numbers `1/n` (`ratInv`). `FiniteSums`: the sums `∑ᶠ` of Mathlib over `ℕ`, `ℤ` and `ℕ × ℕ`.

**Operators on a vector space** over a field; the dimension can be infinite.
* `Eigenvectors`: joint eigenvectors of operators `ψ₀, ψ₁, …` with different sequences of eigenvalues are linearly
  independent (`linearIndepOn_of_eigenvalues`). `JointEigenbases`: if a space has a basis of such vectors, every
  stable subspace is spanned by elements of the basis (`JointEigenbasis.eq_span_of_basis`). A stable subspace of a sum
  of joint eigenspaces is the sum of its intersections with them (`le_iSup_inf_of_le` in `Eigenvectors`).
* `LocallyFiniteOperators`: the vectors that are annihilated by a nonzero polynomial of an operator
  (`locallyFinitePart`). `LocallyFiniteSums`: infinite sums of operators with finitely many terms on every vector
  (`IsLocallyFinite`, `locSum`), their linearity and their commutators.
* `OperatorFamilies`: operators with relations `e_x e_y = c_xy e_y e_x + ∑_z (l_xy)_z e_z`, as in a representation of
  a Lie superalgebra. Irreducible families with the same relations are isomorphic if they have highest vectors with
  the same eigenvalues, to which the lowering operators do not lead back (`SatisfiesRelations.exists_equiv`).
* `MatrixActions`: operators that act on finitely many vectors `w_f` by matrices (`ActsByMatrices`). If these matrices
  generate the algebra of all matrices, and the `w_f` are not all zero, then the `w_f` are linearly independent
  (`ActsByMatrices.linearIndependent`), and their span has no stable subspaces except `0` and itself. Schur's lemma
  holds for the operators on this span (`ActsByMatrices.exists_smul_of_commute`).
* `ConstantMatrices`: the Kronecker symbol (`dl`), the products of matrices of numbers with matrices whose entries are
  elements of a module (`constMul`, `mulConst`), and their traces (`traceMul`). A matrix with entries in a module that
  commutes with the matrices of an irreducible representation of `𝔤𝔩(I)` is a multiple of the identity matrix
  (`IsIrreducibleSpin.eq_scalarMat`).
* `DoubleCommutant`: a matrix that commutes with the commutant of a finite group of matrices is a combination of
  elements of the group, in characteristic zero (`exists_eq_sum_of_double_commutant`).

**Rings, polynomials, tensors, words and diagrams.**
* `Derivations`: linear derivations of an algebra that need not be commutative (`AlgDeriv`). `DualNumbers`: the ring
  `R[ε]`, `ε² = 0`. `IteratedCommutators`: `adIter x m y = [x, … [x, y] …]`. `UnipotentPowers`: the power `D^λ`,
  `λ ∈ 𝕜`, of an operator `D` on families `(G_s)`, `s ∈ ℕⁿ`, if `D - 1` raises the total index `∑ᵢ sᵢ`.
* `PolynomialFunctions`: polynomial functions on `𝕜` that agree at all natural numbers are equal
  (`IsPolyFun.eq_of_nat`). `PolynomialDerivatives`: a criterion for the algebraic independence of polynomials
  and all their derivatives (`algebraicIndependent_derivatives`). `MonicDivision`: cancellation of factors over `ℚ`.
* `TensorFamilies`: over a field, a tensor in `V ⊗ W` is in `S ⊗ T` if its contractions with linear forms on `W` are
  in `S` and those with linear forms on `V` in `T` (`exists_mapIncl_eq`). `TensorCoordinates`: components for a basis.
* `Determinants`: over a domain, a separating set of linear forms has a nonzero maximal minor (`exists_det_ne_zero`).
* `DiamondLemma`: confluent rewriting rules for pairs of letters (`RewritingRules.normal_good`). `Multisets`: the
  generating function of the multisets of letters with positive weights (`mk_ncard_multisetsIn_mul_prod`), also if some
  letters, for example the odd ones, occur at most once (`mk_ncard_nodup_mul_prod`).
* `WeightSeries`: the generating function of the numbers of elements of each weight in a set with weights
  (`weightSeries`), and its product formula for pairs (`weightSeries_prod`).
* `YoungDiagrams`: the diagram without its first `m` rows and `n` columns (`innerPart μ m n`), the other cells
  (`outerPart μ m n`), horizontal strips (`IsHorizontalStrip`). Cells are pairs `(row, column)`, from zero on.

**Bases, spans and scalar extensions.**
* `BasisDescent`, `SpanDescent`: let `S` be a faithfully flat `R`-algebra. Vectors `v_i` of an `R`-module `M` are a
  basis of `M` if the `1 ⊗ v_i` are a basis of `S ⊗ M` (`basis_of_baseChange`). A submodule of `M` is equal to `M` if
  its image spans `S ⊗ M` (`eq_top_of_span_extension`).
* `ScalarCopies`: if `S` is free over `R` with a basis `(b_i)`, a product of copies of `M`, one for each `b_i`, is a
  module over `S`, because it is the space of the `R`-linear maps from `S` to `M` (`ScalarCopies.moduleOfBasis`).
* `DirectFamilies`, `IndexedBasis`: finite families of subspaces of a finite-dimensional space whose sum is direct
  (`DirectOn`); when the union of two or three such families is again one (`DirectOn.union`, `DirectOn.three`); a
  basis of the sum that contains a basis of the sum of every subfamily (`DirectOn.basis`).
* `PolynomialFamily`: families of vectors that depend polynomially on a parameter in a field. If such a family
  vanishes for infinitely many values of the parameter, it is zero (`PolynomialFamily.vanishes`).
* `StableRange`: a representation on `N` restricts to `M` along an injective map `M → N` with stable image
  (`action_of_range`). `FiniteTotal`: sums of families of natural numbers with finitely many nonzero terms.
* `CurrentWords`: linear independence of ordered words in elements `x_a` of an algebra. The assumption is that for
  every letter `a`, except one letter `z`, some element commutes with all other letters and has a nonzero number as
  its commutator with `x_a`, and that the powers of `x_z` are linearly independent (`detectCurrentWords`).

Begin with `SignsAndSums` and `Binomials`, which the definition of a vertex algebra uses. The other files are tools.

**In other directories.** Laurent series: `Series`. Commuting derivations: `DifferentialOperators`. Supercommuting
variables: `LeadingTerms`. Tensors with signs: `FreePairs.SignedTensors`. Hafnians: `Correlators.Hafnians`. Readings
of diagrams: `Representations.DiagramReadings`. Comparison with Mathlib: `Basic.MathlibComparison`.

**Sources.** The identity of Chu and Vandermonde and its history: A. D. Sokal, arXiv:1804.08919, Section 1. The diamond
lemma is Theorem 1.2 of G. M. Bergman, Adv. Math. 29 (1978), 178; here the rules replace words of two letters. The
double commutant theorem: P. Etingof et al., arXiv:0901.0827v5, Theorem 4.54. The criterion for algebraic independence
uses linear parts at a point, as M. Raïs and P. Tauvel, J. Reine Angew. Math. 425 (1992), 123, Section III. Irreducible
families are compared by the argument for irreducible representations with the same highest weight, see B. C. Hall,
arXiv:math-ph/0005032, Proposition 6.17.
-/
