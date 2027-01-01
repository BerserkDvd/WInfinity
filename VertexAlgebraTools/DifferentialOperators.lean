module

public import VertexAlgebraTools.DifferentialOperators.ArbitraryExponents
public import VertexAlgebraTools.DifferentialOperators.CalogeroGenerators
public import VertexAlgebraTools.DifferentialOperators.CalogeroHamiltonians
public import VertexAlgebraTools.DifferentialOperators.CalogeroKernels
public import VertexAlgebraTools.DifferentialOperators.CalogeroUniqueness
public import VertexAlgebraTools.DifferentialOperators.Coefficients
public import VertexAlgebraTools.DifferentialOperators.CommutingDerivations
public import VertexAlgebraTools.DifferentialOperators.Composition
public import VertexAlgebraTools.DifferentialOperators.Conjugation
public import VertexAlgebraTools.DifferentialOperators.ExchangeOperators
public import VertexAlgebraTools.DifferentialOperators.FiniteOrder
public import VertexAlgebraTools.DifferentialOperators.FirstOrderFactors
public import VertexAlgebraTools.DifferentialOperators.FirstOrderUniqueness
public import VertexAlgebraTools.DifferentialOperators.FractionalPowers
public import VertexAlgebraTools.DifferentialOperators.InverseDifferenceDerivatives
public import VertexAlgebraTools.DifferentialOperators.IteratedDerivations
public import VertexAlgebraTools.DifferentialOperators.MatrixComposition
public import VertexAlgebraTools.DifferentialOperators.MatrixKernels
public import VertexAlgebraTools.DifferentialOperators.MatrixOperators
public import VertexAlgebraTools.DifferentialOperators.MatrixPairs
public import VertexAlgebraTools.DifferentialOperators.MatrixUniqueness
public import VertexAlgebraTools.DifferentialOperators.ModuleAction
public import VertexAlgebraTools.DifferentialOperators.ModuleSymbols
public import VertexAlgebraTools.DifferentialOperators.ModuleTranspose
public import VertexAlgebraTools.DifferentialOperators.Monicity
public import VertexAlgebraTools.DifferentialOperators.NonPositive
public import VertexAlgebraTools.DifferentialOperators.OperatorPowers
public import VertexAlgebraTools.DifferentialOperators.PairDerivatives
public import VertexAlgebraTools.DifferentialOperators.PseudoDifferential
public import VertexAlgebraTools.DifferentialOperators.SeriesOperators
public import VertexAlgebraTools.DifferentialOperators.SeveralPoints
public import VertexAlgebraTools.DifferentialOperators.SignedMatrices
public import VertexAlgebraTools.DifferentialOperators.SignedPermutations
public import VertexAlgebraTools.DifferentialOperators.SpinHamiltonians
public import VertexAlgebraTools.DifferentialOperators.SpinKinds
public import VertexAlgebraTools.DifferentialOperators.SpinMatrices
public import VertexAlgebraTools.DifferentialOperators.SymbolProduct
public import VertexAlgebraTools.DifferentialOperators.SymbolTwist
public import VertexAlgebraTools.DifferentialOperators.Symbols
public import VertexAlgebraTools.DifferentialOperators.TaylorExpansion
public import VertexAlgebraTools.DifferentialOperators.TwoKinds
public import VertexAlgebraTools.DifferentialOperators.TwoPairs
public import VertexAlgebraTools.DifferentialOperators.TwoSpinPairs

/-!
# Pseudo-differential operators and Calogero Hamiltonians

How does one compose differential operators in `n` variables with negative or arbitrary powers of the derivatives, and
which of these operators commute with a Calogero Hamiltonian? The base ring `𝕜` is a commutative `ℚ`-algebra.

**Definitions.**
* `CommDerivFamily 𝕜 n R` (`CommutingDerivations`): commuting derivations `∂₁, …, ∂ₙ` of an associative algebra `R`,
  for example of functions or of matrices of functions, with the Leibniz rule for products of powers of the `∂ᵢ`.
* `PsiDS D` (`PseudoDifferential`), for such a family `D`: the operators `F = ∑_α f_α ξ^α`, `α ∈ ℤⁿ`, where `ξᵣ` is
  the formal derivative and the coefficients `f_α ∈ R` stand on the left. The orders `α₁ + ⋯ + αₙ` are bounded above,
  with finitely many terms of each order. The coefficient of `ξ^α` is `PsiDS.coeffMono F α`, and the order is
  `PsiDS.ordTot F`. With the rule `ξᵣ f = f ξᵣ + ∂ᵣ(f)` these operators form an associative algebra (`Composition`).
  For commutative `R` and operators of the orders `d`, `d'` the part of order `d + d' - 1` of the commutator is the
  Poisson bracket of the leading parts (`PsiDS.leadingSymbol_comm`).
* `MultivarPsiDO n 𝕜` (`SeveralPoints`): the operators whose coefficients are functions of `n` points with poles only
  at `xᵢ = xⱼ`, in `ConfigRing n 𝕜` (`Series.RationalFunctions`). Here the formal derivatives are written `∂ᵢ`.
* Arbitrary exponents: an operator `A ∂₁^λ₁ ⋯ ∂ₙ^λₙ`, `λᵢ ∈ 𝕜`, is given by `A` and the list `λ`. With the conjugation
  `PsiDS.tauVec λ B = ∂^λ B ∂^{-λ}` (`Conjugation`) the composition is `(A ∂^λ)(B ∂^μ) = A (tauVec λ B) ∂^{λ+μ}`. If
  `A` contains no positive powers of the derivatives (`NonPos A`), its coefficient at `∂^{-s}`, `s ∈ ℕⁿ`, is
  `coeffFam A s` (`NonPositive`), and `Calogero.ofFam` is the operator with given coefficients (`ArbitraryExponents`).
* `Calogero.hamiltonian e c` (`CalogeroHamiltonians`): `H = ∑ᵢ eᵢ ∂ᵢ² - ∑_{i≠j} cᵢⱼ (xᵢ - xⱼ)⁻²`, summed over ordered
  pairs (`Calogero.calogero n c` if `eᵢ = 1`, `cᵢⱼ = c`). `Calogero.CommutesWith H λ A`: `A ∂^λ` commutes with `H`.
* `calogeroAlgebra e w c` (`CalogeroGenerators`): the algebra of differential operators that is generated by a
  Calogero Hamiltonian and by the functions `∑ᵢ wᵢ xᵢᵐ`, `m ≥ 0`.

**Theorems.**
* `Calogero.commutesWith_hamiltonian_iff` (`CalogeroHamiltonians`): if `NonPos A`, then `A ∂^λ` commutes with `H` if
  and only if the coefficients of `A` satisfy a system of differential equations.
* `Calogero.eq_of_commutesWith` (`CalogeroUniqueness`): **if all `eᵢ` are invertible, for given exponents at most one
  normalized operator commutes with `H`.** Normalized (`Calogero.IsNormalized`) means that `NonPos A` holds and that
  the coefficient at `∂^{-s}` is a homogeneous polynomial of degree `s₁ + ⋯ + sₙ` in the `1/(xᵢ - xⱼ)`, and `1` for
  `s = 0`. When such an operator exists is not discussed in this library.
* `Calogero.commutesWith_ofFam_iff` (`CalogeroKernels`): for the integral kernel `G(x, x')` of `A ∂^λ` the condition
  is `H_x G = H_{x'} G`, if all numbers `1 + λᵢ - m`, `m = 0, 1, 2, …`, are invertible.
* `PsiDS.fractionalPow` (`FractionalPowers`): the powers `P^λ`, `λ ∈ 𝕜`, of an operator `P = ξ₁ ⋯ ξₙ + ⋯` (see
  `Monicity`), with `P^a P^b = P^{a+b}`. `taylorHom` (`TaylorExpansion`): the homomorphism of rings `f(x) ↦ f(x + u)`.

**Matrices of operators** `A ∂^λ` (`MatrixCommutesWith H λ A` in `MatrixOperators`, `IsNormalizedMatrix`).
* `eq_of_matrixCommutesWith` (`MatrixUniqueness`): the uniqueness theorem for `matrixSecondOrder e W = ∑ᵢ eᵢ ∂ᵢ² - W`
  with any matrix `W` of functions.
* `MatrixComposition`: the composition of two normalized matrices that commute with `H` is again normalized and commutes
  with `H` (`IsNormalizedMatrix.comp`, `MatrixCommutesWith.comp`). The coefficients of the `N`-fold composition of a
  normalized matrix with itself are polynomials in `N`, by the binomial theorem
  (`IsNormalizedMatrix.coeffFam_leftComposition_pow`).
* `IsPowerFamily` (`OperatorPowers`): normalized matrices `A c` for all numbers `c`, whose composition adds the
  parameters and whose coefficients are polynomials in the parameter. Then `A (x c)` is the power of `A c` with the
  exponent `x`, given by a binomial series that is finite for every coefficient (`IsPowerFamily.coeffFam_mul`).
* `matrixCommutesWith_ofFam_iff` (`MatrixKernels`): for the kernel the condition is `H_x G = G H_{x'}`, where `H_{x'}`
  acts on the columns; also for operators of first order. `MatrixPairs`: the kernel of an operator
  (`kernelMatrix`), which determines it, and uniqueness for kernels.
* `kindCalogero m ε s` (`TwoKinds`): the spin Calogero Hamiltonian for `n` particles with the kinetic terms `mᵢ ∂ᵢ²`
  and with spins in `𝕜^K` or in the dual space. (So `2mᵢ` is the inverse mass of the particle `i`. For brevity the
  files call `mᵢ` its mass.) The interaction is `ε²/mᵢ + εPᵢⱼ` for equal spins, where `Pᵢⱼ` exchanges the spins, and
  `-εPᵢⱼᵗ` for dual ones. It commutes with operators of first order (`twoKindCharge`), if particles with equal spins
  have the same `mᵢ`, and if `mᵢ + mⱼ + Kε = 0` for dual spins. For `K ≥ 2` these determine a normalized matrix
  (`eq_of_twoKindCharge`), and the equation with the Hamiltonian follows from them
  (`MatrixCommutesWith.twoKindCalogero`).
* *Even and odd matrix indices.* `SpinHamiltonians` and `SpinKinds` prove that `H` commutes with the operators of first
  order for all interactions `Ωᵢⱼ` with the commutators of an invariant of two spins (`IsInvariantPairing`). So this
  holds also for representations of the Lie superalgebra `𝔤𝔩(K₁|K₂)` (`IsSuperSpinSystem`), with `K₁ - K₂` in the place
  of `K`. `SpinMatrices` contains the matrices with their signs (`superSpinUnit`). For equal spins the interaction is
  the graded exchange (`superExchangeAt`), and for dual ones a contraction with signs (`superContractionAt`).
  `TwoKinds`: with `superKindCalogero` and `superTwoKindCharge` in the place of `kindCalogero` and `twoKindCharge` the
  two theorems hold for all parities and at least two indices (`eq_of_superTwoKindCharge`,
  `MatrixCommutesWith.superTwoKindCalogero`). If there are only one even and one odd index, the anticommutator of the
  two operators of first order is a multiple of the Hamiltonian (`superTwoKindCharge_anticommutator`).
  `SignedMatrices`: a matrix that acts at one point, from the left or from the right, on products of even and odd
  entries in the order of the points (`orderSign_mul_superSiteMatrix_mul`, `orderSign_mul_mul_superSiteMatrix`).
  `SignedPermutations`: the matrices of permutations of the points with the graded sign (`superPermMatrix`). An equation
  that contains the matrix indices only through permutations of the points holds for all numbers of even and odd
  indices, if it holds for sufficiently many even ones (`superPermRep_rowElement_comm`).
  `ExchangeOperators` applies this to operators with exchange interactions: the normalized matrix that commutes with
  such an operator is known for all even and odd indices, if it is known for `n` even ones
  (`matrixCommutesWith_rowElement`), for example for the spin Calogero Hamiltonian of particles of one kind
  (`superKindCalogero_rowElement`).
* `isMatrixPairSolution_two_same`, `isMatrixPairSolution_two_ne` (`TwoSpinPairs`): for two pairs of points the solutions
  are hypergeometric functions, and for dual spins linear functions, of the cross ratio. For even and odd indices:
  `isMatrixPairSolution_superTwo_same`, `isMatrixPairSolution_superTwo_ne`. Without spin: `TwoPairs`.

**One variable.** Operators of finite order with coefficients in a module `M` act on functions with values in `N`, for
a bilinear map `M × N → L`: from the left in `ModuleAction` (`FormalCalculus.symbolApply`), from the right in
`ModuleTranspose` (`FormalCalculus.transposeApply`). `ModuleSymbols`: products with operators on the coefficients.
`FiniteOrder`: for operators of finite order each coefficient of the result is a finite sum with bounds that hold for
all operators and functions at the same time, and the rules for matrices of such operators.

Begin with `PseudoDifferential`, `Composition` and `CalogeroHamiltonians`. Tools: `IteratedDerivations`, `Symbols`,
`SymbolProduct`, `SymbolTwist`, `Coefficients`, `PairDerivatives`, `InverseDifferenceDerivatives`, `FirstOrderFactors`,
and `SeriesOperators` (a differential operator is determined by its action on the expansions of functions,
`ActsAs.unique`).
For matrices: `SpinMatrices`, `SpinKinds` and `SpinHamiltonians` (matrix units in tensor products),
`FirstOrderUniqueness`.

**In other directories.** Functions of `n` points: `Series`. A single derivation: `Algebra.Derivations`. Operators
whose coefficients are fields of a vertex algebra: `Correlators.OperatorComposition`. A Ward identity that is sufficient
for a matrix of operators to commute with an operator of first order: `Correlators.WardOperators`.

**Sources.** The algebra of operators: for one variable I. Schur (1905), see A. N. Parshin, arXiv:math/9911098, Section
1; for symbols with several commuting derivations A. Connes, arXiv:hep-th/0101093, Proposition 8, see (7.9) of H. Ha, G.
Lee and R. Ponge, arXiv:1803.03580v3. Arbitrary exponents and powers: J. M. Figueroa-O'Farrill, J. Mas and E. Ramos,
arXiv:hep-th/9207092v3, Section 2; D. Gaiotto, M. Rapčák and Y. Zhou, arXiv:2309.16929v3, Section 4.1. The Hamiltonian:
F. Calogero, J. Math. Phys. 12 (1971), 419. Uniqueness for differential operators: P. Etingof and V. Ginzburg,
arXiv:math/0011114v6, Section 1, before Theorem 1.17, and Proposition 14.5. Particles with spin: the Hamiltonian is in
Z. N. C. Ha and F. D. M. Haldane, arXiv:cond-mat/9204017v1, (2.1), and in J. A. Minahan and A. P. Polychronakos,
arXiv:hep-th/9206046v1, (11), and the operators of first order are in D. Bernard, M. Gaudin, F. D. M. Haldane and V.
Pasquier, arXiv:hep-th/9301084, (2.6), with trigonometric functions, and in D. Bernard, K. Hikami and M. Wadati,
arXiv:hep-th/9412194v1, (5); see also K. Hikami and M. Wadati, J. Phys. Soc. Jpn. 62 (1993) 4203. For even and odd
indices and one kind of particles see C. Ahn and W. M. Koo, arXiv:hep-th/9505060, Section 4, and for the rational model
G. Ju, S. Wang and K. Wu, arXiv:q-alg/9710005, (2.1), (2.9) and (3.8). That only the relations of the exchanges matter
is observed by B. Basu-Mallick, arXiv:hep-th/9602107, section 1. For two kinds of particles see M. Feigin, M. Vasilev
and M. Vrabec, arXiv:2509.14099v2, (3.12), and Gaiotto, Rapčák and Zhou, (2.23), (2.33) and Proposition 5.0.2. Two
pairs of points: D. Gaiotto and K. Zeng, arXiv:2603.08783v2, (3.29)–(3.31); with spin V. G. Knizhnik and A. B.
Zamolodchikov, Nucl. Phys. B 247 (1984), 83–103, see E. Kiritsis and V. Niarchos, arXiv:1011.5900v3, (4.22) and
(4.23).
-/
