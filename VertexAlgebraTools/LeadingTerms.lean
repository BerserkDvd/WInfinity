module

public import VertexAlgebraTools.LeadingTerms.ClosedVectors
public import VertexAlgebraTools.LeadingTerms.ClosedVectorsShifted
public import VertexAlgebraTools.LeadingTerms.CreationOperators
public import VertexAlgebraTools.LeadingTerms.Degrees
public import VertexAlgebraTools.LeadingTerms.FreeGeneration
public import VertexAlgebraTools.LeadingTerms.GeneratorHomotopies
public import VertexAlgebraTools.LeadingTerms.Homotopies
public import VertexAlgebraTools.LeadingTerms.LinearComplexes
public import VertexAlgebraTools.LeadingTerms.ModeHomotopies
public import VertexAlgebraTools.LeadingTerms.Products
public import VertexAlgebraTools.LeadingTerms.Ranks
public import VertexAlgebraTools.LeadingTerms.RelativeLeadingParts
public import VertexAlgebraTools.LeadingTerms.RelativeRanks
public import VertexAlgebraTools.LeadingTerms.SuperFreeGeneration
public import VertexAlgebraTools.LeadingTerms.SymbolAlgebra
public import VertexAlgebraTools.LeadingTerms.Symbols

/-!
# Leading terms with respect to a rank

Let `Voa D` be the vertex superalgebra of a list `D` of linear operator products (see `OperatorProducts`). How does
one prove that given vectors generate a subalgebra freely, that a homomorphism is injective, or that a differential on
`Voa D` has no cohomology? In this directory one gives every generator a rank and compares leading terms. Up to terms
of lower rank the creation operators supercommute, so the leading term of a vector is a polynomial, its symbol. The
theorems assume `IsLie D`. The base ring is a commutative `ℚ`-algebra, and for injective homomorphisms and
differentials a field of characteristic zero.

* `IsRank D ρ` (`Ranks`): a rank gives every generator `a` a natural number `ρ a` such that the generators in the
  singular terms of `a(z)b(w)` have ranks smaller than `ρ a + ρ b`, where the vacuum has the rank zero. One can always
  take the rank one for all generators (`isRank_one`). `rankLT D ρ k` is the span of the words in creation operators of
  rank smaller than `k`.
* `SymbolAlgebra R par` (`SymbolAlgebra`): the polynomials in supercommuting variables `a₍ₘ₎`, `m < 0`, which are the
  algebra `Voa (commOPE R par)` of the list without singular terms. Linear maps of the generators extend to
  derivations (`letterDer`) and homomorphisms (`letterHom`).
* `IsSymbol D ρ σ` (`Symbols`): linear maps `σ k` from `Voa D` to the polynomials, one for every rank `k`. For a
  vector `v` of rank at most `k` the symbol is `σ k v`, and it is zero if and only if the rank of `v` is smaller than
  `k`. Such maps exist (`exists_isSymbol`).

**Theorems.**
* `Products`: the symbol of a product `x₍ₙ₎y` is the product of the symbols (`IsSymbol.prod`). If the values of a
  derivation or homomorphism on the generators are linear up to lower rank, it acts on the symbols by this linear map
  (`IsSymbol.apply_derivation`, `IsSymbol.apply_hom`).
* `FreeGeneration`, for even generators: let the symbols of vectors `uᵢ` and all their derivatives be algebraically
  independent. Then words in the `uᵢ` and their derivatives with different multisets of letters are linearly
  independent (`linearIndependent_modeWord_of_algebraicIndependent`).
* `SuperFreeGeneration`, for even and odd generators: let a homomorphism `F` of the algebras of polynomials map the
  symbol of every `uᵢ` to a constant plus a variable `zᵢ` plus terms of degree at least two. Then words in the `uᵢ`
  with different multisets of letters and without repeated odd letters are linearly independent
  (`linearIndependent_modeWord_of_symbol_linear_part`).
* `LinearComplexes`: a homomorphism that maps generators to different generators, up to lower rank, is injective
  (`hom_injective_of_symbol`). Let `Q` be an odd derivation with `Q² = 0` that maps every generator `a` to a linear
  combination `d(a)` of generators, up to lower rank, and let `k` be a homotopy for `d` (`LetterHomotopy` in
  `Homotopies`). The generators with `dk + kd = 1` can be eliminated (`exists_eq_add_of_apply_mem_range`). If all
  generators of a degree different from zero are of this kind, closed vectors of such a degree are exact
  (`exists_apply_eq_of_closed`).
* `GeneratorHomotopies`: a homotopy for the commutator with a sum of matrix units (`matrixHomotopy`).
  `ModeHomotopies`: for differentials that also change the mode `m` of `a₍ₘ₎` (`ModePairing.exists_homotopy`).

**Relative to a subalgebra.** Let some generators span a subalgebra, for example of currents. To neglect the images of
their creation operators, divide the other generators into blocks that the subalgebra preserves and in which the
creation operators supercommute (`Blocks`). Then there is one linear map for all ranks whose kernel is the span of
these images (`exists_leading` in `RelativeLeadingParts`; `RelativeRanks` compares it with the rank). In
`ClosedVectors` and `ClosedVectorsShifted` a part of this leading term determines a closed vector up to the kernel.

Begin with `Ranks` and `Symbols`. `Degrees` (words of a given degree, lifts of symbols) and `CreationOperators`
(linear maps with given behaviour under creation operators, `exists_freeLift`) are tools.

**In other directories.** The basis of ordered words: `OperatorProducts.Basis`. Complexes of induced modules:
`WeylModules.Vanishing`, `WeylModules.Elimination`, `WeylModules.ShiftedExactness`.

**Sources.** The filtration by ranks is a good filtration in the sense of Li, arXiv:math/0209310, Definition 4.1,
Theorem 4.6 and Proposition 4.7; see also Lian and Linshaw, arXiv:math/0605174, section 3. The cohomology of linear and
almost linear differentials: Kac and Wakimoto, arXiv:math-ph/0304011, Lemmas 3.2 and 3.4, and De Sole and Kac,
arXiv:math-ph/0511055, Theorems 4.7 and 4.19, with other proofs. The statements relative to a subalgebra correspond to
the theorem of Poincaré, Birkhoff and Witt for an inclusion of Lie algebras, see Calaque, Căldăraru and Tu,
arXiv:1010.0985.
-/
