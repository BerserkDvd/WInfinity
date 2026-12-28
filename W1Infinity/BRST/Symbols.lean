module

public import W1Infinity.BRST.SymbolsComplex

/-!
# Leading terms with respect to a rank

This file collects the tools for leading terms. Let `D` be a list of linear operator products that satisfies the Jacobi
identity. A *rank* gives every generator `a` a natural number `ρ(a)` such that the singular terms of `a(z)b(w)` have
ranks smaller than `ρ(a) + ρ(b)`, where the vacuum has the rank zero. So up to lower rank the creation operators `a₍ₘ₎`,
`m < 0`, supercommute, and the leading term of a vector is a polynomial in supercommuting variables, its symbol.

* `SymbolsRank`: ranks, and the ranks of products.
* `SymbolsAlgebra`: the algebra of polynomials in supercommuting variables, its derivations and linear substitutions.
* `SymbolsBasic`: the definition, the existence and the first properties of symbols.
* `SymbolsLeading`: the symbols of products, and the leading parts of derivations and homomorphisms.
* `SymbolsDegree`: words of a given degree, and lifts of symbols.
* `SymbolsHomotopy`: projections of the variables, a differential on the variables with a homotopy, and the cohomology
  of the polynomials.
* `SymbolsComplex`: for a differential on `Voa D` whose leading part is linear in the generators, the elimination of
  generators and the vanishing of the cohomology.

*Leading parts relative to a subalgebra.* In the upper bounds for the cosets one needs leading terms modulo the images
of the creation operators of some of the generators, the currents of `𝔤𝔩(M|L)`. This is the subject of the files
`LeadingPart`, `CreationOperators`, `LeadingRank` and `ClosedLeading`. There the other generators are divided into
blocks such that the creation operators of every block supercommute, and the leading part is one linear map from `Voa D`
to the polynomials in these generators, for all ranks at the same time. The last two files use the algebra of symbols,
its derivations, and the projections of the variables.
-/
