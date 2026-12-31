module

public import VertexAlgebraTools.WeylModules.Coinvariants
public import VertexAlgebraTools.WeylModules.Definition
public import VertexAlgebraTools.WeylModules.Elimination
public import VertexAlgebraTools.WeylModules.ExtendedLists
public import VertexAlgebraTools.WeylModules.Freeness
public import VertexAlgebraTools.WeylModules.FundamentalFields
public import VertexAlgebraTools.WeylModules.Homomorphisms
public import VertexAlgebraTools.WeylModules.LeadingParts
public import VertexAlgebraTools.WeylModules.LetterCount
public import VertexAlgebraTools.WeylModules.NormalWords
public import VertexAlgebraTools.WeylModules.PerturbedElimination
public import VertexAlgebraTools.WeylModules.PrimaryFields
public import VertexAlgebraTools.WeylModules.Reindexing
public import VertexAlgebraTools.WeylModules.ReindexingRanks
public import VertexAlgebraTools.WeylModules.ShiftKernel
public import VertexAlgebraTools.WeylModules.ShiftedExactness
public import VertexAlgebraTools.WeylModules.Sublists
public import VertexAlgebraTools.WeylModules.UniversalProperty
public import VertexAlgebraTools.WeylModules.Vanishing
public import VertexAlgebraTools.WeylModules.Words

/-!
# Weyl modules: modules induced from the zero modes

Let `D` be a list of linear operator products, for example the currents of a Lie superalgebra at any level, and
`Voa D` the vertex superalgebra that it defines (`OperatorProducts`). The zero modes `a₍₀₎` of the generators form a
Lie superalgebra. This directory contains the modules over `Voa D` that are induced from its representations `ρ`:
their universal property, their bases, and the cohomology of complexes of such modules.

**Definitions.**
* `LetterRep D J` (file `ExtendedLists`) is a representation `ρ` with the basis `m_j`, `j ∈ J`, finite or infinite,
  given by the parities of the `m_j` and by the coordinates `act a j` of the vectors `a·m_j`. The vacuum terms of `D`,
  that is the level, play no role. A module of a Lie algebra of Mathlib with a basis `m` is such a representation
  (`LetterRep.ofLieModule`). For the currents of a Lie algebra with a basis `b`, that is for the list `D = lieOPE b κ`
  of `AffineAlgebras.LieAlgebras`, it is `LetterRep.ofLieModule b (fun _ => rfl) (fun _ _ => rfl) m`.
* `D.extend ρ` is the list `D` with additional generators `m_j`, called *letters*, with the operator products
  `a(z)m_j(w) ~ (a·m_j)(w)/(z-w)` and `m_i(z)m_j(w) ~ 0`. If `D` satisfies skew-symmetry and the Jacobi identity
  (`IsLie D`), then so does `D.extend ρ` (`IsLie.extend`). In `Voa (D.extend ρ)` the vector `m_j` is `letterVec ρ j`.
* `weyl ρ` (file `Definition`) is the *Weyl module* of `ρ`: the subspace of `Voa (D.extend ρ)` that is spanned by the
  vectors `a₁₍ₘ₁₎ ⋯ aᵣ₍ₘᵣ₎m_j` with `mᵢ < 0`. The modes of `Voa D` preserve it (`prod_mem_weyl`; `extendHom ρ` is the
  inclusion of `Voa D`), so `VertexSuperModule.ofSubmodule` makes it a module over `Voa D`. The translation operator
  of `Voa (D.extend ρ)` does not preserve it.

**Theorems.** If nothing else is said, the base ring is a commutative `ℚ`-algebra, and `IsLie D` is assumed.
* `exists_weylLift` (file `UniversalProperty`): let `F_j` be vectors of a module over `Voa D` on which the zero modes
  act by `ρ` and which the positive modes annihilate. Then there is a linear map with `m_j ↦ F_j` that commutes on the
  Weyl module with all modes of `Voa D`. For the creation modes alone the `F_j` can be arbitrary.
* `free_letters_weyl` (file `Freeness`): let the set `B` of creation modes be closed under the bracket. Then the Weyl
  module is free over the enveloping algebra of `B`. For `B = ∅` this is a basis that consists of words.
  `IsCommutingFamily.free_weyl`: the case of finitely many commuting even modes.
* `mem_weyl_iff` (file `ShiftKernel`): the Weyl module is the kernel of an operator on the space of the vectors with
  exactly one letter, also without `IsLie D`. In this way theorems on `Voa (D.extend ρ)` are transferred to `weyl ρ`.
* Complexes, over a field. Let `Q` be an odd derivation of `Voa (D.extend ρ)` with `Q² = 0` (`IsLetterDifferential`),
  whose values on the generators are linear in the generators, up to terms of lower rank. Generators that `Q` maps to
  other generators can be removed from the complex (`EliminationData.Letters.exists_weyl_eq_add`, file `Elimination`).
  If `Q` raises a degree by one, if the remaining generators have degrees `≥ 0`, and if the linear part of `Q` has no
  cohomology on those of degree `> 0`, then `weyl ρ` has cohomology only in the degree zero (`WeylComplex.exact`, file
  `Vanishing`). The precise conditions are in `EliminationData`, `ExactnessData` and `WeylComplex`. For operators that
  are not derivations see `PerturbedElimination` and `ShiftedExactness`.
* `exists_tensorTop` (file `Coinvariants`), over a field: let `W` be a second algebra with fields whose operator
  products have the same linear terms as `D`. Then `ρ ⊗ W` is embedded in the quotient of `Voa (D.extend ρ) ⊗ W` by
  the images of the creation modes of all `a ⊗ 1 + 1 ⊗ a`.

* `PrimaryFields`, for even generators: the Weyl module as a `VertexModule` (`weylVertexModule`), and families of
  series `φ_f(x)` of operators between modules over `Voa D` with `[a₍ₙ₎, φ_f(x)] = xⁿ φ_{a·f}(x)`, for a
  representation of the zero modes with the basis `f` (`IsPrimaryField`). Such fields on a Weyl module correspond to
  their values on the vectors `m_j` (`exists_isPrimaryField`). If the product of two of them, applied to the vacuum,
  begins with a multiple of the vacuum, then it begins with a multiple of the identity on the whole vacuum module
  (`IsPrimaryField.exists_isVacuumChannel`).
* `FundamentalFields`: the example of the currents of `𝔤𝔩(I)`, `|I| = K`, with the form `α tr(xy) + tr(x) tr(y)`. Let
  `κ(α + K) = -1`, and let the numbers `κα - m`, `m = 0, 1, 2, …`, be invertible. Then there is exactly one primary
  field `φ_f(x)` from the module of the fundamental representation to the vacuum module that transforms in the dual
  representation, on which translations act by the derivative, and whose values on the lowest vectors `w_g` are
  `x^{-1-κα} (δ_fg|0⟩ + O(x))` (`existsUnique_dualField`). These values are the solution of the equation of Knizhnik and
  Zamolodchikov (`translation_iff_recursion`).

Begin with `Definition` and `UniversalProperty`. `Homomorphisms`: homomorphisms `Voa D₁ → Voa D` that respect the
representations extend to the letters. `LetterCount`, `Words`, `LeadingParts` and `NormalWords` serve the other files;
there also the modes in a word are called letters. Some facts do not need letters: lists that differ only in the names
of the generators (`Reindexing`, `ReindexingRanks`), and sublists (`Sublists`).

**In other directories.** The Weyl modules of `𝔤𝔩(M|L)` at irrational level, which are irreducible for irreducible
`ρ`: `MultiplicitySpaces.IrreducibleWeylModules`. Complexes without letters: `LeadingTerms.LinearComplexes`.

**Sources.** Weyl modules over affine Lie algebras: Kazhdan and Lusztig, J. Amer. Math. Soc. 6 (1993), 905–947; for
arbitrary representations of the zero modes H. Li, arXiv:hep-th/9406185v1, Section 4.3; for Lie superalgebras Kac and
Wakimoto, arXiv:math-ph/0304011v2, (6.7). The vanishing of cohomology: De Sole and Kac,
arXiv:math-ph/0511055v3, Lemma 4.18, without letters; Kac and Wakimoto, Theorem 6.2, and Arakawa and Frenkel,
arXiv:1807.01536v3, Theorem 2.1, for the quantum Drinfeld-Sokolov reduction. Primary fields of currents: V. G. Knizhnik
and A. B. Zamolodchikov, Nucl. Phys. B 247 (1984), 83–103; as homomorphisms from a tensor product, and their extension
to intertwining operators: H. Li, arXiv:q-alg/9706012v1, Propositions 4.15 and 4.13, the second one after A. Tsuchiya
and Y. Kanie, Adv. Stud. Pure Math. 16 (1988), 297–372. `exists_tensorTop`, for affine Lie algebras: Beauville,
arXiv:alg-geom/9405001v1, (3.3).
-/
