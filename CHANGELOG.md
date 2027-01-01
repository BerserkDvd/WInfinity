# Changes

## 0.5.0 (2027-01-01)

New are theorems on the affine Yangian of $\mathfrak{gl}_1$ and on the conjugates of the modules of plane partitions.
Code for version 0.4.0 needs no change. The names are relative to the namespace
`W1Infinity`. Names without a prefix are in `W1Infinity.YangianCharts`.

**The affine Yangian** ([Guide 5](Guides/Yangian.md)). Its parameters $\sigma_2,\sigma_3$, and those of the algebra of
M2 branes, are arbitrary elements of a commutative $\mathbb Q$-algebra.

* Ordered words in the generators are a basis of each of the two algebras (`ordered_bases`), and the map from the
  algebra of M2 branes to the affine Yangian is injective (`m2ToYangian_injective`).
* Two copies of the algebra of M2 branes, with $\psi_0$ adjoined, generate the affine Yangian. Their intersection is
  known (`chart_intersection`). Beyond the common elements one relation links them, $[J_1,J_{-1}]=\psi_0$
  (`Yangian.SphereGluing.existsUnique_iff`).
* Let $\psi_0$ be a number in a representation, and let every vector be annihilated by all sufficiently long words in the
  $f_j$. Then the representation comes from exactly one module of $W_{1+\infty}$ (`symmetric_mode_criterion`).
* Now let $\sigma_2,\sigma_3$ come from elements $\varepsilon_1,\varepsilon_2$ of the base ring. If an element acts by zero
  on all modules of $W_{1+\infty}$ of the level $z$, it is a multiple of $\psi_0-z$ (`ker_toModes`). The image of the affine
  Yangian in the completed algebra of modes is dense (`levelMap_dense`). On tensor products of modules the algebra of M2
  branes acts by the mixed coproduct of Gaiotto and Rapčák (`Yangian.Coproduct.mixed_pair`).

**Modules of plane partitions** ([Guide 6](Guides/Boxes.md)), for irrational $\varepsilon_2/\varepsilon_1$. Take the
irreducible module with three asymptotic Young diagrams, and change the signs of $J$ and of the field of spin three. Let
$U$ be the space that the algebra of M2 branes generates from the highest weight vector.

* The new module is induced from $U$ if and only if its level is not the level of a corner algebra (`leg_induction`).
* At every level the states of $U$ are counted by the box configurations of Pandharipande and Thomas
  (`leg_pt_character`). For one diagram they are labelled by reverse plane partitions (`one_leg_basis`).
* On $U$ the algebra of M2 branes acts through an action on functions of finitely many particles
  (`Degenerate.BosonParameters.leg_particle_action`).

**General tools.** Four new directories of `VertexAlgebraTools` do not use vertex algebras. They contain criteria for
ordered words to span an algebra or to be independent (`LinearAlgebra`), modules induced from a subalgebra (`Induction`),
Stanley's hook formula for reverse plane partitions (`PlanePartitions`), and the numbers of stable subspaces of commuting
nilpotent triples over finite fields (`CommutingTriples`). See the [guide](Guides/Tools.md#words-induced-modules-and-hooks).

### Code for version 0.4.0

All definitions and theorems of version 0.4.0 are still there under the same names, and none has become weaker. Most
modules in `W1Infinity/Yangian` and `W1Infinity/Boxes` are now in subdirectories. For example, `W1Infinity.Yangian.Action`
is now `W1Infinity.Yangian.Modes.Action`. Imports with the old names still work. The library `OldNames`, in the directory
`compat`, contains them.

## 0.4.0 (2026-12-31)

The matrices of generating fields can now have even and odd indices. With $K_1$ even and
$K_2$ odd ones, $\mathfrak{gl}(K_1|K_2)$ takes the place of $\mathfrak{gl}_K$, and the algebras are
vertex superalgebras. For this the general library was extended: most of its statements
on generated subalgebras, tensor products, null vectors, simple quotients and correlators now
hold for vertex superalgebras.
[Code for version 0.3.0](#code-for-version-030) rarely needs a change.

The new definitions and theorems are in the namespace `RectangularW.Super`. They hold for all
$K_1+K_2\ge2$, also for one even and one odd index. The guides on the
[algebras](Guides/Matrices.md#even-and-odd-indices) and on their
[correlators](Guides/MatrixSphere.md#even-and-odd-indices) have a new section each.

* `Super.MatW1Inf` is $W_{1+\infty}$ with matrix coefficients as a vertex superalgebra, for all
  parameters in a commutative $\mathbb Q$-algebra. The ordered words in which no odd letter is
  repeated are a basis (`Super.MatW1Inf.basis`). If $\varepsilon_3$ is invertible, two operator
  products determine the algebra (`Super.MatW1Inf.homEquiv`), and the fields of weight one and
  two generate it (`Super.MatW1Inf.vertexClosure_lowGen`).
* `Super.miuraW` is the algebra of the Miura operator with $L$ factors. It is a quotient of the
  universal algebra (`Super.MatW1Inf.truncation`).
* There are a coproduct (`Super.MatW1Inf.coprod`) and a conjugation whose square is the parity
  automorphism (`Super.MatW1Inf.conj_conj`). If $\varepsilon_2$ is invertible, there is a conformal
  vector (`Super.MatW1Inf.virasoro`). If $\varepsilon_2$ and $\varepsilon_3$ are invertible, their exchange
  is an isomorphism (`Super.MatW1Inf.dualEquiv`).
* The algebra for a subset of the indices with at least two elements is a subalgebra
  (`Super.MatW1Inf.indexMap_injective`). The exchange of even and odd indices is an isomorphism
  that changes the signs of $\varepsilon_1$ and $\mathsf c$ (`Super.MatW1Inf.parityShift`). For even
  indices alone the algebra is `MatW1Inf` (`Super.MatW1Inf.evenEquiv`).
* The correlators of the two Miura operators, in any combination, are the only normalized
  operators with their exponents that commute with a Calogero Hamiltonian with the graded
  exchange of the indices (`Super.MatW1Inf.eq_miuraCorrelator_iff`). Fields with such
  correlators generate the algebra up to null vectors, if $\varepsilon_1$ is invertible
  (`Super.HasSpinCalogeroCorrelators.exists_equiv_generated`).
* If all operators are of the first kind (the kind 3 of the guide), the correlators are signed sums
  over permutations. The coefficients are correlators for ordinary matrices, the same for all $K_1$
  and $K_2$ (`Super.MatW1Inf.famCor_miuraSeq_eq_sum`).
* For one even and one odd index the Hamiltonian is, up to a factor, the anticommutator of two
  operators of first order, for particles of both kinds in any combination
  (`Super.MatW1Inf.charge_anticommutator`).
* The correlators of pairs of degenerate fields are characterized by an equation as before
  (`Super.MatW1Inf.eq_pairCorrelator_iff`). The functions for two pairs are those for ordinary
  matrices, with signs (`Super.MatW1Inf.pairCorrelator_two_same`,
  `Super.MatW1Inf.pairCorrelator_two_ne`).

For odd indices the library does not contain the theorem that the algebra of the Miura operator is
the quantum Drinfeld–Sokolov reduction, and it does not treat degenerate fields as operators
between modules. The guides name the other statements that are missing.

For ordinary matrices the library now has the theorem that the correlators of fields with indices
in a subset are those of the algebra for this subset (`MatW1Inf.cor_indexMap`).

In `VertexAlgebraTools` most statements on null vectors, ideals and simple quotients, on
correlators, Ward identities and the reconstruction from correlators, on words, generated
subalgebras, tensor products, isomorphisms and gradings hold for vertex superalgebras. Exceptions
are Wick's theorem for a current (`cor_current`), `homOfPoles`, `injective_of_leading`,
`VertexSubalgebra.tensorEven` and the bilinear forms of `SimpleQuotients.ContravariantForms`. For
even vectors of a superalgebra the first two can be used in its even part (`evenPart`). Almost all
statements on free bosons and most of those on modules are still for algebras without odd vectors.

New for affine vertex algebras are

* the universal affine vertex superalgebra of a Lie superalgebra with an invariant form
  (`SuperAffineVoa`), with its homomorphisms (`superAffineHomEquiv`), its simple quotient over a
  field (`simpleSuperAffine_simple`), and its Sugawara vector (`superAffineVirasoro`);
* the Sugawara vector of the affine vertex algebra of a finite-dimensional Lie algebra in the sense
  of Mathlib (`exists_affineVirasoro`). Its central charge is $k\dim\mathfrak g/(k+h)$, if the form is
  $k$ times a form $\kappa_0$, and the Killing form is $2h\kappa_0$.

New for vertex algebras and superalgebras are

* the kernel of a homomorphism, and the isomorphism of the quotient by it with the image
  (`VertexIdeal.quotKerEquivRange`);
* the Ward identity of a conformal vector with primary fields (`cor_cons_of_primary`);
* a theorem that compares vectors with given operator products in any vertex superalgebra with the
  generators of the algebra `Voa D` of these products: they have the same vacuum correlators, if the
  functional that defines the correlators is one on the vacuum and vanishes on the images of the
  creation modes of these vectors, as the vacuum expectation value does for fields of positive
  weight (`sameCorrelators_of_hasOPE`);
* a criterion for the commutant of a subalgebra that is given by generators
  (`mem_commutantOfSubalgebra_iff`), and one for null vectors in terms of the positive modes of
  the generators (`mem_rad_of_positive_modes`).

Further new tools are

* a criterion for free generation by even and odd fields
  (`linearIndependent_modeWord_of_symbol_linear_part`), and the inverse of a homomorphism whose
  square is the parity automorphism (`VertexAlgEquiv.ofSquareEqParity`);
* the currents $(-1)^{|b|}E_{ab}$ of $\mathfrak{gl}(K_1|K_2)$, for which products of matrices contain
  no signs (`signedCurrent`);
* products of matrices of vectors with even and odd indices (`matMul`), and supertraces
  (`supertrace`);
* permutations of even and odd vectors (`superPermRep`), the sign for the order of the points
  in products of matrices of even and odd fields (`orderSign`), and Calogero Hamiltonians for
  two kinds of particles with even and odd spins (`superTwoKindCalogero`);
* a theorem that carries equations with exchange interactions from ordinary matrices to all
  $K_1$ and $K_2$ (`matrixCommutesWith_rowElement`), and families of operators that depend on a
  parameter like powers (`IsPowerFamily`);
* a Ward identity that is sufficient for a matrix of operators to commute with an operator of
  first order (`IsWard.commutesWith`).

A few general definitions and theorems of `RectangularW` now stand in `VertexAlgebraTools`, for
example `matMul` and `familyOperator`. Their names in the namespace `RectangularW` still work.

### Code for version 0.3.0

All definitions and theorems of version 0.3.0 still exist under their names. Definitions such as
`IsVertexHom`, `VertexAlgEquiv`, `vertexClosure`, `VertexIdeal` and `cor`, and the theorems about
them, have the argument `[VertexSuperAlgebra R V]` in the place of `[VertexAlgebra R V]`. Lean finds
it for a vertex algebra as well, so code rarely has to change. The examples in the texts of version
0.3.0 compile without a change. Code has to change in these cases.

* A theorem of your own about these definitions may need `[VertexSuperAlgebra R V]` as well, if
  you apply it to a subalgebra, a quotient or a tensor product.
* An instance that is written out in full for one of these definitions needs the ending
  `.toVertexSuperAlgebra`.
* Lean does not unfold the definition of `vertexClosure` by itself any more. The theorems
  `vertexClosure_le`, `vac_mem_vertexClosure`, `subset_vertexClosure` and `prod_mem_vertexClosure`
  say what it is.
* Some definitions are now special cases of more general ones, for example `commutantOf` of
  `superCommutantOf`, `matCurrent` of `glCurrent` and `spinHamiltonianOf` of
  `invariantHamiltonian`. The old formulas still hold by `rfl`. If `rw` or `simp` unfolds such a
  definition, name the more general one as well, as in
  `simp [spinHamiltonianOf, invariantHamiltonian]`.
* Some files import less than before. If a name or an instance is not found, import the file that
  contains it, for example `VertexAlgebraTools.Constructions.Commutants` for `commutantOf`. If Lean
  reports an unknown tactic, import it from Mathlib, for example `Mathlib.Tactic.Module`.

## 0.3.0 (2026-12-30)

The package now has three libraries. `VertexAlgebraTools` contains statements about
arbitrary vertex algebras, their modules and their cohomology. Most of them were a part
of `W1Infinity`. `W1Infinity` keeps the files on $W_{1+\infty}$, together with some general
statements that only one of its proofs uses. New is `RectangularW`, for
$K\times K$ matrices of generating fields, $K\ge2$. Old imports and names
[still work](#names-of-version-020).

`VertexAlgebraTools` consists of directories, one for each subject, in a fixed order. A
file uses only its own directory and those in front of it, and nothing from the other two
libraries. Each directory has a module that imports all its files and describes them, for
example [`OperatorProducts`](VertexAlgebraTools/OperatorProducts.lean). A
[guide](Guides/Tools.md) shows how to use the library for another vertex algebra. These
tools are new:

* A list of operator products of even generators, whose double poles are numbers and whose
  simple poles are linear in the generators, defines a simple vertex algebra over a field,
  if it satisfies the Jacobi identity and the generators have positive weights
  (`simpleVoa_simple`). For the currents of a Lie algebra of Mathlib with a basis and a
  symmetric invariant form see `affineHomEquiv` and `simpleAffine_simple`.
* Every vertex algebra over a field with a grading of CFT type and a nonzero vacuum has a
  simple quotient (`exists_simple_quotient`).
* An irreducible module of a graded vertex algebra with a conformal vector is determined by
  the zero modes of strong generators on its vectors of the lowest energy
  (`existsUnique_isHom_of_families`).
* Operators between modules: the field of a vector of a module (`fieldOfVector`), operators
  with prescribed commutators and their products (`IsInsertion.family`), products of two
  fields with matrix indices that begin with the identity (`IsVacuumChannel.matrix`), and
  primary fields of algebras with linear operator products (`exists_isPrimaryField`).
* Modules from local fields (`moduleOfFields`), and from fields that map a space to a given
  module (`moduleOfPartners`).
* Matrices of differential operators that commute with a Hamiltonian or with operators of
  first order (`eq_of_matrixCommutesWith`, `eq_of_twoKindCharge`).
* Other files treat energy operators without a conformal vector, criteria for free
  generation and for injective homomorphisms, words of bounded weight, generating functions
  of characters, bounded sequences in a vertex algebra, commuting copies, and Ward
  identities.

`W1Infinity` has one new group of theorems. A degenerate field from the vacuum module to a
module is the same as a vector with the equations `IsEndVector` (`Degenerate.bijOn_leftEnd`,
`Degenerate.bijOn_rightEnd`). For irrational $\varepsilon_2/\varepsilon_1$ the highest weight vector
of the irreducible module with one box at infinity is such a vector
(`W1Inf.IsHighestWeight.exists_leftEnd_iff`).

`RectangularW` has two guides, on the [algebras](Guides/Matrices.md) and on their
[correlators and degenerate fields](Guides/MatrixSphere.md), and
[worked examples](Guides/WorkedMatrices.md).

* `MatW1Inf` is $W_{1+\infty}$ with matrix coefficients over any commutative
  $\mathbb Q$-algebra, with a basis of ordered words, coproduct and conjugation, a
  universal property if $\varepsilon_3$ is invertible (`MatW1Inf.homEquiv`), and a
  conformal vector if $\varepsilon_2$ is invertible.
* `miuraW` is the algebra of the matrix Miura operator with $L$ factors. Over a field it is
  the quantum Drinfeld–Sokolov reduction of $\mathfrak{gl}_{KL}$ for $K$ Jordan blocks of
  size $L$, at every level (`Reduction.rectReduction_main`). It is a quotient of the
  universal algebra (`MatW1Inf.truncation`).
* The operator products of two generators are at most quadratic and do not depend on $K$
  (`MatW1Inf.exists_contraction`, `MatW1Inf.indexMap`). Those of the fields of weight one
  and two with all fields are given in closed form (`MatW1Inf.gen_matrixOPE`,
  `MatW1Inf.gen_one_prod`).
* One diagonal entry generates `W1Inf`, if $\varepsilon_1+\varepsilon_3$ is invertible
  (`MatW1Inf.rankOneEquiv`).
* The exchange of $\varepsilon_2$ and $\varepsilon_3$ is an isomorphism, if both are
  invertible (`MatW1Inf.dualEquiv`). At $\alpha=-KM/(L+M)$ and $\beta=-KL/(L+M)$ it
  identifies the simple quotients of the algebras with $L$ factors $\alpha\partial-J$ and
  with $M$ factors $\beta\partial-J$ (`miuraW.exists_simpleQuotient_equiv`).
* The vacuum correlators are the coefficients of a power of a sum over permutations
  (`MatW1Inf.cor_tgen`).
* For generic parameters there are no null vectors
  (`MatW1Inf.isSimple_of_algebraicIndependent`).
* If $\varepsilon_3$ is invertible, the fields of weight one and two generate the algebra
  (`MatW1Inf.vertexClosure_lowGen`). At $\varepsilon_1=0$ all operator products are given in
  closed form (`MatW1Inf.gen_hasLinearProducts`), with realizations by free fermions and
  symplectic bosons (`fermionHom`, `symplecticBosonHom`).
* `RectangularW.Sphere`: if $\varepsilon_2$ and $\varepsilon_3$ are invertible, the algebra
  contains the coefficients of two matrix Miura operators (`MatW1Inf.miuraField`). Their
  correlators, in any combination, are the only normalized operators with their exponents
  that commute with a Calogero Hamiltonian with exchange of the matrix indices
  (`MatW1Inf.eq_miuraCorrelator_iff`), and also the only ones that commute with certain
  operators of first order (`MatW1Inf.eq_miuraCorrelator_iff_charge`). Fields with such
  correlators generate the matrix algebra up to null vectors, if $\varepsilon_1$ is
  invertible (`HasSpinCalogeroCorrelators.exists_equiv_generated`).
* The correlators of pairs of degenerate fields with matrix indices are characterized in the
  same way (`MatW1Inf.eq_pairCorrelator_iff`), if $1+\lambda$, twice the weight of the fields, is
  not one of the numbers $0,1,2,\ldots$ For two pairs they are hypergeometric functions
  or a linear function of the cross ratio (`MatW1Inf.pairCorrelator_two_same`,
  `MatW1Inf.pairCorrelator_two_ne`). The two-point functions of all generators are given in closed
  form for all parameters (`MatW1Inf.vacExp_prod_gen_gen`).
* `RectangularW.Degenerate` contains these fields as operators between modules. A product of
  two of them that begins with the identity is the kernel of a Miura operator
  (`fusion_eq_miuraField`), and such pairs exist at every level at which this kernel is
  defined (`exists_isDegeneratePair`). A field from the vacuum module is the same as a family of vectors
  with a relation at level one (`bijOn_leftEnd`). The zero modes of all generators act on
  these vectors by explicit matrices (`IsLeftMultiplet.act_gen`). Over a field, if
  $\varepsilon_2$ and $\varepsilon_3$ are not zero, there is an irreducible module with such vectors
  for all $\varepsilon_1$ and $\mathsf c$, and it is unique up to isomorphism
  (`exists_irreducible_left`, `existsUnique_linearEquiv_left`).

### Names of version 0.2.0

The general files of `W1Infinity` have new names, and their definitions and theorems are in
the namespace `VertexAlgebraTools`. For example, the module
`W1Infinity.VertexAlgebra.Decoupling` is now `VertexAlgebraTools.FreeBosons.Decoupling`,
and the class `W1Infinity.VOA.VertexAlgebra` is `VertexAlgebraTools.VertexAlgebra`. Code that
was written for version 0.2.0 can be used in two ways.

* *With the old names.* Add the line `import W1Infinity.OldNames` to every file that uses old
  names. The imports of old modules still work. A module that has moved is now in the
  directory `compat`. It imports the new one and declares the old names of this one module,
  but not the old names of the modules that it used to import.
* *With the new names.* Put `open VertexAlgebraTools` in front of the other `open` lines, unless
  Lean says that this namespace is unknown: then the file uses nothing from the new library. Delete
  the namespaces that do not exist any more, `W1Infinity.VOA`, `W1Infinity.Algebra`,
  `W1Infinity.Configuration` and `W1Infinity.BRST.Cohomology`, also inside longer names. Keep `W1Infinity`,
  `W1Infinity.BRST` and `W1Infinity.Fock`, which still contain many names. The tables below show
  the other changes.

Some remarks for both ways:

* A few theorems of version 0.2.0 were special cases of others and are not used any more. They
  are collected in `W1Infinity.SpecialCases`, which `import W1Infinity` contains. A file that
  imports only single modules needs this one as well, if it uses such a name. Eight auxiliary
  theorems have another form now, for example `Degenerate.onTuples_tuple`; the old statements are
  in `W1Infinity.OldStatements`, which `W1Infinity.OldNames` imports.
* The files import less of each other than before, and some statements stand in another file of
  `W1Infinity` now, for example `biLegsWeight_flowDiagram`. If an import of a single old module
  does not show a name any more, `import W1Infinity` does.
* If your code adds a theorem `foo` to a type that has moved, under the old name of the type,
  Lean does not find it in the form `x.foo`. Use the new name of the type.
* The notation for the coefficients of formulas is switched on by
  `open VertexAlgebraTools.IndexCalculus.Poly`.

| Old namespace | New namespace |
| --- | --- |
| `W1Infinity.VOA`, `W1Infinity.Algebra`, `W1Infinity.Configuration`, `W1Infinity.BRST.Cohomology` | `VertexAlgebraTools` |
| `W1Infinity`, `W1Infinity.BRST`, `W1Infinity.Fock`, `W1Infinity.Degenerate`, for general names such as `IsCurrent`, `NullQuotient`, `VertexModule`, `LinearOPE` | `VertexAlgebraTools` |
| `W1Infinity.BRST.LinearOPE`, `W1Infinity.BRST.GlRep`, `W1Infinity.VertexModule`, `W1Infinity.ModeFamily`, `W1Infinity.ModuleShift` | the same with `VertexAlgebraTools`, without `BRST` |
| `W1Infinity.Ser`, `W1Infinity.Laurent`, `W1Infinity.FormalCalculus`, and `W1Infinity.Calogero` for differential operators | the same with `VertexAlgebraTools` |
| `W1Infinity.BRST.Cohomology.GlSuper` | `VertexAlgebraTools.GeneralLinear` |
| `W1Infinity.BRST.Twisting` | `VertexAlgebraTools.ModeLocalization` |
| `W1Infinity.BRST.PairOps`, `W1Infinity.BRST.InvariantBilinears`, `W1Infinity.BRST.Restriction` | `VertexAlgebraTools.FreePairs` |
| `W1Infinity.BRST.Hook.Hatted` | `VertexAlgebraTools.DrinfeldSokolov` |
| `W1Infinity.Calc` | `VertexAlgebraTools.IndexCalculus` |
| `W1Infinity.Exponential` | `VertexAlgebraTools.ExponentialFields` |
| `W1Infinity.Yangian`, `W1Infinity.W1Inf.RationalModules`, `W1Infinity.W1Inf.SpectralShift`, for power series such as `atInfinity` | `VertexAlgebraTools.GeneratingFunctions` |
| `W1Infinity.Foundation` | `VertexAlgebraTools`, and `VertexAlgebraTools.MathlibComparison` for the comparison with Mathlib |

The last part of a name has changed only if it was misleading, if two names would have been
equal, or if it is an everyday word. The most frequent cases:

| Old name | New name |
| --- | --- |
| `Fock.MultiHeisenbergVOA`, `BRST.Pairs` | `FreeBosons`, `FreePairs` |
| `BRST.Cohomology.Form`, `BRST.Cohomology.Inverse` | `InvariantForm`, `InverseForm` |
| `BRST.Cohomology.Currents`, `BRST.Cohomology.Embedding` | `AffineCurrents`, `MatterEmbedding` |
| `BRST.Cohomology.TopSpace` | `LowestSpace` |
| `BRST.LinearOPE.Flow` | `LinearOPE.SpectralFlow` |
| `BRST.modes_comm`, `BRST.prod_nonneg_symm` | `super_modes_comm`, `super_prod_nonneg_symm` |
| `Calogero.miuraProduct`, `Calogero.slot` | `operatorComposition`, `correlatorAt` |
| `IsNil`, `energy` | `IsKilledByModes`, `currentEnergy` |
| `half`, `third` | `ratHalf`, `ratThird` |
| `ofInjective`, `ofSpanning`, `restrictScalars`, `specialize` | the same names in the namespace `VertexAlgebra` |

The files in `compat` contain the complete list: new names in the lines with `old_name`, and
names that only changed their namespace in the lines with `export`.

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
