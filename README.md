# WInfinity

Lean 4 libraries for the vertex algebra $W_{1+\infty}$ and for W-algebras related
to it, on top of a library of tools for arbitrary vertex algebras.

| Library | Subject |
| --- | --- |
| `W1Infinity` | The vertex algebra $W_{1+\infty}$, its representations, and the commutant $W_\infty$ of its current |
| `RectangularW` | The algebras whose generating fields are $K\times K$ matrices, also with even and odd matrix indices, and the W-algebras of $\mathfrak{gl}_{KL}$ for nilpotent matrices with $K$ Jordan blocks of size $L$ |
| `VertexAlgebraTools` | Statements about arbitrary vertex algebras and superalgebras, their modules and their BRST cohomology, and tools from algebra and combinatorics that do not use vertex algebras. The other two libraries rest on it, and it can be [used alone](Guides/Tools.md) |

How can the coefficients of a finite differential operator describe an
infinite vertex algebra? Why does forbidding one box in a plane partition
give a quotient? The guides below follow these questions from the first
definitions to the proofs. Each includes a Lean example you can run on its own.

Lean is a proof assistant, a program that checks every step of a proof. It has
checked all proofs in these libraries, which use only
[the standard axioms](#check-the-full-library). It cannot check that the
definitions and statements mean what the guides say. [Authors](#authors) says who
has checked this.

AI systems devised the proofs and wrote the Lean code ([Authors](#authors)).

> The README is AI generated too, so please don't read its wording as mine.
>
> — Davide Gaiotto

The libraries are built on
[Mathlib](https://github.com/leanprover-community/mathlib4), the mathematical
library of the Lean community. For the general theory of vertex operator algebras
over $\mathbb C$ in Lean see [LeanVOA](https://github.com/Fedor-Popov/Lean_VOA) by
F. K. Popov and L. Rastelli ([arXiv:2611.06616](https://arxiv.org/abs/2611.06616)).
`VertexAlgebraTools` starts from a definition of its own, because the parameters here lie
in an arbitrary commutative $\mathbb Q$-algebra.

Read [From a product of currents to a forbidden box](Companion.md) for a
continuous account of the argument, with links to the Lean statements.
If you are reading a paper, the [parameter dictionary and theorem index](Reference.md)
translate its notation and point to the corresponding results.

## Sources

The mathematics comes from many papers.

* **Universal algebra.** Linshaw ([arXiv:1710.02275](https://arxiv.org/abs/1710.02275))
  constructed the universal algebra with two parameters, without the current.
  Gaiotto, Rapčák and Zhou ([arXiv:2309.16929](https://arxiv.org/abs/2309.16929))
  constructed it with the current, from Miura operators, which go back to Fateev and
  Lukyanov and which the library also uses. Procházka
  ([arXiv:1411.7697](https://arxiv.org/abs/1411.7697)) had studied the operator
  products of the coefficients of these operators and the continuation in the rank.
* **Calogero Hamiltonians.** Procházka
  ([arXiv:1903.10372](https://arxiv.org/abs/1903.10372)) obtained the integrals of
  Calogero models from products of Miura operators. Gaiotto and Rapčák
  ([arXiv:2012.04118](https://arxiv.org/abs/2012.04118)) found the Hamiltonian for
  particles of three kinds, one for each kind of Miura operator. Gaiotto, Rapčák and
  Zhou computed the vacuum correlators for one kind, and Gaiotto and Zeng
  ([arXiv:2603.08783](https://arxiv.org/abs/2603.08783)) observed that a symmetry
  that contains the Hamiltonian determines them.
* **Degenerate fields.** Belavin, Polyakov and Zamolodchikov derived differential
  equations for the correlators of these fields, Nucl. Phys. B 241 (1984) 333, and
  Cardy ([arXiv:hep-th/0310291](https://arxiv.org/abs/hep-th/0310291)) related them to
  Calogero models. Estienne, Bernevig and Santachiara
  ([arXiv:1005.3475](https://arxiv.org/abs/1005.3475)) found an equation with two
  Calogero Hamiltonians for fields of two types. Gaiotto and Rapčák found one condition
  for degenerate fields and Miura operators, and Miura operators as products of two
  degenerate fields. Gaiotto and Zeng used an equation with two Hamiltonians for the
  four-point function of fields of one kind. Fateev and Litvinov
  ([arXiv:0709.3806](https://arxiv.org/abs/0709.3806)) and Papadodimas and Raju
  ([arXiv:1108.3077](https://arxiv.org/abs/1108.3077)) computed four-point functions
  for $W_N$. Hornfeck
  ([arXiv:hep-th/9307170](https://arxiv.org/abs/hep-th/9307170)) computed the first
  charges of the simplest modules that such fields generate, for a class of W-algebras
  that contains the $W_N$. Gaberdiel and Gopakumar
  ([arXiv:1205.2472](https://arxiv.org/abs/1205.2472)) found for $W_\infty$ that the null
  vectors determine all charges.
* **Affine Yangian.** The affine Yangian of $\mathfrak{gl}_1$ and its action on
  modules of W-algebras come from Schiffmann and Vasserot
  ([arXiv:1202.2756](https://arxiv.org/abs/1202.2756)) and Maulik and Okounkov
  ([arXiv:1211.1287](https://arxiv.org/abs/1211.1287)), who found them on the
  cohomology of moduli spaces of instantons. The library uses the presentation that
  Tsymbaliuk ([arXiv:1404.5240](https://arxiv.org/abs/1404.5240)) found with
  B. Feigin. Gaiotto, Rapčák and Zhou
  ([arXiv:2309.16929](https://arxiv.org/abs/2309.16929), Definition 7.0.1 and Theorem 17)
  glue the affine Yangian from two copies of the algebra of M2 branes. They also gave
  bases of both algebras. [Guide 5](Guides/Yangian.md) follows this construction.
* **Plane partitions.** Feigin, Jimbo, Miwa and Mukhin
  ([arXiv:1110.5310](https://arxiv.org/abs/1110.5310)) constructed modules with
  bases of plane partitions, also with a forbidden box, for the quantum toroidal
  algebra, a $q$-deformation of the affine Yangian. Procházka
  ([arXiv:1512.07178](https://arxiv.org/abs/1512.07178)) described such modules for
  the affine Yangian and related them to $W_{1+\infty}$.
  Gaiotto and Rapčák ([arXiv:2012.04118](https://arxiv.org/abs/2012.04118), §4)
  described the conjugates of these modules by boxes at two kinds of positions, and
  suggested that they are induced from modules of the algebra of M2 branes.
  [Guide 6](Guides/Boxes.md) says at which levels this holds.
* **Corner algebras.** Gaiotto and Rapčák
  ([arXiv:1703.00982](https://arxiv.org/abs/1703.00982)) defined the corner algebras
  $Y_{L,M,N}[\Psi]$, also called Y-algebras, which have three labels and a
  parameter. The definition uses the quantum Drinfeld–Sokolov reduction, which goes
  back to Feigin and Frenkel. For Lie superalgebras it was studied by Sevrin and
  Troost ([arXiv:hep-th/9306033](https://arxiv.org/abs/hep-th/9306033)) and by Kac,
  Roan and Wakimoto ([arXiv:math-ph/0302015](https://arxiv.org/abs/math-ph/0302015)).
  Gaiotto and Rapčák also suggested that the corner algebras are quotients of
  $W_{1+\infty}$. Procházka and Rapčák
  ([arXiv:1711.06888](https://arxiv.org/abs/1711.06888),
  [arXiv:1808.08837](https://arxiv.org/abs/1808.08837)) made this a precise
  conjecture and proposed a description of these algebras by free bosons. Such
  free-field algebras had been studied by Bershtein, Feigin and Merzon
  ([arXiv:1512.08779](https://arxiv.org/abs/1512.08779)) and by Litvinov and
  Spodyneiko ([arXiv:1609.06271](https://arxiv.org/abs/1609.06271)).
* **Triality.** Gaberdiel and Gopakumar
  ([arXiv:1205.2472](https://arxiv.org/abs/1205.2472)) found this symmetry for
  $W_\infty$. Gaiotto and Rapčák conjectured it for the corner algebras, where it
  permutes the labels and changes $\Psi$ accordingly. Creutzig and Linshaw
  ([arXiv:2005.10234](https://arxiv.org/abs/2005.10234)) proved it for a zero label
  and generic $\Psi$. The introduction of their paper also contains two ideas on
  which the proof in the library rests.
* **Matrices of fields.** Arakawa and Molev
  ([arXiv:1403.1017](https://arxiv.org/abs/1403.1017)) gave generators of the W-algebras
  for Jordan blocks of equal size and their images under the Miura map. For
  $`\mathfrak{sl}_n`$ and gradings by integers, as here, the reduction and the vanishing
  of its cohomology are due to de Boer and Tjin
  ([arXiv:hep-th/9302006](https://arxiv.org/abs/hep-th/9302006)). Kac, Roan and Wakimoto
  gave the general definition, and Kac and Wakimoto
  ([arXiv:math-ph/0304011](https://arxiv.org/abs/math-ph/0304011)) proved the vanishing in
  general. Creutzig and Hikida ([arXiv:1812.07149](https://arxiv.org/abs/1812.07149))
  computed the operator products for two factors, expected a universal algebra with
  matrices of fields, and conjectured its realization by cosets. Eberhardt and Procházka
  ([arXiv:1910.00041](https://arxiv.org/abs/1910.00041)) studied the operator products,
  the parameters and the symmetries of $W_{1+\infty}$ with matrix coefficients. Rapčák
  ([arXiv:1910.00031](https://arxiv.org/abs/1910.00031)) introduced three further kinds of
  matrix Miura factors, one of which the library uses. For matrices with even and odd
  indices he computed the first operator products and conjectured the universal algebra.
  Procházka and Rapčák ([arXiv:1711.06888](https://arxiv.org/abs/1711.06888), §§1.2 and 5.3)
  had proposed such algebras with two parameters before. Gaiotto, Rapčák and Zhou
  constructed the universal algebra for ordinary matrices with its coproduct and computed the correlators of the
  Miura operators. Ueda ([arXiv:2002.03479](https://arxiv.org/abs/2002.03479)) proved that
  for $K\ge2$ and $\alpha\ne0$ the fields of weight one and two generate the W-algebras, also
  for $K_1$ even and $K_2$ odd matrix indices with $K_1\ne K_2$.
  The collapsing levels that appear in the library are due to Arakawa, van Ekeren and
  Moreau ([arXiv:2102.13462](https://arxiv.org/abs/2102.13462)) for $K=2$ and even $L$,
  and to Adamović, Möseneder Frajria and Papi
  ([arXiv:2203.08497](https://arxiv.org/abs/2203.08497)) in general. Xie and Yan
  ([arXiv:1902.02838](https://arxiv.org/abs/1902.02838)) had conjectured them for
  $L\ge K$, with $K$ and $L+1$ coprime.
* **Matrices on the sphere.** The Calogero Hamiltonian with exchange of spins goes back to
  Ha and Haldane ([arXiv:cond-mat/9204017](https://arxiv.org/abs/cond-mat/9204017)) and to
  Minahan and Polychronakos
  ([arXiv:hep-th/9206046](https://arxiv.org/abs/hep-th/9206046)), and the operators of
  first order that commute with it to Bernard, Gaudin, Haldane and Pasquier
  ([arXiv:hep-th/9301084](https://arxiv.org/abs/hep-th/9301084)) and to Hikami and Wadati,
  J. Phys. Soc. Jpn. 62 (1993) 4203. Gaiotto, Rapčák and Zhou showed that it commutes with
  the correlators of matrix Miura operators of one kind. For spins in a superspace the
  Hamiltonian is in Ahn and Koo
  ([arXiv:hep-th/9505060](https://arxiv.org/abs/hep-th/9505060)), and for one even and one odd
  spin state in Freedman and Mende, Nucl. Phys. B 344 (1990) 317. Estienne and Bernevig
  ([arXiv:1107.2534](https://arxiv.org/abs/1107.2534)) and Creutzig and Hikida
  ([arXiv:1906.05868](https://arxiv.org/abs/1906.05868)) studied fields of two kinds with
  matrix indices in connection with cosets. Gaiotto and Zeng defined matrix Miura
  operators of two kinds as products of such fields. For one copy of the currents these
  fields are primary fields of Knizhnik and Zamolodchikov, Nucl. Phys. B 247 (1984) 83.

[Where the results come from](Reference.md#where-the-results-come-from) lists
the sources of each part and says what the library proves.

WInfinity is software infrastructure, not a paper. It was made to formalize known results.
In the process some further proofs emerged, and some of them cover open conjectures. For
example, Creutzig, Kovalchuk, Linshaw, Song and Suh
([arXiv:2612.08865](https://arxiv.org/abs/2612.08865), §2.1) describe triality for three
positive labels as open, and the library proves it at irrational $\Psi$. For matrices of
fields it proves that the exchange of $\varepsilon_2$ and $\varepsilon_3$ is an
isomorphism, if both are invertible. Creutzig and Hikida (§4.1 of their first paper) and
Eberhardt and Procházka stated this on the basis of the level and the central charge.
Gaiotto, Rapčák and Zhou proved it for two algebras that act through the modes of the
W-algebra (Proposition 2.4.1 and §7 of their paper). The proof here rests on a realization
that Rapčák conjectured (Conjecture 3). For matrices with even and odd indices the library
proves that the universal algebra and its coproduct exist, for all parameters. Rapčák conjectured
both in the same paper (Conjectures 1 and 2). That associativity determines the algebra, which
is also a part of Conjecture 1, is not proved here. For integral lengths the coproduct was known
for $K_1\ne K_2$ and $K_1,K_2\ge2$: it is the parabolic induction of Kodera and Ueda
([arXiv:2107.00780](https://arxiv.org/abs/2107.00780), §12), see also Bao
([arXiv:2208.13395](https://arxiv.org/abs/2208.13395), §5.1). Lean has checked these proofs, but people have not
yet understood them. So we do not present them as new scientific results, and we do not
claim priority. If a proof on paper appears later, an acknowledgment of the library would
be welcome.

## Choose a starting point

Each row lists the imports of the runnable examples in reading order.
To try one block, build just the module in its `import` line.

| Guide | A question to try | Example imports |
| --- | --- | --- |
| [1 · Vertex algebras and free fields](Guides/FreeFields.md) | What does a double pole tell us about oscillators? | `VertexAlgebraTools.Basic.Definition`<br>`VertexAlgebraTools.FreeBosons.CurrentModes` |
| [2 · Miura construction and recognition](Guides/Miura.md) | Which fields survive in two bosons? | `W1Infinity.Truncation` |
| [3 · Miura operators and the Calogero Hamiltonian](Guides/Calogero.md) | How does a Calogero Hamiltonian determine the vacuum correlators? | `W1Infinity.Calogero.Powers`<br>`W1Infinity.Calogero.Reconstruction` |
| [4 · Degenerate fields on the sphere](Guides/DegenerateFields.md) | What do two pairs of degenerate fields see of each other? | `W1Infinity.Calogero.PairCorrelators`<br>`W1Infinity.Calogero.PairReconstruction`<br>`W1Infinity.Degenerate.ModuleReconstruction` |
| [5 · Affine Yangian and M2](Guides/Yangian.md) | How do two charts give the Yangian? | `W1Infinity.Yangian.Shifted.Image`<br>`W1Infinity.Yangian.Gluing.Injection`<br>`W1Infinity.Yangian.Modes.ModeKernel` |
| [6 · Plane partitions and corner modules](Guides/Boxes.md) | At which weight does a forbidden box first matter? | `W1Infinity.Boxes.PlanePartition` |
| [7 · BRST reduction and triality](Guides/BRST.md) | How do two corner labels exchange places? | `W1Infinity.BRST.Hook.Triality` |
| [8 · Matrices of fields](Guides/Matrices.md) | What survives of triality? | `RectangularW.Presentation`<br>`RectangularW.RankOne`<br>`RectangularW.Duality`<br>`RectangularW.Coincidences`<br>`RectangularW.Super.Presentation` |
| [9 · Matrices on the sphere](Guides/MatrixSphere.md) | How do particles with a spin and with a dual spin interact? | `RectangularW.Sphere.Correlators`<br>`RectangularW.Sphere.Reconstruction`<br>`RectangularW.Degenerate.IrreducibleModules`<br>`RectangularW.Super.Sphere.Correlators` |
| [Tools for another vertex algebra](Guides/Tools.md) | What can I use if my algebra is not here? | `VertexAlgebraTools.SimpleQuotients.FromOperatorProducts`<br>`VertexAlgebraTools.AffineAlgebras.LieAlgebras`<br>`VertexAlgebraTools.SimpleQuotients.Simplicity`<br>`VertexAlgebraTools.Correlators.Reconstruction`<br>`VertexAlgebraTools.Correlators.WardIdentities`<br>`VertexAlgebraTools.OperatorProducts.VacuumFunctional`<br>`VertexAlgebraTools.OperatorProducts.EvenGenerators`<br>`VertexAlgebraTools.Modules.LowestSpaces` |

The short [zero-mode guide](Guides/ZeroModes.md) explains how to test
whether a highest weight descends to a corner. Try
[five worked examples](WorkedExamples.md), from a single free boson to a
nonsimple corner, or follow the longer [examples](Examples.md). For two matrix Miura
factors there is a list of [all operator products](Guides/WorkedMatrices.md) of the
generators. To trace an import,
open the [dependency explorer](Imports.html) from your copy of the library in a
browser. It works offline. Search by module, topic or declaration from the
companion, inspect imports and users, or find a shortest path to a prerequisite.
Try `first relation` or `ker_corner`.

## Try one proof

Install [Lean with elan](https://lean-lang.org/install/) and Git. Clone the
repository, fetch the Mathlib cache and build the plane-partition module for
the first calculation. This needs network access and about 12 GB of disk space,
3 GB for Lean and most of the rest for Mathlib. The files
`lean-toolchain` and `lake-manifest.json` select version v4.36.0 of both.

```sh
git clone https://github.com/DGaiotto/WInfinity
cd WInfinity
lake exe cache get
lake build --wfail W1Infinity.Boxes.PlanePartition
```

Copy the entire Lean block from [guide 6](Guides/Boxes.md), including
its `import` line, into `Try.lean` in this directory. Run `lake env lean Try.lean`.
Success is silent. You have proved that any plane partition containing a
box must contain at least as many boxes as the cuboid below it.

## Check the full library

The following commands check the arrangement of the files, build all modules, audit
their axioms and test the documentation. Run them in the same directory, after
`lake exe cache get`. The three checkers require Python 3.9 or later. On four cores
the full build takes 30 to 40 minutes. It needs about 3 GB more.

```sh
python3 -I check_structure.py
lake build --wfail VertexAlgebraTools W1Infinity RectangularW OldNames
lake env lean -DwarningAsError=true VertexAlgebraTools/Audit.lean
lake env lean -DwarningAsError=true W1Infinity/Audit.lean
lake env lean -DwarningAsError=true RectangularW/Audit.lean
python3 -I check_examples.py
python3 -I check_downstream.py
```

The first command checks that `VertexAlgebraTools` imports nothing from the other two
libraries, and that each of its directories imports only the directories in front of
it that [the script](check_structure.py) lists. The last command uses the Lake
configuration below in a fresh project, with your copy of the library in place of the
address. It checks the inherited
revisions and compiles the sample proof and the five worked examples as
separate client modules.

[`VertexAlgebraTools`](VertexAlgebraTools.lean), [`W1Infinity`](W1Infinity.lean) and
[`RectangularW`](RectangularW.lean) import the entire libraries. The three separate
audits, for example [that of W1Infinity](W1Infinity/Audit.lean), traverse the
declarations of the libraries and permit only `propext`, `Classical.choice` and
`Quot.sound` as axioms. They print the number of declarations and the statements
of selected results. Any other axiom would appear as an error.

## Use WInfinity in another project

Create an empty directory. Save the line `leanprover/lean4:v4.36.0` in it as
`lean-toolchain`, and the following as `lakefile.toml`.

```toml
name = "WInfinityClient"

[[require]]
name = "WInfinity"
git = "https://github.com/DGaiotto/WInfinity"
rev = "main"

[[lean_lib]]
name = "Client"
leanOptions = { autoImplicit = false, relaxedAutoImplicit = false }
```

Save the following as `Client.lean`. It is the rank-three case of
[Linshaw's polynomial](Reference.md#linshaws-coordinate). Here $c'$ is the
central charge after removing the current. Substituting $N=3$ gives
$\lambda(22+5c')=8$.

```lean
import W1Infinity.WInftyClassification

open VertexAlgebraTools W1Infinity W1Inf

example {K : Type*} [Field K] [Algebra ℚ K] (a b : K) (ψ : Kˣ) (lam : K)
    (h : -a * b * (ψ : K) = 3) (hl : lam * normalizedMu a b ψ = 1) :
    lam * (22 + 5 * (centralCharge a b (ψ : K) - 1)) = 8 := by
  have p := linshaw_polynomial a b ψ 3 lam (by simpa using h) hl
  norm_num at p
  linear_combination p
```

Run these commands in the new directory. The first one also fetches the
Mathlib cache, another 8 GB. Keep the generated `lake-manifest.json` with your
project. It pins the revisions of the library and of its dependencies.

```sh
lake update
lake build --wfail Client
```

If a file of your project imports modules of Mathlib itself, Lake prints a warning, and
`--wfail` makes it an error. Then leave out `--wfail`, or write `module` in the first
line of the file.

In a project that exists already, add the `[[require]]` block and run
`lake update WInfinity`. The project has to use Lean v4.36.0, and Mathlib
v4.36.0 if it requires Mathlib itself.

To change the library and your project together, put the path of your clone in
place of the lines `git` and `rev`, for example `path = "../WInfinity"` for a
clone next to the project. Then run `lake update` again. Without this, Lake
continues to use the copy from GitHub. The package name is `WInfinity`. Lean
imports begin with `VertexAlgebraTools`, `W1Infinity` or `RectangularW`.

The general files of version 0.2.0 were a part of `W1Infinity`. Their old names and
the old names of their theorems still work, as the [change log](CHANGELOG.md#names-of-version-020)
explains.

## Parameters and scope

Start with [`W1Inf R ε₁ ε₂ ψ`](W1Infinity/Definition.lean), where $R$
is a commutative $\mathbb Q$-algebra. Set
$\varepsilon_3=-\varepsilon_1-\varepsilon_2$. The current $J$ has level
$\psi$. It splits off as a Heisenberg factor when $\psi$ is a unit,
leaving its commutant [`wInfty`](W1Infinity/WInfty.lean). The full algebra
exists even at level zero. For the free-field comparison with BRST corners,
work over a characteristic-zero field with $\varepsilon_1\ne0$ and
$\Psi=-\varepsilon_2/\varepsilon_1\notin\mathbb Q$.

For matrices start with [`MatW1Inf I R ε₁ ε₃ c`](RectangularW/Definition.lean), where $I$
is the set of the $K\ge2$ matrix indices. Its arguments are
$\varepsilon_1,\varepsilon_3,\mathsf c$, and
$K\varepsilon_1+\varepsilon_2+\varepsilon_3=0$. If the indices have the parities `p`, the
algebra is the vertex superalgebra [`Super.MatW1Inf p R ε₁ ε₃ c`](RectangularW/Super/Definition.lean), and
in the last equation $K$ is replaced by the number of the even indices minus the number of the odd
ones.
[Guide 8](Guides/Matrices.md#what-is-not-proved) says what is not proved.

Three boundaries are useful when reading the proofs.

* The theorem on the [vacuum determinant](W1Infinity/KacDeterminant/Factorization.lean)
  says which factors occur. A closed formula for their multiplicities is
  outside this theorem.
* The algebra of M2 branes, a version of the deformed double current algebra of
  $`\mathfrak{gl}_1`$, [embeds](W1Infinity/Yangian/Gluing/Injection.lean) into the affine Yangian, over
  every commutative $\mathbb Q$-algebra. An element of the affine Yangian acts by zero on all modules
  of $W_{1+\infty}$ of the level $z$ exactly if it is a multiple of $\psi_0-z$
  ([ModeKernel](W1Infinity/Yangian/Modes/ModeKernel.lean)). The image is dense in the completed
  algebra of modes: on a given finite list of vectors every completed mode acts like some element of
  the affine Yangian. In general this element depends on the list.
* [Conformal triality](W1Infinity/BRST/Hook/Triality.lean), the conjecture of
  Gaiotto and Rapčák, is proved for all nonnegative corner labels at irrational
  $\Psi$. Rational values are not covered. The reductions of
  [modules with three diagrams](Guides/BRST.md) have additional hypotheses.

## Authors

Davide Gaiotto, Claude, ChatGPT and Gemini. The last three are AI systems. They
devised the proofs and wrote the Lean code and the texts. Davide Gaiotto started
the project in order to formalize his papers with Miroslav Rapčák and Yehao Zhou,
and guided the AI systems. He has neither written nor read any of the Lean code.
Lean has checked every proof. Whether the definitions and statements mean what
the texts say has so far been checked only by AI systems.

To cite the library, use the entry in [CITATION.cff](CITATION.cff) and give the
commit or the release tag that you used. For a mathematical result please cite
its [sources](Reference.md#where-the-results-come-from) as well. If a source is
missing or misquoted, please [tell us](CONTRIBUTING.md).

Copyright 2026 Davide Gaiotto. WInfinity is distributed under the
[Apache License 2.0](LICENSE).

[Changes](CHANGELOG.md) · [Contributing](CONTRIBUTING.md)
