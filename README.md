# WInfinity

A Lean 4 library for the vertex algebra $W_{1+\infty}$, its representations,
and the commutant $W_\infty$ of its current.

How can the coefficients of a finite differential operator describe an
infinite vertex algebra? Why does forbidding one box in a plane partition
give a quotient? The guides below follow these questions from the first
definitions to the proofs. Each includes a Lean example you can run on its own.

Lean is a proof assistant, a program that checks every step of a proof. It has
checked all proofs in this library, which use only
[the standard axioms](#check-the-full-library). It cannot check that the
definitions and statements mean what the guides say.

Read [From a product of currents to a forbidden box](Companion.md) for a
continuous account of the argument, with links to the Lean statements.
If you are reading a paper, the [parameter dictionary and theorem index](Reference.md)
translate its notation and point to the corresponding results.

The mathematics comes from many papers. Gaiotto and Rapčák
([arXiv:1703.00982](https://arxiv.org/abs/1703.00982)) defined the corner
algebras $Y_{L,M,N}[\Psi]$, which have three labels and a parameter. They
conjectured triality, a symmetry that permutes the labels and changes $\Psi$
accordingly. Creutzig and Linshaw
([arXiv:2005.10234](https://arxiv.org/abs/2005.10234)) proved it for a zero
label and generic $\Psi$. The universal algebra with two parameters was
constructed by Linshaw ([arXiv:1710.02275](https://arxiv.org/abs/1710.02275)),
without the current, and by Gaiotto, Rapčák and Zhou
([arXiv:2309.16929](https://arxiv.org/abs/2309.16929)) with the Miura operators
that the library also uses. The affine Yangian of $\mathfrak{gl}_1$ and its
action on modules of W-algebras come from Schiffmann and Vasserot
([arXiv:1202.2756](https://arxiv.org/abs/1202.2756)) and Maulik and Okounkov
([arXiv:1211.1287](https://arxiv.org/abs/1211.1287)).
[Where the results come from](Reference.md#where-the-results-come-from) lists
the sources of each part and says what the library proves. WInfinity makes no
claim of novelty, even where the list names no earlier proof.

## Choose a starting point

Each row lists the imports of the runnable examples in reading order.
To try one block, build just the module in its `import` line.

| Guide | A question to try | Example imports |
| --- | --- | --- |
| [1 · Vertex algebras and free fields](Guides/FreeFields.md) | What does a double pole tell us about oscillators? | `W1Infinity.Foundation.Basic`<br>`W1Infinity.VertexAlgebra.Current` |
| [2 · Miura construction and recognition](Guides/Miura.md) | Which fields survive in two bosons? | `W1Infinity.Truncation` |
| [3 · Affine Yangian and M2](Guides/Yangian.md) | Which mode is missing before we fix the level? | `W1Infinity.Yangian.Shifted.Image` |
| [4 · Plane partitions and corner modules](Guides/Boxes.md) | At which weight does a forbidden box first matter? | `W1Infinity.Boxes.PlanePartition` |
| [5 · BRST reduction and triality](Guides/BRST.md) | How do two corner labels exchange places? | `W1Infinity.BRST.Hook.Triality` |

The short [zero-mode guide](Guides/ZeroModes.md) explains how to test
whether a highest weight descends to a corner. Try
[five worked examples](WorkedExamples.md), from a single free boson to a
nonsimple corner, or follow the longer [examples](Examples.md). To trace an import,
open the [dependency explorer](Imports.html) from your copy of the library in a
browser. It works offline. Search by module, topic or declaration from the
companion, inspect imports and users, or find a shortest path to a prerequisite.
Try `first relation` or `ker_corner`.

## Try one proof

Install [Lean with elan](https://lean-lang.org/install/) and Git. Clone the
repository, fetch the Mathlib cache and build the plane-partition module for
the first calculation. This needs network access and about 12 GB of disk space,
3 GB for Lean and most of the rest for its library Mathlib. The files
`lean-toolchain` and `lake-manifest.json` select version v4.36.0 of both.

```sh
git clone https://github.com/DGaiotto/WInfinity
cd WInfinity
lake exe cache get
lake build --wfail W1Infinity.Boxes.PlanePartition
```

Copy the entire Lean block from [guide 4](Guides/Boxes.md), including
its `import` line, into `Try.lean` in this directory. Run `lake env lean Try.lean`.
Success is silent. You have proved that any plane partition containing a
box must contain at least as many boxes as the cuboid below it.

## Check the full library

The following commands build all modules, audit their axioms and test the
documentation. Run them in the same directory, after `lake exe cache get`. The
two checkers require Python 3.9 or later. On four cores the full build takes
about 20 minutes. It needs about 3 GB more.

```sh
lake build --wfail W1Infinity
lake env lean -DwarningAsError=true W1Infinity/Audit.lean
python3 -I check_examples.py
python3 -I check_downstream.py
```

The last command uses the Lake configuration below in a fresh project, with
your copy of the library in place of the address. It checks the inherited
revisions and compiles the sample proof and the five worked examples as
separate client modules.

[`W1Infinity`](W1Infinity.lean) imports the entire library.
The separate [audit](W1Infinity/Audit.lean) traverses the declarations of
the imported library and permits only `propext`, `Classical.choice` and
`Quot.sound` as axioms. It prints the number of declarations and the statements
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

open W1Infinity W1Inf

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

In a project that exists already, add the `[[require]]` block and run
`lake update WInfinity`. The project has to use Lean v4.36.0, and Mathlib
v4.36.0 if it requires Mathlib itself.

To change the library and your project together, put the path of your clone in
place of the lines `git` and `rev`, for example `path = "../WInfinity"` for a
clone next to the project. Then run `lake update` again. Without this, Lake
continues to use the copy from GitHub. The package name is `WInfinity`. Lean
imports begin with `W1Infinity`.

## Parameters and scope

Start with [`W1Inf R ε₁ ε₂ ψ`](W1Infinity/Definition.lean), where $R$
is a commutative $\mathbb Q$-algebra. Set
$\varepsilon_3=-\varepsilon_1-\varepsilon_2$. The current $J$ has level
$\psi$. It splits off as a Heisenberg factor when $\psi$ is a unit,
leaving its commutant [`wInfty`](W1Infinity/WInfty.lean). The full algebra
exists even at level zero. For the free-field comparison with BRST corners,
work over a characteristic-zero field with $\varepsilon_1\ne0$ and
$\Psi=-\varepsilon_2/\varepsilon_1\notin\mathbb Q$.

Three boundaries are useful when reading the proofs.

* The theorem on the [vacuum determinant](W1Infinity/KacDeterminant/Factorization.lean)
  says which factors occur. A closed formula for their multiplicities is
  outside this theorem.
* The [M2 homomorphism](W1Infinity/Yangian/Shifted/Homomorphism.lean) maps the
  algebra of M2 branes to the affine Yangian. Its injectivity is not proved in
  this library. Over $\mathbb C[\varepsilon_1,\varepsilon_2]$ it follows from
  Gaiotto, Rapčák and Zhou, [arXiv:2309.16929](https://arxiv.org/abs/2309.16929),
  Proposition 4.6.9.
* [Conformal triality](W1Infinity/BRST/Hook/Triality.lean), the conjecture of
  Gaiotto and Rapčák, is proved for all nonnegative corner labels at irrational
  $\Psi$. Rational values are not covered. The reductions of
  [modules with three diagrams](Guides/BRST.md) have additional hypotheses.

## Authors

Davide Gaiotto, Claude, ChatGPT and Gemini. The last three are AI systems.
To cite the library, use the entry in [CITATION.cff](CITATION.cff) and give the
commit or the release tag that you used. For a mathematical result please cite
its [sources](Reference.md#where-the-results-come-from) as well.

Copyright 2026 Davide Gaiotto. WInfinity is distributed under the
[Apache License 2.0](LICENSE).

[Changes](CHANGELOG.md) · [Contributing](CONTRIBUTING.md)
