# Longer examples

The library `W1Infinity` constructs $W_{1+\infty}$ over a commutative $\mathbb Q$-algebra,
separates its Heisenberg factor at invertible level, and relates its modules to the
affine Yangian of $\mathfrak{gl}_1$. Its root import is `W1Infinity`. The other two
libraries have [guides](README.md#choose-a-starting-point) of their own.
The examples below use smaller imports.

## Building and checking

The toolchain and dependency lock pin Lean and Mathlib to v4.36.0. From the package directory run

```sh
lake exe cache get
lake build --wfail W1Infinity
lake env lean -DwarningAsError=true W1Infinity/Audit.lean
```

The [audit](W1Infinity/Audit.lean) checks the declarations imported from the library
for dependence on axioms outside `propext`, `Classical.choice` and `Quot.sound`.
It also checks examples of how to use the library. A single module can be built with
a command such as `lake build W1Infinity.Yangian.Shifted.Image`.

## Choosing an import

Read the arrows from prerequisite to result. Each arrow follows one or more Lean imports.
The diagrams show selected paths. The labels are the names to import.

```mermaid
flowchart TD
    W["W1Infinity.Definition"] --> C["W1Infinity.Coproduct"]
    C --> S["W1Infinity.Correlators.SphereReconstruction"]
    S --> Q["W1Infinity.Calogero.Reconstruction"]
    C --> A["W1Infinity.Yangian.Modes.Action"]
    Y["W1Infinity.Yangian.AffineYangian"] --> A
    Y --> M["W1Infinity.Yangian.Shifted.Modes"]
    M --> T["W1Infinity.Yangian.VertexModules.M2Action"]
    A --> T
    A --> V["W1Infinity.Boxes.Corners.VacuumBasis"]
    P["W1Infinity.Boxes.Model.PlanePartitionModel"] --> V
    V --> I["W1Infinity.Boxes.Annihilators.Ideals"]
    I --> K["W1Infinity.KacDeterminant.Factorization"]
    I --> L["W1Infinity.BRST.LimitRealization"]
    L --> H["W1Infinity.BRST.Hook.Triality"]
    B["VertexAlgebraTools.GeneralLinear.Reduction"] --> H
```

For the shifted generators alone, use [Modes](W1Infinity/Yangian/Shifted/Modes.lean).
The [box model](W1Infinity/Boxes/Model/PlanePartitionModel.lean) describes configurations and
residues. The [vacuum basis](W1Infinity/Boxes/Corners/VacuumBasis.lean) identifies states of a
vertex module and needs the Yangian action. The [limit in the BRST calculation](W1Infinity/BRST/LimitRealization.lean)
does not use the sphere formula in `Correlators.SphereReconstruction`.

### When do two parity assignments agree up to relabeling?

On finite index sets it suffices to match the numbers of even and odd indices
separately. A bijection between the even fibers and another between the odd fibers
give a bijection of the index sets. Equality of superdimensions alone would lose the
two counts. For example, adding one even and one odd index preserves their difference.

```lean
import VertexAlgebraTools.OperatorProducts.Commutants

open VertexAlgebraTools

#check exists_equiv_of_count
#check sdim_eq
#check sdim_comp_equiv
```

The [representation](VertexAlgebraTools/Representations/Reindexing.lean) uses this
bijection to rename the matrix units. The [coset fields](W1Infinity/BRST/Fields.lean)
use the same counts to form the two box labels.

```mermaid
flowchart TD
    C["VertexAlgebraTools.OperatorProducts.Commutants"] --> R["VertexAlgebraTools.Representations.Reindexing"]
    M["VertexAlgebraTools.Representations.Morphisms"] --> R
    C --> F["W1Infinity.BRST.Fields"]
    P["W1Infinity.Boxes.PlanePartition"] --> F
    F --> G["W1Infinity.BRST.GradedCurrents"]
    E["W1Infinity.BRST.CosetEven"] --> G
```

### Removing pairs of rows

For the reduction by an odd zero mode, the row maps and the homotopies of generators
can be used before introducing a charge. The proof for contracted matrix products
uses the charge. The proof for the derivation uses reduction along a sublist.

```mermaid
flowchart TD
    R["W1Infinity.BRST.LineOperators.OddElement.OddRows"] --> G["W1Infinity.BRST.LineOperators.OddElement.OddGenerators"]
    R --> M["W1Infinity.BRST.LineOperators.OddElement.OddMatrices"]
    C["VertexAlgebraTools.BRST.OddCharge"] --> M
    C --> S["VertexAlgebraTools.BRST.OddChargeElimination"]
    S --> D["W1Infinity.BRST.LineOperators.OddElement.OddDerivation"]
    G --> D
    D --> F["W1Infinity.BRST.LineOperators.OddElement.OddDifferential"]
    M --> F
```

### Dual letters and spectral flow

The order of the inverted modes is shared by two calculations. The first constructs
the action on polynomials in the dual letters. The second lifts words to closed
vectors in the reduction. For the substitution on a tensor product and its degree
shift, import [TwistDualLetters](W1Infinity/BRST/SpectralFlow/Twist/TwistDualLetters.lean).
The two-sided count enters later, when locating the image of the leading map.

```mermaid
flowchart TD
    I["W1Infinity.BRST.SpectralFlow.Twist.IndexLists"] --> D["W1Infinity.BRST.SpectralFlow.Twist.DualSubstitution"]
    D --> L["W1Infinity.BRST.SpectralFlow.Twist.TwistDualLetters"]
    I --> T["W1Infinity.BRST.SpectralFlow.Twist.TwistData"]
    T --> C["W1Infinity.BRST.SpectralFlow.Twist.ClosedLifts"]
    C --> F["W1Infinity.BRST.SpectralFlow.Twist.ClosedFree"]
    F --> E["W1Infinity.BRST.SpectralFlow.Twist.TwistLeadingEnergy"]
    L --> E
    B["W1Infinity.BRST.SpectralFlow.Count.BiCount"] --> E
```

### What does a dual word contribute?

Fix the shift $\alpha$. Each pair $j=(u_j,m_j)$ with $u_j$ even and
$1\le m_j\le\alpha$ supplies the letter $x_{u_j}$ in mode $m_j-\alpha-1$.
Write this letter $x_j$. The word $W_k$ begins with $k_j$ copies of each $x_j$,
in the order of the pairs, followed by one copy for each odd index and
each mode in the same range. The normalized vector $B_k$ divides $W_k$ by
$\prod_j k_j!$.

To compute the weight of the even part, assign a weight $w(x_j)$ to each
letter and sum $\sum_j k_j w(x_j)$. The formula `sum_map_dualList` works
in any additive commutative monoid. Taking the constant weight one counts
the letters, including the case where every multiplicity is zero.

```lean
import W1Infinity.BRST.SpectralFlow.Twist.TwistDualLetters

open W1Infinity.BRST.Hook

example {I : Type*} [Fintype I] {p : I → VertexAlgebraTools.Parity} {n α : ℕ}
    (k : Fin (rootPairs p α).length → ℕ) :
    (dualList (n := n) p α k).length = ∑ j, k j := by
  simpa [List.map_const', List.sum_replicate] using
    sum_map_dualList (n := n) α k (fun _ => (1 : ℕ))
```

For example, take one even index, one odd index and $\alpha=3$. Use multiplicities
$2,0,1$ at $m=1,2,3$ for the even index. The even part has three letters and
degree $2\cdot2+0\cdot1+1\cdot0=4$. The odd part contributes three letters of
total degree $2+1+0=3$. Hence the degree is seven. For a monotone flow with
first value three, the same six letters each have rank $-1$, giving rank $-6$.

| Question | Result | Reason |
|---|---|---|
| Which modes occur? | `mem_dualWord_letters` | Each mode is $m-\alpha-1$ with $1\le m\le\alpha$. |
| What is the degree of $W_k$? | `degOp_dualWord` | Each letter contributes $\alpha-m$. |
| What is the rank of the even part? | `absWordRank_dualList` | Each occurrence contributes $-1$ at the first row. |

For the full [substitution on a monomial](W1Infinity/BRST/SpectralFlow/Twist/TwistAbsorptionMonomial.lean),
the negative modes of the $y$ letters split into two cases. When $-m>\alpha$ the
letter is renamed. When $-m\le\alpha$ the theorem requires an odd index and
distinct corresponding dual letters. Each such derivative removes its letter.
The theorem records the resulting word up to permutation and a nonzero scalar.

```lean
import W1Infinity.BRST.SpectralFlow.Twist.TwistAbsorptionMonomial

open W1Infinity.BRST.Hook

#check leadList
#check dualSubst_word_eq
```

```mermaid
flowchart TD
    D["W1Infinity.BRST.SpectralFlow.Twist.TwistDualLetters"] --> M["W1Infinity.BRST.SpectralFlow.Twist.TwistAbsorptionMonomial"]
    D --> R["W1Infinity.BRST.SpectralFlow.Twist.TwistAbsorptionRank"]
    D --> E["W1Infinity.BRST.SpectralFlow.Twist.TwistLeadingEnergy"]
    M --> L["W1Infinity.BRST.SpectralFlow.Twist.TwistAbsorptionLists"]
    N["W1Infinity.BRST.SpectralFlow.Twist.TwistNeg"] --> L
    L --> I["W1Infinity.BRST.SpectralFlow.Twist.TwistAbsorptionIndex"]
    R --> C["W1Infinity.BRST.SpectralFlow.Twist.TwistAbsorptionCongruence"]
    C --> I
```

### Which modes are allowed on each side?

The two lists of gaps determine the allowed modes. For a left row $j$, the mode
$i$ must be negative and $\gamma_j-i$ must avoid the left gaps. The right rows
obey the same rule with the right gaps.

```lean
import W1Infinity.BRST.SpectralFlow.Count.BiModes

open W1Infinity.BRST.Hook

#check mem_biModes_castAdd
#check mem_biModes_natAdd
#check biFreeDeg
```

[BiCount](W1Infinity/BRST/SpectralFlow/Count/BiCount.lean) uses these modes to bound
dimensions. The [rank bound](W1Infinity/BRST/SpectralFlow/Twist/TwistAbsorptionRank.lean)
uses the modes and the filtration on free words. The congruence combines the rank bound
with the absorption calculation.

```mermaid
flowchart TD
    M["W1Infinity.BRST.SpectralFlow.Count.BiModes"] --> B["W1Infinity.BRST.SpectralFlow.Count.BiCount"]
    M --> R["W1Infinity.BRST.SpectralFlow.Twist.TwistAbsorptionRank"]
    S["W1Infinity.BRST.SpectralFlow.LeadingTerms.FlowSubstitution"] --> R
    D["W1Infinity.BRST.SpectralFlow.Twist.TwistDualLetters"] --> R
    B --> A["W1Infinity.BRST.SpectralFlow.Twist.TwistAbsorption"]
    A --> C["W1Infinity.BRST.SpectralFlow.Twist.TwistAbsorptionCongruence"]
    R --> C
```

## Which shifted modes come from M2?

The [Yangian guide](Guides/Yangian.md) introduces the M2 algebra and its map to
the affine Yangian $Y$. Take arbitrary parameters $\sigma_2,\sigma_3$ in a
commutative $\mathbb Q$-algebra $R$.
Write $S$ for the image of the [M2 homomorphism](W1Infinity/Yangian/Shifted/Homomorphism.lean)
and $T$ for the [shifted subalgebra](W1Infinity/Yangian/Shifted/Image.lean)
generated by $e_{j+1},f_j,\psi_j$ for $j\geq 0$. This choice of shift omits $e_0$.

* Inside $Y$, one has $T=S[\psi_0]$. Adjoining $e_0$ to $S$ generates $Y$.
* The commuting modes $\psi_0,e_0$ generate a polynomial algebra $P$.
  The [intersection theorems](W1Infinity/Yangian/VertexModules/MissingMode.lean) give
  $P\cap S=R$ and $P\cap T=R[\psi_0]$. Both inclusions $S\subset T\subset Y$ are
  strict whenever $R$ is nonzero.
* In every representation where $\psi_0$ acts by a scalar, $S$ and $T$ have the
  same image. This includes level zero.
* The homomorphism is [injective](W1Infinity/Yangian/Gluing/Injection.lean), so $S$ is a
  copy of the M2 algebra. For the parameters $\mathbb C[\varepsilon_1,\varepsilon_2]$ this follows
  from Proposition 4.6.9 of Gaiotto, Rapčák and Zhou,
  [arXiv:2309.16929](https://arxiv.org/abs/2309.16929).

```lean
import W1Infinity.Yangian.VertexModules.MissingMode

open W1Infinity.Yangian.Shifted

example {R : Type*} [CommRing R] [Algebra ℚ R] [Nontrivial R] (a b : R) :
    (m2ToYangian a b).range < shifted a b ∧ shifted a b < ⊤ :=
  ⟨m2_range_lt_shifted a b, shifted_lt_top a b⟩

#check map_shifted_of_level
#check evalPsiE_mem_shifted_iff
#check W1Infinity.W1Inf.isHom_iff_m2
```

For the proof, act on the vacuum at an indeterminate level. Every M2 element
acts on the vacuum line by a scalar independent of that level. The operator $e_0$
acts by $J_{-1}$, so the coefficient of the PBW word with $n$ undifferentiated
currents recovers the coefficient of $e_0^n$. For arbitrary $\sigma_2,\sigma_3$
one first splits the parameter cubic by an injective ring extension.

On any [vertex module](W1Infinity/Yangian/VertexModules/M2Action.lean) over $W_{1+\infty}$,
the M2 action together with $J_{-1}$ determines submodules and intertwiners
(`isSubmodule_iff_m2` and `isHom_iff_m2`).

The extra mode matters even for endomorphisms. Send a state at level $\psi$
to its vacuum coefficient times the vacuum at level $\chi$. This
[vacuum map](W1Infinity/Yangian/HighestWeight/VacuumLine.lean) intertwines M2 exactly when
$\psi=0$, independently of $\chi$. Indeed $J_1 J=\psi\mathbf 1$ forces the
condition, and at level zero the counit gives the converse. For $\psi=\chi=0$
the resulting projection commutes with the whole shifted algebra. It kills $J$
but fixes the vacuum, so it cannot commute with $J_{-1}$ over a nonzero ring.

## How do intertwiners specialize?

For a ring map $g:R\to S$ between commutative $\mathbb Q$-algebras, transport
the three parameters along $g$. A $g$-semilinear map between modules intertwines
the vertex actions exactly when it intertwines the
[affine Yangian actions](W1Infinity/Yangian/VertexModules/ModuleBaseChange.lean).
One can instead check $J_{-1}$ together with
[the shifted Yangian or M2](W1Infinity/Yangian/VertexModules/M2BaseChange.lean).

Here the first example extends constants and evaluates back. The second
specializes the level $X$ to zero, including the action of an arbitrary
Yangian element. Neither example needs a field.

```lean
import W1Infinity.Yangian.VertexModules.M2BaseChange

open VertexAlgebraTools W1Infinity GeneratingFunctions W1Infinity.Yangian Polynomial

variable {R : Type*} [CommRing R] [Algebra ℚ R] (a b : R)

example (v : W1Inf R a b 0) :
    W1Inf.map (evalRingHom (0 : R)) (by simp) (by simp) (by simp)
      (W1Inf.map (C : R →+* R[X]) rfl rfl rfl v) = v := by
  apply W1Inf.ext
  ext m
  simp [W1Inf.map_coeff]

example (x : AffineYangian (sigma₂ (C a) (C b)) (sigma₃ (C a) (C b)))
    (v : W1Inf R[X] (C a) (C b) X) :
    W1Inf.map (evalRingHom (0 : R)) (by simp) (by simp) (by simp)
        (W1Inf.yangianActionAdjoint (C a) (C b) X x v) =
      W1Inf.yangianActionAdjoint a b 0
        (AffineYangian.specialize (evalRingHom (0 : R))
          (by rw [map_sigma₂]; simp) (by rw [map_sigma₃]; simp) x)
        (W1Inf.map (evalRingHom (0 : R)) (by simp) (by simp) (by simp) v) :=
  W1Inf.map_yangianActionAdjoint_of_eq (evalRingHom (0 : R)) (C a) (C b) X
    (by simp) (by simp) (by simp) x v

#check W1Inf.isHomOver_iff_shifted
```

## What determines a box configuration?

The [plane-partition model](W1Infinity/Boxes/Model/PlanePartitionModel.lean) describes
which weights can occur, which boxes can be added or removed, and the residues.
At independent roots the multiset of weights determines the plane partition.
The model itself makes sense at every scalar level. Constructing a basis in a
particular module requires a separate argument.

```lean
import W1Infinity.Boxes.Model.PlanePartitionModel

open VertexAlgebraTools W1Infinity

example {K : Type*} [Field K] [Algebra ℚ K] {a b : K}
    (h : LinearIndependent ℚ ![a, b]) (ψ : K) :
    (planePartitionModel h ψ).mem = Set.range (PlanePartition.weights a b) :=
  planePartitionModel_mem h ψ

#check @Yangian.BoxModel.exists_isStates
```

For the geometry of three Young diagrams, start with
[leg cuts](W1Infinity/Boxes/Legs/LegCuts.lean) and
[diagonal slices](W1Infinity/Boxes/Flow/FlowSlices.lean).
For invariant subspaces of a family of diagonal operators, use
[joint eigenbases](VertexAlgebraTools/Algebra/JointEigenbases.lean).

## Can the vacuum basis be chosen polynomially in the level?

Fix a field $K$ of characteristic zero and two roots linearly independent over
$\mathbb Q$. Start from the [box basis](W1Infinity/Boxes/Corners/VacuumBasis.lean) at
level zero. Extend scalars to $K[X]$ and transport this basis to level $X$ by
an isomorphism preserving the vacuum, weights and all raising operators $e_j$.

Every evaluation $X\mapsto a$ gives exactly the prescribed box states at level
$a$, since those operators and the vacuum determine the states. This also
proves uniqueness over $K[X]$ by evaluating each PBW coefficient. The
[family theorem](W1Infinity/Boxes/Annihilators/LevelFamily.lean) works over any commutative
$K$-algebra and all its $K$-points. Uniqueness here uses the polynomial ring.

```lean
import W1Infinity.Boxes.Annihilators.LevelFamily

open VertexAlgebraTools W1Infinity GeneratingFunctions W1Infinity.W1Inf Polynomial

example {K : Type*} [Field K] [Algebra ℚ K] {a b : K}
    (h : LinearIndependent ℚ ![a, b]) (v : W1Inf K[X] (C a) (C b) X) (π : PlanePartition) :
    eval 0 ((polynomialBoxBasis h).repr v π) =
      (boxBasis h 0).repr (W1Inf.map (evalRingHom (0 : K)) (by simp) (by simp) (by simp) v) π :=
  eval_polynomialBoxBasis_repr h 0 v π
```

## Which parameters determine the conformal algebra?

[The full family](W1Infinity/Definition.lean) is `W1Inf R ε₁ ε₂ ψ`. All three
parameters may vanish. Set $\varepsilon_3=-\varepsilon_1-\varepsilon_2$ and let
$\sigma_2,\sigma_3$ be the elementary symmetric polynomials in the three roots.
For a unit $\psi$, [decoupling](W1Infinity/WInfty.lean) gives
$W_{1+\infty}\simeq H(\psi)\otimes W_\infty$. The commutant is `WInf ε₁ ε₂ ψ`.

For the commutant, take $x=\sigma_2\psi$ and $y=\sigma_3^2\psi^3$.
The central charge $c'$ and the normalized spin-three coefficient $r$ are

$$
c'=-1-x-y,\qquad r=\mu/\rho=-8-4x-y,\qquad \rho=(2\psi)^{-1}.
$$

The linear part has determinant $-3$. Thus the two coordinate systems determine
each other, including at $\mu=0$. Within this family, [conformal equivalence](W1Infinity/WInftyClassification.lean)
is equivalent to equality of $c'$, $r$ and the square class of the unit $\psi$.
Over an ordered field, taking both roots zero gives the same pair $(-1,-8)$
at levels $\psi$ and $-\psi$, yet the two conformal algebras are inequivalent.
Over an algebraically closed field of characteristic zero the square class
is automatic and every pair occurs at any fixed nonzero level.

```lean
import W1Infinity.WInftyClassification

open VertexAlgebraTools W1Infinity W1Inf

example {K : Type*} [Field K] [Algebra ℚ K] [IsAlgClosed K] (ψ : Kˣ) (c : K) :
    ∃ a b : K, centralCharge a b (ψ : K) - 1 = c ∧ normalizedMu a b ψ = 0 :=
  exists_opeCoordinates ψ c 0

#check wInfty_equiv_iff_ope
#check wInfty_zero_not_equiv_neg
```

[Recognition from an abstract vertex algebra](W1Infinity/Uniqueness.lean)
requires additional hypotheses, including primary, charge conjugation and ordered
basis data. The classification of members of the family alone does not give recognition.

## Further entry points

| Question | Where to start |
|---|---|
| How do the finite Miura algebras fit together? | [Ordered PBW basis](W1Infinity/Construction/FiniteMiura.lean) and [finite coproduct](W1Infinity/Construction/FiniteCoproduct.lean) |
| How are the coefficients continued in the rank? | [Polynomial structure constants](W1Infinity/Construction/Interpolation/Constants.lean) and [specialization](W1Infinity/Construction/Interpolation/Continuation.lean) |
| What can be proved without a vertex algebra? | [Affine Yangian presentation](W1Infinity/Yangian/AffineYangian.lean), [M2 presentation](W1Infinity/Yangian/Shifted/Presentation.lean) and [change of parameters](W1Infinity/Yangian/ScalarExtension/Specialization.lean) |
| How do plane partitions enter? | [Order ideals of boxes](W1Infinity/Boxes/PlanePartition.lean) and [ideals of the vertex algebra](W1Infinity/Boxes/Annihilators/Ideals.lean) |
| Which factors occur in the vacuum Gram determinant? | [Factorization](W1Infinity/KacDeterminant/Factorization.lean) determines the support. The formula leaves multiplicities unspecified. |
| When is the full algebra simple? | [Vacuum radical](W1Infinity/NullVectors.lean) and [generic simplicity](W1Infinity/Generic.lean). Over rings with zero divisors the weightwise criterion needs multiplication by the specialized discriminant to be injective. |
| What does the sphere formula determine? | [Reconstruction](W1Infinity/Correlators/SphereReconstruction.lean) and [uniqueness](W1Infinity/Correlators/SphereUniqueness.lean) |
| Which operators commute with a Calogero Hamiltonian? | [DifferentialOperators.CalogeroUniqueness](VertexAlgebraTools/DifferentialOperators/CalogeroUniqueness.lean), [correlators of Miura operators](W1Infinity/Calogero/SphereCorrelators.lean) and [reconstruction](W1Infinity/Calogero/Reconstruction.lean) |
| What does relative BRST reduction recover? | [Cohomology](VertexAlgebraTools/GeneralLinear/Reduction.lean), [conformal triality](W1Infinity/BRST/Hook/Triality.lean) and [line modules](W1Infinity/BRST/LineOperators/LineTriality.lean) |
