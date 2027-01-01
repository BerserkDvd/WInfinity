# Five calculations with small corners

Read the three subscripts as numbers of bosons of the three kinds. Put
$\varepsilon_3=-\varepsilon_1-\varepsilon_2$ and
$\kappa_3=-1/(\varepsilon_1\varepsilon_2)$. The examples use `a`, `b`
for the first two parameters. The first two calculations only require
these two units in a commutative $\mathbb Q$-algebra. The comparison
with the box basis needs a field and rational independence.

The four corners below are examples in the paper of Gaiotto and Rapčák that
defines these algebras, [arXiv:1703.00982](https://arxiv.org/abs/1703.00982),
§§7.1–7.3 and 8.1.

Every block is a separate file. See [the introduction](README.md) for the
commands and [the companion](Companion.md) for the general theorems.

## One boson · $Y_{0,0,1}$

At $\psi=\kappa_3$ the Miura operator has order one. Its first coefficient
is the sum of the currents of the factors. Here the sum has a single term.
The image contains the generating Heisenberg current, and hence the entire
one-boson algebra. The following proves the key identity in the Fock space.

```lean
import W1Infinity.LowSpin

open VertexAlgebraTools W1Infinity W1Inf Fock

example {R : Type} [CommRing R] [Algebra ℚ R] (a b : Rˣ) :
    toFock a b 1 (J (a : R) b _) = FreeBosons.J 0 := by
  rw [toFock_J, miura_one_eq (mul_level₃ a b), Fin.sum_univ_one]
```

The first missing box is $(0,0,1)$. With coordinates starting at zero
its lower set contains two boxes. Thus the first relation in the box
description occurs in weight two, even though the current survives.

## Two bosons · $Y_{0,0,2}$

Now $\psi=2\kappa_3$. The spin-three coefficient vanishes in the image
(`gen` starts at zero). Subtracting the diagonal Heisenberg stress
tensor leaves the spin-two generator of the commutant, of charge $c-1$.
By the [spanning theorem](W1Infinity/WSl.lean) the words in all modes of this
field, applied to the vacuum, span the commutant. The modes satisfy the
Virasoro relations, so the creation modes are enough, and the field is a
strong generator. This last step is not part of the Lean theorem.

```lean
import W1Infinity.WSl

open VertexAlgebraTools W1Infinity W1Inf

example {R : Type} [CommRing R] [Algebra ℚ R] (a b : Rˣ) :
    toFock a b 2 (gen (a : R) b _ 2) = 0 ∧
    (wSlVirasoro a b 2 (by decide)).omega = wSlGen a b 2 (by decide) 2 ∧
    (wSlVirasoro a b 2 (by decide)).centralCharge =
      centralCharge (a : R) b (2 * level₃ a b) - 1 := by
  refine ⟨toFock_gen_eq_zero a b 2 le_rfl, wSlVirasoro_omega a b 2 _, ?_⟩
  simpa using wSlVirasoro_centralCharge a b 2 (by decide)
```

Over a field with independent parameters, the box $(0,0,2)$ first
excludes the three-box column. The [kernel](W1Infinity/Boxes/Corners/CornerKernel.lean)
is zero below weight three and one-dimensional there. Since the label
has a zero entry, this kernel is the radical. The spin-three relation above
is a nonzero PBW vector before taking the quotient. This identifies the
first null in the **full** algebra, before removing the current.

## Two kinds · $Y_{0,1,1}$

The level equation is $\sigma_3\psi=-(\varepsilon_2+\varepsilon_3)
=\varepsilon_1$. The smallest forbidden diagram is now a square of
four boxes. Compare weight four with weight three for two identical
bosons. Swapping the first two directions changes
$\Psi=-\varepsilon_2/\varepsilon_1$ to $1/\Psi$. In the BRST construction
the two reductions look different. [Triality](W1Infinity/BRST/Hook/Triality.lean)
provides an equivalence preserving the conformal vector. Here we
retain just the underlying vertex algebra equivalence.

```lean
import W1Infinity.BRST.Hook.Triality

open VertexAlgebraTools W1Infinity BRST

example {K : Type} [Field K] [Algebra ℚ K] {Ψ : K}
    (irr : ∀ q : ℚ, algebraMap ℚ K q ≠ Ψ) :
    Nonempty (VertexAlgEquiv K (brstCorner 0 1 1 Ψ).carrier
      (brstCorner 1 0 1 Ψ⁻¹).carrier) :=
  (exists_brstCorner_equiv_inv irr 0 1 1).nonempty
```

## A nonsimple corner · $Y_{1,1,1}$

Adding one to all three labels leaves the level unchanged. In particular,
$(0,0,0)$ and $(1,1,1)$ both give $\psi=0$. Forbidding the origin leaves
only the empty partition. Forbidding $(1,1,1)$ first removes the
$2\times2\times2$ cube in weight eight. The one-box state survives in
$Y_{1,1,1}$ and dies under the [tower map](W1Infinity/Boxes/Corners/CornerQuotients.lean)
to $Y_{0,0,0}$. The latter is the one-dimensional simple quotient.

```lean
import W1Infinity.Boxes.Corners.CornerQuotients

open VertexAlgebraTools W1Infinity GeneratingFunctions W1Infinity.W1Inf

example {K : Type} [Field K] [Algebra ℚ K] {a b c : Kˣ}
    (h : (a : K) + b + c = 0) (hi : LinearIndependent ℚ ![(a : K), (b : K)]) :
    ¬ IsSimpleVertexAlgebra K (YAlgebra a b c h 1 1 1) ∧
      IsSimpleVertexAlgebra K (YAlgebra a b c h 0 0 0) := by
  simp [isSimpleVertexAlgebra_YAlgebra_iff h hi]
```

## The vacuum projection at $\psi=0$

Return to the universal algebra. Send each vector to its vacuum
coefficient times the vacuum. The criterion below shows that this
projection commutes with the entire [M2 action](Guides/Yangian.md) at level
zero. It cannot commute with $J_{-1}$ over a nonzero ring. Creating a current
and then projecting gives zero, while projecting the vacuum and then creating
a current gives $J$. This explains the extra mode in the
[intertwiner criterion](W1Infinity/Yangian/VertexModules/M2Action.lean).

```lean
import W1Infinity.Yangian.HighestWeight.VacuumLine

open VertexAlgebraTools W1Infinity W1Inf

attribute [local instance] VertexModule.adjoint

example {R : Type} [CommRing R] [Algebra ℚ R] [Nontrivial R] (a b : R) :
    let P := vacuumMap a b 0 0
    (∀ x v, P (m2Action a b 0 (W1Inf R a b 0) x v) =
      m2Action a b 0 (W1Inf R a b 0) x (P v)) ∧
      ¬ VertexModule.IsHom R (W1Inf R a b 0) P := by
  refine ⟨(vacuumMap_intertwines_m2_iff a b 0 0).mpr rfl, ?_⟩
  exact fun h => vacuumMap_modeJ_ne a b 0 0 ((isHom_iff_m2.mp h).1 _)
```
