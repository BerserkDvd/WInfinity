module

public import VertexAlgebraTools.FreeBosons.Coassociativity
public import VertexAlgebraTools.FreeBosons.CurrentEnergy
public import VertexAlgebraTools.FreeBosons.CurrentModes
public import VertexAlgebraTools.FreeBosons.Decoupling
public import VertexAlgebraTools.FreeBosons.DecouplingBasis
public import VertexAlgebraTools.FreeBosons.Definition
public import VertexAlgebraTools.FreeBosons.Nilpotency
public import VertexAlgebraTools.FreeBosons.Normalization
public import VertexAlgebraTools.FreeBosons.Rescaling
public import VertexAlgebraTools.FreeBosons.TensorProducts
public import VertexAlgebraTools.FreeBosons.UniversalProperty

/-!
# Free bosons, and a U(1) current in any vertex algebra

What is the vertex algebra of free bosons, what are the homomorphisms from it, and when does a U(1) current `a`, that
is `a(z)a(w) ~ κ/(z-w)²`, split off from a vertex algebra as a tensor factor?

**Definitions.** All algebras here are vertex algebras without odd vectors, over a commutative `ℚ`-algebra `R`. The
level `κ ∈ R` is arbitrary, also zero, if nothing else is said.

* `FreeBosons R L κ` (`Definition`) is the vertex algebra of `L` free bosons of the same level, with the operator
  products `Jᵢ(z)Jⱼ(w) ~ δᵢⱼ κ/(z-w)²`. The bosons `FreeBosons.J i` are numbered from `0` to `L - 1`. The space is the
  polynomial ring in variables `x_{i,r}`, `r ≥ 0`, which stand for the operators `Jᵢ₍₋₁₋ᵣ₎`. The zero modes `Jᵢ₍₀₎`
  vanish.
* `IsCurrent a κ` (`CurrentModes`): the vector `a` of a vertex superalgebra is a current of level `κ`, that is
  `a₍₁₎a = κ|0⟩`, and `a₍ₙ₎a = 0` for all other `n ≥ 0`. `IsBosonFamily b κ` (`UniversalProperty`): the `bᵢ` are
  currents of level `κ`, and `bᵢ₍ₙ₎bⱼ = 0` for `i ≠ j` and `n ≥ 0`.
* `IsKilledByModes R a N v` (`CurrentEnergy`): all products of at least `N` positive modes of `a` annihilate `v`.

**Theorems.**

* `bosonHomEquiv` (`UniversalProperty`): the homomorphisms from `FreeBosons R L κ` to a vertex algebra are the
  families of `L` vectors with the property `IsBosonFamily`. The case of one current is `heisenbergHom`.
* `decoupling` (`Decoupling`): let `a` be a current of invertible level `κ` in `V`. Suppose that its zero mode
  vanishes on `V`, and that every vector is annihilated by all products of sufficiently many positive modes of `a`.
  Then `V` is isomorphic to the tensor product of `FreeBosons R 1 κ` and the commutant `commutantOf R a`, by
  `x ⊗ c ↦ x₍₋₁₎c` and `J ↦ a`. Both conditions can be checked on generators (`prod_zero_of_closure` in
  `Constructions.GeneratedImages`, `exists_isKilledByModes_of_closure` in `Nilpotency`). `commutantOf R a` is also the
  commutant of the image of `FreeBosons R 1 κ` (`commutantOfSubalgebra_heisenbergHom`, for any level).
* `commutantBasis` (`DecouplingBasis`): in this situation let `g₀, g₁, …` belong to the commutant. If the ordered
  words in `a, g₀, g₁, …` and their derivatives are a basis of `V`, then those in `g₀, g₁, …` are a basis of the
  commutant.
* `bosonTensorEquiv` (`TensorProducts`): `FreeBosons R L κ ⊗ FreeBosons R M κ ≅ FreeBosons R (L + M) κ`.
  `bosonRescaleEquiv` (`Normalization`): for a unit `u`, `J ↦ u J` is an isomorphism from the level `u² κ` to the
  level `κ`.
* `bosonBasis` (`UniversalProperty`): the ordered words in the bosons and their derivatives are a basis. For the
  bilinear form `FreeBosons.shapovalov` (`Definition`) the monomials are orthogonal; that `Jᵢ₍ₙ₎` and `Jᵢ₍₋ₙ₎` are
  adjoint is proved in the library `W1Infinity`, where the same form is called `fockForm` (theorem `fockForm_J`).

Begin with `Definition` and `CurrentModes`, which has the commutator `[a₍ₘ₎, a₍ₙ₎] = m κ δ_{m+n,0}`
(`IsCurrent.comm_int`). `Rescaling`, `Coassociativity` and `CurrentEnergy`, with the operator `(aa)₍₁₎/(2κ)`, are
tools.

**In other directories.** A conformal vector is not defined here; for an invertible level it is the Sugawara vector
`JJ/(2κ)` of a Lie algebra of dimension one (`AffineCurrents.virasoro` in `AffineAlgebras.ConformalVectors`). Modules
with momentum and vertex operators: `Modules.ShiftByCurrent`, `Modules.VertexOperators`. Correlators of a current:
`Correlators.Wick`. Bosons of different levels: `heisOPE κ` in `OperatorProducts.CommutingCurrents`. Fermions,
symplectic bosons: `FreePairs`. Currents of a Lie algebra: `AffineAlgebras`.

**Sources.** The polynomial model: E. Frenkel, arXiv:math/0007054v4, section 2.3. The universal property and the basis
are the case of a commutative Lie algebra in M. Primc, arXiv:math/9901095, Theorem 5.5, and A. De Sole and V. Kac,
arXiv:math-ph/0511055v3, Proposition 1.20. Decoupling of a current without charged fields: A. Deckmyn and K. Thielemans,
arXiv:hep-th/9306129, section 2.3; K. Thielemans, arXiv:hep-th/9506159, Theorem 5.1.1. For modules of the Heisenberg Lie
algebra: I. Frenkel, J. Lepowsky and A. Meurman, *Vertex Operator Algebras and the Monster* (1988), Theorem 1.7.3.
-/
