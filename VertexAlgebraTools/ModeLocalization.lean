module

public import VertexAlgebraTools.ModeLocalization.AdNilpotent
public import VertexAlgebraTools.ModeLocalization.Borcherds
public import VertexAlgebraTools.ModeLocalization.Coinvariants
public import VertexAlgebraTools.ModeLocalization.Definition
public import VertexAlgebraTools.ModeLocalization.Fractions
public import VertexAlgebraTools.ModeLocalization.FreeModules
public import VertexAlgebraTools.ModeLocalization.Modules
public import VertexAlgebraTools.ModeLocalization.Operators
public import VertexAlgebraTools.ModeLocalization.TensorProducts
public import VertexAlgebraTools.ModeLocalization.TowerFractions
public import VertexAlgebraTools.ModeLocalization.TowerMaps
public import VertexAlgebraTools.ModeLocalization.Towers

/-!
# Modules in which a mode is inverted

Let `S` be a module over a vertex superalgebra `V` on the space `M`, let `u ∈ V` be even, and let `e = u₍P₎` be one of
its modes. This directory contains the localization `M[e⁻¹]`, on which `e` is invertible, and the quotient
`T_e(M) = M[e⁻¹]/M`, as modules over `V`. It describes bases of them, their behaviour under maps and tensor products,
and the iteration for several modes.

**Conventions.** The base ring is a field that contains `ℚ`, and `S` is a `VertexSuperModule`
(`Modules.SuperModules`). The vector `u` has to be ad-nilpotent (`ModeLocalization.IsAdNilpotent`): for every `a ∈ V`
there is an `N` such that all products `u₍ᵢ₎⋯u₍ⱼ₎a` with `N` modes of nonnegative index vanish. Nothing is assumed
about `M`. The kernel of the map `M → M[e⁻¹]` consists of the vectors that a power of `e` annihilates. The module
`T_e(M)` is called the *twist* of `M`, or the twisted module. This has nothing to do with a twist by an automorphism.

**Definitions.**
* `ModeLocalization.Loc e` and `ModeLocalization.Tw e` (file `Definition`) are the spaces `M[e⁻¹]` and `T_e(M)`, for
  any linear operator `e` on a vector space `M`. On both act the operators `x` with `(ad e)^N x = 0` for some `N`
  (`ModeLocalization.adNil e`). The modes of `V` are of this kind. The fraction `m/e^k` and its class in `T_e(M)` are
  `ModeLocalization.locDiv e m k` and `ModeLocalization.twDiv e m k` (file `Fractions`).
* `ModeLocalization.locModule` and `ModeLocalization.twistModule` (file `Modules`) are the modules over `V` on these
  spaces. A parity on `M`, given as a sign operator (`ModuleSign S`), extends to both.
* `ModeLocalization.twistTower Ds X` (file `Towers`) is the iterated twist of a module `X` with a parity, for a list
  `Ds` of pairs `(u, P)`.

**Theorems.**
* `Fractions`: when two fractions are equal, and how the operators `x` act on a fraction
  (`ModeLocalization.locAct_locDiv`, the Ore formula). A homomorphism of modules induces a homomorphism of the twists
  (`ModeLocalization.twMap_act`).
* `FreeModules`: if the vectors `e^k bᵢ`, `k ≥ 0`, form a basis of `M`, then the classes of `bᵢ/e^{k+1}`, `k ≥ 0`,
  form a basis of `T_e(M)` (`ModeLocalization.Tw.basisOfFree`).
* `Towers`: the same for the iterated twist, if the modes commute (`ModeLocalization.twistTowerBasis`), and the action
  of all modes of `V` on the fractions (`ModeLocalization.twistTower_act_towerDiv`).
* `Operators`: an operator `D` on `M` with `[D, e] = c e` acts on `T_e(M)`. For integers `c`, if `M` is spanned by
  joint eigenvectors of such operators with integral eigenvalues, then so is `T_e(M)`
  (`ModeLocalization.iSup_iInf_eigenspace_twAct`).
* `TensorProducts`: the twist of `X ⊗ Y` at modes of the second factor is `X ⊗ T(Y)`
  (`ModeLocalization.exists_twistTensorEquiv`).
* `TowerMaps`: maps between the iterated twists of modules over two algebras (`ModeLocalization.towerMap`).
* `TowerFractions`: a criterion for a fraction `e^{-1}u` in an iterated twist to be different from zero
  (`ModeLocalization.towerDiv_one_ne_zero`).
* `Coinvariants`: a basis of the quotient of an iterated twist by the images of a set of modes, under the conditions
  of `ModeLocalization.IsCoinvFree`.

Begin with `Modules` and `Fractions`. Their proofs are in `AdNilpotent` and `Borcherds`.

**In other directories.** An example is in `FreePairs.LocalizedFlow`: a twist of the spectral flow of the vacuum
module of symplectic bosons is the vacuum module.

**Sources.** Localization of modules over Lie algebras at root vectors: Deodhar, Invent. Math. 57 (1980), 101–118, and
Mathieu, Ann. Inst. Fourier 50 (2000), 537–592, with the Ore condition in Lemma 4.2. The quotient `M[e⁻¹]/M` is a part
of the twisting functors of Arkhipov, arXiv:math/0105042v1, Sections 2.1 and 2.3, with the iteration in Lemma 2.1.10.
Modules over affine vertex algebras: Futorny and Křižka, arXiv:2002.05586v1, Theorem 4.9. Localization of vertex
algebras at functions: Borisov, arXiv:math/9809094v2, Proposition 3.5, and of their modules: Arakawa, Dai and Song,
arXiv:2610.34953v1, Lemma 3.10 and Theorem 3.12.
-/
