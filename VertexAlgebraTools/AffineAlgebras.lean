module

public import VertexAlgebraTools.AffineAlgebras.ConformalVectors
public import VertexAlgebraTools.AffineAlgebras.FreeGhosts
public import VertexAlgebraTools.AffineAlgebras.GhostCurrents
public import VertexAlgebraTools.AffineAlgebras.Ghosts
public import VertexAlgebraTools.AffineAlgebras.LieAlgebras
public import VertexAlgebraTools.AffineAlgebras.LieSuperalgebras
public import VertexAlgebraTools.AffineAlgebras.ShiftedConformalVectors
public import VertexAlgebraTools.AffineAlgebras.Sugawara

/-!
# Affine vertex algebras of Lie algebras and superalgebras, and ghosts

What is the affine vertex algebra of a Lie algebra with an invariant form, what is its simple quotient, and when do
currents have a conformal vector? The directory also contains the ghosts of a Lie superalgebra and the currents that
are bilinear in them. The base ring is a commutative `ℚ`-algebra. There is no separate parameter for the level: the
form `κ` in `x(z)y(w) ~ κ(x,y)/(z - w)² + [x,y](w)/(z - w)` contains it, and `κ` can be degenerate or zero. The Lie
algebra is described in two ways, and no general theorem of the library connects them. In particular there is no
conformal vector for the algebra `AffineVoa b κ` of the first description. The Sugawara vector is available for
`AffineCurrents`, that is, for a Lie superalgebra that is given by its structure constants.

**A Lie algebra `𝔤` in the sense of Mathlib** (`LieAlgebras`), with a basis `b`, finite or infinite, and a symmetric
invariant bilinear form `κ`.
* `AffineVoa b κ` is the universal affine vertex algebra, and `affineCur b κ` maps the elements of `𝔤` to their
  currents. It is `Voa D` for the list `D = lieOPE b κ`, which satisfies the Jacobi identity (`lieOPE_isLie`). So the
  theorems of `OperatorProducts` apply, for example on the basis of ordered words. For matrices this list is `glOPE`
  (`glOPE_eq_lieOPE`).
* `affineHomEquiv`: the homomorphisms from it to a vertex algebra `W` are the linear maps `𝔤 → W` with the operator
  products above (`IsLieCurrent κ`). Another basis gives an isomorphic algebra (`exists_affineVoa_equiv`).
* Over a field the quotient by the null vectors is simple (`simpleAffine_simple`). It contains `𝔤` if `κ` is not
  degenerate (`simpleAffine_cur_injective`). A vector that the positive modes of all currents annihilate is null, if
  its vacuum expectation value is zero (`mem_rad_of_singular`).

**A Lie superalgebra `g : SuperLie I 𝕜`** (`LieSuperalgebras`), given by the parities `|a|` and the structure
constants `f_ab^c` for a homogeneous basis with a finite index set `I`.
* `InvariantForm g` is an even, supersymmetric, invariant form, and `InverseForm κ` its inverse. `AffineCurrents κ V`
  are currents `J` of `g` with the form `κ` in some vertex superalgebra `V`.
* `Sugawara`, `ConformalVectors`: let `Y` be the inverse of the form `2κ + killing` (`IsSugawaraForm`). For the vector
  `Ω = ∑ Y_ac J_a₍₋₁₎J_c` the currents are primary fields of weight one (`AffineCurrents.Ω_X`). If `Ω₍₀₎` is the
  translation operator, then `Ω` is a conformal vector of the central charge `2 ∑ Y_ac κ_ac`
  (`AffineCurrents.virasoro`). This is so if the currents generate `V`; to prove it see `zeroMode_eq_T` in
  `OperatorProducts.ProductWeights`.
* `Ghosts`: ghosts `b`, `c` of the parity `|a| + 1` with `c^a(z)b_e(w) ~ δ/(z - w)` in some vertex superalgebra
  (`GhostFields g W`), with the ghost number `+1` for `c` and `-1` for `b` (`GhostFields.num`). Over a field a vector
  of positive ghost number is zero if all modes `b_a₍ₘ₎`, `m ≥ 0`, annihilate it (`GhostFields.detect`). This assumes
  that the energy of the ghosts, with the weights one for `b` and zero for `c`, is diagonalizable with the eigenvalues
  `0, 1, 2, …`, as in the algebra of free pairs (`ghostFields`, `ghostFields_positive` in `FreeGhosts`).
* `GhostCurrents`: every matrix defines a current that is bilinear in the ghosts (`GhostFields.matrixCurrent`). For
  the adjoint representation these are currents of `g` whose form is the Killing form (`GhostFields.J`,
  `GhostFields.J_J_zero`, `GhostFields.J_J_pos`).
* `ConformalVectors`: for ghosts the conformal vector `Ω = -∑ b_a₍₋₁₎∂c^a`, if `Ω₍₀₎ = T` (`GhostFields.virasoro`).
  `ShiftedConformalVectors`: the conformal vector `ω + ∂h` for a current `h` (`exists_shifted`).

Begin with `LieAlgebras` or with `LieSuperalgebras`; all other files use the second one.
**In other directories.** The universal affine algebra of `𝔤𝔩(M|L)`: `AffineGl` and `VGl` in `OperatorProducts`. Its
currents as `AffineCurrents` (`GeneralLinear.glCurrents`), its Killing form, its invariant forms:
`GeneralLinear.Definition`. For other Lie superalgebras one writes down a list of operator products
(`OperatorProducts`) and checks the conditions `IsLie`; the library has no such list for a given `SuperLie`. The BRST
operator: `BRST.Charge`. Induced modules: `WeylModules`. A single current: `FreeBosons`.

**Sources.** Universal affine vertex algebras: Frenkel and Zhu, Duke Math. J. 66 (1992), 123; for any Lie algebra with
an invariant form Lian, Comm. Math. Phys. 163 (1994), 307. The Sugawara vector for the inverse of `2κ + killing`:
Mohammedi, arXiv:hep-th/9312182, section 2; for Lie superalgebras Figueroa-O'Farrill and Stanciu, arXiv:hep-th/9506151,
section 7. Ghosts and their currents: Kac, Roan and Wakimoto, arXiv:math-ph/0302015, Example 1.3, Lemma 2.1 and
Theorem 2.4. The conformal vector `ω + ∂h`: Chodos and Thorn, Nucl. Phys. B 72 (1974), 509.
-/
