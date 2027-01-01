module

public import VertexAlgebraTools.AffineAlgebras.AffineSuperalgebras
public import VertexAlgebraTools.AffineAlgebras.ConformalVectors
public import VertexAlgebraTools.AffineAlgebras.FreeGhosts
public import VertexAlgebraTools.AffineAlgebras.GhostCurrents
public import VertexAlgebraTools.AffineAlgebras.Ghosts
public import VertexAlgebraTools.AffineAlgebras.LieAlgebraConformalVectors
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
algebra is described in two ways: as a Lie algebra of Mathlib with a basis, and by its structure constants, as it is
done here for Lie superalgebras. For a finite basis `LieAlgebraConformalVectors` connects the two descriptions.

**A Lie algebra `𝔤` in the sense of Mathlib** (`LieAlgebras`), with a basis `b`, finite or infinite, and a symmetric
invariant bilinear form `κ`.
* `AffineVoa b κ` is the universal affine vertex algebra, and `affineCur b κ` maps the elements of `𝔤` to their
  currents. It is `Voa D` for the list `D = lieOPE b κ`, which satisfies the Jacobi identity (`lieOPE_isLie`). So the
  theorems of `OperatorProducts` apply, for example on the basis of ordered words. For matrices this list is `glOPE`
  (`glOPE_eq_lieOPE`).
* `affineHomEquiv`: the homomorphisms from it to a vertex algebra `W` are the linear maps `𝔤 → W` with the operator
  products above (`IsLieCurrent κ`). If `W` has odd vectors, take its even part `evenPart R W` in the place of `W`, or
  `HasOPE.lift` for the list `lieOPE b κ`. Another basis gives an isomorphic algebra (`exists_affineVoa_equiv`).
* Over a field the quotient by the null vectors is simple (`simpleAffine_simple`). It contains `𝔤` if `κ` is not
  degenerate (`simpleAffine_cur_injective`). A vector that the positive modes of all currents annihilate is null, if
  its vacuum expectation value is zero (`mem_rad_of_singular`).
* `LieAlgebraConformalVectors`, for a finite basis `b`: the Sugawara conformal vector `affineVirasoro` of
  `AffineVoa b κ`, given by a family `u i` that is dual to the basis for the form `2κ + killing`. Over a field it
  exists if this form is not degenerate (`exists_affineVirasoro`). The currents of all elements of `𝔤` are primary
  fields of weight one (`affineVirasoro_cur`). If `κ = k κ₀`, and if the Killing form is `2h κ₀`, the central charge
  is `k dim 𝔤/(k + h)` (`add_mul_affineVirasoro_centralCharge`). The translation to the second description:
  `SuperLie.ofBasis`, `InvariantForm.ofBilinForm`, `IsLieCurrent.affineCurrents`, `superLieOPE_ofBilinForm`.

**A Lie superalgebra `g : SuperLie I 𝕜`** (`LieSuperalgebras`), given by the parities `|a|` and the structure
constants `f_ab^c` for a homogeneous basis with a finite index set `I`.
* `InvariantForm g` is an even, supersymmetric, invariant form, and `InverseForm κ` its inverse. It exists if the
  matrix of `κ` is invertible (`InverseForm.ofIsUnitDet`). The Killing form is an invariant form
  (`SuperLie.killingForm`), and so are the multiple `k κ` (`InvariantForm.smul`) and the sum `2κ + killing`
  (`InvariantForm.sugawaraForm`). `AffineCurrents κ V` are currents `J` of `g` with the form `κ` in some vertex
  superalgebra `V`.
* `AffineSuperalgebras`: `SuperAffineVoa κ` is the universal affine vertex superalgebra. It is `Voa D` for the list
  `D = superLieOPE κ`, which satisfies the Jacobi identity (`superLieOPE_isLie`). The homomorphisms from it to a
  vertex superalgebra `W` are the elements of `AffineCurrents κ W` (`superAffineHomEquiv`). Over a field the quotient
  by the null vectors is simple (`simpleSuperAffine_simple`). Singular vectors: `mem_rad_of_positive_modes` in
  `SimpleQuotients.FromOperatorProducts`.
* `Sugawara`, `ConformalVectors`: let `Y` be the inverse of the form `2κ + killing` (`IsSugawaraForm`). For the vector
  `Ω = ∑ Y_ac J_a₍₋₁₎J_c` the currents are primary fields of weight one (`AffineCurrents.Ω_X`). If `Ω₍₀₎` is the
  translation operator, then `Ω` is a conformal vector (`AffineCurrents.virasoro`). This is so if the currents
  generate `V` (`AffineCurrents.virasoroOfClosure` in `AffineSuperalgebras`), in particular for the universal algebra
  (`superAffineVirasoro`). The central charge is `2 ∑ Y_ac κ_ac = sdim g - ∑ Y_ac killing_ac`
  (`AffineCurrents.virasoro_centralCharge`, `superAffineVirasoro_centralCharge`).
* `exists_superAffineVirasoro` (`AffineSuperalgebras`): let `κ = k κ₀` for an invertible form `κ₀`, and let the
  Killing form be `2h κ₀`. If `k + h` is invertible, the Sugawara vector exists, and its central charge is
  `k sdim g/(k + h)`. For any currents with these forms see `AffineCurrents.add_mul_centralCharge`.
* `Ghosts`: ghosts `b`, `c` of the parity `|a| + 1` with `c^a(z)b_e(w) ~ δ/(z - w)` in some vertex superalgebra
  (`GhostFields g W`), with the ghost number `+1` for `c` and `-1` for `b` (`GhostFields.num`). Over a field a vector
  of positive ghost number is zero if all modes `b_a₍ₘ₎`, `m ≥ 0`, annihilate it (`GhostFields.detect`). This assumes
  that the energy of the ghosts, with the weights one for `b` and zero for `c`, is diagonalizable with the eigenvalues
  `0, 1, 2, …`, as in the algebra of free pairs (`ghostFields`, `ghostFields_positive` in `FreeGhosts`).
* `GhostCurrents`: every matrix defines a current that is bilinear in the ghosts (`GhostFields.matrixCurrent`). For
  the adjoint representation these are currents of `g` whose form is the Killing form (`GhostFields.J`,
  `GhostFields.J_J_zero`, `GhostFields.J_J_pos`).
* `ConformalVectors`: for ghosts the conformal vector `Ω = -∑ b_a₍₋₁₎∂c^a`, if `Ω₍₀₎ = T` (`GhostFields.virasoro`).
  `ShiftedConformalVectors`: the conformal vector `ω + ∂h` for a current `h` (`exists_shifted`). It also contains the
  image of a conformal vector under a surjective homomorphism, and the preimage under an injective one
  (`virasoroOfSurjective`, `virasoroOfInjective`).

Begin with `LieAlgebras`, or with `LieSuperalgebras` and `AffineSuperalgebras`. The files on conformal vectors and on
ghosts use the second description.

**In other directories.** The universal affine algebra of `𝔤𝔩(M|L)`: `AffineGl` and `VGl` in `OperatorProducts`. Its
currents as `AffineCurrents` (`GeneralLinear.glCurrents`), its Killing form, its invariant forms:
`GeneralLinear.Definition`. The BRST operator: `BRST.Charge`. Induced modules: `WeylModules`. A single current:
`FreeBosons`.

**Sources.** Universal affine vertex algebras: Frenkel and Zhu, Duke Math. J. 66 (1992), 123; for any Lie algebra with
an invariant form Lian, Comm. Math. Phys. 163 (1994), 307; for simple Lie superalgebras Kac, Roan and Wakimoto,
arXiv:math-ph/0302015, Example 1.4, with the central charge (1.8). The Sugawara vector for the inverse of
`2κ + killing`: Mohammedi, arXiv:hep-th/9312182, section 2; for Lie superalgebras Figueroa-O'Farrill and Stanciu,
arXiv:hep-th/9506151, section 7, and Mohammedi, arXiv:hep-th/9404132, section 2. Ghosts and their currents: Kac, Roan
and Wakimoto, arXiv:math-ph/0302015, Example 1.3, Lemma 2.1 and Theorem 2.4. The conformal vector `ω + ∂h`: Chodos and
Thorn, Nucl. Phys. B 72 (1974), 509.
-/
