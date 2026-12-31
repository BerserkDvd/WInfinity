module

public import VertexAlgebraTools.BRST.Charge
public import VertexAlgebraTools.BRST.Coefficients
public import VertexAlgebraTools.BRST.Commutant
public import VertexAlgebraTools.BRST.Complex
public import VertexAlgebraTools.BRST.ComplexIsomorphisms
public import VertexAlgebraTools.BRST.DrinfeldSokolovCharge
public import VertexAlgebraTools.BRST.DrinfeldSokolovCurrents
public import VertexAlgebraTools.BRST.Energy
public import VertexAlgebraTools.BRST.Functoriality
public import VertexAlgebraTools.BRST.Homotopy
public import VertexAlgebraTools.BRST.InvariantFamilies
public import VertexAlgebraTools.BRST.MatterEmbedding
public import VertexAlgebraTools.BRST.ModuleCohomology
public import VertexAlgebraTools.BRST.ModuleIsomorphisms
public import VertexAlgebraTools.BRST.ModuleStructure
public import VertexAlgebraTools.BRST.OddCharge
public import VertexAlgebraTools.BRST.OddChargeElimination
public import VertexAlgebraTools.BRST.RelativeCohomology
public import VertexAlgebraTools.BRST.SubspaceCohomology
public import VertexAlgebraTools.BRST.TensorCoefficients

/-!
# BRST complexes and their cohomology

Let `A` be a vertex superalgebra with currents of a finite-dimensional Lie superalgebra `𝔤`. When is the BRST
cohomology for these currents the coset, that is, their commutant in `A`? This is the main question. Other subjects
are coefficients in modules, the BRST operator of a Drinfeld–Sokolov reduction, and the zero mode of any odd vector.

**Conventions.** `𝔤` is given by the parities and the structure constants of a basis (`SuperLie`), and currents are
vectors with the operator products of an invariant form (`AffineCurrents`). For every basis element there are two
ghosts `b_a`, `c^a` of the parity `|a| + 1` and of the ghost numbers `-1` and `1` (`GhostFields`). These notions are
in `AffineAlgebras`. The base ring is a commutative `ℚ`-algebra, for `Q² = 0`, for tensor products and for the main
theorems a field.

* `MatterCurrents` (`Charge`): currents with minus the Killing form (`-killing`) that commute with the ghosts. The
  BRST operator `MatterCurrents.Q` is the zero mode of an odd vector, and `Q² = 0` (`MatterCurrents.Q_sq`), if the
  energy of the ghosts is diagonalizable with the eigenvalues `0, 1, 2, …` (`GhostFields.Positive`).
* `BRSTComplex g A U` (`Complex`): the complex `A ⊗ (U ⊗ ghosts)` for currents with the forms `κ₁` in `A` and `κ₂` in
  an auxiliary algebra `U`, where `κ₁ + κ₂ = -killing`. The condition on the energy of the ghosts holds. `BRSTData`
  (`Homotopy`) describes the same situation in an arbitrary vertex superalgebra.
* `MatterCurrents.H` (`RelativeCohomology`): `H J n` is the cohomology in the ghost number `n`, relative to a set `J`
  of basis elements: the zero modes of `b_a` and of the total currents annihilate the vectors of the complex for
  `a ∈ J`. `J = ∅` is the absolute case, `J = Set.univ` is relative to `𝔤`. `H J 0` is a vertex superalgebra.

**The main theorem** (`Commutant`). Let `U ≠ 0` be generated from the vacuum by its currents (`complexEmbedding` in
`Complex`), and let the form `κ₁ - κ₂ = 2κ₁ + killing` be invertible. Let `L` be the Sugawara operator of the currents
in `A`. Suppose that every vector of `A` is annihilated by a nonzero polynomial in `L`, and that `L` has none of the
eigenvalues `-1/2, -1, -3/2, …` (`complex_neg` transfers this condition to the complex).

* `MatterEmbedding.toCohomology_bijective`: the commutant is isomorphic to `H J 0` by `v ↦ [v ⊗ 1 ⊗ 1]`, for all `J`.
* `MatterEmbedding.subsingleton_H_neg`, `MatterEmbedding.subsingleton_H`: `H J n = 0` for `n < 0` and all `J`, and for
  all `n ≠ 0` in the case of the cohomology relative to `𝔤`.

**Coefficients** are a subspace that is stable under the currents and the ghosts (`SubspaceCohomology`), for example
`NA ⊗ NU ⊗ ghosts` (`TensorCoefficients`), or a module over the complex (`ModuleCohomology`).
`BRSTCoefficients.toH_bijective` (`Coefficients`) is the theorem for subspaces, under similar conditions, with
invariants (`InvariantFamilies`) in the place of the commutant. `H J 0` acts on the cohomology with coefficients
(`ModuleStructure`, `ModuleCohomology`). Isomorphic coefficients have isomorphic cohomologies (`Functoriality`,
`ComplexIsomorphisms`, `ModuleIsomorphisms`).

**Other differentials.** `DrinfeldSokolovCurrents`, `DrinfeldSokolovCharge`: for a grading of `𝔤` by integers, the
currents with ghost terms, their operator products, and the BRST operator on them (`DrinfeldSokolov.HatData.Q_hat`).
`OddCharge`, `OddChargeElimination`: criteria for the cohomology of the zero mode of an odd vector.

Begin with `Complex` and `Commutant`; `Homotopy`, `Energy` and `MatterEmbedding` are steps of the proof.

**In other directories.** `𝔤𝔩(M|L)` at irrational level, where the conditions on `L` follow from a grading of `A`:
`GeneralLinear.Reduction`; with coefficients: `MultiplicitySpaces`. Vanishing theorems for differentials on `Voa D`:
`LeadingTerms.LinearComplexes`. The cohomology of a Drinfeld–Sokolov reduction is not calculated in this library.

**Sources.** Relative semi-infinite cohomology: B. Feigin, Russian Math. Surveys 39:2 (1984) 155; I. B. Frenkel,
H. Garland and G. J. Zuckerman, Proc. Natl. Acad. Sci. USA 83 (1986) 8442. Cosets as BRST cohomology: D. Karabali and
H. J. Schnitzer, Nucl. Phys. B 329 (1990) 649; S. Hwang and H. Rhedin, arXiv:hep-th/9305174, §3; for reductive Lie
algebras and `osp(1|2m)` at irrational level T. Creutzig, A. R. Linshaw, S. Nakatsuka and R. Sato,
arXiv:2203.01843, Theorem 3.3. Drinfeld–Sokolov reduction: J. de Boer and T. Tjin, arXiv:hep-th/9302006, §2; V. Kac and
M. Wakimoto, arXiv:math-ph/0304011, (2.4)–(2.6). Zero modes of odd vectors: M. Gorelik and V. Serganova,
arXiv:1711.10149, §3.2.
-/
