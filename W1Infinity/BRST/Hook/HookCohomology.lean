module

public import W1Infinity.BRST.CosetCohomology
public import W1Infinity.BRST.Hook.ReductionCurrents

/-!
# The BRST cohomology of `𝔤𝔩(M|L)` with the Drinfeld–Sokolov reduction as matter algebra

Let `p` be the parities of a finite set of indices, with `M` even and `L` odd ones, and let `n ≥ 1`. Let `W` be the
Drinfeld–Sokolov reduction of `V^Ψ(𝔤𝔩(M+n|L))` for the nilpotent element with one Jordan block of the size `n`
(`HookReduction p q Ψ`). It has currents of `𝔤𝔩(M|L)` of the level `Ψ - 1` (`reductionCurrents`). The corner algebra
`Y_{L,M,M+n}` of Gaiotto and Rapčák, arXiv:1703.00982, §5, is the BRST reduction of `W ⊗ V^{1-Ψ}(𝔤𝔩(M|L))` by the
diagonal `𝔤𝔩(M|L)`. This file defines this reduction and compares it with the commutant of `𝔤𝔩(M|L)` in `W`. For `n = 1`
the subalgebra `𝔪` is zero, `W` is the affine algebra itself, and this is the case `N = M + 1` of `CosetCohomology`.

The BRST complex is the tensor product of `W` with the affine algebra `V^{1-Ψ}(𝔤𝔩(M|L))` and with the ghosts of
`𝔤𝔩(M|L)`, see `gaugeData` in `UniversalComplex`. The BRST cohomology in the ghost number `m` is
`hookBRSTCohomology p q Ψ m`. It is defined relative to `𝔤𝔩(M|L)`: the vectors of the complex are annihilated by the
zero modes of all ghosts `b_ij` and of all total currents. In the ghost number zero it is a vertex algebra,
`hookBRSTH0 p q Ψ`. These definitions make sense for every `Ψ` and for every column `q`. The main statements hold for
irrational `Ψ`:

* `reductionCosetHom_bijective`: `x ↦ [x ⊗ 1 ⊗ 1]` is an isomorphism of vertex superalgebras from the commutant of
  `𝔤𝔩(M|L)` in `W` (`reductionCoset p q Ψ`) to the cohomology in the ghost number zero.
* `hookCosetHom_bijective`: the same for the algebra `hookCoset p q Ψ` of the closed vectors of the affine algebra of
  `𝔭` that commute with the hatted currents of `𝔤𝔩(M|L)`, and for the homomorphism `v ↦ [[v] ⊗ 1 ⊗ 1]`.
* `reductionCosetEquiv`, `hookCosetEquiv`: these two statements as isomorphisms of vertex algebras. All three algebras
  are even, for every `Ψ`, so they are vertex algebras in the sense of `VertexAlgebra`.
* `hookBRSTCohomology_eq_zero`: the cohomology in the other ghost numbers vanishes.
* In ghost numbers `≤ 0` the result does not depend on the treatment of the zero modes of the ghosts. One can impose
  the conditions on the zero modes only for a set `J` of matrix units. For example, `J` empty gives the absolute
  cohomology. The first two statements hold for every `J`, the natural homomorphisms between the algebras for
  different `J` are isomorphisms (`hookBRSTH0_bijective`), and the cohomology relative to every `J` vanishes in
  negative ghost numbers (`hookBRST_H_neg`).

*Proof.* These are applications of the general statements in `CosetCohomology`. Their assumptions on the matter algebra
are proved in `ReductionCurrents`: the reduction is graded by the conformal weights with finite dimensional weight
spaces, the zero modes of the currents `E_aa` are diagonalizable with integral eigenvalues (`reductionGraded`), and the
parity of a vector is the parity of its charge (`reduction_charged`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open VertexAlgebraTools VertexSuperAlgebra LinearOPE

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} (p : I → Parity)
  (q : Fin n) (Ψ : K)

/-! ### The cohomology and the homomorphisms from the commutant -/

/-- **The BRST cohomology** of `W ⊗ V^{1-Ψ}(𝔤𝔩(M|L))` in the ghost number `m`, relative to `𝔤𝔩(M|L)`, where `W` is the
Drinfeld–Sokolov reduction of `V^Ψ(𝔤𝔩(M+n|L))`. -/
abbrev hookBRSTCohomology (m : ℤ) : Type _ := gaugeCohomology (reductionCurrents p q Ψ) m

/-- **The BRST cohomology in the ghost number zero.** It is a vertex algebra. -/
abbrev hookBRSTH0 : Type _ := hookBRSTCohomology p q Ψ 0

/-- **The BRST cohomology in the ghost number zero is a vertex algebra**: it is even. -/
instance : VertexAlgebra K (hookBRSTH0 p q Ψ) where
  odd_eq_zero := gaugeH0_even (reduction_charged p q Ψ)

/-- The homomorphism `x ↦ [x ⊗ 1 ⊗ 1]` from the commutant of `𝔤𝔩(M|L)` in the reduction to the BRST cohomology
relative to a set `J` of matrix units in the ghost number zero. -/
def reductionCosetHom (J : Set (I × I)) :
    VertexAlgHom K (reductionCoset p q Ψ).carrier ((gaugeData (reductionCurrents p q Ψ)).matter.H J 0) :=
  gaugeHom (reductionCurrents p q Ψ) J

/-- The homomorphism `v ↦ [[v] ⊗ 1 ⊗ 1]` from `hookCoset p q Ψ` to the BRST cohomology relative to a set `J` of matrix
units in the ghost number zero. Here `[v]` is the class of the closed vector `v` in the reduction. -/
def hookCosetHom (J : Set (I × I)) :
    VertexAlgHom K (hookCoset p q Ψ).carrier ((gaugeData (reductionCurrents p q Ψ)).matter.H J 0) :=
  (reductionCosetHom p q Ψ J).comp (cosetClass p q Ψ)

/-! ### Irrational level -/

variable {Ψ} (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ)
include hΨ

/-- **For irrational `Ψ` the commutant of `𝔤𝔩(M|L)` in the reduction is the BRST cohomology in the ghost number
zero**: the homomorphism `x ↦ [x ⊗ 1 ⊗ 1]` is an isomorphism of vertex superalgebras. This holds for the cohomology
relative to every set `J` of matrix units. For the set of all matrix units this is the algebra `hookBRSTH0 p q Ψ`. -/
theorem reductionCosetHom_bijective (J : Set (I × I)) : Function.Bijective (reductionCosetHom p q Ψ J) :=
  gaugeHom_bijective (reductionGraded p q Ψ) hΨ J

/-- **For irrational `Ψ` the algebra `hookCoset p q Ψ` is the BRST cohomology in the ghost number zero**: the
homomorphism `v ↦ [[v] ⊗ 1 ⊗ 1]` is an isomorphism of vertex superalgebras. This holds for the cohomology relative to
every set `J` of matrix units. -/
theorem hookCosetHom_bijective (J : Set (I × I)) : Function.Bijective (hookCosetHom p q Ψ J) :=
  (reductionCosetHom_bijective p q hΨ J).comp (cosetClass_bijective p q Ψ)

/-- **The isomorphism of vertex algebras** `x ↦ [x ⊗ 1 ⊗ 1]` from the commutant of `𝔤𝔩(M|L)` in the reduction to the
BRST cohomology in the ghost number zero, for irrational `Ψ`. -/
def reductionCosetEquiv : VertexAlgEquiv K (reductionCoset p q Ψ).carrier (hookBRSTH0 p q Ψ) :=
  VertexAlgebraTools.equivOfBijective (reductionCosetHom p q Ψ Set.univ) (reductionCosetHom_bijective p q hΨ _)

/-- **The isomorphism of vertex algebras** `v ↦ [[v] ⊗ 1 ⊗ 1]` from `hookCoset p q Ψ` to the BRST cohomology in the
ghost number zero, for irrational `Ψ`. -/
def hookCosetEquiv : VertexAlgEquiv K (hookCoset p q Ψ).carrier (hookBRSTH0 p q Ψ) :=
  VertexAlgebraTools.equivOfBijective (hookCosetHom p q Ψ Set.univ) (hookCosetHom_bijective p q hΨ _)

/-- **For irrational `Ψ` the BRST cohomology vanishes in all ghost numbers except zero.** -/
theorem hookBRSTCohomology_eq_zero {m : ℤ} (hm : m ≠ 0) : Subsingleton (hookBRSTCohomology p q Ψ m) :=
  gaugeCohomology_eq_zero (reductionGraded p q Ψ) hΨ hm

/-- **For irrational `Ψ` the algebra `hookBRSTH0 p q Ψ` does not depend on the treatment of the zero modes of the
ghosts.** For every set `J` of matrix units the natural homomorphism from `hookBRSTH0 p q Ψ` to the cohomology
relative to `J` in the ghost number zero is an isomorphism. -/
theorem hookBRSTH0_bijective (J : Set (I × I)) :
    Function.Bijective ((gaugeData (reductionCurrents p q Ψ)).matter.inclusionH (Set.subset_univ J)) :=
  gaugeH0_bijective (reductionGraded p q Ψ) hΨ J

/-- For irrational `Ψ` the BRST cohomology relative to any set `J` of matrix units vanishes in the negative ghost
numbers. -/
theorem hookBRST_H_neg (J : Set (I × I)) {m : ℤ} (hm : m < 0) :
    Subsingleton ((gaugeData (reductionCurrents p q Ψ)).matter.H J m) :=
  gauge_H_neg (reductionGraded p q Ψ) hΨ J hm

end W1Infinity.BRST.Hook
