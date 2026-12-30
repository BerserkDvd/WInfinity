module

public import VertexAlgebraTools.GeneralLinear.EvenCohomology
public import W1Infinity.BRST.GradedCurrents
public import VertexAlgebraTools.GeneralLinear.UniversalComplex

/-!
# The BRST reduction by `𝔤𝔩(M|L)` for `N = M` and `N = M + 1`

The general theorem on the BRST complex `gaugeData X` of a matter algebra with currents `X` of `𝔤𝔩(M|L)` is in
`VertexAlgebraTools.GeneralLinear.UniversalComplex`: for irrational `Ψ` the cohomology is the commutant of the currents,
in the ghost number zero. This file applies it to two matter algebras. A third example is the Drinfeld–Sokolov
reduction, see `Hook/HookCohomology`.


* For `N = M` the matter algebra is `V^Ψ(𝔤𝔩(M|L)) ⊗ Sb` with the total currents (`matterCurrents p Ψ`). The commutant is
  `cornerCoset p Ψ`, and the cohomology is `matterCohomology p Ψ n`.
* For `N = M + 1` it is the affine algebra `V^Ψ(𝔤𝔩(M+1|L))` with the currents of the block `𝔤𝔩(M|L)`
  (`oneCurrents p Ψ`). The commutant is `oneCoset p Ψ`, and the cohomology is `oneCohomology p Ψ n`.

In both cases the commutant and the cohomology in the ghost number zero (`matterH0`, `oneH0`) are even, for every `Ψ`.
So they are vertex algebras in the sense of `VertexAlgebra`. `matterCosetEquiv` and `oneCosetEquiv` are the isomorphisms
between them for irrational `Ψ`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open VertexAlgebraTools VertexSuperAlgebra LinearOPE
open GeneralLinear (glForm glCurrents glData glForm_add_glForm_neg Graded brst_main)
open scoped TensorProduct

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I]

/-! ### The case `N = M` -/

section Matter

variable (p : I → Parity) (Ψ : K)

/-- **The BRST cohomology for `N = M`** in the ghost number `n`, relative to `𝔤𝔩(M|L)`. The complex is
`V^Ψ(𝔤𝔩(M|L)) ⊗ Sb ⊗ V^{1-Ψ}(𝔤𝔩(M|L)) ⊗ ghosts`. -/
abbrev matterCohomology (n : ℤ) : Type _ := gaugeCohomology (matterCurrents p Ψ) n

/-- **The BRST cohomology for `N = M` in the ghost number zero.** It is a vertex algebra. -/
abbrev matterH0 : Type _ := matterCohomology p Ψ 0

/-- **The BRST cohomology for `N = M` in the ghost number zero is a vertex algebra**: it is even. -/
instance : VertexAlgebra K (matterH0 p Ψ) where
  odd_eq_zero := gaugeH0_even (matter_charged p Ψ)

/-- The homomorphism `v ↦ [v ⊗ 1 ⊗ 1]` from the coset `Com(𝔤𝔩(M|L), V^Ψ(𝔤𝔩(M|L)) ⊗ Sb)` to the BRST cohomology
relative to a set `J` of matrix units in the ghost number zero. -/
def matterCosetHom (J : Set (I × I)) :
    VertexAlgHom K (cornerCoset p Ψ).carrier ((gaugeData (matterCurrents p Ψ)).matter.H J 0) :=
  gaugeHom (matterCurrents p Ψ) J

variable {Ψ} (hΨ : ∀ q : ℚ, algebraMap ℚ K q ≠ Ψ)
include hΨ

/-- **The isomorphism of vertex algebras** `v ↦ [v ⊗ 1 ⊗ 1]` from the coset for `N = M` to the BRST cohomology in the
ghost number zero, for irrational `Ψ`. -/
def matterCosetEquiv : VertexAlgEquiv K (cornerCoset p Ψ).carrier (matterH0 p Ψ) :=
  equivOfBijective (matterCosetHom p Ψ Set.univ) (gaugeHom_bijective (matterGraded p Ψ) hΨ _)

/-- **For irrational `Ψ` the BRST cohomology for `N = M` vanishes in all ghost numbers except zero.** -/
theorem matterCohomology_eq_zero {n : ℤ} (hn : n ≠ 0) : Subsingleton (matterCohomology p Ψ n) :=
  gaugeCohomology_eq_zero (matterGraded p Ψ) hΨ hn

/-- **For irrational `Ψ` the algebra `matterH0 p Ψ` does not depend on the treatment of the zero modes of the
ghosts.** For every set `J` of matrix units the natural homomorphism from `matterH0 p Ψ` to the cohomology relative to
`J` in the ghost number zero is an isomorphism. -/
theorem matterH0_bijective (J : Set (I × I)) :
    Function.Bijective ((gaugeData (matterCurrents p Ψ)).matter.inclusionH (Set.subset_univ J)) :=
  gaugeH0_bijective (matterGraded p Ψ) hΨ J

/-- For irrational `Ψ` the BRST cohomology for `N = M` relative to any set `J` of matrix units vanishes in the negative
ghost numbers. -/
theorem matter_H_neg (J : Set (I × I)) {n : ℤ} (hn : n < 0) :
    Subsingleton ((gaugeData (matterCurrents p Ψ)).matter.H J n) := gauge_H_neg (matterGraded p Ψ) hΨ J hn

end Matter

/-! ### The case `N = M + 1` -/

section One

variable (p : I → Parity) (Ψ : K)

/-- **The BRST cohomology for `N = M + 1`** in the ghost number `n`, relative to `𝔤𝔩(M|L)`. The complex is
`V^Ψ(𝔤𝔩(M+1|L)) ⊗ V^{1-Ψ}(𝔤𝔩(M|L)) ⊗ ghosts`. -/
abbrev oneCohomology (n : ℤ) : Type _ := gaugeCohomology (oneCurrents p Ψ) n

/-- **The BRST cohomology for `N = M + 1` in the ghost number zero.** It is a vertex algebra. -/
abbrev oneH0 : Type _ := oneCohomology p Ψ 0

/-- **The coset for `N = M + 1` is a vertex algebra**: it is even. -/
instance : VertexAlgebra K (oneCoset p Ψ).carrier where
  odd_eq_zero v := Subtype.ext (commutant_even (one_charged p Ψ v.1) v.2)

/-- **The BRST cohomology for `N = M + 1` in the ghost number zero is a vertex algebra**: it is even. -/
instance : VertexAlgebra K (oneH0 p Ψ) where
  odd_eq_zero := gaugeH0_even (one_charged p Ψ)

/-- The homomorphism `v ↦ [v ⊗ 1 ⊗ 1]` from the coset `Com(𝔤𝔩(M|L), V^Ψ(𝔤𝔩(M+1|L)))` to the BRST cohomology relative
to a set `J` of matrix units in the ghost number zero. -/
def oneCosetHom (J : Set (I × I)) :
    VertexAlgHom K (oneCoset p Ψ).carrier ((gaugeData (oneCurrents p Ψ)).matter.H J 0) := gaugeHom (oneCurrents p Ψ) J

variable {Ψ} (hΨ : ∀ q : ℚ, algebraMap ℚ K q ≠ Ψ)
include hΨ

/-- **The isomorphism of vertex algebras** `v ↦ [v ⊗ 1 ⊗ 1]` from the coset for `N = M + 1` to the BRST cohomology in
the ghost number zero, for irrational `Ψ`. -/
def oneCosetEquiv : VertexAlgEquiv K (oneCoset p Ψ).carrier (oneH0 p Ψ) :=
  equivOfBijective (oneCosetHom p Ψ Set.univ) (gaugeHom_bijective (oneGraded p Ψ) hΨ _)

/-- **For irrational `Ψ` the BRST cohomology for `N = M + 1` vanishes in all ghost numbers except zero.** -/
theorem oneCohomology_eq_zero {n : ℤ} (hn : n ≠ 0) : Subsingleton (oneCohomology p Ψ n) :=
  gaugeCohomology_eq_zero (oneGraded p Ψ) hΨ hn

/-- **For irrational `Ψ` the algebra `oneH0 p Ψ` does not depend on the treatment of the zero modes of the ghosts.** For
every set `J` of matrix units the natural homomorphism from `oneH0 p Ψ` to the cohomology relative to `J` in the ghost
number zero is an isomorphism. -/
theorem oneH0_bijective (J : Set (I × I)) :
    Function.Bijective ((gaugeData (oneCurrents p Ψ)).matter.inclusionH (Set.subset_univ J)) :=
  gaugeH0_bijective (oneGraded p Ψ) hΨ J

/-- For irrational `Ψ` the BRST cohomology for `N = M + 1` relative to any set `J` of matrix units vanishes in the
negative ghost numbers. -/
theorem one_H_neg (J : Set (I × I)) {n : ℤ} (hn : n < 0) :
    Subsingleton ((gaugeData (oneCurrents p Ψ)).matter.H J n) := gauge_H_neg (oneGraded p Ψ) hΨ J hn

end One

end W1Infinity.BRST
