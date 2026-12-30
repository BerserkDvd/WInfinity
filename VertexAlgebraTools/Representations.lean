module

public import VertexAlgebraTools.Representations.BlockDiagonal
public import VertexAlgebraTools.Representations.BlockSeparation
public import VertexAlgebraTools.Representations.BlockTypes
public import VertexAlgebraTools.Representations.BranchingExistence
public import VertexAlgebraTools.Representations.BranchingRule
public import VertexAlgebraTools.Representations.Casimir
public import VertexAlgebraTools.Representations.CasimirValues
public import VertexAlgebraTools.Representations.CompleteReducibility
public import VertexAlgebraTools.Representations.ContravariantTypes
public import VertexAlgebraTools.Representations.Cuts
public import VertexAlgebraTools.Representations.DefiningRepresentation
public import VertexAlgebraTools.Representations.Definition
public import VertexAlgebraTools.Representations.DiagramReadings
public import VertexAlgebraTools.Representations.DirectSums
public import VertexAlgebraTools.Representations.Existence
public import VertexAlgebraTools.Representations.FamilyMaps
public import VertexAlgebraTools.Representations.HighestVectors
public import VertexAlgebraTools.Representations.HookDiagrams
public import VertexAlgebraTools.Representations.Morphisms
public import VertexAlgebraTools.Representations.OddReflections
public import VertexAlgebraTools.Representations.PieriExistence
public import VertexAlgebraTools.Representations.PieriRule
public import VertexAlgebraTools.Representations.PolynomialRepresentations
public import VertexAlgebraTools.Representations.RationalForms
public import VertexAlgebraTools.Representations.Reindexing
public import VertexAlgebraTools.Representations.SchurLemma
public import VertexAlgebraTools.Representations.SmallerHook
public import VertexAlgebraTools.Representations.SupertraceTwist
public import VertexAlgebraTools.Representations.SupertraceTwistTypes
public import VertexAlgebraTools.Representations.Supertranspose
public import VertexAlgebraTools.Representations.SymmetricAlgebra
public import VertexAlgebraTools.Representations.SymmetricPowerType
public import VertexAlgebraTools.Representations.SymmetricPowers
public import VertexAlgebraTools.Representations.TensorAssociativity
public import VertexAlgebraTools.Representations.TensorOperators
public import VertexAlgebraTools.Representations.TensorPowers
public import VertexAlgebraTools.Representations.TensorProducts
public import VertexAlgebraTools.Representations.Weights
public import VertexAlgebraTools.Representations.ZeroModeCasimir
public import VertexAlgebraTools.Representations.ZeroWeightPart

/-!
# Representations of gl(M|L) labelled by Young diagrams

Which irreducible representations of `𝔤𝔩(M|L)` are labelled by Young diagrams, and how do they decompose under
restriction and under multiplication with symmetric powers? Up to a shift of the parities they are the irreducible
subrepresentations of the tensor powers of the defining representation `V` and of its dual. Only `ZeroModeCasimir` and
`BlockSeparation` use vertex algebras.

**Definitions.** The field `K` has characteristic zero. `p : I → Parity` are the parities of `M` even and `L` odd
indices. Diagrams are `YoungDiagram`s of Mathlib; the cell `(r, s)` is in the row `r ≥ 0` and the column `s ≥ 0`.
* `GlRep K p J` (`Definition`): a representation with a basis `J` of homogeneous weight vectors with integral weights,
  on the space `J →₀ K`. The matrix unit `E_ab`, for which `E_ab e_b = e_a` in `V`, acts by `ρ.op (a, b)`.
* `GlRep.IsHighest` (`HighestVectors`): `ρ.IsHighest o w v` says that `v` is a highest vector of the weight `w` for
  the order `o` of the indices. The orders (`Weights`) stand for the Borel subalgebras.
* `GlRep.IsCovariant` (`OddReflections`): `ρ.IsCovariant l` says that `ρ` is irreducible with the label `l` (in the
  files: of covariant type `l`). If all even indices come first, the highest weight consists of the lengths of the
  first `M` rows of `l` and of the numbers of the cells below them in the first `L` columns
  (`GlRep.isCovariant_iff_evenOdd` in `Existence`). Other orders: `DiagramReadings`. Duals: `GlRep.IsContravariant`.

**Theorems.** The labels are the diagrams without the cell `(M, L)` (`InHook p l` in `HookDiagrams`).
* `GlRep.exists_isCovariant` (`Existence`): for every label there is a representation with a finite basis. It is
  unique up to a shift of the parities (`GlRep.IsCovariant.exists_equivalent` in `Morphisms`). Every irreducible
  representation with a finite basis and nonnegative weights has a label (`GlRep.IsIrreducible.exists_isCovariant`).
* `SchurLemma`: the duals of these representations, and the dimensions of the spaces of homomorphisms.
* `GlRep.HasRationalForm.exists_isCompl` (`CompleteReducibility`): representations with a finite basis and a positive
  rational form are completely reducible, for example the tensor powers of `V` (`RationalForms`,
  `PolynomialRepresentations`). Every label occurs in a tensor power (`TensorPowers`).
* Pieri rule: `ρ ⊗ Sym^b(V)` is the sum over all labels that arise by adding a horizontal strip with `b` cells, each
  once (`GlRep.IsCovariant.tensor_sym` in `PieriRule`, `GlRep.IsCovariant.mem_of_tensor_sym` in `PieriExistence`).
* Branching rule: if one even index is removed, the restriction is the sum over all labels that arise by removing a
  horizontal strip, each once (`GlRep.IsCovariant.restrict` in `BranchingRule`, `GlRep.IsCovariant.mem_of_restrict` in
  `BranchingExistence`). For the duals see `ContravariantTypes` and the two files on existence.
* Casimir operator (`CasimirValues`, `Casimir`): `∑ (-1)^{|j|} E_ij E_ji = (M - L)|l| + 2 ∑ (s - r)`, the sum over the
  cells of `l` (`GlRep.IsCovariant.casimir_apply`). It is an integer for all irreducible `ρ` with a finite basis. For
  the zero modes of currents in a vertex superalgebra see `ZeroModeCasimir`.
* Two blocks of indices (`GlRep.IsContravariant.exists_cut` in `Cuts`): let the first block have `M₁` even and `L₁`
  odd indices. The dual with the label `l` contains `ρ₁ ⊗ ρ₂`, where the label of `ρ₂` is `l` without its first `M₁`
  rows and `L₁` columns, and the rest is the label of `ρ₁`. Also: `BlockTypes`, `SmallerHook`, `ZeroWeightPart`.

**Constructions.** `DefiningRepresentation` (`V`, duals), `DirectSums`, `TensorProducts`, `TensorAssociativity`,
`SymmetricPowers` (also exterior powers), `SymmetricPowerType`, `SymmetricAlgebra`, `Supertranspose`,
`SupertraceTwist` (`ρ ⊗ (t · str)`; its label: `SupertraceTwistTypes`), `Reindexing`. Begin with `Definition`,
`OddReflections` and `Existence`. Tools: `BlockDiagonal` (tensor products of representations of two blocks inside a
representation of `𝔤𝔩(I₁ ⊔ I₂)`), `FamilyMaps` (injective maps from an irreducible family of operators),
`TensorOperators` (tensors as products of operators).

**In other directories.** The Lie superalgebra, its forms: `GeneralLinear.Definition`. Horizontal strips:
`Algebra.YoungDiagrams`. Induced modules of the currents: `WeylModules`, `MultiplicitySpaces.IrreducibleWeylModules`.
Characters, dimensions and general tensor products are not treated.

**Sources.** Labels and tensor powers of `V`: A. Sergeev, Mat. Sb. 123 (1984) 422; A. Berele and A. Regev, Adv. Math. 64
(1987) 118, with the branching rule in Theorem 5.14; for more see S.-J. Cheng and W. Wang, arXiv:1001.0074. For all
orders of the indices: S.-J. Cheng, N. Lam and W. Wang, arXiv:0911.0129, Remark 6.14 (highest weights); S. Clark,
Y.-N. Peng and S. K. Thamrongpairoj, arXiv:1301.0174, Theorem 3.1.1 (branching). The Pieri rule is a case of the
Littlewood–Richardson rule, see T. Heidersdorf, arXiv:1406.0444, §1. The Casimir operator on a highest vector:
E. Mukhin, B. Vicedo and C. A. S. Young, arXiv:1404.3526, §2.8.
-/
