module

public import VertexAlgebraTools.Basic.ConformalVectors
public import VertexAlgebraTools.Basic.Definition
public import VertexAlgebraTools.Basic.EvenAlgebras
public import VertexAlgebraTools.Basic.Fields
public import VertexAlgebraTools.Basic.Homomorphisms
public import VertexAlgebraTools.Basic.LinearProducts
public import VertexAlgebraTools.Basic.Locality
public import VertexAlgebraTools.Basic.LowPoles
public import VertexAlgebraTools.Basic.MathlibComparison
public import VertexAlgebraTools.Basic.Reconstruction
public import VertexAlgebraTools.Basic.SuperLowPoles
public import VertexAlgebraTools.Basic.WeightedWords
public import VertexAlgebraTools.Basic.Words

/-!
# Vertex superalgebras, fields, homomorphisms, words

What is a vertex algebra in this library, which rules hold for its modes, and how is one constructed from fields?

**Definitions and conventions.** `VertexSuperAlgebra 𝕜 V` (`Definition`) is the structure of a vertex superalgebra on
a module `V` over a commutative `ℚ`-algebra `𝕜`, for example over `ℂ` or `ℂ[x]`.
* `prod n a b` is the product `a₍ₙ₎b`, `n ∈ ℤ`, the coefficient of `z^{-n-1}` in `Y(a,z)b`; so `a₍₋₁₎b` is the
  normally ordered product. `vac` is the vacuum `|0⟩`, and `T` the translation operator. Often the base ring is given
  as a named argument, `prod (𝕜 := R) n a b`.
* `proj p` is the projection to the even or to the odd part, and `proj p a = a` says that `a` has the parity `p`.
  `VertexAlgebra 𝕜 V` is a vertex superalgebra without odd vectors.
* `finiteSum f` is the sum of a sequence with finitely many terms `≠ 0`, `genChoose m j` the binomial coefficient
  `m(m-1)⋯(m-j+1)/j!`, and `intSign 𝕜 k`, `Parity.koszulSign 𝕜 p q` are the signs `(-1)^k`, `(-1)^{pq}` (`Algebra`).
* The definition contains no grading and no conformal vector. `VirasoroElement 𝕜 V` (`ConformalVectors`) is a
  conformal vector `ω` with its central charge; for its modes `Lₙ = ω₍ₙ₊₁₎` see `VirasoroElement.virasoro_comm`.
* `VertexAlgHom 𝕜 V W` and `VertexSubalgebra 𝕜 V` are the homomorphisms and the vertex subalgebras (`Homomorphisms`). A
  vertex subalgebra becomes a vertex algebra as the type `VertexSubalgebra.carrier`; the subalgebra itself, used as a
  type, has no structure in Lean. The inclusion is `VertexSubalgebra.valHom`.
  `commutantSubalgebra` is the commutant of a set `S`: the vectors `a` with `s₍ₙ₎a = 0` for all `s ∈ S` and `n ≥ 0`.
  The set has to contain the even and the odd part of each of its elements. For vertex algebras `IsVertexHom φ`
  (`EvenAlgebras`) says that a map `φ` is a homomorphism; it may be semilinear over a homomorphism of base rings.

**Theorems.**
* *Rules for modes.* `Definition` has the commutator formula `borcherds_comm`, the formula `borcherds_iterate` for the
  modes of `a₍ₖ₎b`, `skew_symmetry` and `locality`, for even or odd `a` and `b`. `EvenAlgebras` has the first three
  for all vectors of a vertex algebra, without parities (`comm_formula`, `iterate_formula`, `skew_formula`).
  `LowPoles` and, for superalgebras, `SuperLowPoles` write them out for poles of low order.
* *Reconstruction* (`Reconstruction`). `StrongGeneratorsData 𝕜 V I` consists of fields `Gᵢ`, `i ∈ I`, on a module `V`
  with a parity, a vacuum and an operator `T`. They are local to each other and to themselves, with `Gᵢ₍ₙ₎|0⟩ = 0` for
  `n ≥ 0` and `[T, Gᵢ₍ₙ₎] = -n Gᵢ₍ₙ₋₁₎`, and the words in their modes with `n < 0`, applied to the vacuum, span `V`.
  Then `V` is a vertex superalgebra in which `Gᵢ` is the field of `Gᵢ₍₋₁₎|0⟩` (`StrongGeneratorsData.reconstruct`). If
  all products are given, one can check locality instead of the Borcherds identity (`ofLocality` in `Locality`).
* *Words* in a vertex algebra (`Words`). `modeWord R g l` is a word in the creation operators of a family `g`. Give
  every `gᵢ` a positive degree. If all `gᵢ₍ₙ₎gⱼ`, `n ≥ 0`, are combinations of words of a degree less than the sum of
  the degrees of `gᵢ` and `gⱼ` (`PoleBound`), then products of words are combinations of words (`PoleBound.prod_mem`),
  and the words with a chosen order of the letters have the same span (`PoleBound.wordSpan_le_sorted`). If the words
  span the algebra, a map that preserves the vacuum and commutes with the modes of the `gᵢ` is a homomorphism
  (`isVertexHom_of_modes`). For superalgebras it must also preserve the parity and commute with `T`
  (`vertexAlgHom_of_generators` in `Reconstruction`). `WeightedWords` also controls the conformal weight.
* `commutator_mem_modeSpan` (`LinearProducts`): if a subspace is closed under the products `x₍ₙ₎y` with `n ≥ 0`, the
  span of the modes of its vectors is a Lie algebra.

Begin with `Definition`, `Homomorphisms` and `EvenAlgebras`. `Fields` (Dong's lemma, Goddard's uniqueness theorem) is
for the proof of the reconstruction theorem. `MathlibComparison` relates the definition to Mathlib.

**In other directories.** Algebras given by operator products: `OperatorProducts`. Generated subalgebras, tensor
products: `Constructions`. Quotients: `SimpleQuotients`. Gradings: `Conformal`. Modules: `Modules`.

**Sources.** Vertex algebras: R. E. Borcherds, Proc. Nat. Acad. Sci. U.S.A. 83 (1986) 3068, section 4. The identity with
three integers is the Jacobi identity of I. Frenkel, J. Lepowsky and A. Meurman (1988). Locality in its place, products
of fields, Dong's lemma: H. Li, arXiv:hep-th/9406185, Propositions 2.2.4 and 3.2.7. Uniqueness: P. Goddard, *Meromorphic
conformal field theory* (1989). Reconstruction: E. Frenkel, V. Kac, A. Radul and W. Wang,
arXiv:hep-th/9405121, Proposition 3.1. Words in generators: H. Li, arXiv:math/0209310v2, Theorems 4.6 and 4.8. Base
rings: Borcherds (1986) and G. Mason, arXiv:1707.00328.
-/
