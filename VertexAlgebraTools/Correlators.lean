module

public import VertexAlgebraTools.Correlators.Definition
public import VertexAlgebraTools.Correlators.FieldFamilies
public import VertexAlgebraTools.Correlators.FromOperatorProducts
public import VertexAlgebraTools.Correlators.GeneratedSubalgebras
public import VertexAlgebraTools.Correlators.Hafnians
public import VertexAlgebraTools.Correlators.Insertion
public import VertexAlgebraTools.Correlators.ModeInsertion
public import VertexAlgebraTools.Correlators.OperatorComposition
public import VertexAlgebraTools.Correlators.Quotients
public import VertexAlgebraTools.Correlators.Rationality
public import VertexAlgebraTools.Correlators.Reconstruction
public import VertexAlgebraTools.Correlators.SimplePoles
public import VertexAlgebraTools.Correlators.TensorProducts
public import VertexAlgebraTools.Correlators.WardIdentities
public import VertexAlgebraTools.Correlators.WardOperators
public import VertexAlgebraTools.Correlators.Wick

/-!
# Correlators, Ward identities and reconstruction

What are the correlators of the fields of a vertex algebra, how does one compute them, and how far do they determine
the algebra? The base ring is a commutative `ℚ`-algebra `R`. The definitions are for vertex superalgebras. Many theorems
exist in two forms: without signs for vertex algebras, and for fields that are even or odd, with the ending
"of_homogeneous". If a theorem below has such a second form, the form without this ending is for algebras without odd
vectors. The rules `coeff_cor`, `cor_T`, `cor_hom` and `map_cor` contain no signs and hold for all fields.

**Definitions.** Let `ω` be a linear functional on a vertex superalgebra `V`, for example the vacuum expectation value.
* `cor ω b v` (`Definition`) is the correlator `ω(b_{n-1}(x_{n-1}) ⋯ b₁(x₁) b₀(x₀) v)` for `b₀, …, b_{n-1}` and `v` in
  `V`, with `b(x) = ∑ₘ b₍ₘ₎ x^{-m-1}`. The field with the number `0` acts first. The correlator is an element of
  `Ser R n` (`Series.IteratedLaurent`), that is, it is expanded in the region `|x₀| < |x₁| < ⋯`. Its coefficients are
  the values of `ω` on products of modes, applied to `v` (`coeff_cor`). A vacuum correlator has `v = vac`.
* `KillsCreation ω X` (`Definition`): `ω` vanishes on the images of the creation modes `X₍₋₁₋ᵣ₎`, `r ≥ 0`. All Ward
  identities for `X` need this. It holds in a grading of CFT type if `X` has positive weight and `ω` vanishes on the
  vectors of nonzero weight (`killsCreation_of_wt` in `Rationality`). For the vacuum expectation value of `Voa D` see
  `voaVacExp_gen` in `OperatorProducts.VacuumFunctional` for the generators, and `voaVacExp_prod_of_mem_wtSpace` in
  `SimpleQuotients.FromOperatorProducts` for all fields of positive weight, which can be a fraction.
* `Ser.dInv i j` (`Series.InverseDifferences`) is the expansion of `1/(xᵢ - xⱼ)`, and zero for `i = j`.

**Even and odd fields.** If `ω` vanishes on the odd vectors, the vacuum correlators with an odd number of odd fields
vanish (`cor_eq_zero_of_odd`). In the identities an operator `X₍ₗ₎` of the parity `r` acts on the field at a point
`i`. It comes from the left and passes the fields at the points `k > i`, of the parities `πₖ`. This gives the sign
`∏_{k > i} (-1)^{r πₖ}` (`passSign` in `Algebra.PassingSigns`). If every term contains this sign, the identities are
those for even fields.

**Computation of correlators.**
* Rules (`Definition`): correlators are linear in every field, a derivative of a field gives a derivative of the
  correlator (`cor_T`), and homomorphisms preserve correlators (`cor_hom`; `map_cor` for a change of the base ring).
  Correlators in a tensor product factorize (`cor_tensor` in `TensorProducts`).
* `cor_insert_vac` (`Insertion`) and `cor_insert_mode` (`ModeInsertion`): a vacuum correlator with the field
  `X₍₋₁₋ₖ₎y` at one point is a sum of correlators with `y` at this point and `X₍ₗ₎bⱼ`, `l ≥ 0`, at another point. The
  operator products of `X` with the `bⱼ` can have poles of any order. If `ω` vanishes on the image of the zero mode
  `X₍₀₎`, correlators are invariant under it (`cor_zero_mode`).
* `WardIdentities`: the case of at most double poles (`cor_ward`), for example a current with charged fields
  (`cor_cons_of_charges`) or a conformal vector with primary fields (`cor_cons_of_primary`), and the two-point
  function (`cor_two_fields`). In a grading of CFT type the two-point function of two fields of given weights has only
  one term (`cor_two_fields_of_wt`).
* `cor_current` (`Wick`), for algebras without odd vectors: let `a` be a current of level `κ` with `KillsCreation ω a`,
  and `ω(|0⟩) = 1`. The correlator of `a` at `n` points is the hafnian of `κ/(xᵢ - xⱼ)²`, a sum over all pairings
  (`haf_eq_sum` in `Hafnians`).
* `exists_rational_cor` (`Rationality`): **in a grading of CFT type correlators are rational functions.** If `ω`
  vanishes on the vectors of nonzero weight, the vacuum correlator of fields of the weights `dᵢ` is the expansion of a
  homogeneous polynomial of degree `∑ᵢ dᵢ` in the `1/(xᵢ - xⱼ)`. This rational function is `ratCor ω b`. The weights are
  integers. There is no such theorem here for half-integral weights, as of free fermions.
* `cor_operatorComposition` (`OperatorComposition`): let fields be the coefficients of operators `∑ₛ Uₛ(x) ∂^{λ-s}`.
  The correlator of the composition of two such operators in `V ⊗ V'` is the composition of the two correlators.
* `IsWard.commutesWith` (`WardOperators`): a matrix of operators `∑ₛ F(s) ∏ᵢ (-eᵢ∂ᵢ)^{λᵢ-sᵢ}`, for a family of matrices
  `F(s)` of functions of `n` points, commutes with an operator of first order if the `F(s)` satisfy a Ward identity.

**Reconstruction.** The null vectors are the vectors `x` with `ω(b₍ₙ₎x) = 0` for all `b` and `n` (`rad ω`). For
superalgebras the theorems are `existsUnique_hom_of_cor_of_homogeneous`, `exists_equiv_of_cor_of_homogeneous`,
`exists_nullQuotient_equiv_of_sameCorrelators_of_homogeneous`, `SameCorrelators.exists_equiv_generated_of_homogeneous`,
`SameCorrelators.extend_of_homogeneous` and `SameCorrelators.of_at_most_one_of_homogeneous`: the vectors `g i` and
`g' i` are even or odd, with the same parity, and the homomorphisms preserve the parity.
* `existsUnique_hom_of_cor` (`Reconstruction`): let `V` and `W` be generated by families `g` and `g'` with the same
  vacuum correlators, for functionals that vanish on derivatives. If `W` has no null vectors, there is a unique
  homomorphism `V → W` with `g i ↦ g' i`. It is onto, and its kernel consists of the null vectors of `V`.
* `exists_nullQuotient_equiv_of_sameCorrelators` (`Quotients`): in general the quotients by the null vectors are
  isomorphic. If `g'` does not generate `W`, the same holds with the subalgebra generated by `g'` in the place of `W`
  (`SameCorrelators.exists_equiv_generated` in `GeneratedSubalgebras`).
* `sameCorrelators_of_hasOPE` (`FromOperatorProducts`): vectors `φ a` with the operator products `D` in any vertex
  superalgebra have the same correlators as the generators of `Voa D`, for every functional `ω` with `ω(|0⟩) = 1` and
  `KillsCreation ω (φ a)`. So the subalgebra that they generate, divided by its null vectors, is isomorphic to
  `SimpleVoa h` (`exists_simpleVoa_equiv_generated`).
* `SameCorrelators.extend` (`GeneratedSubalgebras`): one additional field. Let `g` and `g'` have the same correlators,
  let `g` generate `V`, let the functional of `V` vanish on derivatives, and let `f`, `f'` be further families in `V`
  and `W`. If the correlators of the `g i` with one field `f k` agree with those of the `g' i` with one field `f' k`,
  and if the `f' k` belong to the subalgebra generated by `g'`, then all correlators of the fields `f k` agree with
  those of the fields `f' k`. For several families of fields, of which one generates `V`, it is enough to compare the
  correlators with at most one field outside this family (`SameCorrelators.of_at_most_one`).

Begin with `Definition` and `Insertion`. Tools: `FieldFamilies` (sums of fields).
`SimplePoles`: two fields, even or odd, with the operator product `A(x)B(x') ~ t/(x - x')`, where `t` is a number, are
in the channel of the vacuum (`isVacuumChannel_simplePole`), in the sense of `Series.VacuumChannel`.

**In other directories.** The vacuum expectation value: `OperatorProducts.VacuumFunctional` for `Voa D`, and
`exists_vacuumFunctional` (`SimpleQuotients.Simplicity`) for a grading over a field. Null vectors and simple
quotients: `SimpleQuotients`. Gradings: `Conformal.Gradings`. Vertex operators of a current:
`Modules.VertexOperators`.

**Sources.** Rationality: I. B. Frenkel, Y.-Z. Huang and J. Lepowsky, Mem. Amer. Math. Soc. 104, no. 494 (1993),
Proposition 3.5.1. The insertion identities are cases of the recursion of Y. Zhu, J. Amer. Math. Soc. 9 (1996) 237; for
genus zero see M. P. Tuite and M. Welby, arXiv:1911.06596, Theorems 3.1 and 3.2. A current: G. Mason and M. P. Tuite,
arXiv:0909.4460, Theorem 10.5. Theories with the same amplitudes: M. R. Gaberdiel and P. Goddard, arXiv:hep-th/9810019,
sections 2 and 4. Composition of operators: T. Procházka, arXiv:1411.7697, section 3.8; D. Gaiotto, M. Rapčák and
Y. Zhou, arXiv:2309.16929v3, section 8.3.
-/
