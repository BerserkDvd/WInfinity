module

public import VertexAlgebraTools.IndexCalculus.Algorithm
public import VertexAlgebraTools.IndexCalculus.Expressions
public import VertexAlgebraTools.IndexCalculus.Images
public import VertexAlgebraTools.IndexCalculus.Linear
public import VertexAlgebraTools.IndexCalculus.Models
public import VertexAlgebraTools.IndexCalculus.NormalForm
public import VertexAlgebraTools.IndexCalculus.Products
public import VertexAlgebraTools.IndexCalculus.Realization
public import VertexAlgebraTools.IndexCalculus.Signs
public import VertexAlgebraTools.IndexCalculus.Weights
public import VertexAlgebraTools.IndexCalculus.ZeroCriterion

/-!
# Operator products with sums over matrix indices, checked by computation

Many fields are sums over matrix indices, for example `∑_{a,b} (-1)^{|b|} A_ab x_b y_a` with the currents `A` of
`𝔤𝔩(M|L)` and free pairs `x`, `y`. How does one prove, for all `M` and `L` at the same time, that a combination of
products of such fields vanishes? One writes it as a formula, and Lean brings the formula to a normal form by a finite
computation. The index sets are arbitrary finite sets. They enter only through their superdimensions, which are
variables in the coefficients.

All names are in the namespace `IndexCalculus`, which is omitted here. After `open IndexCalculus` the name `sgn` is
ambiguous; the sign of a parity is `VertexAlgebraTools.sgn`.

* `Sig` (`Algorithm`): a signature `S`. It describes fields of the types `t = 0, 1, 2, …`, each with at most a left
  and a right index. The sort of an index is a number that names the set over which the index runs, and `0` means that
  there is no index. A signature describes a field for every natural number `t`. For the numbers that are not used,
  let `ls t` be a sort that no index has. Then there are no such fields, and the other types form a finite list, as
  `Realization.ofHasOPE` and `Realization.ofImages` require. `S` contains the sorts of the two indices (`ls`, `rs`),
  the parity `od` of the field without its indices, twice its conformal weight (`hw`), and the products `a₍₀₎b` and
  `a₍₁₎b` (`Sig.ope0`, `Sig.ope1`), which are linear in the fields. All `a₍ₙ₎b` with `n ≥ 2` are zero. The
  coefficients are polynomials over `ℤ` (`Poly`), and `dv s` is the superdimension of the sort `s`.
* `Realization S K M 𝕀` (`Realization`): fields with these operator products in a vertex superalgebra `M` over a
  commutative `ℚ`-algebra `K`. The indices belong to a finite set `𝕀` with sorts and parities, and the variables have
  values in `K`.
* `Expr` (`Expressions`): formulas, built from the vacuum and the fields `gen t l r` by derivatives, products `e₍ₙ₎f`
  (`mul n e f`), multiples, signs, Kronecker deltas, sums, and sums over an index (`sum x s e`). An index is
  represented by a label, a natural number: `0` stands for no index, `1` for an odd unit in signs, and the others are
  at least `2`. The value of a formula `e` in a realization `R` is `e.val R ρ`, where `ρ` gives the values of the free
  labels.

**Theorems.** The tests in the first three files assume for all signatures that their operator products respect
weights and sorts (`Sig.WF`). This is proved by a computation, too (`Sig.WF.of_types` in `Products`).
* `ZeroCriterion`: if the test `Expr.isZero S ctx e` succeeds, the value of `e` is zero in every realization
  (`Expr.val_eq_zero`). The list `ctx` contains the free labels with their sorts. One proves the hypothesis by
  `decide +kernel`. If the test fails, nothing follows. `Expr.normal` is the normal form (`Expr.normal_sound`).
* `Weights`: the weight and the parity of a formula (`Expr.val_grade`), and a test for the vanishing of all products
  `e₍ₙ₎f` with `n ≥ 0` (`Expr.isRegular`, `Expr.prod_eq_zero`).
* `Images`: free field realizations. If formulas for the fields of another signature pass the test `imageOK`, their
  values have the operator products of this signature (`Realization.ofImages`). For the test the weights of any two
  fields have to add up to less than three, as they do for currents.
* `Models`: vectors with `HasOPE D φ` for a list `D` of linear operator products are a realization of every signature
  that describes `D` and has no other fields (`Models`, `Realization.ofHasOPE`). The entries of a signature for the
  currents of `𝔤𝔩(I)` and for free pairs are `glPole`, `glForm`, `xyPole`, `yxPole` (`models_gl`, `models_pair`).

Begin with `ZeroCriterion` and `Models`. `Signs`, `NormalForm`, `Products` and `Linear` prove that the steps of the
algorithm do not change the value of a formula.

**In other directories.** The lists `glOPE` and `pairOPE`, and the bilinears in free pairs:
`OperatorProducts.AffineGlAndPairs`. The Sugawara vector and the ghost currents for arbitrary structure constants:
`AffineAlgebras`.

**Sources.** The rules for products and for the ordering of normally ordered products are those of the program OPEdefs
of Thielemans, Int. J. Mod. Phys. C 2 (1991), 787, see section 3.3.1 of arXiv:hep-th/9506159. A program that handles
fields with indices is described by Ekstrand, arXiv:1004.5264. That a closed loop of indices gives the superdimension as
a variable is also the rule for the composition in the category of Deligne for the general linear groups, see Comes and
Wilson, arXiv:1108.0652, Definition 3.2.1 and section 8.3.
-/
