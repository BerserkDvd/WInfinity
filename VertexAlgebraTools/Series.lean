module

public import VertexAlgebraTools.Series.CrossRatio
public import VertexAlgebraTools.Series.Expansion
public import VertexAlgebraTools.Series.FaithfulExpansion
public import VertexAlgebraTools.Series.GeneratingFunctions
public import VertexAlgebraTools.Series.Hahn
public import VertexAlgebraTools.Series.HahnExpansion
public import VertexAlgebraTools.Series.HahnLocalization
public import VertexAlgebraTools.Series.HankelForms
public import VertexAlgebraTools.Series.Hypergeometric
public import VertexAlgebraTools.Series.InverseDifferences
public import VertexAlgebraTools.Series.IteratedLaurent
public import VertexAlgebraTools.Series.KernelExpansions
public import VertexAlgebraTools.Series.Laurent
public import VertexAlgebraTools.Series.LaurentOperators
public import VertexAlgebraTools.Series.LaurentProducts
public import VertexAlgebraTools.Series.LocalizationExpansion
public import VertexAlgebraTools.Series.PolynomialExpansion
public import VertexAlgebraTools.Series.RationalExpansions
public import VertexAlgebraTools.Series.RationalFunctions
public import VertexAlgebraTools.Series.TwoPoints
public import VertexAlgebraTools.Series.VacuumChannel
public import VertexAlgebraTools.Series.VariableShift

/-!
# Laurent series, rational functions of several points, and generating functions

In which rings do the correlators of `n` fields live, and does the expansion of a rational function in one region
determine it? The directory also has Laurent series with coefficients in a module, and power series in one variable.

**Functions of `n` points** over any commutative ring `R`. The points are numbered from `0` to `n - 1`.
* `ConfigRing n R` (`RationalFunctions`): the rational functions whose only poles are at `zᵢ = zⱼ`, that is, the
  localization of the polynomials at `∏_{i<j} (zᵢ - zⱼ)`. So `1/zᵢ` does not belong to it. `ConfigRing.z i` is a
  coordinate, `ConfigRing.invDiff0 i j` is `1/(zᵢ - zⱼ)`, or zero if `i = j`, `ConfigRing.pderiv i` is a partial
  derivative, and `ConfigRing.permAct w` is the action of a permutation of the points.
* `Ser R n` (`IteratedLaurent`; note the order of `R` and `n`): the ring `R((x_{n-1})) ⋯ ((x₁))((x₀))` of iterated
  Laurent series. The expansions in the region `|x₀| < |x₁| < ⋯ < |x_{n-1}|` and the correlators belong to it.
  `Ser.x i` is a coordinate, `Ser.xinv i` its inverse, `Ser.D i` a partial derivative, and `Ser.coeff f e` is the
  coefficient of `∏ᵢ xᵢ^{eᵢ}`. The coefficient of `x₀^e` alone, a series in the other variables, is `Ser.head f e`. The
  numbers are embedded by `Ser.const R n : R →+* Ser R n`; there is no instance of an `R`-algebra, so one writes
  `const R n r * f`. `Ser.lift n : Ser R n →+* Ser R (n + 1)` regards a series in `n` variables as a series in
  `x₁, …, xₙ` that does not depend on `x₀`.
* `expand R n` (`Expansion`): the expansion in this region, a homomorphism of rings from `ConfigRing n R` to `Ser R n`
  that commutes with the partial derivatives (`expand_pderiv`).
* `expand_injective` (`FaithfulExpansion`): **the expansion in this one region determines the function.** The same
  holds for every localization of the polynomials to which the expansion extends, also if the coordinates are inverted
  (`localization_expand_injective` in `LocalizationExpansion`).
* `InverseDifferences`: `Ser.dInv i j` is the expansion of `1/(xᵢ - xⱼ)`, and zero for `i = j`. Its derivatives are
  given by `Ser.D_dInv`. `invSpan R n` is the span of the functions `1/(zᵢ - zⱼ)`, and the power `invSpan R n ^ d`
  consists of the homogeneous polynomials of degree `d` in them.
* Partial fractions for three points: `ConfigRing.invDiff_arnold`, and `dInv_mul_dInv` in `RationalExpansions`.

**Laurent series with coefficients in a module** `M` (`HahnSeries ℤ M` of Mathlib), such as `φ(x)v` for a field `φ`.
* `LaurentOperators`: operators on the series `Ψ(x)`, such as the multiplication by `xⁿ` (`FormalCalculus.mulX`), the
  derivative of `x^s Ψ(x)` for a number `s` (`FormalCalculus.derivX`), and the multiplication by a power series of
  operators. `LaurentProducts`: products of two series for a bilinear map of the coefficients, with the Leibniz rule.
* `TwoPoints`: series in `x` and `x'` for `|x| > |x'|`, multiplied by `(1 - x'/x)^μ` for a number `μ` in a commutative
  `ℚ`-algebra (`FormalCalculus.mulPower`), and Taylor coefficients at `x' = x` (`FormalCalculus.taylorCoeff`).
* `VacuumChannel`: products of two series `φ(x)`, `χ(x')` of linear maps between modules that have the form
  `(x - x')^{-μ} ∑_{d ≥ 0} (x' - x)^d W_d(x)` with integer powers of `x` in `W_d(x)` (`IsVacuumChannel`). If `W₀ = 1`,
  this is the channel of the vacuum in an operator product. The coefficients of the `W_d` are `fusion`, and their
  commutators are calculated from those of the product (`IsVacuumChannel.map_fusion_of_deriv`).
* `KernelExpansions`: the opposite direction. For given series `W_d` the kernel `(x - x')^{-μ} ∑ (x' - x)^d W_d(x)` is
  expanded in the powers of `x` and `x'` (`HasExpansion`), and its commutators are calculated from those of the `W_d`.
  Every family of linear maps `K(x, y)` is a product `l_x r_y` through the space of its columns (`factorSpace`).

**Power series.**
* `VariableShift`: the substitution `x ↦ x/(1 - ax)`, that is, `u ↦ u - a` for `u = 1/x`
  (`GeneratingFunctions.shiftSubst`). `GeneratingFunctions`: products and shifts of series `1 + c ∑ₙ pₙ u^{-n-1}`.
* `HankelForms`: over a field, the form `(Xⁱ, Xʲ) ↦ p_{i+j}` on the polynomials is degenerate if and only if
  `∑ₙ pₙ u^{-n-1}` is a rational function (`GeneratingFunctions.hankelIdeal_ne_bot_iff_rational`). Then its rank is
  the degree of the denominator (`GeneratingFunctions.exists_lowest_terms`).
* `Hypergeometric`: `hypergeometricSeries a b c` over a commutative `ℚ`-algebra. `CrossRatio`: power series in the
  cross ratio of four points, and their coefficients (`FormalCalculus.coeff_subst_crossRatio_succ`).

Begin with `RationalFunctions`, `IteratedLaurent` and `Expansion`. Tools: `Laurent`, `PolynomialExpansion`, and
`Hahn`, `HahnExpansion`, `HahnLocalization`, which compare `Ser R n` with a ring of Hahn series.

**In other directories.** The correlators: `Correlators`. Taylor expansions and differential operators for functions
of `n` points: `DifferentialOperators`. Fields and locality: `Basic.Fields`.

**Sources.** Iterated Laurent series over a ring: S. Gorchinskiy and D. Osipov, arXiv:1604.07005v3, Section 2. The
expansion map and its injectivity: H. Li, arXiv:math/0404110, (2.3)–(2.5), after I. Frenkel, J. Lepowsky, A. Meurman and
Y.-Z. Huang. Hahn series: G. Xin, arXiv:math/0405133, Propositions 2-1.2 and 3-1.14. `invDiff_arnold` corresponds to the
relation of V. I. Arnold, Math. Notes 5 (1969), 138, for the forms `d log(zᵢ - zⱼ)`. Hankel forms of finite rank:
L. Kronecker (1881), see A. Bakan and C. Berg, arXiv:1605.01196v2, Section 2, and M. Khovanov, arXiv:2007.03361,
Theorem 2.3. Operator products with exponents that need not be integers: B. Bakalov and V. G. Kac, arXiv:math/0602072v1,
Section 3.5.
-/
