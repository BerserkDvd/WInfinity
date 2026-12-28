[WInfinity](README.md) · [Companion](Companion.md) · [Worked examples](WorkedExamples.md)

# Parameter dictionary and theorem index

When two papers use $\lambda$, first ask what is being varied. In a
Miura product it can count factors. In a normalized operator product
it specifies a coupling. At rank three the first is $3$ while the
second still varies with the central charge. The sources of the results
are in the [last section](#where-the-results-come-from).

## From roots to fields

Write $a=\varepsilon_1$, $b=\varepsilon_2$, $\varepsilon_3=-a-b$,
$\sigma_2=\sum_{i<j}\varepsilon_i\varepsilon_j$ and
$\sigma_3=\varepsilon_1\varepsilon_2\varepsilon_3$. The inputs to
`W1Inf R a b ψ` lie in a commutative $\mathbb Q$-algebra $R$.
Every denominator below requires a unit.

| In the literature | In WInfinity | How to use it |
| --- | --- | --- |
| Affine Yangian, $h_i$ and $\psi_0$ in Tsymbaliuk and Procházka | $h_i=\varepsilon_i$, $\psi_0=\psi$ on the module | $\psi$ is the current level. It may be zero. |
| Three triality parameters, Procházka, [arXiv:1411.7697](https://arxiv.org/abs/1411.7697), (50)–(52) | $\lambda_i=-\varepsilon_j\varepsilon_k\psi$ for distinct $i,j,k$ | This polynomial expression also works at $\varepsilon_i=0$. Otherwise one often writes $-\sigma_3\psi/\varepsilon_i$. |
| Gaiotto–Rapčák–Zhou, scalar Miura interpolation | $\alpha=\varepsilon_3/a$, $n=\lambda_3=-ab\psi$ | The third boson has level $\kappa_3=-1/(ab)$. At $\psi=N\kappa_3$, their rank variable $\lambda$ equals $N$. |
| Gaiotto–Rapčák–Zhou's coefficients $W^{(s)}$ in $N$ bosons | $U_s=\sum_{j=0}^s(-1)^j\binom{N-s+j}{j}(\alpha\partial)^jW^{(s-j)}$ | They write the powers of $\alpha\partial$ to the left of the coefficients. The library writes them [to the right](Guides/Miura.md), like Procházka, [arXiv:1411.7697](https://arxiv.org/abs/1411.7697), (67). |
| Full central charge | $c=-\sigma_2\psi-\sigma_3^2\psi^3$ | Use `centralCharge a b ψ` for $W_{1+\infty}$. |
| Linshaw's $c$ | $c'=c-1=\prod_i(\lambda_i-1)$ | Removing the current uses a unit $\psi$. The [`W1Inf.centralCharge_eq_prod`](W1Infinity/Uniqueness.lean#L255) identity itself is polynomial. |
| Gaiotto–Rapčák's $\Psi$, Creutzig–Linshaw's corner parameter $\psi$ | $\Psi=-b/a$ | This is the ratio of roots. It stays fixed when the current level varies. |

For the Yangian put $p_j$ equal to the eigenvalue of $\psi_j$. A common
series is $1+\sigma_3\sum_{j\ge0}p_j u^{-j-1}$. At $\sigma_3=0$ this
loses the entire sequence. The classification in
[highest weights](Companion.md#highest-weights-and-rational-functions)
keeps the $p_j$. The eigenvalues $\omega_s$ of the zero modes of
$u_{s+1}$ are a second set of coordinates. For example,
$p_0=\psi$ and $p_1=\omega_0$.

## Linshaw's coordinate

Assume $\psi$ is a unit. Write $W$ for the primary spin-three field
in the commutant. The coefficients $\mu,\rho$ in the
[operator products](W1Infinity/VertexAlgebra/WInfinityOPE.lean)
satisfy $\rho=1/(2\psi)$ and

$$
r=\mu/\rho=\prod_{i=1}^3(\lambda_i-2).
$$

See [`W1Inf.muOf_eq_prod`](W1Infinity/Uniqueness.lean#L261).
Lean calls $r$ `normalizedMu`. Here $\mu$ is the coefficient determined
by $W_{(3)}W=2\mu T'$. Gaberdiel and Gopakumar, who found the triality of
$W_\infty$ ([arXiv:1205.2472](https://arxiv.org/abs/1205.2472), §2.2),
write $W_\infty[\mu]$ for this algebra. Their $\mu$ plays the role of a
triality parameter such as $n=\lambda_3$. See
[Linshaw, (1.1)](https://arxiv.org/html/1710.02275v5#S1.E1).

* **For the scalar coordinate**, Linshaw's $\lambda$ is $r^{-1}$ when
  $r$ is a unit. At $(a,b,\psi)=(1,-1,2)$ one has $n=2$ and $r=0$.
  The commutant still exists at that point.
* **For a fixed field**, choose $s$ with $s^2\mu=1$. Then $W^3=sW$
  has normalized products and $\lambda=s^2\rho$. A unit need not have
  a square root in the base ring.
* **For prescribed products**, over an algebraically closed field of
  characteristic zero any $c'$ and any nonzero $\lambda$ can be realized.
  This is a statement about individual parameter values. The universal
  algebra over $\mathbb C[c',\lambda]$ is Linshaw's
  [Theorem 5.1](https://arxiv.org/html/1710.02275v5#S5.Thmthm1). It is not
  constructed here.

To pass from rank to the coupling, substitute $n=-ab\psi$ into the
product formulas and eliminate $a+b$. The result is

$$
(n-2)(3n^2-n-2+c'(n+2))=(n-1)(n+1)r.
$$

This form avoids division. At $n=N\ge3$ integral and $\lambda r=1$
it gives $p_N(c',\lambda)=0$ in Linshaw's notation. The
[client example](README.md#use-winfinity-in-another-project) specializes
this identity to $N=3$.

## From a truncation curve to a box

For $Y_{L,M,N}$, set $h=L\varepsilon_1+M\varepsilon_2+N\varepsilon_3$.
The level equation is $\sigma_3\psi+h=0$. Where the divisions make sense,
this says $L/\lambda_1+M/\lambda_2+N/\lambda_3=1$. The polynomial equation
also handles $L=M=N$ at level zero. Adding one to every label preserves
$h$ but moves the forbidden box, hence changes the kernel.

The first box is $(0,0,0)$ in Lean. In coordinates starting at one,
the excluded box is $(L+1,M+1,N+1)$. Its lower set contains
$(L+1)(M+1)(N+1)$ boxes. For $(1,1,1)$ this gives a first relation
at weight eight, while the simple quotient at the same level already
has a relation at weight one. See [the worked example](WorkedExamples.md).

## Selected papers and Lean statements

The links pair specific passages with results under the hypotheses
shown. A comparison may cover part of a theorem, or prove a claim
posed as a conjecture in the cited passage. Names are relative to
`W1Infinity`. For a focused import, replace the slashes in the linked
source path by dots and drop `.lean`.

### Construction and operator products

| Passage | What to check in Lean |
| --- | --- |
| Gaiotto, Rapčák and Zhou, [Prop. 4.4.3](https://arxiv.org/html/2309.16929v3#S4.SS4.SSS3) and [§4.6](https://arxiv.org/html/2309.16929v3#S4.SS6) | At matrix rank one, [`Construction.structure_constants_polynomial`](W1Infinity/Construction/Interpolation/Coordinates.lean#L376) proves that the structure constants are polynomials, and [`Fock.wInfStructConst_unique`](W1Infinity/Construction/Interpolation/Constants.lean#L52) that the large ranks determine them. [`latticeVertexAlgebra`](W1Infinity/Integral/Lattice.lean#L364) is the integral form, with generators $u_s=\varepsilon_1^{s-1}\varepsilon_2^{-1}U_s$. The paper scales by $\varepsilon_1^{s-1}$ alone. |
| Linshaw, [Thms. 5.1](https://arxiv.org/html/1710.02275v5#S5.Thmthm1) and [5.2](https://arxiv.org/html/1710.02275v5#S5.Thmthm2) | [`W1Inf.W1Inf_uniqueness`](W1Infinity/UniquenessU1.lean#L287) recognizes the algebra together with its current. It assumes a charge conjugation and a basis of derivative words over an algebraically closed field, and $\rho\ne0$ for the equivalence. |
| Linshaw, [(5.4)](https://arxiv.org/html/1710.02275v5#S5.E4) and [(5.7)](https://arxiv.org/html/1710.02275v5#S5.E7) | [`W1Inf.linshaw_rescale`](W1Infinity/WInftyClassification.lean#L153) for a chosen scale, [`W1Inf.exists_linshaw_ope`](W1Infinity/WInftyClassification.lean#L166) for prescribed normalized coefficients over an algebraically closed field. |
| Linshaw, [Thm. 7.4, (7.7)](https://arxiv.org/html/1710.02275v5#S7.Thmthm4) | [`W1Inf.linshaw_principal_curve`](W1Infinity/WInftyClassification.lean#L177) and [`W1Inf.linshaw_polynomial`](W1Infinity/WInftyClassification.lean#L191) give the scalar relation. Identifying a simple quotient needs more than this equality. |
| Procházka, [§5.4](https://arxiv.org/html/1512.07178v2#S5.SS4) | [`W1Inf.yangian_relations`](W1Infinity/Yangian/Action.lean#L48) verifies the Yangian action on vertex modules, including $e_0=J_{-1}$ and $f_0=-J_1$, for the relations of Tsymbaliuk, [§1.3](https://arxiv.org/html/1404.5240v2#S1.SS3). This gives an action without identifying two completed algebras. |
| Gaiotto and Rapčák, [§4](https://arxiv.org/html/2012.04118v1#S4) and [App. A.7](https://arxiv.org/html/2012.04118v1#A1.SS7), and Gaiotto, Rapčák and Zhou, [§9.2](https://arxiv.org/html/2309.16929v3#S9.SS2) | [`Yangian.Shifted.m2ToYangian`](W1Infinity/Yangian/Shifted/Homomorphism.lean#L63) has $t_{2,0}\mapsto[e_2,e_1]$. The relation $[[t_{2,0},t_{0,1}],t_{0,1}]=2t_{0,0}$ with $t_{0,0}\mapsto\psi_1$ fixes this sign. It is opposite in (4.4) of the first paper, numbered (167) in the HTML version. The second paper has the same map with $e_j$ and $f_j$ exchanged up to signs. Both papers count every $\psi_j$ among the generators of the image. This is right when $\psi_0$ is a number, but in the Yangian itself $\psi_0$ is not in the image ([`Yangian.Shifted.m2_range_lt_shifted`](W1Infinity/Yangian/M2Vacuum.lean#L146)). See the [comparison of the images](Guides/Yangian.md#compare-the-images). |

### Boxes, modules and reductions

Work over a characteristic-zero field and take $\varepsilon_1,\varepsilon_2$
linearly independent over $\mathbb Q$. This means $\varepsilon_1\ne0$
and $\Psi$ lies outside the image of $\mathbb Q$. For a specified
corner use its level.

| Passage | What to check in Lean |
| --- | --- |
| Procházka, [§§4.3–4.4](https://arxiv.org/html/1512.07178v2#S4.SS3) | [`W1Inf.boxBasis`](W1Infinity/Boxes/VacuumBasis.lean#L404) gives the plane-partition basis of the ambient vacuum module at arbitrary level. |
| Procházka and Rapčák, [(2.14) and the following discussion](https://arxiv.org/html/1711.06888v1#S2.EGx17), numbered (18) in the HTML version | [`W1Inf.sigma₃_mul_cornerLevel_add`](W1Infinity/Boxes/CornerKernel.lean#L229) gives the level equation. [`W1Inf.exists_corner_tower`](W1Infinity/Boxes/CornerQuotients.lean#L207) distinguishes simultaneous shifts of the labels. |
| Gaiotto and Rapčák, [§9.2.3, first relation](https://arxiv.org/html/1703.00982v2#S9.SS2.SSS3), and [§9.3, vacuum character conjecture](https://arxiv.org/html/1703.00982v2#S9.SS3) | [`W1Inf.ker_corner`](W1Infinity/Boxes/CornerKernel.lean#L238) removes the states containing the box. [`W1Inf.finrank_corner`](W1Infinity/Boxes/CornerKernel.lean#L252) counts the survivors in each weight. [`W1Inf.ker_corner_inf_wt`](W1Infinity/Boxes/CornerKernel.lean#L279) identifies the first relation. These statements are about the image in free fields. `BRST.exists_YAlgebra_equiv_brstCorner` below carries them to the reduction that defines the algebra in the paper. |
| Procházka and Rapčák, [§4.3](https://arxiv.org/html/1808.08837v1#S4.SS3) and [(4.23)](https://arxiv.org/html/1808.08837v1#S4.E76), numbered (76) in the HTML version | [`W1Inf.boxIdeal_le_annihilator_iff_zeroMode`](W1Infinity/Boxes/ZeroModeIdeal.lean#L94) tests irreducible highest weight modules. [`W1Inf.exists_zeroModePoly_eq_iff`](W1Infinity/Boxes/ZeroModeIdeal.lean#L140) needs a zero label. [`W1Inf.exists_bosons_of_corner_module`](W1Infinity/Boxes/CornerWeights.lean#L359) uses algebraic closure. For the number of generators in §4.3 see the [last table](#where-the-results-come-from). |
| Gaiotto and Rapčák, [§1.1, main conjecture](https://arxiv.org/html/1703.00982v2#S1.SS1), Procházka and Rapčák, [§2.3, conjecture on truncations](https://arxiv.org/html/1711.06888v1#S2.SS3), and Creutzig and Linshaw, [Thm. 1.1, proof for a zero label](https://arxiv.org/html/2005.10234v4#S1.Thmthm1) | [`BRST.exists_YAlgebra_equiv_brstCorner`](W1Infinity/BRST/Hook/Triality.lean#L106) compares free fields with the reduction. [`BRST.exists_brstCorner_equiv_inv`](W1Infinity/BRST/Hook/Triality.lean#L167) and [`BRST.exists_brstCorner_equiv_one_sub`](W1Infinity/BRST/Hook/Triality.lean#L182) give conformal triality for individual irrational parameters and all triples. The cosets in the last paper have one Heisenberg factor less, see its (1.2). |
| Gaiotto and Rapčák, [§6.1, degenerate modules](https://arxiv.org/html/1703.00982v2#S6.SS1), and [§9.4, character conjecture for modules](https://arxiv.org/html/1703.00982v2#S9.SS4) | [`BRST.exists_brstLine_of_legs`](W1Infinity/BRST/LineOperators/LineTriality.lean#L196) realizes the modules of plane partitions with an empty diagram by a reduction with Weyl modules, up to triality. [`BRST.exists_brstFlowLine_of_mul_eq_zero`](W1Infinity/BRST/SpectralFlow/FlowLineTriality.lean#L384) does this for three diagrams if a label is zero, with a spectral flow in the reduction. The fusion products of §6.1 are not treated. |

## Where the results come from

The table names the origin of each part of the subject, in the order of the
guides, and says what the library proves. *Irrational* $\Psi$ means that
$\Psi=-\varepsilon_2/\varepsilon_1$ lies in a field of characteristic zero
and is not a rational number. *Generic* $\Psi$ refers to a theorem about
one-parameter families, which can fail at special values. The cells
abbreviate the hypotheses. The Lean statements are exact. The sources
contain much more than the parts named here.

| Subject | Sources | In this library |
| --- | --- | --- |
| Vertex algebras from fields | The reconstruction theorem in this form is Proposition 3.1 of Frenkel, Kac, Radul and Wang, [arXiv:hep-th/9405121](https://arxiv.org/abs/hep-th/9405121). The definition of a grading follows the library [Lean_VOA](https://github.com/Fedor-Popov/Lean_VOA) of F. K. Popov and L. Rastelli, [arXiv:2611.06616](https://arxiv.org/abs/2611.06616). | The theorem for vertex superalgebras over every commutative $\mathbb Q$-algebra, without a grading. |
| Miura construction and universal algebra | Fateev and Lukyanov, Int. J. Mod. Phys. A 3 (1988) 507, realized $W_N$ by a product of $N$ first-order operators. Procházka, [arXiv:1411.7697](https://arxiv.org/abs/1411.7697), §3, studied the operator products of the coefficients, their continuation in $N$ and the coproduct. Gaiotto, Rapčák and Zhou, [arXiv:2309.16929](https://arxiv.org/abs/2309.16929), Proposition 4.4.3 and Theorem 6, constructed the universal algebra for every matrix rank. | Matrix rank one, with another proof that the structure constants are polynomials. [`W1Inf`](W1Infinity/Definition.lean#L36) is defined for all parameters in a commutative $\mathbb Q$-algebra and has a basis of ordered derivative words ([`W1Inf.basis_eq_derivWord`](W1Infinity/Definition.lean#L214)). The coproduct is `W1Inf.coprod`. |
| Integral form | Gaiotto, Rapčák and Zhou, [arXiv:2309.16929](https://arxiv.org/abs/2309.16929), §4.6, for every matrix rank, over $\mathbb C[\varepsilon_1,\varepsilon_2,\lambda/\varepsilon_1]$. | Matrix rank one, over $\mathbb Q[\varepsilon_1,\varepsilon_2,\psi]$ (`latticeVertexAlgebra`). The generators are also divided by $\varepsilon_2$, and the level $\psi$ replaces $\lambda/\varepsilon_1=-\varepsilon_2\psi$. |
| Vacuum correlators | Gaiotto, Rapčák and Zhou, [arXiv:2309.16929](https://arxiv.org/abs/2309.16929), Corollary 9, for every matrix rank. | The formula at matrix rank one, for all parameters (`W1Inf.cor_tgen`). If $\varepsilon_1\varepsilon_2$ is a unit, these correlators determine the algebra up to null vectors (`W1Inf.existsUnique_hom_of_sphereCor`). |
| Uniqueness | Linshaw, [arXiv:1710.02275](https://arxiv.org/abs/1710.02275), Theorem 5.1, constructed the universal algebra over $\mathbb C[c,\lambda]$ and proved that it is unique. Theorem 5.2 characterizes its simple quotients by operator products. | Single values of the parameters. Over an algebraically closed field `W1Inf.W1Inf_uniqueness` recognizes freely generated algebras, so it does not cover the quotients. [`W1Inf.wInfty_equiv_iff_ope`](W1Infinity/WInftyClassification.lean#L71) says when two of the commutants $W_\infty$ are conformally isomorphic. |
| Triality of $W_\infty$ | Gaberdiel and Gopakumar, [arXiv:1205.2472](https://arxiv.org/abs/1205.2472), §2.2, found it in the structure constants. The symmetric parameters $\lambda_i$ are from Procházka, [arXiv:1411.7697](https://arxiv.org/abs/1411.7697), (50)–(52). | Triality of $W_{1+\infty}$ for all parameters in a commutative $\mathbb Q$-algebra. The isomorphisms that fix $J,T,V$ are unique ([`W1Inf.triality_unique`](W1Infinity/Triality.lean#L456)) and compose like the permutations ([`W1Inf.triality_comp`](W1Infinity/Triality.lean#L463)). |
| Affine Yangian of $\mathfrak{gl}_1$ | The algebra and its action on modules of W-algebras come from Schiffmann and Vasserot, [arXiv:1202.2756](https://arxiv.org/abs/1202.2756), and Maulik and Okounkov, [arXiv:1211.1287](https://arxiv.org/abs/1211.1287). Presentations are due to Arbesfeld and Schiffmann, [arXiv:1209.0429](https://arxiv.org/abs/1209.0429), and Tsymbaliuk, [arXiv:1404.5240](https://arxiv.org/abs/1404.5240), §1.3. Procházka, [arXiv:1512.07178](https://arxiv.org/abs/1512.07178), §5.4, writes the generators in modes of $W_{1+\infty}$. | The algebra with the relations of Tsymbaliuk acts on every module of $W_{1+\infty}$, for all parameters in a commutative $\mathbb Q$-algebra (`W1Inf.yangian_relations`). An isomorphism with a completed algebra of modes is not proved. |
| Algebra of M2 branes | This is the algebra $\mathsf A$ of Gaiotto and Rapčák, [arXiv:2012.04118](https://arxiv.org/abs/2012.04118), a deformed double current algebra of $\mathfrak{gl}_1$ (N. Guay). Costello, [arXiv:1705.02500](https://arxiv.org/abs/1705.02500), had found algebras of this kind as algebras of operators on M2 branes. For the map to the affine Yangian see §4 of Gaiotto and Rapčák. Gaiotto, Rapčák and Zhou, [arXiv:2309.16929](https://arxiv.org/abs/2309.16929), §2, define such an algebra for every matrix rank and compare it with shifted affine Yangians in §9.2. | The map at matrix rank one, for arbitrary $\sigma_2,\sigma_3$ in a commutative $\mathbb Q$-algebra. The image and $\psi_0$ generate the shifted algebra ([`Yangian.Shifted.shifted_eq_range_sup`](W1Infinity/Yangian/Shifted/Image.lean#L112)). Injectivity is not proved here. Over $\mathbb C[\varepsilon_1,\varepsilon_2]$ it follows from Proposition 4.6.9 of Gaiotto, Rapčák and Zhou. |
| Quasi-finite modules | Kac and Radul, [arXiv:hep-th/9308153](https://arxiv.org/abs/hep-th/9308153), for $\sigma_3=0$, with another generating function. Procházka, [arXiv:1512.07178](https://arxiv.org/abs/1512.07178), §§4.1–4.2, and Tsymbaliuk, [arXiv:1404.5240](https://arxiv.org/abs/1404.5240), Proposition 4.11, for the affine Yangian. | For all parameters over a field of characteristic zero, an irreducible highest weight module is quasi-finite exactly when the series of the eigenvalues of the $\psi_j$ is rational ([`W1Inf.isQuasiFinite_iff_rational`](W1Infinity/Yangian/QuasiFinite.lean#L266)). The eigenvalues classify these modules ([`W1Inf.IsHighestWeight.exists_linearEquiv_iff_highestPsi`](W1Infinity/Yangian/Classification.lean#L76)). |
| Vacuum determinant | Procházka, [arXiv:1411.7697](https://arxiv.org/abs/1411.7697), §4.2, computed it up to weight eight, with the multiplicities, and found these factors. For $\varepsilon_3=0$ the null vectors are known from Frenkel, Kac, Radul and Wang, [arXiv:hep-th/9405121](https://arxiv.org/abs/hep-th/9405121), Kac and Radul, [arXiv:hep-th/9512150](https://arxiv.org/abs/hep-th/9512150), and, at negative integral charge, Linshaw, [arXiv:0811.4067](https://arxiv.org/abs/0811.4067). | The factors in every weight, without their multiplicities ([`W1Inf.exists_vacDet_eq`](W1Infinity/KacDeterminant/Factorization.lean#L323)). The weights with null vectors follow for $\sigma_3\ne0$ ([`W1Inf.rad_inf_wt_eq_bot_iff`](W1Infinity/KacDeterminant/NullVectors.lean#L79)) and for $\varepsilon_3=0\ne\varepsilon_1$ ([`W1Inf.rad_inf_wt_eq_bot_iff_of_eps₃_eq_zero`](W1Infinity/KacDeterminant/LinearLimit.lean#L53)). |
| Modules of plane partitions | Feigin, Jimbo, Miwa and Mukhin, [arXiv:1110.5310](https://arxiv.org/abs/1110.5310), Theorem 3.1 and Proposition 3.2, constructed them for the quantum toroidal algebra of $\mathfrak{gl}_1$, with three asymptotic diagrams and, at special levels, with a forbidden box. For the affine Yangian see Procházka, [arXiv:1512.07178](https://arxiv.org/abs/1512.07178), §§4.3–4.4. Bershtein, Feigin and Merzon, [arXiv:1512.08779](https://arxiv.org/abs/1512.08779), computed characters with a forbidden box. | The modules of $W_{1+\infty}$ with three asymptotic diagrams, at every level and for irrational $\Psi$. [`exists_corner_module_iff`](W1Infinity/Boxes/CornerModules.lean#L184) says which of them are modules of a corner algebra, and [`exists_basis_corner_module`](W1Infinity/Boxes/CornerModules.lean#L128) gives their bases. |
| Corner algebras and free fields | Gaiotto and Rapčák, [arXiv:1703.00982](https://arxiv.org/abs/1703.00982), §5, defined $Y_{L,M,N}[\Psi]$ by Drinfeld–Sokolov and BRST reduction. Procházka and Rapčák, [arXiv:1808.08837](https://arxiv.org/abs/1808.08837), §3, described these algebras by free fields. Algebras of this kind had been defined by screening operators, by Bershtein, Feigin and Merzon, [arXiv:1512.08779](https://arxiv.org/abs/1512.08779), and Litvinov and Spodyneiko, [arXiv:1609.06271](https://arxiv.org/abs/1609.06271). Rapčák, Soibelman, Yang and Zhao, [arXiv:1810.10402](https://arxiv.org/abs/1810.10402), Theorem 4.3.1, proved that they act on the cohomology of moduli spaces of spiked instantons, by means of the affine Yangian. | For irrational $\Psi$ and all labels, the reduction [`BRST.brstCorner`](W1Infinity/BRST/Hook/BRSTCorner.lean#L124) is isomorphic to the image of $W_{1+\infty}$ in free bosons of three kinds, with the conformal vector (`BRST.exists_YAlgebra_equiv_brstCorner`). The algebras defined by screening operators are not treated. |
| Truncations of $W_{1+\infty}$ | Procházka and Rapčák, [arXiv:1711.06888](https://arxiv.org/abs/1711.06888), §2.3, conjectured that the corner algebras are truncations of $W_{1+\infty}$, on the curve (2.14). For generic $\Psi$ Creutzig and Linshaw, [arXiv:2005.10234](https://arxiv.org/abs/2005.10234), Corollary 1.1, proved that they are simple quotients if a label is zero. For all labels see Theorem 6.2 of Creutzig, Kovalchuk, Linshaw, Song and Suh, [arXiv:2612.08865](https://arxiv.org/abs/2612.08865). | For irrational $\Psi$ and all labels, the corner is the quotient of $W_{1+\infty}$ by the states of the plane partitions with the box $(L+1,M+1,N+1)$ (`W1Inf.ker_corner`). Every proper nonzero ideal is the kernel of the map to exactly one corner ([`W1Inf.IsIdeal.existsUnique_corner`](W1Infinity/Boxes/CornerQuotients.lean#L230)). |
| Counting of states | Gaiotto and Rapčák, [arXiv:1703.00982](https://arxiv.org/abs/1703.00982), expect the first relation in weight $(L+1)(M+1)(N+1)$ (§9.2.3) and conjecture that the plane partitions without the box $(L+1,M+1,N+1)$ count the states (§9.3). | Both for irrational $\Psi$ and all labels (`W1Inf.ker_corner_inf_wt`, `W1Inf.finrank_corner`). |
| Triality of the corner algebras | This is the main conjecture of Gaiotto and Rapčák, [arXiv:1703.00982](https://arxiv.org/abs/1703.00982), §1.1, for all $\Psi$. Creutzig and Linshaw, [arXiv:2005.10234](https://arxiv.org/abs/2005.10234), Theorem 1.1 and Corollary 1.1, proved it for a zero label and generic $\Psi$. For $L=M=0$ it contains the duality of Feigin and Frenkel. | All labels and every irrational $\Psi$, with the conformal vector (`BRST.exists_brstCorner_equiv_inv`, `BRST.exists_brstCorner_equiv_one_sub`). Rational values of $\Psi$ are not covered. |
| Strong generators | Procházka and Rapčák, [arXiv:1808.08837](https://arxiv.org/abs/1808.08837), §4.3, proposed $(L+1)(M+1)(N+1)-1$ generators for all labels. They assume that the next generator has a nonzero coefficient in the first relation. Creutzig and Linshaw, [arXiv:2005.10234](https://arxiv.org/abs/2005.10234), Theorems 6.1 and 7.1, proved this number for a zero label and generic $\Psi$. | For a zero label and irrational $\Psi$ this number is the least one ([`W1Inf.isLeast_card_strongGenerators`](W1Infinity/Boxes/StrongGenerators.lean#L536)). For three positive labels the coefficient is zero ([`W1Inf.coeff_gen_eq_zero_of_corner_eq_zero`](W1Infinity/Boxes/StrongGenerators.lean#L437)), and no finite set of fields generates strongly ([`W1Inf.exists_strongGenerators_iff`](W1Infinity/Boxes/StrongGenerators.lean#L546)). With all products allowed, three fields generate every corner algebra. |
| Drinfeld–Sokolov reduction | Feigin and Frenkel for the principal nilpotent element, and Kac, Roan and Wakimoto, [arXiv:math-ph/0302015](https://arxiv.org/abs/math-ph/0302015), for affine superalgebras. Kac and Wakimoto, [arXiv:math-ph/0304011](https://arxiv.org/abs/math-ph/0304011), Theorem 4.1, proved that the cohomology vanishes outside degree zero, for simple Lie superalgebras and good pairs. | The same vanishing for $\mathfrak{gl}(M+n\vert L)$ at every level, for the nilpotent element with one Jordan block of size $n$ and blocks of size one (`BRST.Hook.hookCohomology_subsingleton`). |
| BRST form of a coset | Karabali and Schnitzer, Nucl. Phys. B 329 (1990) 649, and Hwang and Rhedin, [arXiv:hep-th/9305174](https://arxiv.org/abs/hep-th/9305174), for Lie algebras, relative to the ghost zero modes. Gaiotto and Rapčák, [arXiv:1703.00982](https://arxiv.org/abs/1703.00982), §9.2, leave the treatment of these modes open for three positive labels. | For $\mathfrak{gl}(M\vert L)$ at irrational level the commutant is the cohomology in degree zero, for every choice of the relative zero modes. The other degrees vanish if all zero modes are relative ([`BRST.Cohomology.GlSuper.brst_main`](W1Infinity/BRST/Cohomology/Main.lean#L67)). |
| Line operators, spectral flow and twist | Gaiotto and Rapčák, [arXiv:1703.00982](https://arxiv.org/abs/1703.00982), §§6.1 and 9.4, for the modules and the conjecture on their characters. Arakawa and Frenkel, [arXiv:1807.01536](https://arxiv.org/abs/1807.01536), §2.1 and Theorem 2.2, for the reduction with spectral flow and its duality, the case $L=M=0$. Futorny and Křižka, [arXiv:2002.05586](https://arxiv.org/abs/2002.05586), §4.3, for twisting functors of affine Lie algebras. | For irrational $\Psi$ and under conditions on the labels, the reduction with spectral flow gives modules of plane partitions, and triality permutes the labels ([`BRST.exists_brstFlowLine_equiv_permute`](W1Infinity/BRST/SpectralFlow/FlowLineTriality.lean#L173)). A twist covers further labels ([`BRST.isCornerPlanePartitionModule_twistFlowLine_of_cuts`](W1Infinity/BRST/SpectralFlow/Twist/TwistMissing.lean#L424)). |
| Invariant theory | Sergeev, [arXiv:math/9810113](https://arxiv.org/abs/math/9810113), Theorem 1.1 and Corollary 1.1.1, for the invariants of $\mathfrak{gl}(M\vert L)$. Berele and Regev, Adv. Math. 64 (1987) 118, and Sergeev for the tensor representations labelled by hook diagrams. | Both over every field of characteristic zero, in the form that the count of states needs (`BRST.pairInv_eq_span`, `BRST.GlRep.exists_isCovariant_tensorPower`). |
