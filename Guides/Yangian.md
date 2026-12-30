[WInfinity](../README.md) / 5 of 9

# The affine Yangian and the M2 algebra

Does the M2 algebra give every shifted mode? The answer depends on whether
we work inside the affine Yangian or look at operators at a fixed level.
The difference is a single central generator.

The M2 algebra is a version of the deformed double current algebra of
$\mathfrak{gl}_1$. N. Guay introduced such algebras for $\mathfrak{sl}_n$.
Costello, [arXiv:1705.02500](https://arxiv.org/abs/1705.02500), found algebras of
this kind as algebras of operators on M2 branes. Gaiotto and Rapčák,
[arXiv:2012.04118](https://arxiv.org/abs/2012.04118), call this one $\mathsf A$ and
map it to the affine Yangian. No physics is needed below. We start from generators
and relations.

## Start with generators and relations

Over a commutative ring $R$, take two arbitrary parameters
$\sigma_2,\sigma_3\in R$. No choice of roots is required.
[`AffineYangian σ₂ σ₃`](../W1Infinity/Yangian/AffineYangian.lean) has
generators $e_j,f_j,\psi_j$ for $j\geq0$. For instance the $\psi_j$ commute,
$\psi_0$ is central and $[e_i,f_j]=\psi_{i+j}$. The relations are those of
Tsymbaliuk, [arXiv:1404.5240](https://arxiv.org/abs/1404.5240), §1.3.
To define a representation in an associative $R$-algebra, verify
[`Relations`](../W1Infinity/Yangian/Relations.lean) and apply
`AffineYangian.lift`. To compare two maps use `AffineYangian.hom_ext`.

We shift by omitting $e_0$. The [shifted algebra](../W1Infinity/Yangian/Shifted/Modes.lean)
is $T=R\langle e_{j+1},f_j,\psi_j\mid j\geq0\rangle$. In particular
$[e_{j+1},f_0]$ recovers every $\psi_{j+1}$. This calculation misses $\psi_0$.

Shifted affine Yangians of $\mathfrak{gl}_1$ come from Kodera and Nakajima,
[arXiv:1608.00875](https://arxiv.org/abs/1608.00875), §6(v), who use them for
quantized Coulomb branches. In their affine Yangian $\psi_0$ is zero. At this
value $T$ corresponds, up to rescaling, to the algebra $Y_1$ in their Remark 6.15,
with $e_j$ and $f_j$ exchanged.

## Construct the M2 map

Assume henceforth that $R$ is a commutative $\mathbb Q$-algebra.
The [M2 presentation](../W1Infinity/Yangian/Shifted/Presentation.lean)
has generators $t_{n,m}$, for nonnegative $n,m$. It is the one of Gaiotto,
Rapčák and Zhou, [arXiv:2309.16929](https://arxiv.org/abs/2309.16929),
Lemma 2.0.7, at matrix rank one. An earlier presentation of the deformed double
current algebra is in Etingof, Kalinov and Rains,
[arXiv:2005.13604](https://arxiv.org/abs/2005.13604), §4.2. Let $E=[e_2,e_1]$. For
the proposed map $t_{n,m}\mapsto u_{n,m}$ to the affine Yangian put

$$
u_{0,0}=\psi_1,\qquad
u_{0,m+1}=-\frac{1}{m!}\mathrm{ad}_{f_1}^{m}f_0,\qquad
u_{n+1,m}=\frac{[E,u_{n,m+1}]}{2(m+1)} .
$$

In particular $t_{0,1}$ goes to $-f_0$, and $t_{2,0}$ goes to $E$.
By the recursion the values on $t_{0,m}$ and $t_{2,0}$ determine the map.
For existence one must still check the relations. The Serre relations
show that the $u_{0,m}$ commute. The recursion propagates the
low-degree brackets, and [`m2Mode_cubic`](../W1Infinity/Yangian/Shifted/Homomorphism.lean)
supplies the higher relation. This produces `m2ToYangian`.

The map is in §4 and Appendix A.7 of Gaiotto and Rapčák. Compare the values above
with their (4.1), (4.2) and (4.4). The M2 relation
$[[t_{2,0},t_{0,1}],t_{0,1}]=2t_{0,0}$ with $t_{0,0}\mapsto\psi_1$ fixes the sign of
the value on $t_{2,0}$, because $[[E,f_0],f_0]=2\psi_1$. Gaiotto, Rapčák and Zhou, (9.9), have the same map
with $e_j$ and $f_j$ exchanged, up to signs.

## Compare the images

Let $S$ be the range. [`shifted_eq_range_sup`](../W1Infinity/Yangian/Shifted/Image.lean)
proves $T=S[\psi_0]$. If $\psi_0$ acts by a scalar, adjoining it adds no
operators, since the image of an $R$-algebra map already contains scalars.
Here is the case of level zero, for any target algebra $B$.

```lean
import W1Infinity.Yangian.Shifted.Image

open W1Infinity.Yangian W1Infinity.Yangian.Shifted

example {R B : Type*} [CommRing R] [Algebra ℚ R] [Ring B] [Algebra R B]
    {a b : R} (φ : AffineYangian a b →ₐ[R] B)
    (h : φ (AffineYangian.psi a b 0) = 0) :
    (shifted a b).map φ = (φ.comp (m2ToYangian a b)).range :=
  map_shifted_of_level φ (p := 0) (by simpa using h)
```

Inside the Yangian $Y$, for $R$ nonzero, both inclusions $S\subset T\subset Y$
are strict. To detect the missing $\psi_0$, vary the level on the vacuum
line. Every M2 element acts there by a scalar independent of the level.
To detect $e_0$, use the coefficients of words in the current. The
[intersection calculation](../Examples.md#which-shifted-modes-come-from-m2)
makes these tests precise.

Gaiotto and Rapčák (Appendix A.7) and Gaiotto, Rapčák and Zhou
(Proposition 9.2.2) count every $\psi_j$ among the generators of the image.
If $\psi_0$ is a number, the image contains all of them. Inside $Y$ it is an
independent central element, and one has to adjoin it.

**This library does not prove that the M2 map is injective.** Over
$\mathbb C[\varepsilon_1,\varepsilon_2]$, with $\sigma_2,\sigma_3$ the
elementary symmetric polynomials of $\varepsilon_1$, $\varepsilon_2$ and
$-\varepsilon_1-\varepsilon_2$, this follows from
[Proposition 4.6.9](https://arxiv.org/html/2309.16929v3#S4.SS6.SSS9) of
Gaiotto, Rapčák and Zhou. They prove that the map from the M2 algebra to the
modes of $W_{1+\infty}$ is injective, and this map factors through $Y$.

## Where the vertex algebra enters

Choose $\varepsilon_1+\varepsilon_2+\varepsilon_3=0$ and take $\sigma_i$
to be their elementary symmetric polynomials. On any vertex module of
$W_{1+\infty}$ at level $\psi$, [`yangianAction`](../W1Infinity/Yangian/Action.lean)
has $e_0=J_{-1}$, $f_0=-J_1$, $\psi_0=\psi\thinspace\mathrm{id}$,
$\psi_1=J_0$, $\psi_2=2L_0$. These are the values of Procházka,
[arXiv:1512.07178](https://arxiv.org/abs/1512.07178), §5.4, and of Gaiotto and
Rapčák, Appendix A.5. The sign in $f_0$ makes the commutator $[e_0,f_0]$ equal
to the level, by the [oscillator calculation](FreeFields.md).
The higher modes come from commutators with a Hamiltonian $t$, for which
$\psi_3=6t+2\sigma_3\psi L_0$. For $\psi_3$ in terms of the fields of spin one, two
and three see Gaberdiel, Gopakumar, Li and Peng,
[arXiv:1702.05100](https://arxiv.org/abs/1702.05100), §3.1. Truncation on each
vector makes the infinite sum in it meaningful. The proof uses a conserved
coefficient of the inverse Miura operator. For one boson it is due to Nazarov and
Sklyanin, [arXiv:1309.6464](https://arxiv.org/abs/1309.6464), see also Procházka,
[arXiv:1903.10372](https://arxiv.org/abs/1903.10372), §4.3. A second calculation
with generators avoids dividing by $\varepsilon_1\varepsilon_2$.

The affine Yangian of $\mathfrak{gl}_1$ and its action on modules of
W-algebras come from Schiffmann and Vasserot,
[arXiv:1202.2756](https://arxiv.org/abs/1202.2756), and Maulik and Okounkov,
[arXiv:1211.1287](https://arxiv.org/abs/1211.1287). The first presentation
in print is Theorem 3.2 of Arbesfeld and Schiffmann,
[arXiv:1209.0429](https://arxiv.org/abs/1209.0429). Tsymbaliuk found the one used
here with B. Feigin (Remark 1.2 of his paper). All sources are listed under
[where the results come from](../Reference.md#where-the-results-come-from).

[Previous · Degenerate fields](DegenerateFields.md) · [Next · Plane partitions](Boxes.md)
