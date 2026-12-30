[WInfinity](../README.md) / worked examples

# Two Miura factors

For $L=2$ the matrix Miura operator has only two coefficients. All operator products of the generators fit
on one page. The algebra is the W-algebra of $\mathfrak{gl}_{2K}$ for a nilpotent matrix $f$ of rank $K$ with
$f^2=0$, that is, for $K$ Jordan blocks of size two.

## All operator products

Expand $(\alpha\partial-J_1)(\alpha\partial-J_0)=(\alpha\partial)^2-U_1\thinspace\alpha\partial+U_2$. This gives

$$
U_1=J_0+J_1,\qquad U_2=J_1J_0-\alpha\partial J_0 .
$$

The products of $U_1$ with $U_1$ and $U_2$ are those of [the guide](Matrices.md) at $\varepsilon_1=1$, $\varepsilon_3=\alpha$, $\mathsf c=2$:

$$
U_1^{ab}(z)U_1^{cd}(w)\sim\frac{2(\alpha\thinspace\delta_{ad}\delta_{cb}+\delta_{ab}\delta_{cd})}{(z-w)^2}
+\frac{\delta_{cb}U_1^{ad}-\delta_{ad}U_1^{cb}}{z-w},
$$

$$
U_1^{ab}(z)U_2^{cd}(w)\sim-\frac{2\alpha(\alpha\thinspace\delta_{ad}\delta_{cb}+\delta_{ab}\delta_{cd})}{(z-w)^3}
+\frac{\alpha\thinspace\delta_{ad}U_1^{cb}+\delta_{ab}U_1^{cd}}{(z-w)^2}+\frac{\delta_{cb}U_2^{ad}-\delta_{ad}U_2^{cb}}{z-w}.
$$

In $U_2^{ab}(z)U_2^{cd}(w)$ the poles of order four to one have the coefficients

```math
\begin{aligned}
P_4&=(1-5\alpha^2)\thinspace\delta_{ab}\delta_{cd}+2\alpha(1-3\alpha^2)\thinspace\delta_{ad}\delta_{cb},\\
P_3&=(2\alpha^2-1)(\delta_{ad}U_1^{cb}-\delta_{cb}U_1^{ad})+\alpha(\delta_{ab}U_1^{cd}-\delta_{cd}U_1^{ab}),\\
P_2&=\thinspace:\thinspace U_1^{ab}U_1^{cd}\thinspace:+\alpha:\thinspace U_1^{ad}U_1^{cb}\thinspace:-2\alpha(\delta_{cd}\thinspace\partial U_1^{ab}+\alpha\thinspace\delta_{cb}\thinspace\partial U_1^{ad})\\
&\quad-\delta_{ab}U_2^{cd}-\delta_{cd}U_2^{ab}-\alpha(\delta_{ad}U_2^{cb}+\delta_{cb}U_2^{ad}),\\
P_1&=\thinspace:\thinspace\partial U_1^{ab}U_1^{cd}\thinspace:+\alpha:\thinspace\partial U_1^{ad}U_1^{cb}\thinspace:+:\thinspace U_1^{cb}U_2^{ad}\thinspace:-:\thinspace U_1^{ad}U_2^{cb}\thinspace:\\
&\quad-\delta_{ab}\thinspace\partial U_2^{cd}-\alpha\thinspace\delta_{cb}\thinspace\partial U_2^{ad}-\alpha(\delta_{cd}\thinspace\partial^2U_1^{ab}+\alpha\thinspace\delta_{cb}\thinspace\partial^2U_1^{ad}).
\end{aligned}
```

All fields are at $w$. Here $:XY:$ is $X_{(-1)}Y$. The size $K$ does not occur. The coefficients are the four formulas
`SecondRow.two_two_three`, `two_two_two`, `two_two_one`, `two_two_zero`, applied to `miura_secondRow` ([SecondRow](../RectangularW/SecondRow.lean)).

These products are in Rapčák, [arXiv:1910.00031](https://arxiv.org/abs/1910.00031), (4.6), with $-U_1$ in the place of $U_1$, and in Eberhardt and
Procházka, [arXiv:1910.00041](https://arxiv.org/abs/1910.00041), (3.7). The formulas here differ from (3.7d) in the arXiv version of the second paper by a factor 2 in the
first term of the pole of order four, and by the sign of the products of two currents in the poles of order two and one. Without the trace current the products are
in Creutzig and Hikida, [arXiv:1812.07149](https://arxiv.org/abs/1812.07149), §3.3.

```lean
import RectangularW.SecondRow

open VertexAlgebraTools RectangularW VertexSuperAlgebra

/-- Two by two matrices: the pole of order four in `U₂¹²(z)U₂²¹(w)`. -/
example {R : Type*} [CommRing R] [Algebra ℚ R] (α : R) :
    prod (𝕜 := R) 3 (miura (I := Fin 2) α 2 2 0 1) (miura α 2 2 1 0) =
      (2 * α * (1 - 3 * α ^ 2)) • vac (𝕜 := R) := by
  have h := (miura_secondRow (Fin 2) α 2).two_two_three 0 1 1 0
  simp only [Nat.cast_ofNat, dl] at h
  refine h.trans (congrArg (· • vac (𝕜 := R)) ?_)
  simp
  ring
```

## The central charge for two by two matrices

For $K=L=2$ the general formula for the central charge ([Stress](../RectangularW/Stress.lean)) gives

$$
c_{\mathrm{Vir}}=\frac{4(1-\alpha)(1+3\alpha)}{\alpha+2}.
$$

It vanishes at $\alpha=1$ and $\alpha=-\frac13$. At $\alpha=-2$, the critical level, there is no conformal
vector, because the current $\mathrm{tr}\thinspace U_1$ is central there. (This remark is not part of the library.)

```lean
import RectangularW.Stress

open VertexAlgebraTools RectangularW

/-- The central charge for `K = L = 2`, where `e` is the inverse of `α + 2`. -/
example (α e : ℚ) (h : (α + Fintype.card (Fin 2)) * e = 1) :
    (miuraVirasoro (Fin 2) α 2 h).centralCharge = 4 * (1 - α) * (1 + 3 * α) * e := by
  rw [miuraVirasoro_centralCharge]
  simp
  ring
```

## The duality in numbers

Take $\varepsilon_1=1,\varepsilon_2=-3,\varepsilon_3=1$. The duality maps the algebra with $\varepsilon_3=1$ and $\mathsf c=-3\mathsf c'$ to
the one with $\varepsilon_3=-3$ and $\mathsf c'$. A current goes to itself plus the trace on the diagonal, for example
$u_0^{11}\mapsto2\tilde u_0^{11}+\tilde u_0^{22}$.

```lean
import RectangularW.Duality
import Mathlib.Tactic.Module

open VertexAlgebraTools RectangularW MatW1Inf

/-- The image of the first diagonal entry of the matrix of currents. -/
example (c : ℚ) : dualHom (Fin 2) (ε₂ := -3) (ε₃ := 1) (κ := 1) (c := -3 * c) (c' := c)
    (by norm_num) isUnit_one (by norm_num) (by ring) (gen 1 1 (-3 * c) 0 0 0) =
      (2 : ℚ) • gen 1 (-3) c 0 0 0 + gen 1 (-3) c 0 1 1 := by
  rw [dualHom_gen_zero]
  simp [dualOne, matTrace, dl]
  module
```

## Where the algebra collapses

At $\alpha=-\frac23$ the algebra for $K=L=2$ becomes the one of the currents of $\mathfrak{gl}_2$ at level $-\frac43$, up to null vectors
([the guide](Matrices.md) explains this). At $\alpha=-1$ also $\beta=-1$, and the duality is an automorphism of the universal algebra with
$\mathsf c=2$, which maps $u_0$ to $u_0-\mathrm{tr}\thinspace u_0$. For two by two matrices it is the conjugation, which extends $J\mapsto-J^{\mathsf T}$, followed by a change of the
basis of the matrix indices; one checks this on $u_0$ and $u_1$, which generate the algebra. So it also maps the algebra with $L=2$ to itself. (This statement is not part of
the library.)

[Matrices of fields](Matrices.md) · [Return to the library](../README.md)
