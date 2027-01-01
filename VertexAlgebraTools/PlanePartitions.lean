module

public import VertexAlgebraTools.PlanePartitions.ArrayPaths
public import VertexAlgebraTools.PlanePartitions.ArraySites
public import VertexAlgebraTools.PlanePartitions.ArrayStep
public import VertexAlgebraTools.PlanePartitions.ArrayVolume
public import VertexAlgebraTools.PlanePartitions.CornerSwitch
public import VertexAlgebraTools.PlanePartitions.DiagonalToggle
public import VertexAlgebraTools.PlanePartitions.DiagonalTrace
public import VertexAlgebraTools.PlanePartitions.HookBoundary
public import VertexAlgebraTools.PlanePartitions.HookCorrespondence
public import VertexAlgebraTools.PlanePartitions.HookCounts
public import VertexAlgebraTools.PlanePartitions.HookDenominator
public import VertexAlgebraTools.PlanePartitions.HookExcess
public import VertexAlgebraTools.PlanePartitions.HookFillings
public import VertexAlgebraTools.PlanePartitions.HookIntervals
public import VertexAlgebraTools.PlanePartitions.HookSeries
public import VertexAlgebraTools.PlanePartitions.ReversePlane
public import VertexAlgebraTools.PlanePartitions.RotatedComplement

/-!
# Reverse plane partitions and hooks

A reverse plane partition of the shape `D` is a filling of the cells of a Young diagram `D` with natural numbers that
do not decrease along the rows and along the columns. How many of them have a given sum of entries? The statements
contain no vertex algebras.

**Definitions.** Cells are pairs `(row, column)`, from zero on. `RPP D` (`ReversePlane`) is the type of the reverse
plane partitions of the shape `D`; zero is allowed as an entry. `volume` (`HookCorrespondence`) is the sum of the
entries (`volume_cells` in `ArrayVolume`). `hook D p` (`HookIntervals`) is the length of the hook of the cell `p`.

**The hook formula.**
* `hook_product` (`HookSeries`): `∑_π q^{|π|} = ∏_{p ∈ D} 1/(1 - q^{h(p)})`, with the hook lengths `h(p)`.
* `exists_equiv`, `hook_correspondence` (`HookCorrespondence`): a bijection between the reverse plane partitions of
  the shape `D` and all fillings of `D` with natural numbers (`Filling D`). The sum of the entries of `π` on a
  diagonal is the sum of the entries of the filling in the cells whose hook meets this diagonal. So the volume of `π`
  is the sum of the entries of the filling, each multiplied by the length of its hook.
* The bijection removes the corners of `D` one after the other (`CornerSwitch`). At every step the entries on the
  diagonal of the corner are toggled (`DiagonalToggle`). `DiagonalTrace` and `HookFillings` contain the effect on the
  sums over the diagonals, `HookIntervals` the contents of the cells of a hook.

**The complement in a square.** `rotate D n` (`RotatedComplement`) is the complement of `D` in the square of side `n`,
turned by 180 degrees.
* `Fits.multiplicity_rotate` (`HookCounts`): if `D` fits into the square of side `n - r`, `0 < r ≤ n`, then
  `rotate D n` has exactly `r` more hooks of length `r` than `D`. The proof counts the differences between the labels
  of the rows and those of the columns (`HookBoundary`, `HookExcess`).
* `Fits.coeff_rotate` (`HookDenominator`): if `D` fits into the square of side `n - d`, the product of the
  `1 - q^{h(p)}` for `rotate D n` agrees up to the degree `d` with the product for `D` times `∏_{k=1}^d (1 - q^k)^k`.

**Cells that move along diagonals.** Move every cell `(i, j)` of `D` to `(i + t, j + t)`, where `t` is its entry
(`site` in `ArraySites`).
* `sites_injective` (`ArraySites`), `departures_injective` (`ArrayPaths`): the new positions determine the reverse
  plane partition, and so does the multiset of the positions from which the single steps of the cells start.
* `predecessor` (`ArrayStep`): every reverse plane partition of positive volume comes from another one by adding one
  to one entry. For such a step the three other cells of the unit square must be free (`Step.vacant`).

*Sources.* The product formula is Proposition 18.3 of R. P. Stanley, *Theory and application of plane partitions. Part
2*, Stud. Appl. Math. 50 (1971) 259. A. P. Hillman and R. M. Grassl, J. Combin. Theory Ser. A 21 (1976) 216, gave the
first bijective proof, and E. R. Gansner, J. Combin. Theory Ser. A 30 (1981) 71, refined it by the sums over the
diagonals. The bijection by toggles on the diagonals is in I. Pak, *Hook length formula and geometric combinatorics*,
Sém. Lothar. Combin. 46 (2001/02) B46f. The same construction, with the proof for the sums over the diagonals, is in S.
Hopkins, *RSK via local transformations*, arXiv:2510.22082, Propositions 10, 11, 13 and 15. For more on these
bijections see R. Sulzgruber, arXiv:1710.09695. The hooks of the complement: C. Bessenrodt, *On hooks of Young
diagrams*, Ann. Comb. 2 (1998) 103, Theorem 3.2, also with the lengths of arms and legs. The generating functions of a
diagram and of its complement: B. E. Sagan, *Combinatorial proofs of hook generating functions for skew plane
partitions*, Theoret. Comput. Sci. 117 (1993) 273, Theorem 2.1. For both see D. Accadia, D. Lewański and S. Monavari,
arXiv:2603.29435, Theorem 1.1 and Corollary 1.4. The steps of `ArrayStep` and `ArraySites` are the excited moves of T.
Ikeda and H. Naruse, arXiv:math/0703637, and of V. Kreiman, arXiv:math/0512204; for the relation to tableaux see A. H.
Morales, I. Pak and G. Panova, arXiv:1512.08348, Proposition 3.6.
-/
