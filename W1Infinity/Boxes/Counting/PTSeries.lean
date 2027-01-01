module

public import W1Infinity.Boxes.Counting.PTCount
public import VertexAlgebraTools.Algebra.WeightSeries
public import W1Infinity.Character
import W1Infinity.Boxes.OneLeg.OneLegCharacter

/-!
# The series of Pandharipande and Thomas for three legs

`PT.series Λ` counts the box configurations of R. Pandharipande and R. P. Thomas, arXiv:0709.3823, §2.5, for three
Young diagrams `Λ`, with a factor two for every component whose label is not determined (`PT.Config`). `PT` in the
names stands for the two authors. The theorem `PT.vertex` says that the series of the plane partitions with the legs
`Λ` is this series times the series of MacMahon. This is the correspondence between the vertices of Donaldson–Thomas
theory and of Pandharipande–Thomas theory, without weights. It follows from J. Stoppa and R. P. Thomas,
arXiv:0903.1444, (1.7), by torus localization. H. Jenne, G. Webb and B. Young, arXiv:2109.11773, Theorem 1.0.1, gave a
combinatorial proof. The proof here is described in `W1Infinity.Boxes.Counting.PTCount`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.PT

open VertexAlgebraTools PowerSeries

/-- The series of the box configurations of Pandharipande and Thomas, without weights. -/
def series (Λ : Fin 3 → YoungDiagram) : PowerSeries ℤ :=
  PowerSeries.mk fun d => (Nat.card (Config Λ d) : ℤ)

/-- The coefficient counts the configurations of the specified size. -/
theorem coeff_series (Λ : Fin 3 → YoungDiagram) (d : ℕ) :
    coeff d (series Λ) = (Nat.card (Config Λ d) : ℤ) := coeff_mk _ _

/-- **The identity for three legs**: the series of the plane partitions with the legs `Λ` is the series of MacMahon
times `PT.series Λ`. -/
theorem vertex (Λ : Fin 3 → YoungDiagram) :
    weightSeries (fun T : SkewPartition (legs Λ) => T.size) = macMahon * series Λ := by
  ext d
  rw [weightSeries, coeff_mk, count, coeff_mul, Nat.cast_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [macMahon, coeff_mk, coeff_series, W1Inf.card_planePartition, Nat.cast_mul]

/-- The normalized character is forced by the unweighted skew partition identity. -/
theorem normalized {Λ : Fin 3 → YoungDiagram} {S : PowerSeries ℤ}
    (h : weightSeries (fun T : SkewPartition (legs Λ) => T.size) = macMahon * S) : S = series Λ :=
  mul_left_cancel₀ macMahon_ne_zero (h.symm.trans (vertex Λ))

end W1Infinity.PT
