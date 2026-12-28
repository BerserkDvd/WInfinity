module

public import W1Infinity.Boxes.LowestPiecePoles

/-!
# The lowest piece at ten cuts with missing boxes

Let `K` be a field that contains `ℚ`, and let `ε₁`, `ε₂` be linearly independent over `ℚ`. This file applies the
criterion `IsBounded.isPlanePartitionModule_of_cutPolesCondition` of `W1Infinity.Boxes.LowestPiecePoles` to ten cuts at
the box `(0,0,1)`. In each case the legs are `ν`, `λ`, `μᵗ` in the three directions (`rowLegs`), the box is
`N = (L, M, M + 1)`, and the inner box is `N₂ = (L, M, M)`. Let `R` be the irreducible module for the outer legs and the
box `(0,0,1)`, `P` a module of plane partitions for the inner legs and `N₂`, `U` a module bounded by `(Λ, N)`, and
`g : U → R ⊗ P` an injective homomorphism. If `U` has a vector `Ω ≠ 0` with `L₀Ω = h_Λ Ω`, then `U` is the module of
plane partitions for `Λ` and `N`. No other hypothesis is needed.

| `N` | `ν` | `λ` | `μ` | missing boxes | `N₀` | plane partitions with one box | poles | theorem |
|---|---|---|---|---|---|---|---|---|
| `(3,1,2)` | `(1)` | `∅` | `(2,1)` | `(0,1,0)` | `(2,0,0)` | 3 | 4 | `…_312_1_0_21` |
| `(3,1,2)` | `(1)` | `∅` | `(2,1,1)` | `(0,1,0)`, `(0,2,0)` | `(2,0,0)` | 3 | 5–8 | `…_312_1_0_211` |
| `(3,1,2)` | `(1)` | `∅` | `(2,2)` | `(0,1,0)`, `(1,1,0)` | `(2,0,0)` | 3 | 5–8 | `…_312_1_0_22` |
| `(3,1,2)` | `(1)` | `(1,1)` | `(2,2)` | `(1,1,0)` | `(2,0,0)` | 4 | 5 | `…_312_1_11_22` |
| `(3,1,2)` | `(1)` | `(1,1,1)` | `(2,2)` | `(1,1,0)` | `(2,0,0)` | 4 | 5 | `…_312_1_111_22` |
| `(4,1,2)` | `(1)` | `∅` | `(3,1)` | `(0,1,0)` | `(3,0,0)` | 3 | 4 | `…_412_1_0_31` |
| `(3,2,3)` | `(1)` | `(1^k)`, `k = 1, …, 4` | `(2,2)` | `(1,1,0)` | `(2,1,1)` | 4 | — | `…_323_1_1…1_22` |

The theorems are `IsBounded.isPlanePartitionModule_…` (the criterion) and `cutPolesCondition_…` (the condition on the
poles). The column "poles" gives the numbers of the poles in lowest terms of the functions `ψ_T(u) ψ_S(u - h_a)` of the
candidates for a highest weight vector of `R ⊗ P` at `L₀ = h_Λ` that is not a lowest vector. With one missing box the
only candidate is `T = ∅`, `S = {N₀}`. With two missing boxes there are five: `T = ∅` and `S = {N₀, c}` for four boxes
`c`, and `T = {(0,1,0)}`, `S = {N₀}`. For the four cuts `(3,2,3)` there is no candidate: the box `N₀ = (2,1,1)` cannot
be added to the inner legs, because `(2,0,1)` does not belong to them (`cutPolesCondition_of_size_one_of_notMem`).

The cuts are the last steps of the induction over the columns of `ν` for the following legs `ν/λ/μ` and boxes
`(L, M, N)`: `(3,1,3) 21/1/21`, `(3,1,3) 211/1/21`, `(3,1,4) 31/11/21` (the first cut); `(3,1,3) 21/1/211`,
`(3,1,3) 211/1/211`, `(3,1,4) 31/11/211` (the second); `(3,1,3) 211/1/22` (the third); `(3,1,3) 211/111/22` and
`(3,1,3) 211/1111/22` (the fourth and the fifth); `(4,1,3) 21/2/31` and `(4,1,3) 211/2/31` (the sixth);
`(3,2,3) 1/1^k/22`, `k = 1, …, 4` (the induction has one step).

*Proof.* `CutPolesCondition` is reduced to finite computations by `cutPolesCondition_of_size_one`,
`cutPolesCondition_of_size_two` and `cutPolesCondition_of_size_one_of_notMem`: the plane partitions with one box, the
missing boxes, the first box `N₀`, the candidates and the numbers of poles. They are checked by `decide +kernel`. The
criterion also needs that the box `(0,0,1) + N₀` is tight, which is checked in the same way, and that `N₂ 1 ≤ N₂ 2`,
which holds for `N₂ = (L, M, M)`.

For the cuts `(3,1,2)` with `ν = (1,1)`, `λ = ∅`, `μ = (2,1,1)` and with `ν = (1)`, `λ = (1)`, `μ = (2,2)` the count
gives four poles and four plane partitions with one box, so `CutPolesCondition` fails there. These two cuts are treated
in `W1Infinity.Boxes.LowestPieceProjection`, which also counts the pole of the function of the outer legs.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.VOA W1Inf BoxSet
open VertexModule (IsHom)
open scoped TensorProduct

attribute [local instance] tensorModule

/-- The legs with the Young diagrams `ν`, `l` and `mᵗ` in the three directions, where the diagrams `ν`, `l` and `m` are
given by the lengths of their rows. -/
def rowLegs (ν l m : List ℕ) (hν : ν.SortedGE := by decide) (hl : l.SortedGE := by decide)
    (hm : m.SortedGE := by decide) : Fin 3 → YoungDiagram :=
  ![YoungDiagram.ofRowLens ν hν, YoungDiagram.ofRowLens l hl, (YoungDiagram.ofRowLens m hm).transpose]

/-! ### The conditions on the poles -/
/-- The condition on the poles for the cut at `(0,0,1)` of the legs `(1)`, `∅`, `(2, 1)ᵗ` with `N₂ = (3, 1, 1)`: one
missing box, at most 3 plane partitions with one box. -/
theorem cutPolesCondition_312_1_0_21 : CutPolesCondition (rowLegs [1] [] [2, 1]) ![0, 0, 1] ![3, 1, 1] :=
  cutPolesCondition_of_size_one (N₀ := ![2, 0, 0]) (k := 3)
    (card_states_one_le [![0, 2, 0], ![1, 1, 0], ![2, 0, 1]] (by decide +kernel))
    (missingBoxes_size_eq [![0, 1, 0]] (by decide) (by decide +kernel) (by decide +kernel))
    (by
      rw [show (![3, 1, 1] : Box) = ![2, 0, 0] + 1 by decide]
      exact BoxSet.firstOutside_add_one (by rw [mem_legs_iff_legsMem]; decide +kernel) ⟨1, rfl⟩)
    (by rw [cutPoleCount, reducedPoles, cutZeros, cutPoles, legsRows_eq, legsRows_eq]; decide +kernel)

/-- The condition on the poles for the cut at `(0,0,1)` of the legs `(1)`, `∅`, `(2, 1, 1)ᵗ` with `N₂ = (3, 1, 1)`: two
missing boxes, at most 3 plane partitions with one box. -/
theorem cutPolesCondition_312_1_0_211 : CutPolesCondition (rowLegs [1] [] [2, 1, 1]) ![0, 0, 1] ![3, 1, 1] :=
  cutPolesCondition_of_size_two (N₀ := ![2, 0, 0]) (k := 3)
    (card_states_one_le [![0, 3, 0], ![1, 1, 0], ![2, 0, 1]] (by decide +kernel))
    (missingBoxes_size_eq [![0, 1, 0], ![0, 2, 0]] (by decide) (by decide +kernel) (by decide +kernel))
    (by
      rw [show (![3, 1, 1] : Box) = ![2, 0, 0] + 1 by decide]
      exact BoxSet.firstOutside_add_one (by rw [mem_legs_iff_legsMem]; decide +kernel) ⟨1, rfl⟩)
    [![0, 3, 0], ![1, 1, 0], ![2, 0, 1], ![3, 0, 0]] (by decide +kernel) [![0, 1, 0]] (by decide +kernel)
    (by simp only [cutPoleCount, reducedPoles, cutZeros, cutPoles, legsRows_eq]; decide +kernel)
    (by simp only [cutPoleCount, reducedPoles, cutZeros, cutPoles, legsRows_eq]; decide +kernel)

/-- The condition on the poles for the cut at `(0,0,1)` of the legs `(1)`, `∅`, `(2, 2)ᵗ` with `N₂ = (3, 1, 1)`: two
missing boxes, at most 3 plane partitions with one box. -/
theorem cutPolesCondition_312_1_0_22 : CutPolesCondition (rowLegs [1] [] [2, 2]) ![0, 0, 1] ![3, 1, 1] :=
  cutPolesCondition_of_size_two (N₀ := ![2, 0, 0]) (k := 3)
    (card_states_one_le [![0, 2, 0], ![2, 0, 1], ![2, 1, 0]] (by decide +kernel))
    (missingBoxes_size_eq [![0, 1, 0], ![1, 1, 0]] (by decide) (by decide +kernel) (by decide +kernel))
    (by
      rw [show (![3, 1, 1] : Box) = ![2, 0, 0] + 1 by decide]
      exact BoxSet.firstOutside_add_one (by rw [mem_legs_iff_legsMem]; decide +kernel) ⟨1, rfl⟩)
    [![0, 2, 0], ![2, 0, 1], ![2, 1, 0], ![3, 0, 0]] (by decide +kernel) [![0, 1, 0]] (by decide +kernel)
    (by simp only [cutPoleCount, reducedPoles, cutZeros, cutPoles, legsRows_eq]; decide +kernel)
    (by simp only [cutPoleCount, reducedPoles, cutZeros, cutPoles, legsRows_eq]; decide +kernel)

/-- The condition on the poles for the cut at `(0,0,1)` of the legs `(1)`, `(1, 1)`, `(2, 2)ᵗ` with `N₂ = (3, 1, 1)`:
one missing box, at most 4 plane partitions with one box. -/
theorem cutPolesCondition_312_1_11_22 : CutPolesCondition (rowLegs [1] [1, 1] [2, 2]) ![0, 0, 1] ![3, 1, 1] :=
  cutPolesCondition_of_size_one (N₀ := ![2, 0, 0]) (k := 4)
    (card_states_one_le [![0, 2, 2], ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]] (by decide +kernel))
    (missingBoxes_size_eq [![1, 1, 0]] (by decide) (by decide +kernel) (by decide +kernel))
    (by
      rw [show (![3, 1, 1] : Box) = ![2, 0, 0] + 1 by decide]
      exact BoxSet.firstOutside_add_one (by rw [mem_legs_iff_legsMem]; decide +kernel) ⟨1, rfl⟩)
    (by rw [cutPoleCount, reducedPoles, cutZeros, cutPoles, legsRows_eq, legsRows_eq]; decide +kernel)

/-- The condition on the poles for the cut at `(0,0,1)` of the legs `(1)`, `(1, 1, 1)`, `(2, 2)ᵗ` with `N₂ = (3, 1, 1)`:
one missing box, at most 4 plane partitions with one box. -/
theorem cutPolesCondition_312_1_111_22 : CutPolesCondition (rowLegs [1] [1, 1, 1] [2, 2]) ![0, 0, 1] ![3, 1, 1] :=
  cutPolesCondition_of_size_one (N₀ := ![2, 0, 0]) (k := 4)
    (card_states_one_le [![0, 2, 3], ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]] (by decide +kernel))
    (missingBoxes_size_eq [![1, 1, 0]] (by decide) (by decide +kernel) (by decide +kernel))
    (by
      rw [show (![3, 1, 1] : Box) = ![2, 0, 0] + 1 by decide]
      exact BoxSet.firstOutside_add_one (by rw [mem_legs_iff_legsMem]; decide +kernel) ⟨1, rfl⟩)
    (by rw [cutPoleCount, reducedPoles, cutZeros, cutPoles, legsRows_eq, legsRows_eq]; decide +kernel)

/-- The condition on the poles for the cut at `(0,0,1)` of the legs `(1)`, `∅`, `(3, 1)ᵗ` with `N₂ = (4, 1, 1)`: one
missing box, at most 3 plane partitions with one box. -/
theorem cutPolesCondition_412_1_0_31 : CutPolesCondition (rowLegs [1] [] [3, 1]) ![0, 0, 1] ![4, 1, 1] :=
  cutPolesCondition_of_size_one (N₀ := ![3, 0, 0]) (k := 3)
    (card_states_one_le [![0, 2, 0], ![1, 1, 0], ![3, 0, 1]] (by decide +kernel))
    (missingBoxes_size_eq [![0, 1, 0]] (by decide) (by decide +kernel) (by decide +kernel))
    (by
      rw [show (![4, 1, 1] : Box) = ![3, 0, 0] + 1 by decide]
      exact BoxSet.firstOutside_add_one (by rw [mem_legs_iff_legsMem]; decide +kernel) ⟨1, rfl⟩)
    (by rw [cutPoleCount, reducedPoles, cutZeros, cutPoles, legsRows_eq, legsRows_eq]; decide +kernel)

/-! ### The cuts with fewer missing boxes than boxes below `N₀` -/

/-- The first box on the line of `N₂ = (3,2,2)` outside of the inner legs of the cut at `(0,0,1)` of the legs `(1)`,
`(1)`, `(2,2)ᵗ` is `(2,1,1)`. -/
theorem firstOutside_323_1_1_22 :
    (legs (innerLegs (rowLegs [1] [1] [2, 2]) ![0, 0, 1])).firstOutside ![3, 2, 2] = ![2, 1, 1] := by
  rw [show (![3, 2, 2] : Box) = ![2, 1, 1] + 1 by decide]
  refine BoxSet.firstOutside_add_one_of_eq (BoxSet.firstOutside_eq_self_iff.mpr
    ⟨by rw [mem_legs_iff_legsMem]; decide +kernel, fun c hc => ?_⟩)
  obtain rfl : c = ![1, 0, 0] := funext fun i => by have := hc i; fin_cases i <;> simp at this ⊢ <;> omega
  rw [mem_legs_iff_legsMem]
  decide +kernel

/-- The condition on the poles for the cut at `(0,0,1)` of the legs `(1)`, `(1)`, `(2,2)ᵗ` with `N₂ = (3,2,2)`: one
missing box, and no candidate, since `(2,1,1)` cannot be added to the inner legs. -/
theorem cutPolesCondition_323_1_1_22 : CutPolesCondition (rowLegs [1] [1] [2, 2]) ![0, 0, 1] ![3, 2, 2] :=
  cutPolesCondition_of_size_one_of_notMem
    (missingBoxes_size_eq [![1, 1, 0]] (by decide) (by decide +kernel) (by decide +kernel))
    firstOutside_323_1_1_22 (i := 1) (by decide) (by rw [mem_legs_iff_legsMem]; decide +kernel)

/-- The first box on the line of `N₂ = (3,2,2)` outside of the inner legs of the cut at `(0,0,1)` of the legs `(1)`,
`(1,1)`, `(2,2)ᵗ` is `(2,1,1)`. -/
theorem firstOutside_323_1_11_22 :
    (legs (innerLegs (rowLegs [1] [1, 1] [2, 2]) ![0, 0, 1])).firstOutside ![3, 2, 2] = ![2, 1, 1] := by
  rw [show (![3, 2, 2] : Box) = ![2, 1, 1] + 1 by decide]
  refine BoxSet.firstOutside_add_one_of_eq (BoxSet.firstOutside_eq_self_iff.mpr
    ⟨by rw [mem_legs_iff_legsMem]; decide +kernel, fun c hc => ?_⟩)
  obtain rfl : c = ![1, 0, 0] := funext fun i => by have := hc i; fin_cases i <;> simp at this ⊢ <;> omega
  rw [mem_legs_iff_legsMem]
  decide +kernel

/-- The condition on the poles for the cut at `(0,0,1)` of the legs `(1)`, `(1,1)`, `(2,2)ᵗ` with `N₂ = (3,2,2)`: one
missing box, and no candidate, since `(2,1,1)` cannot be added to the inner legs. -/
theorem cutPolesCondition_323_1_11_22 : CutPolesCondition (rowLegs [1] [1, 1] [2, 2]) ![0, 0, 1] ![3, 2, 2] :=
  cutPolesCondition_of_size_one_of_notMem
    (missingBoxes_size_eq [![1, 1, 0]] (by decide) (by decide +kernel) (by decide +kernel))
    firstOutside_323_1_11_22 (i := 1) (by decide) (by rw [mem_legs_iff_legsMem]; decide +kernel)

/-- The first box on the line of `N₂ = (3,2,2)` outside of the inner legs of the cut at `(0,0,1)` of the legs `(1)`,
`(1,1,1)`, `(2,2)ᵗ` is `(2,1,1)`. -/
theorem firstOutside_323_1_111_22 :
    (legs (innerLegs (rowLegs [1] [1, 1, 1] [2, 2]) ![0, 0, 1])).firstOutside ![3, 2, 2] = ![2, 1, 1] := by
  rw [show (![3, 2, 2] : Box) = ![2, 1, 1] + 1 by decide]
  refine BoxSet.firstOutside_add_one_of_eq (BoxSet.firstOutside_eq_self_iff.mpr
    ⟨by rw [mem_legs_iff_legsMem]; decide +kernel, fun c hc => ?_⟩)
  obtain rfl : c = ![1, 0, 0] := funext fun i => by have := hc i; fin_cases i <;> simp at this ⊢ <;> omega
  rw [mem_legs_iff_legsMem]
  decide +kernel

/-- The condition on the poles for the cut at `(0,0,1)` of the legs `(1)`, `(1,1,1)`, `(2,2)ᵗ` with `N₂ = (3,2,2)`: one
missing box, and no candidate, since `(2,1,1)` cannot be added to the inner legs. -/
theorem cutPolesCondition_323_1_111_22 : CutPolesCondition (rowLegs [1] [1, 1, 1] [2, 2]) ![0, 0, 1] ![3, 2, 2] :=
  cutPolesCondition_of_size_one_of_notMem
    (missingBoxes_size_eq [![1, 1, 0]] (by decide) (by decide +kernel) (by decide +kernel))
    firstOutside_323_1_111_22 (i := 1) (by decide) (by rw [mem_legs_iff_legsMem]; decide +kernel)

/-- The first box on the line of `N₂ = (3,2,2)` outside of the inner legs of the cut at `(0,0,1)` of the legs `(1)`,
`(1,1,1,1)`, `(2,2)ᵗ` is `(2,1,1)`. -/
theorem firstOutside_323_1_1111_22 :
    (legs (innerLegs (rowLegs [1] [1, 1, 1, 1] [2, 2]) ![0, 0, 1])).firstOutside ![3, 2, 2] = ![2, 1, 1] := by
  rw [show (![3, 2, 2] : Box) = ![2, 1, 1] + 1 by decide]
  refine BoxSet.firstOutside_add_one_of_eq (BoxSet.firstOutside_eq_self_iff.mpr
    ⟨by rw [mem_legs_iff_legsMem]; decide +kernel, fun c hc => ?_⟩)
  obtain rfl : c = ![1, 0, 0] := funext fun i => by have := hc i; fin_cases i <;> simp at this ⊢ <;> omega
  rw [mem_legs_iff_legsMem]
  decide +kernel

/-- The condition on the poles for the cut at `(0,0,1)` of the legs `(1)`, `(1,1,1,1)`, `(2,2)ᵗ` with `N₂ = (3,2,2)`:
one missing box, and no candidate, since `(2,1,1)` cannot be added to the inner legs. -/
theorem cutPolesCondition_323_1_1111_22 : CutPolesCondition (rowLegs [1] [1, 1, 1, 1] [2, 2]) ![0, 0, 1] ![3, 2, 2] :=
  cutPolesCondition_of_size_one_of_notMem
    (missingBoxes_size_eq [![1, 1, 0]] (by decide) (by decide +kernel) (by decide +kernel))
    firstOutside_323_1_1111_22 (i := 1) (by decide) (by rw [mem_legs_iff_legsMem]; decide +kernel)

/-! ### The criterion at the ten cuts -/

section Criterion

universe u

variable {K : Type u} [Field K] [Algebra ℚ K] {ε₁ ε₂ : K} (hε : LinearIndependent ℚ ![ε₁, ε₂]) {ψ χ κ : K}
  {R P : Type*} [AddCommGroup R] [Module K R] [VertexModule K (W1Inf K ε₁ ε₂ ψ) R] [AddCommGroup P] [Module K P]
  [VertexModule K (W1Inf K ε₁ ε₂ χ) P] {U : Type*} [AddCommGroup U] [Module K U] [VertexModule K (W1Inf K ε₁ ε₂ κ) U]

include hε in
/-- **The criterion at a cut of the legs `(1)`, `∅`, `(2, 1)ᵗ` with `N = (3, 1, 2)`.** Let `R` be the irreducible module
for the outer legs and the box `(0,0,1)`, `P` a module of plane partitions for the inner legs and `N₂ = (3, 1, 1)`, and
let `κ = ψ + χ`. Let `U` be bounded by `(Λ, N)`, `g : U → R ⊗ P` an injective homomorphism, and `Ω ≠ 0` a vector of `U`
with `L₀Ω = h_Λ Ω`. Then `U` is the module of plane partitions for `Λ` and `N`. -/
theorem IsBounded.isPlanePartitionModule_312_1_0_21 (hκ : κ = ψ + χ)
    (hR : IsTightModule ε₁ ε₂ ψ (outerLegs (rowLegs [1] [] [2, 1]) ![0, 0, 1]) ![0, 0, 1] R)
    (hP : IsPlanePartitionModule ε₁ ε₂ χ (innerLegs (rowLegs [1] [] [2, 1]) ![0, 0, 1]) ![3, 1, 1] P)
    (hU : IsBounded ε₁ ε₂ κ (rowLegs [1] [] [2, 1]) ![3, 1, 2] U) {g : U →ₗ[K] R ⊗[K] P}
    (hg : letI := castModule ε₁ ε₂ hκ (R ⊗[K] P); IsHom K (W1Inf K ε₁ ε₂ κ) g) (hgi : Function.Injective g)
    {Ω : U} (hΩ0 : Ω ≠ 0) (hΩ : modeL ε₁ ε₂ κ U 0 Ω = legsWeight ε₁ ε₂ κ (rowLegs [1] [] [2, 1]) • Ω) :
    IsPlanePartitionModule ε₁ ε₂ κ (rowLegs [1] [] [2, 1]) ![3, 1, 2] U := by
  have hN₀ : (legs (innerLegs (rowLegs [1] [] [2, 1]) ![0, 0, 1])).firstOutside ![3, 1, 1] = ![2, 0, 0] := by
    rw [show (![3, 1, 1] : Box) = ![2, 0, 0] + 1 by decide]
    exact BoxSet.firstOutside_add_one (by rw [mem_legs_iff_legsMem]; decide +kernel) ⟨1, rfl⟩
  refine hU.isPlanePartitionModule_of_cutPolesCondition hε hκ (by decide) hR hP (by decide) ?_
    cutPolesCondition_312_1_0_21 hg hgi hΩ0 hΩ
  rw [hN₀]
  exact isTight_of_eq_zero (by rw [mem_legs_iff_legsMem]; decide +kernel) ⟨1, rfl⟩

include hε in
/-- **The criterion at a cut of the legs `(1)`, `∅`, `(2, 1, 1)ᵗ` with `N = (3, 1, 2)`.** Let `R` be the irreducible
module for the outer legs and the box `(0,0,1)`, `P` a module of plane partitions for the inner legs and
`N₂ = (3, 1, 1)`, and let `κ = ψ + χ`. Let `U` be bounded by `(Λ, N)`, `g : U → R ⊗ P` an injective homomorphism, and
`Ω ≠ 0` a vector of `U` with `L₀Ω = h_Λ Ω`. Then `U` is the module of plane partitions for `Λ` and `N`. -/
theorem IsBounded.isPlanePartitionModule_312_1_0_211 (hκ : κ = ψ + χ)
    (hR : IsTightModule ε₁ ε₂ ψ (outerLegs (rowLegs [1] [] [2, 1, 1]) ![0, 0, 1]) ![0, 0, 1] R)
    (hP : IsPlanePartitionModule ε₁ ε₂ χ (innerLegs (rowLegs [1] [] [2, 1, 1]) ![0, 0, 1]) ![3, 1, 1] P)
    (hU : IsBounded ε₁ ε₂ κ (rowLegs [1] [] [2, 1, 1]) ![3, 1, 2] U) {g : U →ₗ[K] R ⊗[K] P}
    (hg : letI := castModule ε₁ ε₂ hκ (R ⊗[K] P); IsHom K (W1Inf K ε₁ ε₂ κ) g) (hgi : Function.Injective g)
    {Ω : U} (hΩ0 : Ω ≠ 0) (hΩ : modeL ε₁ ε₂ κ U 0 Ω = legsWeight ε₁ ε₂ κ (rowLegs [1] [] [2, 1, 1]) • Ω) :
    IsPlanePartitionModule ε₁ ε₂ κ (rowLegs [1] [] [2, 1, 1]) ![3, 1, 2] U := by
  have hN₀ : (legs (innerLegs (rowLegs [1] [] [2, 1, 1]) ![0, 0, 1])).firstOutside ![3, 1, 1] = ![2, 0, 0] := by
    rw [show (![3, 1, 1] : Box) = ![2, 0, 0] + 1 by decide]
    exact BoxSet.firstOutside_add_one (by rw [mem_legs_iff_legsMem]; decide +kernel) ⟨1, rfl⟩
  refine hU.isPlanePartitionModule_of_cutPolesCondition hε hκ (by decide) hR hP (by decide) ?_
    cutPolesCondition_312_1_0_211 hg hgi hΩ0 hΩ
  rw [hN₀]
  exact isTight_of_eq_zero (by rw [mem_legs_iff_legsMem]; decide +kernel) ⟨1, rfl⟩

include hε in
/-- **The criterion at a cut of the legs `(1)`, `∅`, `(2, 2)ᵗ` with `N = (3, 1, 2)`.** Let `R` be the irreducible module
for the outer legs and the box `(0,0,1)`, `P` a module of plane partitions for the inner legs and `N₂ = (3, 1, 1)`, and
let `κ = ψ + χ`. Let `U` be bounded by `(Λ, N)`, `g : U → R ⊗ P` an injective homomorphism, and `Ω ≠ 0` a vector of `U`
with `L₀Ω = h_Λ Ω`. Then `U` is the module of plane partitions for `Λ` and `N`. -/
theorem IsBounded.isPlanePartitionModule_312_1_0_22 (hκ : κ = ψ + χ)
    (hR : IsTightModule ε₁ ε₂ ψ (outerLegs (rowLegs [1] [] [2, 2]) ![0, 0, 1]) ![0, 0, 1] R)
    (hP : IsPlanePartitionModule ε₁ ε₂ χ (innerLegs (rowLegs [1] [] [2, 2]) ![0, 0, 1]) ![3, 1, 1] P)
    (hU : IsBounded ε₁ ε₂ κ (rowLegs [1] [] [2, 2]) ![3, 1, 2] U) {g : U →ₗ[K] R ⊗[K] P}
    (hg : letI := castModule ε₁ ε₂ hκ (R ⊗[K] P); IsHom K (W1Inf K ε₁ ε₂ κ) g) (hgi : Function.Injective g)
    {Ω : U} (hΩ0 : Ω ≠ 0) (hΩ : modeL ε₁ ε₂ κ U 0 Ω = legsWeight ε₁ ε₂ κ (rowLegs [1] [] [2, 2]) • Ω) :
    IsPlanePartitionModule ε₁ ε₂ κ (rowLegs [1] [] [2, 2]) ![3, 1, 2] U := by
  have hN₀ : (legs (innerLegs (rowLegs [1] [] [2, 2]) ![0, 0, 1])).firstOutside ![3, 1, 1] = ![2, 0, 0] := by
    rw [show (![3, 1, 1] : Box) = ![2, 0, 0] + 1 by decide]
    exact BoxSet.firstOutside_add_one (by rw [mem_legs_iff_legsMem]; decide +kernel) ⟨1, rfl⟩
  refine hU.isPlanePartitionModule_of_cutPolesCondition hε hκ (by decide) hR hP (by decide) ?_
    cutPolesCondition_312_1_0_22 hg hgi hΩ0 hΩ
  rw [hN₀]
  exact isTight_of_eq_zero (by rw [mem_legs_iff_legsMem]; decide +kernel) ⟨1, rfl⟩

include hε in
/-- **The criterion at a cut of the legs `(1)`, `(1, 1)`, `(2, 2)ᵗ` with `N = (3, 1, 2)`.** Let `R` be the irreducible
module for the outer legs and the box `(0,0,1)`, `P` a module of plane partitions for the inner legs and
`N₂ = (3, 1, 1)`, and let `κ = ψ + χ`. Let `U` be bounded by `(Λ, N)`, `g : U → R ⊗ P` an injective homomorphism, and
`Ω ≠ 0` a vector of `U` with `L₀Ω = h_Λ Ω`. Then `U` is the module of plane partitions for `Λ` and `N`. -/
theorem IsBounded.isPlanePartitionModule_312_1_11_22 (hκ : κ = ψ + χ)
    (hR : IsTightModule ε₁ ε₂ ψ (outerLegs (rowLegs [1] [1, 1] [2, 2]) ![0, 0, 1]) ![0, 0, 1] R)
    (hP : IsPlanePartitionModule ε₁ ε₂ χ (innerLegs (rowLegs [1] [1, 1] [2, 2]) ![0, 0, 1]) ![3, 1, 1] P)
    (hU : IsBounded ε₁ ε₂ κ (rowLegs [1] [1, 1] [2, 2]) ![3, 1, 2] U) {g : U →ₗ[K] R ⊗[K] P}
    (hg : letI := castModule ε₁ ε₂ hκ (R ⊗[K] P); IsHom K (W1Inf K ε₁ ε₂ κ) g) (hgi : Function.Injective g)
    {Ω : U} (hΩ0 : Ω ≠ 0) (hΩ : modeL ε₁ ε₂ κ U 0 Ω = legsWeight ε₁ ε₂ κ (rowLegs [1] [1, 1] [2, 2]) • Ω) :
    IsPlanePartitionModule ε₁ ε₂ κ (rowLegs [1] [1, 1] [2, 2]) ![3, 1, 2] U := by
  have hN₀ : (legs (innerLegs (rowLegs [1] [1, 1] [2, 2]) ![0, 0, 1])).firstOutside ![3, 1, 1] = ![2, 0, 0] := by
    rw [show (![3, 1, 1] : Box) = ![2, 0, 0] + 1 by decide]
    exact BoxSet.firstOutside_add_one (by rw [mem_legs_iff_legsMem]; decide +kernel) ⟨1, rfl⟩
  refine hU.isPlanePartitionModule_of_cutPolesCondition hε hκ (by decide) hR hP (by decide) ?_
    cutPolesCondition_312_1_11_22 hg hgi hΩ0 hΩ
  rw [hN₀]
  exact isTight_of_eq_zero (by rw [mem_legs_iff_legsMem]; decide +kernel) ⟨1, rfl⟩

include hε in
/-- **The criterion at a cut of the legs `(1)`, `(1, 1, 1)`, `(2, 2)ᵗ` with `N = (3, 1, 2)`.** Let `R` be the
irreducible module for the outer legs and the box `(0,0,1)`, `P` a module of plane partitions for the inner legs and
`N₂ = (3, 1, 1)`, and let `κ = ψ + χ`. Let `U` be bounded by `(Λ, N)`, `g : U → R ⊗ P` an injective homomorphism, and
`Ω ≠ 0` a vector of `U` with `L₀Ω = h_Λ Ω`. Then `U` is the module of plane partitions for `Λ` and `N`. -/
theorem IsBounded.isPlanePartitionModule_312_1_111_22 (hκ : κ = ψ + χ)
    (hR : IsTightModule ε₁ ε₂ ψ (outerLegs (rowLegs [1] [1, 1, 1] [2, 2]) ![0, 0, 1]) ![0, 0, 1] R)
    (hP : IsPlanePartitionModule ε₁ ε₂ χ (innerLegs (rowLegs [1] [1, 1, 1] [2, 2]) ![0, 0, 1]) ![3, 1, 1] P)
    (hU : IsBounded ε₁ ε₂ κ (rowLegs [1] [1, 1, 1] [2, 2]) ![3, 1, 2] U) {g : U →ₗ[K] R ⊗[K] P}
    (hg : letI := castModule ε₁ ε₂ hκ (R ⊗[K] P); IsHom K (W1Inf K ε₁ ε₂ κ) g) (hgi : Function.Injective g)
    {Ω : U} (hΩ0 : Ω ≠ 0) (hΩ : modeL ε₁ ε₂ κ U 0 Ω = legsWeight ε₁ ε₂ κ (rowLegs [1] [1, 1, 1] [2, 2]) • Ω) :
    IsPlanePartitionModule ε₁ ε₂ κ (rowLegs [1] [1, 1, 1] [2, 2]) ![3, 1, 2] U := by
  have hN₀ : (legs (innerLegs (rowLegs [1] [1, 1, 1] [2, 2]) ![0, 0, 1])).firstOutside ![3, 1, 1] = ![2, 0, 0] := by
    rw [show (![3, 1, 1] : Box) = ![2, 0, 0] + 1 by decide]
    exact BoxSet.firstOutside_add_one (by rw [mem_legs_iff_legsMem]; decide +kernel) ⟨1, rfl⟩
  refine hU.isPlanePartitionModule_of_cutPolesCondition hε hκ (by decide) hR hP (by decide) ?_
    cutPolesCondition_312_1_111_22 hg hgi hΩ0 hΩ
  rw [hN₀]
  exact isTight_of_eq_zero (by rw [mem_legs_iff_legsMem]; decide +kernel) ⟨1, rfl⟩

include hε in
/-- **The criterion at a cut of the legs `(1)`, `∅`, `(3, 1)ᵗ` with `N = (4, 1, 2)`.** Let `R` be the irreducible module
for the outer legs and the box `(0,0,1)`, `P` a module of plane partitions for the inner legs and `N₂ = (4, 1, 1)`, and
let `κ = ψ + χ`. Let `U` be bounded by `(Λ, N)`, `g : U → R ⊗ P` an injective homomorphism, and `Ω ≠ 0` a vector of `U`
with `L₀Ω = h_Λ Ω`. Then `U` is the module of plane partitions for `Λ` and `N`. -/
theorem IsBounded.isPlanePartitionModule_412_1_0_31 (hκ : κ = ψ + χ)
    (hR : IsTightModule ε₁ ε₂ ψ (outerLegs (rowLegs [1] [] [3, 1]) ![0, 0, 1]) ![0, 0, 1] R)
    (hP : IsPlanePartitionModule ε₁ ε₂ χ (innerLegs (rowLegs [1] [] [3, 1]) ![0, 0, 1]) ![4, 1, 1] P)
    (hU : IsBounded ε₁ ε₂ κ (rowLegs [1] [] [3, 1]) ![4, 1, 2] U) {g : U →ₗ[K] R ⊗[K] P}
    (hg : letI := castModule ε₁ ε₂ hκ (R ⊗[K] P); IsHom K (W1Inf K ε₁ ε₂ κ) g) (hgi : Function.Injective g)
    {Ω : U} (hΩ0 : Ω ≠ 0) (hΩ : modeL ε₁ ε₂ κ U 0 Ω = legsWeight ε₁ ε₂ κ (rowLegs [1] [] [3, 1]) • Ω) :
    IsPlanePartitionModule ε₁ ε₂ κ (rowLegs [1] [] [3, 1]) ![4, 1, 2] U := by
  have hN₀ : (legs (innerLegs (rowLegs [1] [] [3, 1]) ![0, 0, 1])).firstOutside ![4, 1, 1] = ![3, 0, 0] := by
    rw [show (![4, 1, 1] : Box) = ![3, 0, 0] + 1 by decide]
    exact BoxSet.firstOutside_add_one (by rw [mem_legs_iff_legsMem]; decide +kernel) ⟨1, rfl⟩
  refine hU.isPlanePartitionModule_of_cutPolesCondition hε hκ (by decide) hR hP (by decide) ?_
    cutPolesCondition_412_1_0_31 hg hgi hΩ0 hΩ
  rw [hN₀]
  exact isTight_of_eq_zero (by rw [mem_legs_iff_legsMem]; decide +kernel) ⟨1, rfl⟩

include hε in
/-- **The criterion at the cut of the legs `(1)`, `(1)`, `(2,2)ᵗ` with `N = (3,2,3)`.** Let `R` be the irreducible
module for the outer legs and the box `(0,0,1)`, `P` a module of plane partitions for the inner legs and `N₂ = (3,2,2)`,
and let `κ = ψ + χ`. Let `U` be bounded by `(Λ, N)`, `g : U → R ⊗ P` an injective homomorphism, and `Ω ≠ 0` a vector of
`U` with `L₀Ω = h_Λ Ω`. Then `U` is the module of plane partitions for `Λ` and `N`. -/
theorem IsBounded.isPlanePartitionModule_323_1_1_22 (hκ : κ = ψ + χ)
    (hR : IsTightModule ε₁ ε₂ ψ (outerLegs (rowLegs [1] [1] [2, 2]) ![0, 0, 1]) ![0, 0, 1] R)
    (hP : IsPlanePartitionModule ε₁ ε₂ χ (innerLegs (rowLegs [1] [1] [2, 2]) ![0, 0, 1]) ![3, 2, 2] P)
    (hU : IsBounded ε₁ ε₂ κ (rowLegs [1] [1] [2, 2]) ![3, 2, 3] U) {g : U →ₗ[K] R ⊗[K] P}
    (hg : letI := castModule ε₁ ε₂ hκ (R ⊗[K] P); IsHom K (W1Inf K ε₁ ε₂ κ) g) (hgi : Function.Injective g)
    {Ω : U} (hΩ0 : Ω ≠ 0) (hΩ : modeL ε₁ ε₂ κ U 0 Ω = legsWeight ε₁ ε₂ κ (rowLegs [1] [1] [2, 2]) • Ω) :
    IsPlanePartitionModule ε₁ ε₂ κ (rowLegs [1] [1] [2, 2]) ![3, 2, 3] U := by
  refine hU.isPlanePartitionModule_of_cutPolesCondition hε hκ (by decide) hR hP (by decide) ?_
    cutPolesCondition_323_1_1_22 hg hgi hΩ0 hΩ
  rw [firstOutside_323_1_1_22]
  refine isTight_iff.mpr ⟨by rw [mem_legs_iff_legsMem]; decide +kernel, fun c hc => ?_⟩
  obtain rfl : c = ![1, 0, 1] := funext fun i => by have := hc i; fin_cases i <;> simp at this ⊢ <;> omega
  rw [mem_legs_iff_legsMem]
  decide +kernel

include hε in
/-- **The criterion at the cut of the legs `(1)`, `(1,1)`, `(2,2)ᵗ` with `N = (3,2,3)`.** Let `R` be the irreducible
module for the outer legs and the box `(0,0,1)`, `P` a module of plane partitions for the inner legs and `N₂ = (3,2,2)`,
and let `κ = ψ + χ`. Let `U` be bounded by `(Λ, N)`, `g : U → R ⊗ P` an injective homomorphism, and `Ω ≠ 0` a vector of
`U` with `L₀Ω = h_Λ Ω`. Then `U` is the module of plane partitions for `Λ` and `N`. -/
theorem IsBounded.isPlanePartitionModule_323_1_11_22 (hκ : κ = ψ + χ)
    (hR : IsTightModule ε₁ ε₂ ψ (outerLegs (rowLegs [1] [1, 1] [2, 2]) ![0, 0, 1]) ![0, 0, 1] R)
    (hP : IsPlanePartitionModule ε₁ ε₂ χ (innerLegs (rowLegs [1] [1, 1] [2, 2]) ![0, 0, 1]) ![3, 2, 2] P)
    (hU : IsBounded ε₁ ε₂ κ (rowLegs [1] [1, 1] [2, 2]) ![3, 2, 3] U) {g : U →ₗ[K] R ⊗[K] P}
    (hg : letI := castModule ε₁ ε₂ hκ (R ⊗[K] P); IsHom K (W1Inf K ε₁ ε₂ κ) g) (hgi : Function.Injective g)
    {Ω : U} (hΩ0 : Ω ≠ 0) (hΩ : modeL ε₁ ε₂ κ U 0 Ω = legsWeight ε₁ ε₂ κ (rowLegs [1] [1, 1] [2, 2]) • Ω) :
    IsPlanePartitionModule ε₁ ε₂ κ (rowLegs [1] [1, 1] [2, 2]) ![3, 2, 3] U := by
  refine hU.isPlanePartitionModule_of_cutPolesCondition hε hκ (by decide) hR hP (by decide) ?_
    cutPolesCondition_323_1_11_22 hg hgi hΩ0 hΩ
  rw [firstOutside_323_1_11_22]
  refine isTight_iff.mpr ⟨by rw [mem_legs_iff_legsMem]; decide +kernel, fun c hc => ?_⟩
  obtain rfl : c = ![1, 0, 1] := funext fun i => by have := hc i; fin_cases i <;> simp at this ⊢ <;> omega
  rw [mem_legs_iff_legsMem]
  decide +kernel

include hε in
/-- **The criterion at the cut of the legs `(1)`, `(1,1,1)`, `(2,2)ᵗ` with `N = (3,2,3)`.** Let `R` be the irreducible
module for the outer legs and the box `(0,0,1)`, `P` a module of plane partitions for the inner legs and `N₂ = (3,2,2)`,
and let `κ = ψ + χ`. Let `U` be bounded by `(Λ, N)`, `g : U → R ⊗ P` an injective homomorphism, and `Ω ≠ 0` a vector of
`U` with `L₀Ω = h_Λ Ω`. Then `U` is the module of plane partitions for `Λ` and `N`. -/
theorem IsBounded.isPlanePartitionModule_323_1_111_22 (hκ : κ = ψ + χ)
    (hR : IsTightModule ε₁ ε₂ ψ (outerLegs (rowLegs [1] [1, 1, 1] [2, 2]) ![0, 0, 1]) ![0, 0, 1] R)
    (hP : IsPlanePartitionModule ε₁ ε₂ χ (innerLegs (rowLegs [1] [1, 1, 1] [2, 2]) ![0, 0, 1]) ![3, 2, 2] P)
    (hU : IsBounded ε₁ ε₂ κ (rowLegs [1] [1, 1, 1] [2, 2]) ![3, 2, 3] U) {g : U →ₗ[K] R ⊗[K] P}
    (hg : letI := castModule ε₁ ε₂ hκ (R ⊗[K] P); IsHom K (W1Inf K ε₁ ε₂ κ) g) (hgi : Function.Injective g)
    {Ω : U} (hΩ0 : Ω ≠ 0) (hΩ : modeL ε₁ ε₂ κ U 0 Ω = legsWeight ε₁ ε₂ κ (rowLegs [1] [1, 1, 1] [2, 2]) • Ω) :
    IsPlanePartitionModule ε₁ ε₂ κ (rowLegs [1] [1, 1, 1] [2, 2]) ![3, 2, 3] U := by
  refine hU.isPlanePartitionModule_of_cutPolesCondition hε hκ (by decide) hR hP (by decide) ?_
    cutPolesCondition_323_1_111_22 hg hgi hΩ0 hΩ
  rw [firstOutside_323_1_111_22]
  refine isTight_iff.mpr ⟨by rw [mem_legs_iff_legsMem]; decide +kernel, fun c hc => ?_⟩
  obtain rfl : c = ![1, 0, 1] := funext fun i => by have := hc i; fin_cases i <;> simp at this ⊢ <;> omega
  rw [mem_legs_iff_legsMem]
  decide +kernel

include hε in
/-- **The criterion at the cut of the legs `(1)`, `(1,1,1,1)`, `(2,2)ᵗ` with `N = (3,2,3)`.** Let `R` be the irreducible
module for the outer legs and the box `(0,0,1)`, `P` a module of plane partitions for the inner legs and `N₂ = (3,2,2)`,
and let `κ = ψ + χ`. Let `U` be bounded by `(Λ, N)`, `g : U → R ⊗ P` an injective homomorphism, and `Ω ≠ 0` a vector of
`U` with `L₀Ω = h_Λ Ω`. Then `U` is the module of plane partitions for `Λ` and `N`. -/
theorem IsBounded.isPlanePartitionModule_323_1_1111_22 (hκ : κ = ψ + χ)
    (hR : IsTightModule ε₁ ε₂ ψ (outerLegs (rowLegs [1] [1, 1, 1, 1] [2, 2]) ![0, 0, 1]) ![0, 0, 1] R)
    (hP : IsPlanePartitionModule ε₁ ε₂ χ (innerLegs (rowLegs [1] [1, 1, 1, 1] [2, 2]) ![0, 0, 1]) ![3, 2, 2] P)
    (hU : IsBounded ε₁ ε₂ κ (rowLegs [1] [1, 1, 1, 1] [2, 2]) ![3, 2, 3] U) {g : U →ₗ[K] R ⊗[K] P}
    (hg : letI := castModule ε₁ ε₂ hκ (R ⊗[K] P); IsHom K (W1Inf K ε₁ ε₂ κ) g) (hgi : Function.Injective g)
    {Ω : U} (hΩ0 : Ω ≠ 0) (hΩ : modeL ε₁ ε₂ κ U 0 Ω = legsWeight ε₁ ε₂ κ (rowLegs [1] [1, 1, 1, 1] [2, 2]) • Ω) :
    IsPlanePartitionModule ε₁ ε₂ κ (rowLegs [1] [1, 1, 1, 1] [2, 2]) ![3, 2, 3] U := by
  refine hU.isPlanePartitionModule_of_cutPolesCondition hε hκ (by decide) hR hP (by decide) ?_
    cutPolesCondition_323_1_1111_22 hg hgi hΩ0 hΩ
  rw [firstOutside_323_1_1111_22]
  refine isTight_iff.mpr ⟨by rw [mem_legs_iff_legsMem]; decide +kernel, fun c hc => ?_⟩
  obtain rfl : c = ![1, 0, 1] := funext fun i => by have := hc i; fin_cases i <;> simp at this ⊢ <;> omega
  rw [mem_legs_iff_legsMem]
  decide +kernel

end Criterion

end W1Infinity
