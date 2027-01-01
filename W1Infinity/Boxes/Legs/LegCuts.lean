module

public import W1Infinity.Boxes.Legs.Asymptotics
public import VertexAlgebraTools.Algebra.YoungDiagrams

import Mathlib.Algebra.Order.Sub.Prod
import Mathlib.Tactic.FinCases

/-!
# Cutting the legs at a box

Let `Λ` be a triple of Young diagrams, let `legs Λ` be the smallest set of boxes with these asymptotic Young diagrams,
and let `a` be a box. The boxes `b` with `b ≥ a` form a copy of the set of all boxes. So `a` cuts every set of boxes
into two parts: the boxes `b ≥ a`, and the others. This file describes the two parts of `legs Λ`. All indices of
directions are taken modulo 3.

* `innerLegs Λ a`, `outerLegs Λ a`: a cell `(p, q)` of the diagram `Λ i` stands for the infinite row of the boxes `b`
  with `(bᵢ₊₁, bᵢ₊₂) = (p, q)`. It belongs to the outer legs, unless `p ≥ aᵢ₊₁` and `q ≥ aᵢ₊₂`. The remaining cells form
  the inner legs, after they have been moved by `-(aᵢ₊₁, aᵢ₊₂)`. Both are triples of Young diagrams, the outer parts and
  the inner parts of the diagrams `Λ i` (`outerPart`, `innerPart`).
* `mem_legs_innerLegs`: the boxes `b ≥ a` of `legs Λ` are the boxes `a + s` with a box `s` of the inner legs. So a box
  `a + a'` belongs to `legs Λ` if and only if `a'` belongs to the inner legs.
* `notMem_legs_outerLegs`: no box `b ≥ a` belongs to the outer legs. In particular `a` does not.
* `missingBoxes Λ a`: the boxes of `legs Λ` that are not `≥ a` and do not belong to the outer legs. There are finitely
  many of them. Together with the outer legs they form the set of all boxes of `legs Λ` that are not `≥ a`
  (`toBoxSet_missingBoxes`).
* `mem_missingBoxes_iff`: a box `b` is missing if and only if `b ≥ a` does not hold, `b` does not belong to the outer
  legs, and `b ≤ a + s` for a box `s` of the inner legs.
* `mem_legs_iff_cut`: so `legs Λ` is the disjoint union of the outer legs, of the missing boxes, and of the inner legs
  moved by `a`.

These statements are used for tensor products. Let `M` be the module of the outer legs at the level with `σ₃ψ = -h_a`,
and let `P` be the module of the inner legs. The missing boxes form a state of `M`. The product of its function `ψ_M(u)`
and of the function of `P`, moved by the weight `h_a` of the box `a`, that is `ψ_M(u) ψ_P(u - h_a)`, is the function of
`legs Λ`. This is proved in `W1Infinity.Boxes.Legs.LegZeros`.

**The line of a box.** Let `N` be a box. At the level with `σ₃ψ = -h_N` the boxes `N - k(1,1,1)`, `k ≥ 1`, play a
special role. They exist only if all coordinates of `N` are positive.

* `lt_ncard_Iic_sdiff_legs`: let `c = N - k(1,1,1)`, `k ≥ 1`, be a box outside of `legs Λ`. If one coordinate of `N` is
  large and the others are fixed, then many boxes `b ≤ c` do not belong to `legs Λ`.

*Proof of the last statement.* Let `Nᵢ` be the large coordinate. Then `k` is at most the minimum of the other two
coordinates, so `cᵢ` is large. Consider the row of the boxes `b ≤ c` with `bᵢ₊₁ = cᵢ₊₁` and `bᵢ₊₂ = cᵢ₊₂`. None of them
belongs to the leg in the direction `i`, because `c` does not. The other two legs contain only boxes of this row with a
bounded coordinate `bᵢ`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools BoxSet

/-! ### The part of a set of boxes beyond a box -/

namespace BoxSet

variable (S : BoxSet) (a : Box) {b : Box}

/-- The part of `S` beyond the box `a`, moved to the origin: the set of the boxes `b` for which `a + b` belongs to
`S`. -/
def beyond : BoxSet where
  boxes := {b | a + b ∈ S.boxes}
  isLowerSet := fun _ _ h hb => S.isLowerSet (add_le_add_right h a) hb
  exists_notMem b := (S.exists_notMem (a + b)).imp fun k hk => by
    simpa only [Set.mem_ofPred_eq, Pi.add_def, add_assoc] using hk

variable {S a}

/-- A box `b` belongs to `S.beyond a` if and only if `a + b` belongs to `S`. -/
theorem mem_beyond : b ∈ (S.beyond a).boxes ↔ a + b ∈ S.boxes := Iff.rfl

/-- The boxes `b` of `S` for which `b ≥ a` does not hold. -/
theorem mem_inf_avoiding : b ∈ (S ⊓ avoiding a).boxes ↔ b ∈ S.boxes ∧ ¬a ≤ b := Iff.rfl

/-- `b ≥ a`, written with the coordinates in the order `i`, `i + 1`, `i + 2`. -/
private theorem le_iff_fin_three (i : Fin 3) : a ≤ b ↔ a i ≤ b i ∧ a (i + 1) ≤ b (i + 1) ∧ a (i + 2) ≤ b (i + 2) :=
  forall_fin_three i

end BoxSet

/-! ### Cutting the legs -/

variable (Λ : Fin 3 → YoungDiagram) (a : Box) {b : Box}

/-- **The inner legs** for the cut of the legs `Λ` at the box `a`: the asymptotic Young diagrams of the set of the boxes
`b` for which `a + b` belongs to `legs Λ`. A cell `(p, q)` belongs to the diagram in the direction `i` if
`(p + aᵢ₊₁, q + aᵢ₊₂)` belongs to `Λ i`. -/
def innerLegs : Fin 3 → YoungDiagram := fun i => innerPart (Λ i) (a (i + 1)) (a (i + 2))

/-- **The outer legs** for the cut of the legs `Λ` at the box `a`: the asymptotic Young diagrams of the set of the boxes
`b` of `legs Λ` for which `b ≥ a` does not hold. The diagram in the direction `i` consists of the cells `(p, q)` of
`Λ i` except those with `p ≥ aᵢ₊₁` and `q ≥ aᵢ₊₂`. -/
def outerLegs : Fin 3 → YoungDiagram := fun i => outerPart (Λ i) (a (i + 1)) (a (i + 2))

variable {Λ a}

/-- The cells of the inner legs. -/
theorem mem_innerLegs {i : Fin 3} {p q : ℕ} : (p, q) ∈ innerLegs Λ a i ↔ (p + a (i + 1), q + a (i + 2)) ∈ Λ i :=
  mem_innerPart

/-- The cells of the outer legs. -/
theorem mem_outerLegs {i : Fin 3} {p q : ℕ} :
    (p, q) ∈ outerLegs Λ a i ↔ (p, q) ∈ Λ i ∧ ¬(a (i + 1) ≤ p ∧ a (i + 2) ≤ q) :=
  mem_outerPart

/-- **The outer legs** of the legs `(ν, l, mᵗ)` for the cut at the box `(a, b, c)`: the diagram `ν` is cut at the cell
`(b, c)`, the diagram `l` at the cell `(c, a)`, and `m` at the cell `(b, a)`. -/
theorem outerLegs_threeLegs (ν l m : YoungDiagram) (a b c : ℕ) : outerLegs ![ν, l, m.transpose] ![a, b, c] =
    ![outerPart ν b c, outerPart l c a, (outerPart m b a).transpose] := by
  refine funext fun i => ?_
  fin_cases i
  · rfl
  · rfl
  · exact outerPart_transpose m _ _

/-- **The inner legs** of the legs `(ν, l, mᵗ)` for the cut at the box `(a, b, c)`: the diagram `ν` is cut at the cell
`(b, c)`, the diagram `l` at the cell `(c, a)`, and `m` at the cell `(b, a)`. -/
theorem innerLegs_threeLegs (ν l m : YoungDiagram) (a b c : ℕ) : innerLegs ![ν, l, m.transpose] ![a, b, c] =
    ![innerPart ν b c, innerPart l c a, (innerPart m b a).transpose] := by
  refine funext fun i => ?_
  fin_cases i
  · rfl
  · rfl
  · exact innerPart_transpose m _ _

/-- **The boxes beyond `a`.** A box `b` belongs to the inner legs if and only if `a + b` belongs to the legs `Λ`. -/
theorem mem_legs_innerLegs : b ∈ (legs (innerLegs Λ a)).boxes ↔ a + b ∈ (legs Λ).boxes := by
  simp only [mem_legs, mem_innerLegs, Pi.add_apply, add_comm (a _)]

/-- The part of the legs beyond the box `a` consists of the inner legs. -/
theorem beyond_legs (Λ : Fin 3 → YoungDiagram) (a : Box) : (legs Λ).beyond a = legs (innerLegs Λ a) :=
  BoxSet.ext (Set.ext fun _ => mem_legs_innerLegs.symm)

/-- **The boxes `b ≥ a` do not belong to the outer legs.** In particular the box `a` does not. -/
theorem notMem_legs_outerLegs (h : a ≤ b) : b ∉ (legs (outerLegs Λ a)).boxes := fun ⟨_, hi⟩ =>
  (mem_outerLegs.mp hi).2 ⟨h _, h _⟩

/-- The outer legs are contained in the legs. -/
theorem legs_outerLegs_le : legs (outerLegs Λ a) ≤ legs Λ := fun _ ⟨i, hi⟩ => ⟨i, (mem_outerLegs.mp hi).1⟩

/-- If a set of boxes has the asymptotic Young diagrams `Λ`, then its part beyond the box `a` has the asymptotic Young
diagrams `innerLegs Λ a`. -/
theorem BoxSet.HasAsymptotics.beyond {S : BoxSet} (h : S.HasAsymptotics Λ) (a : Box) :
    (S.beyond a).HasAsymptotics (innerLegs Λ a) := fun i => by
  obtain ⟨n, hn⟩ := h i
  refine ⟨n, fun b hb => ?_⟩
  rw [mem_beyond, hn _ (hb.trans (Nat.le_add_left _ _)), mem_innerLegs, Pi.add_apply, Pi.add_apply, add_comm (a _),
    add_comm (a _)]

/-- If a set of boxes has the asymptotic Young diagrams `Λ`, then its boxes `b` for which `b ≥ a` does not hold form a
set with the asymptotic Young diagrams `outerLegs Λ a`. -/
theorem BoxSet.HasAsymptotics.inf_avoiding {S : BoxSet} (h : S.HasAsymptotics Λ) (a : Box) :
    (S ⊓ avoiding a).HasAsymptotics (outerLegs Λ a) := fun i => by
  obtain ⟨n, hn⟩ := h i
  refine ⟨n + a i, fun b hb => ?_⟩
  rw [mem_inf_avoiding, hn b (by omega), mem_outerLegs, le_iff_fin_three i]
  exact and_congr_right fun _ => not_congr (and_iff_right (by omega))

variable (Λ a) in
/-- **The missing boxes** for the cut at the box `a`: the boxes of `legs Λ` that are not `≥ a` and do not belong to the
outer legs, considered as a finite extension of the outer legs. -/
def missingBoxes : SkewPartition (legs (outerLegs Λ a)) :=
  (hasAsymptotics_iff.mp ((hasAsymptotics_legs Λ).inf_avoiding a)).choose

variable (Λ a) in
/-- **The boxes that are not beyond `a`.** The outer legs and the missing boxes form the set of the boxes `b` of
`legs Λ` for which `b ≥ a` does not hold. -/
theorem toBoxSet_missingBoxes : (missingBoxes Λ a).toBoxSet = legs Λ ⊓ avoiding a :=
  (hasAsymptotics_iff.mp ((hasAsymptotics_legs Λ).inf_avoiding a)).choose_spec

/-- The missing boxes are the boxes of `legs Λ` that are not `≥ a` and that do not belong to the outer legs. -/
theorem mem_missingBoxes : b ∈ (missingBoxes Λ a).added ↔
    b ∈ (legs Λ).boxes ∧ ¬a ≤ b ∧ b ∉ (legs (outerLegs Λ a)).boxes := by
  rw [SkewPartition.mem_added, toBoxSet_missingBoxes, mem_inf_avoiding, and_assoc]

/-- **The missing boxes** are the boxes `b` that are not `≥ a`, that do not belong to the outer legs, and that lie below
a box `a + s` with a box `s` of the inner legs. -/
theorem mem_missingBoxes_iff : b ∈ (missingBoxes Λ a).added ↔
    ¬a ≤ b ∧ b ∉ (legs (outerLegs Λ a)).boxes ∧ ∃ s ∈ (legs (innerLegs Λ a)).boxes, b ≤ a + s := by
  rw [mem_missingBoxes]
  refine ⟨fun ⟨⟨i, hi⟩, h1, h2⟩ => ⟨h1, h2, ?_⟩, fun ⟨h1, h2, s, hs, hb⟩ =>
    ⟨(legs Λ).isLowerSet hb (mem_legs_innerLegs.mp hs), h1, h2⟩⟩
  -- the box belongs to the leg in a direction `i`, and `b (i+1) ≥ a (i+1)`, `b (i+2) ≥ a (i+2)`
  have h3 : a (i + 1) ≤ b (i + 1) ∧ a (i + 2) ≤ b (i + 2) :=
    not_not.mp fun h => h2 ⟨i, mem_outerLegs.mpr ⟨hi, h⟩⟩
  have h4 : b ≤ a + (b - a) := le_add_tsub
  refine ⟨b - a, mem_legs_innerLegs.mpr ⟨i, ?_⟩, h4⟩
  rwa [Pi.add_apply, Pi.add_apply, Pi.sub_apply, Pi.sub_apply, Nat.add_sub_cancel' h3.1, Nat.add_sub_cancel' h3.2]

/-- No missing box lies on the line of `a` in the direction `(1,1,1)`. For a missing box is not `≥ a`, but it belongs to
a leg, and two of its coordinates are at least those of `a`. On the other hand the boxes `a + k(1,1,1)`, `k ≥ 0`, are
`≥ a`, and all coordinates of the boxes `a - k(1,1,1)`, `k ≥ 1`, are smaller than those of `a`. -/
theorem not_sameLine_of_mem_missingBoxes (hb : b ∈ (missingBoxes Λ a).added) : ¬SameLine a b := fun h => by
  obtain ⟨⟨i, hi⟩, h1, h2⟩ := mem_missingBoxes.mp hb
  have h3 : a (i + 1) ≤ b (i + 1) ∧ a (i + 2) ≤ b (i + 2) :=
    not_not.mp fun h => h2 ⟨i, mem_outerLegs.mpr ⟨hi, h⟩⟩
  obtain ⟨k, hk⟩ := sameLine_iff.mp h
  have h4 := hk (i + 1)
  exact h1 (Pi.le_def.mpr fun j => by have := hk j; omega)

/-- **The boxes of the legs**: a box of `legs Λ` belongs to the outer legs, or it is a missing box, or it is a box
`a + s` with a box `s` of the inner legs. Exactly one of these cases occurs (`notMem_legs_outerLegs`,
`mem_missingBoxes`). -/
theorem mem_legs_iff_cut (a : Box) : b ∈ (legs Λ).boxes ↔ b ∈ (legs (outerLegs Λ a)).boxes ∨
    b ∈ (missingBoxes Λ a).added ∨ ∃ s ∈ (legs (innerLegs Λ a)).boxes, b = a + s := by
  constructor
  · intro hb
    by_cases h : a ≤ b
    · obtain ⟨s, rfl⟩ := exists_add_of_le h
      exact .inr (.inr ⟨s, mem_legs_innerLegs.mpr hb, rfl⟩)
    · by_cases h' : b ∈ (legs (outerLegs Λ a)).boxes
      · exact .inl h'
      · exact .inr (.inl (mem_missingBoxes.mpr ⟨hb, h, h'⟩))
  · rintro (h | h | ⟨s, hs, rfl⟩)
    · exact legs_outerLegs_le h
    · exact (mem_missingBoxes.mp h).1
    · exact mem_legs_innerLegs.mp hs

/-! ### The line of a box -/

/-- Let the boxes `x` and `b` lie on the same line in the direction `(1,1,1)`. If `x ≥ a` holds and `b ≥ a` does not
hold, then `b = x - k(1,1,1)` for an integer `k ≥ 1`. -/
theorem exists_eq_add_of_sameLine {x : Box} (h : SameLine x b) (hx : a ≤ x) (hb : ¬a ≤ b) :
    ∃ k : ℕ, ∀ i, x i = b i + (k + 1) := by
  obtain ⟨k, hk⟩ := sameLine_iff.mp h
  have h0 : k < 0 := not_le.mp fun h0 => hb (hx.trans (Pi.le_def.mpr fun i => by have := hk i; omega))
  exact ⟨(-k - 1).toNat, fun i => by have := hk i; omega⟩

/-- **Boxes below a box outside of the legs.** Let the box `c` lie outside of the legs `Λ`, and let `i` be a direction.
Then at least `cᵢ + 1 - max(A, B)` boxes `b ≤ c` lie outside of the legs. Here `A` is the length of the first row of
`Λ (i + 1)`, and `B` is the length of the first column of `Λ (i + 2)`. These are the bounds for the coordinate `bᵢ` on
the legs in the directions `i + 1` and `i + 2`. -/
theorem le_ncard_Iic_sdiff_legs {c : Box} (hc : c ∉ (legs Λ).boxes) (i : Fin 3) :
    c i + 1 ≤ (Set.Iic c \ (legs Λ).boxes).ncard + max ((Λ (i + 1)).rowLen 0) ((Λ (i + 2)).colLen 0) := by
  obtain ⟨v1, v2, v3, v4, v5, v6, -⟩ := fin_three_add i
  -- the boxes of the row through `c` whose coordinate in the direction `i` is at least the maximum of the two bounds
  let g : ℕ → Box := fun x => Function.update c i x
  have hg : ∀ x, g x i = x ∧ g x (i + 1) = c (i + 1) ∧ g x (i + 2) = c (i + 2) := fun x => by simp [g, v5, v6]
  have hinj : Function.Injective g := fun x y h => by
    have := congrFun h i
    rwa [(hg x).1, (hg y).1] at this
  have hsub : g '' Set.Ico (max ((Λ (i + 1)).rowLen 0) ((Λ (i + 2)).colLen 0)) (c i + 1) ⊆
      Set.Iic c \ (legs Λ).boxes := by
    rintro _ ⟨x, ⟨h1, h2⟩, rfl⟩
    obtain ⟨e1, e2, e3⟩ := hg x
    refine ⟨(le_iff_fin_three i).mpr ⟨by omega, e2.le, e3.le⟩, fun h => ?_⟩
    rw [mem_legs, exists_fin_three i, v1, v2, v3, v4, e1, e2, e3] at h
    rcases h with h | h | h
    · exact hc ⟨i, h⟩
    · have := YoungDiagram.mem_iff_lt_rowLen.mp ((Λ (i + 1)).up_left_mem (Nat.zero_le _) le_rfl h)
      omega
    · have := YoungDiagram.mem_iff_lt_colLen.mp ((Λ (i + 2)).up_left_mem le_rfl (Nat.zero_le _) h)
      omega
  have h := Set.ncard_le_ncard hsub ((Set.finite_Iic c).sdiff)
  rw [Set.ncard_image_of_injective _ hinj, ← Finset.coe_Ico, Set.ncard_coe_finset, Nat.card_Ico] at h
  omega

/-- **If one coordinate of `N` is large, then many boxes below a box `N - k(1,1,1)` lie outside of the legs.** Let
`c = N - k(1,1,1)`, `k ≥ 1`, be a box outside of the legs `Λ`, and suppose that the coordinate `Nᵢ` is at least
`d + min(Nᵢ₊₁, Nᵢ₊₂) + max(A, B)`. Here `A` is the length of the first row of `Λ (i + 1)`, and `B` is the length of the
first column of `Λ (i + 2)`. Then more than `d` boxes `b ≤ c` lie outside of the legs. -/
theorem lt_ncard_Iic_sdiff_legs {N c : Box} {k d : ℕ} (hN : ∀ j, N j = c j + (k + 1)) (hc : c ∉ (legs Λ).boxes)
    {i : Fin 3} (hd : d + min (N (i + 1)) (N (i + 2)) + max ((Λ (i + 1)).rowLen 0) ((Λ (i + 2)).colLen 0) ≤ N i) :
    d < (Set.Iic c \ (legs Λ).boxes).ncard := by
  have h1 := le_ncard_Iic_sdiff_legs hc i
  have h2 := hN i; have h3 := hN (i + 1); have h4 := hN (i + 2)
  omega

/-- The bounds for the coordinates on the outer legs are at most those for the legs. -/
theorem max_rowLen_colLen_outerLegs_le (i j : Fin 3) :
    max ((outerLegs Λ a i).rowLen 0) ((outerLegs Λ a j).colLen 0) ≤ max ((Λ i).rowLen 0) ((Λ j).colLen 0) := by
  refine max_le_max (not_lt.mp fun h => ?_) (not_lt.mp fun h => ?_)
  · exact lt_irrefl _ (YoungDiagram.mem_iff_lt_rowLen.mp (mem_outerLegs.mp (YoungDiagram.mem_iff_lt_rowLen.mpr h)).1)
  · exact lt_irrefl _ (YoungDiagram.mem_iff_lt_colLen.mp (mem_outerLegs.mp (YoungDiagram.mem_iff_lt_colLen.mpr h)).1)

end W1Infinity
