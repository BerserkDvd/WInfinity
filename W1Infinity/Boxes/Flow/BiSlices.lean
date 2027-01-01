module

public import W1Infinity.Boxes.Flow.BiLegs

import W1Infinity.Boxes.Flow.FlowCuts

/-!
# Every plane partition with three legs comes from a two-sided chain

Let `ν`, `l` and `m` be Young diagrams. Cells are pairs `(row, column)`, counted from zero. The plane partitions with
the asymptotic Young diagrams `ν`, `l`, `mᵗ` are the sets `legs ∪ T` for the elements `T` of
`SkewPartition (legs ![ν, l, m.transpose])`. For an integer `c` the slice `c` of `legs ∪ T` outside of the leg `ν` is
the Young diagram of the cells `x` whose boxes `legSliceBox ν c x` belong to `legs ∪ T` (`SkewPartition.legSlice`). This
file proves the converse of `W1Infinity.Boxes.Flow.BiLegs` for every Young diagram `ν`: the slices of a plane partition
form a chain of slices, and a chain of slices that is constant outside of finitely many slices comes from a two-sided
chain. For `ν = ∅` this is `W1Infinity.Boxes.Counting.Slices`, where the slices are numbered by `b₂ - b₃`.

* `SkewPartition.toSliceChain`: **the slices of a plane partition form a chain of slices** in the sense of
  `W1Infinity.Boxes.Flow.FlowSlices`.
* `sliceChainEquiv`: **the slices define a bijection from the plane partitions with the asymptotic Young diagrams `ν`,
  `l`, `mᵗ` to the chains of slices.** Its inverse is `SliceChain.boxSet`.
* `avoidSliceEquiv`: let `p` be the number of the cells of `ν` on the diagonal `n`, and let the box
  `(L, p + M', p + M' + n)` lie outside of the legs. Under this bijection the plane partitions that do not contain the
  box correspond to the chains of slices such that the cell `(M', L)` does not belong to the slice `n`.
* `BiChain.exists_toSliceChain_eq`: let `G`, `G'` be the steps of `ν` around the slice `n`. **A chain of slices with
  `κ_c = l` for `c ≤ n - D` and `κ_c = m` for `c ≥ n + E` is the chain of slices of a two-sided chain** with `D` and `E`
  steps.
* `BiChain.exists_toSkewPartition_eq`: **every plane partition with the asymptotic Young diagrams `ν`, `l`, `mᵗ` is the
  plane partition of a two-sided chain**, for some numbers `D` and `E` of steps.

With `W1Infinity.Boxes.Flow.BiLegs` this is the bijection between the plane partitions with the asymptotic Young
diagrams `ν`, `l`, `mᵗ` without the box `(L, M, N)`, `(M, N) ∉ ν`, and the two-sided chains with `(M - p, L) ∉ r_0`, for
every Young diagram `ν`.

*Proof.* A slice contains finitely many cells: outside of the leg `ν` the legs `l` and `mᵗ` meet a slice in finitely
many boxes. If a cell `(j, q)` belongs to the slice, then the boxes of `(j, q')`, `q' ≤ q`, and of `(j', q)`, `j' ≤ j`,
are smaller boxes, so the slice is a Young diagram. The box `b - e₂` of a box `b` of the slice `c` lies in the slice
`c + 1`, and `b - e₃` in the slice `c - 1`. Let the diagonals `c` and `c + 1` leave `ν` in the same row. Then `b - e₃`
of the box `b` of a cell of `κ_{c+1}` is the box of the same cell of `κ_c`, so `κ_{c+1} ⊆ κ_c`, and `b - e₂` of the box
`b` of a cell `(j + 1, q)` of `κ_c` is the box of the cell `(j, q)` of `κ_{c+1}`, so `κ_c/κ_{c+1}` is a horizontal
strip. If they leave `ν` in neighbouring rows, the roles of `e₂` and `e₃` are exchanged: `b - e₂` of the box of a cell
of `κ_c` is the box of the same cell of `κ_{c+1}`, so `κ_c ⊆ κ_{c+1}`, and `b - e₃` of the box of a cell `(j + 1, q)`
of `κ_{c+1}` is the box of the cell `(j, q)` of `κ_c`, so `κ_{c+1}/κ_c` is a horizontal strip. For large `-c` the
slices are `l`, and for large `c` they are `m`, because `T` is finite and the slices of the legs are `l` and `m` there.
Every box outside of the leg `ν` lies in exactly one slice (`legSliceBox_eq_iff`), so the slices determine `T`. For the
two-sided chain one takes `r_w = κ_{n-w}` and `s_i = κ_{n+i}`; the conditions of `IsBiGaps` say that the steps of the
chain have the right directions.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools

variable {ν l m : YoungDiagram}

namespace SkewPartition

variable (T : SkewPartition (legs ![ν, l, m.transpose]))

/-- A slice outside of the leg `ν` contains finitely many cells. -/
theorem finite_legSlice (c : ℤ) : {x | legSliceBox ν c x ∈ T.toBoxSet.boxes}.Finite := by
  classical
  have h0 := neg_le_exitRow ν c
  refine (l.cells ∪ m.cells ∪ T.added.image fun b => (b 1 - exitRow ν (b 2 - b 1), b 0)).finite_toSet.subset
    fun x hx => ?_
  rw [Finset.mem_coe, Finset.mem_union, Finset.mem_union, Finset.mem_image]
  have hb := legSliceBox_eq_iff.mp (rfl : legSliceBox ν c x = _)
  refine (mem_toBoxSet.mp hx).imp (fun h => ((mem_threeLegs_iff.mp h).resolve_left hb.1).imp ?_ ?_)
    fun h => ⟨_, h, by rw [hb.2.1]; exact hb.2.2⟩
  · -- the leg `l` meets the slice in cells of `l`
    refine l.up_left_mem ?_ le_rfl
    change x.1 ≤ (exitRow ν c + x.1 + c).toNat
    omega
  · -- the leg `mᵗ` meets the slice in cells of `m`
    exact m.up_left_mem (Nat.le_add_left _ _) le_rfl

/-- **The slice `κ_c` of a plane partition** outside of the leg `ν`: the Young diagram of the cells `x` whose boxes
`legSliceBox ν c x` belong to `legs ∪ T`. -/
def legSlice (c : ℤ) : YoungDiagram where
  cells := (T.finite_legSlice c).toFinset
  isLowerSet := by
    rw [Set.Finite.coe_toFinset]
    refine fun x y h hx => T.toBoxSet.isLowerSet (fun i => ?_) hx
    fin_cases i
    · exact h.2
    · exact Nat.add_le_add_left h.1 _
    · change (exitRow ν c + y.1 + c).toNat ≤ (exitRow ν c + x.1 + c).toNat
      have := h.1
      omega

variable {T} in
/-- The cells of the slice `κ_c`. -/
theorem mem_legSlice {c : ℤ} {x : ℕ × ℕ} : x ∈ T.legSlice c ↔ legSliceBox ν c x ∈ T.toBoxSet.boxes :=
  (T.finite_legSlice c).mem_toFinset

variable {T} in
/-- If the box of the cell `(j, q)` of the slice `κ_c` belongs to `legs ∪ T`, then so does every smaller box with the
same first coordinate. -/
private theorem mem_legSlice_of_le {c c' : ℤ} {j j' q : ℕ} (h : (j, q) ∈ T.legSlice c)
    (h1 : exitRow ν c' + j' ≤ exitRow ν c + j)
    (h2 : (exitRow ν c' + j' + c').toNat ≤ (exitRow ν c + j + c).toNat) : (j', q) ∈ T.legSlice c' :=
  mem_legSlice.mpr (T.toBoxSet.isLowerSet (fun i => by
    fin_cases i
    · exact le_rfl
    · exact h1
    · exact h2) (mem_legSlice.mp h))

/-- **The slices of a plane partition form a chain of slices** for the legs `ν`, `l`, `mᵗ`. -/
def toSliceChain : SliceChain ν l m where
  diagram := T.legSlice
  strip_down c hc := by
    -- the boxes `b - e₃` and `b - e₂`
    have h0 := neg_le_exitRow ν c
    exact isHorizontalStrip_iff_mem.mpr ⟨fun _ hx => mem_legSlice_of_le hx (by omega) (by omega),
      fun _ _ hx => mem_legSlice_of_le hx (by omega) (by omega)⟩
  strip_up c hc := by
    -- the boxes `b - e₂` and `b - e₃`
    have h0 := neg_le_exitRow ν c
    exact isHorizontalStrip_iff_mem.mpr ⟨fun _ hx => mem_legSlice_of_le hx (by omega) (by omega),
      fun _ _ hx => mem_legSlice_of_le hx (by omega) (by omega)⟩
  exists_left := by
    -- far away the slices are the slices of the leg `l`
    obtain ⟨D, hD⟩ := hasAsymptotics_iff.mpr ⟨T, rfl⟩ 1
    refine ⟨D + ν.colLen 0, fun c hc => SetLike.ext fun x => mem_legSlice.trans ((hD _ ?_).trans ?_)⟩
    · have h1 := exitRow_of_colLen_le (ν := ν) (c := c) (by omega)
      change D ≤ exitRow ν c + x.1
      omega
    · have h1 := exitRow_of_colLen_le (ν := ν) (c := c) (by omega)
      change ((exitRow ν c + x.1 + c).toNat, x.2) ∈ l ↔ _
      rw [show (exitRow ν c + x.1 + c).toNat = x.1 by omega]
  exists_right := by
    -- far away the slices are the slices of the leg `mᵗ`
    obtain ⟨E, hE⟩ := hasAsymptotics_iff.mpr ⟨T, rfl⟩ 2
    refine ⟨E + ν.rowLen 0, fun c hc => SetLike.ext fun x => mem_legSlice.trans ((hE _ ?_).trans ?_)⟩
    · change E ≤ (exitRow ν c + x.1 + c).toNat
      omega
    · have h1 := exitRow_of_rowLen_le (ν := ν) (c := c) (by omega)
      change (x.2, exitRow ν c + x.1) ∈ m.transpose ↔ _
      rw [h1, zero_add, YoungDiagram.mem_transpose, Prod.swap_prod_mk]

/-- The diagrams of the chain of slices of `T` are the slices of `T`. -/
theorem toSliceChain_apply (c : ℤ) : T.toSliceChain c = T.legSlice c := rfl

/-- **The set of boxes of the chain of slices of `T` is `legs ∪ T`.** -/
theorem boxSet_toSliceChain : T.toSliceChain.boxSet = T.toBoxSet := by
  refine BoxSet.ext (Set.ext fun b => T.toSliceChain.mem_boxSet.trans ?_)
  by_cases hb : (b 1, b 2) ∈ ν
  · -- the boxes of the leg `ν`
    exact iff_of_true (.inl hb) (mem_toBoxSet.mpr (.inl (mem_threeLegs_iff.mpr (.inl hb))))
  · rw [or_iff_right hb, toSliceChain_apply, mem_legSlice, legSliceBox_eq_iff.mpr ⟨hb, rfl, rfl⟩]

end SkewPartition

/-- **Plane partitions and chains of slices.** For every Young diagram `ν` the plane partitions with the asymptotic
Young diagrams `ν`, `l`, `mᵗ` correspond to the chains of slices for these legs. The diagrams of the chain are the
slices of the plane partition, and the plane partition of a chain `S` is its set of boxes `S.boxSet`. -/
def sliceChainEquiv : SkewPartition (legs ![ν, l, m.transpose]) ≃ SliceChain ν l m where
  toFun T := T.toSliceChain
  invFun S := (hasAsymptotics_iff.mp S.hasAsymptotics_boxSet).choose
  left_inv T := by
    have h : (hasAsymptotics_iff.mp T.toSliceChain.hasAsymptotics_boxSet).choose.toBoxSet = T.toBoxSet :=
      (hasAsymptotics_iff.mp T.toSliceChain.hasAsymptotics_boxSet).choose_spec.trans T.boxSet_toSliceChain
    exact le_antisymm (SkewPartition.le_iff_toBoxSet.mpr h.le) (SkewPartition.le_iff_toBoxSet.mpr h.ge)
  right_inv S := by
    have h := (hasAsymptotics_iff.mp S.hasAsymptotics_boxSet).choose_spec
    refine SliceChain.ext (funext fun c => SetLike.ext fun x => ?_)
    change x ∈ SkewPartition.legSlice _ c ↔ x ∈ S c
    rw [SkewPartition.mem_legSlice, h, SliceChain.legSliceBox_mem_boxSet]

/-- The bijection maps `T` to the chain of its slices. -/
theorem sliceChainEquiv_apply (T : SkewPartition (legs ![ν, l, m.transpose])) :
    sliceChainEquiv T = T.toSliceChain := rfl

/-- The set of boxes of the plane partition of a chain `S` is the set of boxes of `S`. -/
theorem toBoxSet_sliceChainEquiv_symm (S : SliceChain ν l m) :
    (sliceChainEquiv.symm S).toBoxSet = S.boxSet :=
  (hasAsymptotics_iff.mp S.hasAsymptotics_boxSet).choose_spec

/-- **Plane partitions without the box `(L, p + M', p + M' + n)`.** Let `p` be the number of the cells of `ν` on the
diagonal `n`, and let the box not belong to the legs. The plane partitions with the asymptotic Young diagrams `ν`, `l`,
`mᵗ` that do not contain this box correspond to the chains of slices such that the cell in the row `M'` and the column
`L` does not belong to the slice `n`. -/
def avoidSliceEquiv {n p : ℕ} (hp : exitRow ν n = p) {L M' : ℕ}
    (hN : ![L, p + M', p + M' + n] ∉ (legs ![ν, l, m.transpose]).boxes) :
    AvoidStates (legs ![ν, l, m.transpose]) ![L, p + M', p + M' + n] ≃
      {S : SliceChain ν l m // (M', L) ∉ S n} :=
  sliceChainEquiv.subtypeEquiv fun T => by
    rw [avoid_iff hN T, sliceChainEquiv_apply, SkewPartition.toSliceChain_apply, SkewPartition.mem_legSlice]
    have e : legSliceBox ν n (M', L) = ![L, p + M', p + M' + n] := by
      rw [legSliceBox_eq_iff]
      refine ⟨fun h => ?_, by simp, by simp [hp]⟩
      change (p + M', p + M' + n) ∈ ν at h
      rw [show p + M' + n = n + (p + M') by omega, mem_diagonal_iff_lt hp] at h
      omega
    rw [e]

namespace BiChain

variable {G G' : Finset ℕ} {n : ℕ} (hG : IsBiGaps ν n G G')
include hG

/-- **A chain of slices that is constant outside of finitely many slices comes from a two-sided chain.** Let `S` be a
chain of slices for the legs `ν`, `l`, `mᵗ` with `κ_c = l` for `c ≤ n - D` and `κ_c = m` for `c ≥ n + E`. Then the
diagrams `r_w = κ_{n-w}`, `w ≤ D`, and `s_i = κ_{n+i}`, `i ≤ E`, form a two-sided chain for the steps `G`, `G'` of `ν`
whose chain of slices is `S`. -/
theorem exists_toSliceChain_eq {D E : ℕ} (S : SliceChain ν l m) (hD : ∀ c : ℤ, c ≤ (n : ℤ) - D → S c = l)
    (hE : ∀ c : ℤ, (n : ℤ) + E ≤ c → S c = m) : ∃ F : BiChain G G' l m D E, F.toSliceChain hG = S := by
  -- `r_w = κ_{n-w}` and `s_i = κ_{n+i}`
  let F : BiChain G G' l m D E :=
    { right := fun w => S ((n : ℤ) - (w : ℕ))
      left := fun i => S ((n : ℤ) + (i : ℕ))
      zero := by simp
      right_last := hD _ (by simp)
      left_last := hE _ (by simp)
      strip_down := fun w hw => by
        obtain ⟨j, hj⟩ := (hG.left w).mp hw
        have h := S.strip_down ((n : ℤ) - 1 - w) ((exitRow_add_one_eq_iff _ _).mpr ⟨j, hj⟩)
        rw [show (n : ℤ) - 1 - w + 1 = n - (w.castSucc : ℕ) by rw [Fin.val_castSucc]; ring,
          show (n : ℤ) - 1 - w = n - (w.succ : ℕ) by rw [Fin.val_succ]; push_cast; ring] at h
        exact h
      strip_up := fun w hw => by
        have h1 : exitRow ν ((n : ℤ) - 1 - w + 1) ≠ exitRow ν ((n : ℤ) - 1 - w) := fun h =>
          hw ((hG.left w).mpr ((exitRow_add_one_eq_iff _ _).mp h))
        have h := S.strip_up ((n : ℤ) - 1 - w) ((exitRow_add_one ν _).resolve_left h1)
        rw [show (n : ℤ) - 1 - w + 1 = n - (w.castSucc : ℕ) by rw [Fin.val_castSucc]; ring,
          show (n : ℤ) - 1 - w = n - (w.succ : ℕ) by rw [Fin.val_succ]; push_cast; ring] at h
        exact h
      strip_left_up := fun i hi => by
        have h := S.strip_up ((n : ℤ) + i) ((hG.right i).mp hi)
        rw [show (n : ℤ) + i + 1 = n + (i.succ : ℕ) by rw [Fin.val_succ]; push_cast; ring,
          show (n : ℤ) + i = n + (i.castSucc : ℕ) by rw [Fin.val_castSucc]] at h
        exact h
      strip_left := fun i hi => by
        have h1 : ¬exitRow ν ((n : ℤ) + i) = exitRow ν ((n : ℤ) + i + 1) + 1 := fun h => hi ((hG.right i).mpr h)
        have h := S.strip_down ((n : ℤ) + i) ((exitRow_add_one ν _).resolve_right h1)
        rw [show (n : ℤ) + i + 1 = n + (i.succ : ℕ) by rw [Fin.val_succ]; push_cast; ring,
          show (n : ℤ) + i = n + (i.castSucc : ℕ) by rw [Fin.val_castSucc]] at h
        exact h }
  refine ⟨F, SliceChain.ext (funext fun c => ?_)⟩
  change F.slice n c = S c
  obtain h | h := le_or_gt c n
  · rw [F.slice_of_le n h]
    change S ((n : ℤ) - (Fin.clamp (n - c).toNat D : ℕ)) = S c
    rw [Fin.coe_clamp]
    obtain h1 | h1 := le_total (n - c).toNat D
    · rw [min_eq_left h1, show (n : ℤ) - (n - c).toNat = c by omega]
    · rw [min_eq_right h1, hD _ le_rfl, hD _ (by omega)]
  · rw [F.slice_of_ge n h.le]
    change S ((n : ℤ) + (Fin.clamp (c - n).toNat E : ℕ)) = S c
    rw [Fin.coe_clamp]
    obtain h1 | h1 := le_total (c - n).toNat E
    · rw [min_eq_left h1, show (n : ℤ) + (c - n).toNat = c by omega]
    · rw [min_eq_right h1, hE _ le_rfl, hE _ (by omega)]

/-- **Every plane partition with the asymptotic Young diagrams `ν`, `l`, `mᵗ` is the plane partition of a two-sided
chain** for the steps `G`, `G'` of `ν` around the slice `n`, for some numbers `D` and `E` of steps. -/
theorem exists_toSkewPartition_eq (T : SkewPartition (legs ![ν, l, m.transpose])) :
    ∃ (D E : ℕ) (F : BiChain G G' l m D E), F.toSkewPartition hG = T := by
  obtain ⟨A, hA⟩ := T.toSliceChain.exists_left
  obtain ⟨B, hB⟩ := T.toSliceChain.exists_right
  obtain ⟨F, hF⟩ := exists_toSliceChain_eq (D := A + n) (E := B) hG T.toSliceChain
    (fun c hc => hA c (by omega)) (fun c hc => hB c (by omega))
  refine ⟨A + n, B, F, ?_⟩
  -- the two plane partitions have the same set of boxes
  have h : (F.toSkewPartition hG).toBoxSet = T.toBoxSet := by
    rw [toBoxSet_toSkewPartition, hF, SkewPartition.boxSet_toSliceChain]
  exact le_antisymm (SkewPartition.le_iff_toBoxSet.mpr h.le) (SkewPartition.le_iff_toBoxSet.mpr h.ge)

end BiChain

end W1Infinity
