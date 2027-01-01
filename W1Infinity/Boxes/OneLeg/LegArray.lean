module

public import W1Infinity.Boxes.OneLeg.LegColumns
public import VertexAlgebraTools.PlanePartitions.ArrayVolume

/-!
# The array of column heights

Read the heights outside the leg after a half turn. Conversely, fill
each column up to the height in the array. Its volume counts the added
boxes since the columns are disjoint.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.LegColumns

open VertexAlgebraTools BoxSet Finset VertexAlgebraTools.ReversePlane

variable {i : Fin 3} {D : YoungDiagram} {p q : ℕ × ℕ} {b : Box} {n : ℕ}

/-- The half turn reverses both coordinate inequalities. -/
theorem turn_le (n : ℕ) (e : p ≤ q) : turn n q ≤ turn n p :=
  ⟨Nat.sub_le_sub_left e.1 _, Nat.sub_le_sub_left e.2 _⟩

open Classical in
/-- The array of heights of the columns inside the square. -/
def toArray (T : Extension i D) (n : ℕ) : RPP (rotate D n) where
  val x y := if Inside (rotate D n) x y then height T (turn n (x.toNat, y.toNat)) else 0
  property := by
    constructor
    · exact fun x y h => ite_eq_right h
    · intro x y h
      simp only [lower, ite_eq_left h]
      refine max_le ?_ ?_
      · split
        · exact height_anti T (turn_le _ ⟨Int.toNat_le_toNat (by omega), le_rfl⟩)
            (mem_rotate.mp h.2.2).2
        · exact Nat.zero_le _
      · split
        · exact height_anti T (turn_le _ ⟨le_rfl, Int.toNat_le_toNat (by omega)⟩)
            (mem_rotate.mp h.2.2).2
        · exact Nat.zero_le _

/-- An entry is the height above the opposite cell. -/
theorem entry_toArray (T : Extension i D) (hp : p ∈ rotate D n) :
    entry (toArray T n).val p = height T (turn n p) := by simp [entry, toArray, hp]

/-- Columns assembled from a reverse plane partition. -/
def columns (i : Fin 3) (v : RPP (rotate D n)) :=
  (rotate D n).cells.biUnion fun p => (range (entry v.val p)).image (pos i (turn n p))

variable (v : RPP (rotate D n))

/-- Membership is tested by the base coordinates and height. -/
theorem mem_columns :
    b ∈ columns i v ↔ base i b ∈ square n ∧ base i b ∉ D ∧ b i < entry v.val (turn n (base i b)) := by
  rw [columns, mem_biUnion]
  constructor
  · rintro ⟨p, hp, h⟩
    obtain ⟨z, hz, rfl⟩ := mem_image.mp h
    obtain ⟨hs, hd⟩ := mem_rotate.mp hp
    rw [base_pos, pos_axis, turn_turn hs]
    exact ⟨turn_mem hs, hd, mem_range.mp hz⟩
  · rintro ⟨hs, hd, hz⟩
    refine ⟨_, (turn_rotate hs).mpr hd, mem_image.mpr ⟨b i, mem_range.mpr hz, ?_⟩⟩
    rw [turn_turn hs, pos_base]

/-- Fill each column from zero up to the corresponding entry. -/
def ofArray (i : Fin 3) (v : RPP (rotate D n)) : Extension i D where
  added := columns i v
  notMem b h := fun e => ((mem_columns v).mp h).2.1 (mem_legs_oneLeg.mp e)
  isLowerSet := by
    intro b c hcb hb
    rcases hb with hb | hb
    · exact Or.inl ((legs (oneLeg i D)).isLowerSet hcb hb)
    obtain ⟨hs, _, hz⟩ := (mem_columns v).mp hb
    by_cases hc : base i c ∈ D
    · exact Or.inl (mem_legs_oneLeg.mpr hc)
    have e : base i c ≤ base i b := ⟨hcb _, hcb _⟩
    have hsc := mem_square.mpr ⟨e.1.trans_lt (mem_square.mp hs).1, e.2.trans_lt (mem_square.mp hs).2⟩
    exact Or.inr ((mem_columns v).mpr ⟨hsc, hc, lt_of_lt_of_le ((hcb i).trans_lt hz)
      (v.property.monotone ((turn_rotate hsc).mpr hc) (turn_le n e))⟩)

/-- The number of added boxes equals the volume of the array. -/
theorem size_ofArray (i : Fin 3) : (ofArray i v).size = volume v := by
  rw [volume_cells]
  change (columns i v).card = _
  rw [columns, card_biUnion]
  · exact sum_congr rfl fun p _ => by rw [card_image_of_injective _ (pos_inj ..), card_range]
  · intro p hp q hq hne
    refine disjoint_left.mpr ?_
    intro b hb hc
    obtain ⟨x, _, rfl⟩ := mem_image.mp hb
    obtain ⟨y, _, e⟩ := mem_image.mp hc
    have he := congrArg (base i) e
    rw [base_pos, base_pos] at he
    exact hne (by rw [← turn_turn (mem_rotate.mp hp).1, ← he, turn_turn (mem_rotate.mp hq).1])

/-- Reading the filled columns recovers the array. -/
theorem to_of (i : Fin 3) : toArray (ofArray i v) n = v := by
  refine Subtype.ext (funext fun x => funext fun y => ?_)
  by_cases e : Inside (rotate D n) x y
  · obtain ⟨hx, hy, hp⟩ := e
    rw [← Int.toNat_of_nonneg hx, ← Int.toNat_of_nonneg hy]
    change entry _ (x.toNat, y.toNat) = entry _ (x.toNat, y.toNat)
    rw [entry_toArray _ hp]
    obtain ⟨hs, hd⟩ := mem_rotate.mp hp
    refine eq_of_forall_lt_iff fun k => ?_
    rw [lt_height]
    change pos i _ k ∈ columns i v ↔ _
    rw [mem_columns, base_pos, pos_axis, turn_turn hs, and_iff_right (turn_mem hs), and_iff_right hd]
  · rw [(toArray _ _).property.outside _ _ e, v.property.outside _ _ e]

/-- A margin as large as the extension suffices to recover all columns. -/
theorem of_to (T : Extension i D) (hn : T.size ≤ n) (hd : Fits D (n-T.size)) :
    ofArray i (toArray T n) = T := by
  apply SkewPartition.ext
  ext b
  change b ∈ columns _ _ ↔ _
  rw [mem_columns]
  constructor
  · rintro ⟨hs, ho, h⟩
    rw [entry_toArray _ ((turn_rotate hs).mpr ho), turn_turn hs, lt_height, pos_base] at h
    exact h
  · intro h
    have hs := bounded T h hn hd
    have ho := outside T h
    refine ⟨hs, ho, ?_⟩
    rw [entry_toArray _ ((turn_rotate hs).mpr ho), turn_turn hs, lt_height, pos_base]
    exact h

/-- In any fixed weight, a square with enough margin suffices. -/
def equiv (i : Fin 3) {d : ℕ} (hd : d ≤ n) (hf : Fits D (n-d)) :
    {T : Extension i D // T.size = d} ≃ {t : RPP (rotate D n) // volume t = d} where
  toFun T := ⟨toArray T.val n, by
    rw [← size_ofArray _ i, of_to _ (by rwa [T.property]) (by rwa [T.property]), T.property]⟩
  invFun v := ⟨ofArray i v.val, by rw [size_ofArray, v.property]⟩
  left_inv T := Subtype.ext (of_to _ (by rwa [T.property]) (by rwa [T.property]))
  right_inv v := Subtype.ext (to_of _ i)

end W1Infinity.LegColumns
