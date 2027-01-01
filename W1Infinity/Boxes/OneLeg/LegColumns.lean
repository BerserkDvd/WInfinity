module

public import W1Infinity.Boxes.Legs.LegValues
public import VertexAlgebraTools.PlanePartitions.RotatedComplement

/-!
# Columns outside a leg

Each added column is an initial interval. A column reaching the far
side of a square would force an entire row or column of added boxes
in the margin between the leg and the side.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.LegColumns

open VertexAlgebraTools BoxSet Finset VertexAlgebraTools.ReversePlane

/-- Finite extensions of one leg. -/
abbrev Extension (i : Fin 3) (D : YoungDiagram) := SkewPartition (legs (oneLeg i D))

/-- Transverse coordinates. -/
def base (i : Fin 3) (b : Box) := (b (i+1), b (i+2))

/-- The box at height z over p. -/
def pos (i : Fin 3) (p : ℕ × ℕ) (z : ℕ) := (boxEquiv i).symm (z, p)

variable {i : Fin 3} {D : YoungDiagram} {p q : ℕ × ℕ} {b : Box} {n z : ℕ}

/-- The base of a box built over a cell is that cell. -/
@[simp] theorem base_pos (i : Fin 3) (p : ℕ × ℕ) (z : ℕ) : base i (pos i p z) = p :=
  congrArg Prod.snd ((boxEquiv i).apply_symm_apply (z, p))

/-- The distinguished coordinate is the chosen height. -/
@[simp] theorem pos_axis (i : Fin 3) (p : ℕ × ℕ) (z : ℕ) : pos i p z i = z :=
  congrArg Prod.fst ((boxEquiv i).apply_symm_apply (z, p))

/-- Rebuilding a box from its coordinates recovers it. -/
@[simp] theorem pos_base (i : Fin 3) (b : Box) : pos i (base i b) (b i) = b :=
  (boxEquiv i).symm_apply_apply b

/-- Comparing the axis and the base compares the boxes. -/
theorem le_box {c : Box} (hz : c i ≤ b i) (hp : base i c ≤ base i b) : c ≤ b :=
  (forall_fin_three i).mpr ⟨hz, hp.1, hp.2⟩

/-- Heights distinguish the boxes in each column. -/
theorem pos_inj (i : Fin 3) (p : ℕ × ℕ) : Function.Injective (pos i p) := by
  intro x y e
  simpa using congrFun e i

variable (T : Extension i D)

/-- Number of boxes added over a pair of transverse coordinates. -/
def height (p : ℕ × ℕ) := (T.added.filter fun b => base i b = p).card

/-- Every added box projects outside the leg. -/
theorem outside (h : b ∈ T.added) : base i b ∉ D :=
  fun e => T.notMem b h (mem_legs_oneLeg.mpr e)

/-- Every smaller box outside the leg is also added. -/
theorem below (h : b ∈ T.added) (hp : p ≤ base i b) (hd : p ∉ D) (hz : z ≤ b i) :
    pos i p z ∈ T.added := by
  have e := T.isLowerSet (le_box (i := i) (by simpa using hz) (by simpa using hp) :
      pos i p z ≤ b) (Or.inr h)
  exact e.resolve_left (fun u => hd (by simpa using
    (show base i (pos i p z) ∈ D from mem_legs_oneLeg.mp u)))

/-- Each column is the initial interval of its stated height. -/
theorem lt_height : z < height T p ↔ pos i p z ∈ T.added := by
  constructor
  · intro h
    by_contra he
    have hs : (T.added.filter fun x => base i x = p) ⊆ (range z).image (pos i p) := by
      intro x hx
      obtain ⟨hb, rfl⟩ := mem_filter.mp hx
      exact mem_image.mpr ⟨x i, mem_range.mpr (lt_of_not_ge fun hz =>
        he (below T hb le_rfl (outside T hb) hz)), pos_base i x⟩
    exact h.not_ge ((card_le_card hs).trans (card_image_le.trans (card_range z).le))
  · intro h
    have hd := outside T h
    rw [base_pos] at hd
    have hs : (range (z+1)).image (pos i p) ⊆ (T.added.filter fun x => base i x = p) := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
      exact mem_filter.mpr ⟨below T h (by simp) hd (by simpa using mem_range.mp hj), base_pos ..⟩
    have e := card_le_card hs
    rw [card_image_of_injective _ (pos_inj i p), card_range] at e
    exact e

/-- Column heights weakly decrease away from the leg. -/
theorem height_anti (hp : p ≤ q) (hd : p ∉ D) : height T q ≤ height T p := by
  refine le_of_forall_lt fun j hj => (lt_height T).mpr ?_
  exact below T ((lt_height T).mp hj) (by simpa using hp) hd (by simp)

/-- A row of more distinct forced columns than added boxes is impossible. -/
theorem margin (hb : b ∈ T.added) (f : ℕ → ℕ × ℕ) (hf : Function.Injective f)
    (hl : ∀ k ≤ T.size, f k ≤ base i b) (hd : ∀ k, f k ∉ D) : False := by
  let g := fun k => pos i (f k) 0
  have hg : Function.Injective g := by
    intro x y e
    exact hf (by simpa [g] using congrArg (base i) e)
  have hs : (range (T.size+1)).image g ⊆ T.added := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
    exact below T hb (hl k (Nat.le_of_lt_succ (mem_range.mp hk))) (hd k) (Nat.zero_le _)
  have e := card_le_card hs
  rw [card_image_of_injective _ hg, card_range] at e
  exact Nat.not_succ_le_self T.size e

/-- Every added box fits inside the square with the prescribed margin. -/
theorem bounded (hb : b ∈ T.added) (hn : T.size ≤ n) (hd : Fits D (n-T.size)) :
    base i b ∈ square n := by
  rw [mem_square]
  constructor
  · by_contra! e
    refine margin T hb (fun k => (n-T.size+k, (base i b).2))
      (fun x y h => Nat.add_left_cancel (congrArg Prod.fst h)) (fun k hk => ⟨?_, le_rfl⟩) ?_
    · dsimp
      omega
    · intro k hk
      have := (hd _ _ hk).1
      omega
  · by_contra! e
    refine margin T hb (fun k => ((base i b).1, n-T.size+k))
      (fun x y h => Nat.add_left_cancel (congrArg Prod.snd h)) (fun k hk => ⟨le_rfl, ?_⟩) ?_
    · dsimp
      omega
    · intro k hk
      have := (hd _ _ hk).2
      omega

end W1Infinity.LegColumns
