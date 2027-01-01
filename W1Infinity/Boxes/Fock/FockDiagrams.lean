module

public import W1Infinity.Boxes.Induction.PositionBasis
public import W1Infinity.Boxes.Legs.LegValues

/-!
# Young diagrams as the one-boson states

At the level of a single boson of kind i, all allowed boxes have
coordinate zero along i. Projection to the other two coordinates
identifies the basis with Young diagrams.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools

variable {K : Type*} [Field K] [Algebra ℚ K] {a b z : K} {i : Fin 3}

/-- The box at a specified cell of the plane perpendicular to i. -/
def layerCell (i : Fin 3) (x : ℕ × ℕ) : Box := (boxEquiv i).symm (0, x)

/-- The layer embedding has height zero and retains both transverse coordinates. -/
theorem layerCell_proj (i : Fin 3) (x : ℕ × ℕ) : boxEquiv i (layerCell i x) = (0, x) :=
  (boxEquiv i).apply_symm_apply _

/-- The distinguished coordinate is zero. -/
theorem layerCell_zero (i : Fin 3) (x : ℕ × ℕ) : layerCell i x i = 0 :=
  congrArg Prod.fst (layerCell_proj i x)

/-- A layer cell belongs to the unit prism precisely over the diagram. -/
theorem layerCell_mem (i : Fin 3) (x : ℕ × ℕ) (D : YoungDiagram) :
    layerCell i x ∈ (prism i 1 D).boxes ↔ x ∈ D := by
  rw [mem_prism]
  change (boxEquiv i (layerCell i x)).1 < 1 ∧ (boxEquiv i (layerCell i x)).2 ∈ D ↔ _
  rw [layerCell_proj]
  exact and_iff_right (by decide : (0:ℕ) < 1)

private theorem layerCell_mono (i : Fin 3) : Monotone (layerCell i) := by
  intro x y h j
  simp only [layerCell, boxEquiv, Equiv.coe_fn_symm_mk]
  split
  · exact le_rfl
  · split
    · exact h.1
    · exact h.2

/-- Distinct cells give distinct boxes. -/
theorem layerCell_injective (i : Fin 3) : Function.Injective (layerCell i) := by
  intro x y h
  exact congrArg Prod.snd ((layerCell_proj i x).symm.trans
    ((congrArg (boxEquiv i) h).trans (layerCell_proj i y)))

/-- Cross section at coordinate zero. -/
def baseDiagram (i : Fin 3) (T : SkewPartition ∅) : YoungDiagram where
  cells := T.added.preimage (layerCell i) (layerCell_injective i).injOn
  isLowerSet x y hy hx := by
    have e (p) := Finset.mem_preimage (s := T.added) (hf := (layerCell_injective i).injOn) (x := p)
    exact (e y).mpr ((T.isLowerSet (layerCell_mono i hy) (.inr ((e x).mp hx))).resolve_left fun h => h.elim)

/-- Membership in the base diagram is detected in the first layer. -/
theorem mem_baseDiagram (i : Fin 3) (T : SkewPartition ∅) (x : ℕ × ℕ) :
    x ∈ baseDiagram i T ↔ layerCell i x ∈ T.added :=
  Finset.mem_preimage (hf := (layerCell_injective i).injOn)

variable (hab : LinearIndependent ℚ ![a, b])
  (hz : sigma₃ a b * z + boxWeight a b (Pi.single i 1) = 0)

include hab hz

/-- The one-boson level is the constraint of having only one layer. -/
theorem one_layer_iff (T : SkewPartition ∅) :
    (∀ c ∈ T.added, sigma₃ a b * z + boxWeight a b c ≠ 0) ↔ ∀ c ∈ T.added, c i = 0 := by
  constructor
  · intro h c hc
    by_contra hn
    have hle : Pi.single i 1 ≤ c := by
      intro j
      by_cases hj : j = i
      · simpa [hj] using Nat.one_le_iff_ne_zero.mpr hn
      · simp [hj]
    exact h _ ((T.isLowerSet hle (.inr hc)).resolve_left fun he => he.elim) hz
  · intro h c hc he
    obtain ⟨k, hk⟩ := (boxWeight_eq_iff hab).mp (add_left_cancel (he.trans hz.symm))
    have hi := hk i
    rw [h c hc, Pi.single_eq_same] at hi
    have hj := hk (i+1)
    rw [Pi.single_eq_of_ne (by simp [BoxSet.fin_three_add i])] at hj
    omega

/-- One layer over the given diagram, with the required level constraint. -/
def oneLayer (D : YoungDiagram) : SkewStates ∅ a b z :=
  ⟨(prism i 1 D).toSkew, (one_layer_iff hab hz _).mpr fun _ hc =>
    Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (mem_prism.mp hc).1)⟩

/-- The one-boson states are ordinary Young diagrams. -/
def layerEquiv : YoungDiagram ≃ SkewStates ∅ a b z where
  toFun := oneLayer hab hz
  invFun T := baseDiagram i T.val
  left_inv D := by
    ext x
    exact (mem_baseDiagram i _ x).trans (layerCell_mem i x D)
  right_inv T := by
    apply Subtype.ext
    apply SkewPartition.ext
    ext c
    change c ∈ (prism i 1 (baseDiagram i T.val)).boxes ↔ _
    rw [mem_prism, mem_baseDiagram]
    have he (hc : c i = 0) : layerCell i (c (i+1), c (i+2)) = c := by
      apply (boxEquiv i).injective
      rw [layerCell_proj]
      exact Prod.ext hc.symm rfl
    constructor
    · rintro ⟨h, hc⟩
      rwa [he (by omega)] at hc
    · intro hc
      have h := (one_layer_iff hab hz _).mp T.2 c hc
      rwa [he h, h, and_iff_right (by decide : 0 < 1)]

end W1Infinity
