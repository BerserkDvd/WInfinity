module

public import W1Infinity.Yangian.Cuts.TriangularChart

/-!
# Ordering the mixed basis at the cut

Keep the negative order, with all negative labels before all nonnegative
labels. The order on the nonnegative part is arbitrary.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.Shifted.PBW

open VertexAlgebraTools AffineYangian

variable (r : ℕ × ℕ → ℕ × ℕ → Prop)

/-- Order the two blocks separately. -/
def block : ℕ × ℤ → ℕ × ℤ → Prop
  | (i, .ofNat m), (j, .ofNat n) => r (i, m) (j, n)
  | (_, .ofNat _), (_, .negSucc _) => False
  | (_, .negSucc _), (_, .ofNat _) => True
  | (i, .negSucc m), (j, .negSucc n) => lowerOrder (i, m) (j, n)

instance [Std.Total r] : Std.Total (block r) := ⟨by
  rintro ⟨i, m | m⟩ ⟨j, n | n⟩
  · exact Std.Total.total (r := r) _ _
  · exact Or.inr trivial
  · exact Or.inl trivial
  · exact Std.Total.total (r := lowerOrder) _ _⟩

instance [Std.Antisymm r] : Std.Antisymm (block r) := ⟨by
  rintro ⟨i, m | m⟩ ⟨j, n | n⟩ h k
  · exact congrArg above (antisymm (r := r) h k)
  · exact False.elim h
  · exact False.elim k
  · exact congrArg below (antisymm (r := lowerOrder) h k)⟩

instance [IsTrans _ r] : IsTrans _ (block r) := ⟨by
  rintro ⟨i, m | m⟩ ⟨j, n | n⟩ ⟨k, l | l⟩ h g <;> simp only [block] at *
  · exact trans_of r h g
  · exact trans_of lowerOrder h g⟩

/-- Concatenate the negative and nonnegative parts in the mixed order. -/
def joinLists (i : OrderedWord lowerOrder × OrderedWord r) : OrderedWord (block r) :=
  ⟨i.1.val.map below ++ i.2.val.map above, by
    refine List.pairwise_append.mpr ⟨List.pairwise_map.mpr ?_, List.pairwise_map.mpr ?_, ?_⟩
    · exact i.1.property
    · exact i.2.property
    intro x hx y hy
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hy
    exact trivial⟩

private def negPart : ℕ × ℤ → Option (ℕ × ℕ)
  | (n, .negSucc j) => some (n, j)
  | _ => none

private def posPart : ℕ × ℤ → Option (ℕ × ℕ)
  | (n, .ofNat j) => some (n, j)
  | _ => none

/-- Concatenating at the cut determines both input words. -/
theorem join_injective : Function.Injective (joinLists r) := by
  have h₁ (i : OrderedWord lowerOrder × OrderedWord r) :
      (joinLists r i).val.filterMap negPart = i.1.val := by
    rw [joinLists, List.filterMap_append, List.filterMap_map, List.filterMap_map]
    change i.1.val.filterMap some ++ i.2.val.filterMap (fun _ => none) = _
    simp
  have h₂ (i : OrderedWord lowerOrder × OrderedWord r) :
      (joinLists r i).val.filterMap posPart = i.2.val := by
    rw [joinLists, List.filterMap_append, List.filterMap_map, List.filterMap_map]
    change i.1.val.filterMap (fun _ => none) ++ i.2.val.filterMap some = _
    simp
  intro i j h
  exact Prod.ext (Subtype.ext (by rw [← h₁, ← h₁ j, h])) (Subtype.ext (by rw [← h₂, ← h₂ j, h]))

/-- Every ordered word can be cut at exponent zero. -/
theorem join_surjective : Function.Surjective (joinLists r) := by
  rintro ⟨l, hl⟩
  induction l with
  | nil => exact ⟨(⟨[], by simp⟩, ⟨[], by simp⟩), rfl⟩
  | cons x l ih =>
    rcases x with ⟨n, m | m⟩
    · have h : (n, Int.ofNat m) :: l ∈ Set.range (List.map above) := by
        rw [Set.range_list_map]
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨(n, m), rfl⟩
        have ht := (List.pairwise_cons.mp hl).1 y hy
        rcases y with ⟨k, j | j⟩
        · exact ⟨(k, j), rfl⟩
        exact False.elim ht
      obtain ⟨w, hw⟩ := h
      have hq : (w.map above).Pairwise (block r) := hw.symm ▸ hl
      have hp := List.pairwise_map.mp hq
      exact ⟨(⟨[], by simp⟩, ⟨w, hp⟩), Subtype.ext hw⟩
    · obtain ⟨⟨u, v⟩, hv⟩ := ih (List.pairwise_cons.mp hl).2
      have he : u.val.map below ++ v.val.map above = l := congrArg Subtype.val hv
      have hp : ((n, m) :: u.val).Pairwise lowerOrder := by
        refine List.pairwise_cons.mpr ⟨fun y hy => ?_, u.property⟩
        apply (List.pairwise_cons.mp hl).1 (below y)
        rw [← he]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨_, hy, rfl⟩)
      exact ⟨(⟨_, hp⟩, v), Subtype.ext (congrArg (List.cons (n, Int.negSucc m)) he)⟩

/-- A full index consists of the negative letters and a shifted index. -/
def cutIndex : (((ℕ × ℕ) →₀ ℕ) × ℕ × OrderedWord r) ≃ (ℕ × OrderedWord (block r)) :=
  (Equiv.prodCongr lowerLetters (Equiv.refl _)).trans
    ((Equiv.prodAssoc _ _ _).symm.trans
      ((Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.refl _)).trans
        ((Equiv.prodAssoc _ _ _).trans
          (Equiv.prodCongr (Equiv.refl _) (Equiv.ofBijective (joinLists r)
            ⟨join_injective r, join_surjective r⟩)))))

variable {R : Type*} [CommRing R] [Algebra ℚ R] (s p : R)

/-- The ordered words of the nonnegative chart. -/
def chartProduct (i : OrderedWord r) : shifted s p := (i.val.map (chartLetter s p)).prod

/-- A power of the central generator and an ordered chart word. -/
def chartPower (i : ℕ × OrderedWord r) : shifted s p :=
  (centralLetter s p)^i.1 * chartProduct r s p i.2

/-- Splitting the ordered word at the cut separates the two families of letters. -/
theorem familyWord_cut (m : (ℕ × ℕ) →₀ ℕ) (i : ℕ × OrderedWord r) :
    familyWord s p true (cutIndex r (m, i)) = lowerWord s p m * (chartPower r s p i : AffineYangian s p) := by
  have hn : family s p true ∘ below = loopMode s p ∘ below := by
    funext j
    simp [family, below]
  have hp : family s p true ∘ above = (shifted s p).val ∘ chartLetter s p := by
    funext j
    simp [family, above, chartLetter]
  change (-psi s p 0)^i.1 * (((lowerLetters m).val.map below ++ i.2.val.map above).map
    (family s p true)).prod = lowerWord s p m * (shifted s p).val (chartPower r s p i)
  rw [List.map_append, List.prod_append, List.map_map, List.map_map, hn, hp, chartPower, map_mul, map_pow,
    chartProduct, map_list_prod, List.map_map, ← mul_assoc, ← mul_assoc]
  have hc : Commute (lowerWord s p m) (psi s p 0) := psi_zero_comm _
  change (-psi s p 0)^i.1 * lowerWord s p m * _ = lowerWord s p m * (-psi s p 0)^i.1 * _
  rw [(hc.neg_right.pow_right i.1).eq]

end W1Infinity.Yangian.Shifted.PBW
