module

public import W1Infinity.Boxes.Octants.OctantChart

/-!
# Flags and invariant families

Take the image at each point and extend by zero to every other tag.
For the inverse take the preimage inside each upper space. Rank-nullity
and the finite-total rule show that the two sizes agree.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.Octant

open Triples
open scoped Classical

variable {K G : Type*} [Field K] {H : Type*} [Fintype G] {D : Triples.System K G H}
  (w : D.Grading (Option (Fin 3))) {n m : ℕ}
open Module

variable {S : Submodule K (D.arrays m)} {F : Degree → Submodule K (G → K)}
variable {V : Type*} [AddCommGroup V] [Module K V]

variable {w} {A B : Point → Submodule K V} (J : Chart w A B)

namespace Chart

/-- Extend the family of images by zero on the other tags. -/
def push (L : Point → Submodule K V) (d : Degree) : Submodule K (G → K) :=
  if d none = 0 then (L (point d)).map (J.linear (point d)) else ⊥

/-- At the specified degree we read exactly the image. -/
theorem push_rev (L : Point → Submodule K V) (p : Point) :
    J.push L (rev p) = (L p).map (J.linear p) := by
  unfold push
  rw [ite_eq_left (show rev p none = 0 from rfl), point_rev]

/-- Increasing families give invariant images. -/
theorem invariant (L : Flags A B n) : Invariant w (J.push L.val) := by
  constructor
  · intro d x hx
    by_cases hd : d none = 0
    · obtain ⟨p, rfl⟩ : d ∈ Set.range rev := ⟨_, rev_point hd⟩
      rw [J.push_rev] at hx
      exact (J.image p x).mpr (Submodule.map_mono (L.property.2.1 p).2 hx)
    · rw [push, ite_eq_right hd, Submodule.mem_bot] at hx
      subst x
      exact ⟨fun _ _ => rfl, by simp⟩
  · intro d e he x hx
    by_cases hd : e none = 0
    · have hd' := ((reaches_iff.mp he).1.trans hd)
      obtain ⟨p, rfl⟩ : e ∈ Set.range rev := ⟨_, rev_point hd⟩
      obtain ⟨q, rfl⟩ : d ∈ Set.range rev := ⟨_, rev_point hd'⟩
      rw [J.push_rev] at hx ⊢
      obtain ⟨v, hv, rfl⟩ := hx
      have h := reaches_rev.mp he
      exact ⟨v, L.property.1 h hv, (J.restrict h v ((L.property.2.1 p).2 hv)).symm⟩
    · rw [push, ite_eq_right hd, Submodule.mem_bot] at hx
      rw [hx, map_zero]
      exact zero_mem _

/-- Preimages inside the upper spaces are increasing and contain the kernels. -/
theorem pull_bounds (S : Slice w 0 n) :
    Monotone (fun p => J.pull p (S.val (rev p))) ∧
    ∀ p, B p ≤ J.pull p (S.val (rev p)) ∧ J.pull p (S.val (rev p)) ≤ A p := by
  constructor
  · intro p q h x hx
    have he := S.property.1.lower (reaches_rev.mpr h) _ hx.2
    rw [J.restrict h _ hx.1] at he
    exact ⟨J.mono h hx.1, he⟩
  · intro p
    refine ⟨fun x hx => ⟨J.le p hx, ?_⟩, inf_le_left⟩
    change J.linear p x ∈ S.val (rev p)
    rw [(J.kernel p _ (J.le p hx)).mpr hx]
    exact zero_mem _

/-- Taking preimages and extending the images recovers the whole slice. -/
theorem push_pull (S : Slice w 0 n) : J.push (fun p => J.pull p (S.val (rev p))) = S.val := by
  funext d
  by_cases hd : d none = 0
  · obtain ⟨p, rfl⟩ : d ∈ Set.range rev := ⟨_, rev_point hd⟩
    rw [J.push_rev]
    apply le_antisymm
    · rintro _ ⟨v, hv, rfl⟩
      exact hv.2
    · intro x hx
      obtain ⟨v, hv, rfl⟩ := (J.image p x).mp (S.property.1.valid _ _ hx)
      exact ⟨v, ⟨hv, hx⟩, rfl⟩
  · rw [push, ite_eq_right hd]
    exact (Classical.byContradiction fun hn => hd (S.property.2.2 d hn)).symm

variable [FiniteDimensional K V]

/-- The image dimensions are exactly the multiplicities of the flag. -/
theorem total {L : Point → Submodule K V} (h : ∀ p, B p ≤ L p ∧ L p ≤ A p) :
    FiniteTotal (fun p => finrank K (L p) - finrank K (B p)) n ↔
      FiniteTotal (fun d => finrank K (J.push L d)) n := by
  have he (p : Point) : finrank K (J.push L (rev p)) = finrank K (L p) - finrank K (B p) := by
    rw [J.push_rev, J.rank p (h p)]
  have hz (d : Degree) (hd : d ∉ Set.range rev) : finrank K (J.push L d) = 0 := by
    apply Submodule.finrank_eq_zero.mpr
    exact ite_eq_right (fun h => hd ⟨_, rev_point h⟩)
  constructor
  · exact fun ht => ht.extend rev_injective he hz
  · intro ht
    obtain ⟨m, hm⟩ := ht.restrict rev_injective (fun p => (he p).symm.le)
    exact (hm.extend rev_injective he hz).unique ht ▸ hm

/-- The equivalence with the invariant families on the tag zero slice. -/
def equiv (n : ℕ) : Flags A B n ≃ Slice w 0 n where
  toFun L := ⟨J.push L.val, J.invariant L, (J.total L.property.2.1).mp L.property.2.2,
    fun d hd => Classical.byContradiction fun h => hd (ite_eq_right h)⟩
  invFun S := ⟨_, (J.pull_bounds S).1, (J.pull_bounds S).2, by
    apply (J.total (J.pull_bounds S).2).mpr
    rw [J.push_pull]
    exact S.property.2.1⟩
  left_inv L := by
    apply Subtype.ext
    funext p
    change J.pull p (J.push L.val (rev p)) = _
    rw [J.push_rev, J.pull_map p (L.property.2.1 p)]
  right_inv S := Subtype.ext (J.push_pull S)

end Chart

end VertexAlgebraTools.Octant
