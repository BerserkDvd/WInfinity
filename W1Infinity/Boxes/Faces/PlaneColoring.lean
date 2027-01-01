module

public import W1Infinity.Boxes.Faces.PlaneRealization

/-!
# Line colorings classify plane flags

Recover the pattern from the dimensions, then recover each
label by evaluating at any site of the corresponding component.
Forced components need no color choice.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.Plane

open Octant Module
open scoped Classical

variable {N M : Point → Fin 3 → Prop} {n : ℕ} {K : Type*} [Field K]

/-- The subspaces read from a decoration recover both its dimensions and its line values. -/
theorem make_injective :
    Function.Injective (fun D : Decorated N M K n => make D.1 D.2) := by
  rintro ⟨d, l⟩ ⟨e, k⟩ h
  have he : realize d l = realize e k := congrArg (fun x : Bounded N M K n => x.val) h
  have hd : d = e := by
    apply Subtype.ext
    funext p
    rw [← rank_realize d l, he, rank_realize]
  subst e
  have hl : l = k := by
    apply Subtype.ext
    funext c
    induction c using Quot.ind with
    | mk x =>
      apply Subtype.ext
      exact (realize_one d l x.property).symm.trans
        ((congrFun he x.val).trans (realize_one d k x.property))
  rw [hl]

/-- The zero space, the recorded line and the whole plane exhaust all possibilities. -/
theorem make_read (L : Bounded N M K n) : make (read L).1 (read L).2 = L := by
  apply Subtype.ext
  funext p
  let d := (read L).1
  let l := (read L).2
  change realize d l p = L.val p
  have hh : d.val p = finrank K (L.val p) := rfl
  have := d.property.bound p
  rcases (show d.val p = 0 ∨ d.val p = 1 ∨ d.val p = 2 by omega) with h|h|h
  · rw [realize_zero d l h, Submodule.finrank_eq_zero.mp (hh.symm.trans h)]
  · exact realize_one d l h
  · rw [realize_two d l h]
    exact (eq_plane K (in_plane L p) (hh.symm.trans h)).symm

/-- A line-valued coloring of the free components is exactly a plane flag. -/
def coloring (N M : Point → Fin 3 → Prop) (K : Type*) [Field K] (n : ℕ) :
    Bounded N M K n ≃ Colored N M (Line K) n :=
  (Equiv.ofBijective (fun D : Decorated N M K n => make D.1 D.2)
    ⟨make_injective, fun L => ⟨read L, make_read L⟩⟩).symm.trans (Equiv.sigmaCongrRight (freeEquiv K))

end VertexAlgebraTools.Plane
