module

public import VertexAlgebraTools.CommutingTriples.TripleRows
public import VertexAlgebraTools.CommutingTriples.TripleFrame
public import Mathlib.LinearAlgebra.Prod

/-!
# Block form along a subspace of the common kernel

In coordinates on a space and a complement, the source operators
are block upper triangular with zero first column. Only the lower
right blocks enter the condition on the map to the target.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.Triples

open Module LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {U W : Type*} [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]

variable {Y : Fin 3 → Module.End K W}

/-- Iterate an intertwining equation. -/
theorem intertwine_power (A : Module.End K V) (B : Module.End K U) (f : V →ₗ[K] U)
    (h : ∀ v, f (A v) = B (f v)) (n : ℕ) (v : V) : f ((A^n) v) = (B^n) (f v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ']
    exact (h _).trans (congrArg B ih)

/-- A frame killing the first summand, with the source trivial there. -/
abbrev Above (Y : Fin 3 → Module.End K W) (U V : Type*) [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] :=
  {F : Frame Y (U × V) // ∀ u, (u, 0) ∈ F.common}

namespace Above

variable (F : Above Y U V)

/-- Dropping the first coordinate does not change any image. -/
theorem act_snd (i) (p : U × V) : F.val.source.act i (0, p.2) = F.val.source.act i p := by
  have h := ((F.val.mem_common _).mp (F.property p.1)).2 i
  rw [← zero_add (F.val.source.act i (0, p.2)), ← h, ← map_add]
  simp

/-- The same reduction holds for the intertwining map. -/
theorem map_snd (p : U × V) : F.val.map (0, p.2) = F.val.map p := by
  have h := ((F.val.mem_common _).mp (F.property p.1)).1
  rw [← zero_add (F.val.map (0, p.2)), ← h, ← map_add]
  simp

/-- The lower right operator. -/
def lower (i : Fin 3) : Module.End K V :=
  (LinearMap.snd K U V).comp ((F.val.source.act i).comp (LinearMap.inr K U V))

/-- The projection intertwines the original operator and its lower right block. -/
theorem lower_snd (i) (p : U × V) : F.lower i p.2 = (F.val.source.act i p).2 :=
  congrArg Prod.snd (F.act_snd i p)

/-- The triple on the quotient. -/
def bottom : Rep K V where
  act := F.lower
  comm i j v := by
    change (F.val.source.act i (0, (F.val.source.act j (0, v)).2)).2 =
      (F.val.source.act j (0, (F.val.source.act i (0, v)).2)).2
    rw [F.act_snd, F.act_snd, F.val.source.comm]
  nil i := by
    obtain ⟨n, hn⟩ := F.val.source.nil i
    refine ⟨n, LinearMap.ext fun v => ?_⟩
    have h := intertwine_power _ _ (LinearMap.snd K U V) (fun p => (F.lower_snd i p).symm) n (0, v)
    rw [hn] at h
    exact h.symm

/-- Extract the two nonzero blocks and the map from the quotient. -/
def split : Σ D : Rep K V, Rows D U × Maps D.act Y :=
  ⟨F.bottom, ⟨fun i => (LinearMap.fst K U V).comp ((F.val.source.act i).comp (LinearMap.inr K U V)), by
    intro i j v
    change (F.val.source.act i (0, (F.val.source.act j (0, v)).2)).1 =
      (F.val.source.act j (0, (F.val.source.act i (0, v)).2)).1
    rw [F.act_snd, F.act_snd, F.val.source.comm]⟩,
    ⟨F.val.map.comp (LinearMap.inr K U V), by
      intro i v
      change F.val.map (0, (F.val.source.act i (0, v)).2) = _
      rw [F.map_snd, F.val.intertwine]
      rfl⟩⟩

end Above

namespace Rows

variable {D : Rep K V} (b : Rows D U)

/-- The block endomorphism with zero first column. -/
def block (i : Fin 3) : Module.End K (U × V) := ((b.val i).prod (D.act i)).comp (LinearMap.snd K U V)

/-- Nilpotence of a lower right block suffices, with at most one more step. -/
theorem block_nil (i) : IsNilpotent (b.block i) := by
  obtain ⟨n, hn⟩ := D.nil i
  refine ⟨n+1, LinearMap.ext fun p => ?_⟩
  have h := intertwine_power (b.block i) (D.act i) (LinearMap.snd K U V) (fun _ => rfl) n p
  rw [hn] at h
  rw [pow_succ']
  change (b.val i (((b.block i)^n) p).2, D.act i (((b.block i)^n) p).2) = (0, 0)
  rw [show (((b.block i)^n) p).2 = 0 from h, map_zero, map_zero]

/-- Assemble the extension and its intertwiner. -/
def join (f : Maps D.act Y) : Above Y U V := by
  let X : Rep K (U × V) := {
    act := b.block
    comm := fun i j p => Prod.ext (b.property i j p.2) (D.comm i j p.2)
    nil := b.block_nil }
  let F : Frame Y (U × V) := {
    source := X
    map := f.val.comp (LinearMap.snd K U V)
    intertwine := fun i p => f.property i p.2 }
  refine ⟨F, fun u => (F.mem_common _).mpr ⟨map_zero f.val, fun i => ?_⟩⟩
  exact Prod.ext (map_zero (b.val i)) (map_zero (D.act i))

end Rows

/-- The block coordinates are independent once the quotient triple is fixed. -/
def blockEquiv : Above Y U V ≃ (Σ D : Rep K V, Rows D U × Maps D.act Y) where
  toFun := Above.split
  invFun x := x.2.1.join x.2.2
  left_inv F := by
    apply Subtype.ext
    apply Frame.ext
    · apply Rep.ext
      funext i
      apply LinearMap.ext
      intro p
      exact F.act_snd i p
    · apply LinearMap.ext
      intro p
      exact F.map_snd p
  right_inv := by rintro ⟨D, ⟨b, hb⟩, ⟨f, hf⟩⟩; rfl

end VertexAlgebraTools.Triples
