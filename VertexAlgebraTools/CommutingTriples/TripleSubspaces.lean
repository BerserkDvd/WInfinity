module

public import VertexAlgebraTools.CommutingTriples.TripleDuality

/-!
# Counting invariant subspaces by injective maps

For an injective map the three source operators are determined
by the map, and its range is invariant. Conversely every choice
of coordinates on an invariant subspace gives one such map.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.Triples

open Module LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {U W : Type*} [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]

variable (Y : Rep K W)

/-- Invariance under each of the operators. -/
def Stable (S : Submodule K W) : Prop := ∀ i, ∀ w ∈ S, Y.act i w ∈ S

/-- Subspaces of the given dimension invariant under the triple. -/
abbrev Spaces (n : ℕ) := {S : Submodule K W // Stable Y S ∧ finrank K S = n}

/-- Frames that embed the source. -/
abbrev Injections (V : Type*) [AddCommGroup V] [Module K V] :=
  {F : Frame Y.act V // Function.Injective F.map}

variable {Y}

/-- An injective map determines the source triple. -/
theorem injection_ext {F G : Injections Y V} (h : F.val.map = G.val.map) : F = G := by
  apply Subtype.ext
  refine Frame.ext ?_ h
  apply Rep.ext
  funext i
  apply LinearMap.ext
  intro x
  apply F.property
  rw [F.val.intertwine, h, G.val.intertwine]

namespace Stable

variable {S : Submodule K W} (h : Stable Y S)

include h in
/-- The operators induced on an invariant subspace. -/
def restrict : Rep K S where
  act i := (Y.act i).restrict (h i)
  comm i j v := Subtype.ext (Y.comm i j v)
  nil i := by
    obtain ⟨n, hn⟩ := Y.nil i
    refine ⟨n, LinearMap.ext fun v => Subtype.ext ?_⟩
    have he := intertwine_power ((Y.act i).restrict (h i)) (Y.act i) S.subtype (fun _ => rfl) n v
    rw [hn] at he
    exact he

include h in
/-- A frame from coordinates on the invariant subspace. -/
def embed (e : V ≃ₗ[K] S) : Injections Y V :=
  ⟨{ source := h.restrict.move e.symm
     map := S.subtype.comp e.toLinearMap
     intertwine := fun i v => by
       change (e (e.symm (h.restrict.act i (e v)))).val = _
       rw [e.apply_symm_apply]
       rfl }, S.subtype_injective.comp e.injective⟩

include h in
/-- Its image is the prescribed space. -/
theorem embed_range (e : V ≃ₗ[K] S) : range (h.embed e).val.map = S := by
  ext w
  constructor
  · rintro ⟨v, rfl⟩
    exact (e v).property
  · intro hw
    refine ⟨e.symm ⟨w, hw⟩, ?_⟩
    exact congrArg Subtype.val (e.apply_symm_apply ⟨w, hw⟩)

end Stable

/-- Disjoint union over all invariant ranges. -/
def injectionEquiv :
    (Σ S : Spaces Y (finrank K V), V ≃ₗ[K] S.val) ≃ Injections Y V := by
  apply Equiv.ofBijective (fun a => a.1.property.1.embed a.2)
  constructor
  · rintro ⟨S, e⟩ ⟨T, f⟩ he
    have h : S = T := by
      apply Subtype.ext
      rw [← S.property.1.embed_range e, ← T.property.1.embed_range f]
      exact congrArg (fun F : Injections Y V => range F.val.map) he
    subst T
    have hf : e = f := by
      apply LinearEquiv.ext
      intro v
      exact Subtype.ext (congrArg (fun F : Injections Y V => F.val.map v) he)
    rw [hf]
  · intro F
    let e := LinearEquiv.ofInjective F.val.map F.property
    have hs : Stable Y (range F.val.map) := by
      rintro i _ ⟨v, rfl⟩
      exact ⟨_, F.val.intertwine i v⟩
    exact ⟨⟨⟨_, hs, e.finrank_eq.symm⟩, e⟩, injection_ext rfl⟩

/-- Removing the coordinates contributes the same factor for every invariant range. -/
theorem injections_card [FiniteDimensional K V] [FiniteDimensional K W] :
    Nat.card (Injections Y V) =
      Nat.card (Spaces Y (finrank K V)) * Nat.card (V ≃ₗ[K] V) := by
  rw [← Nat.card_prod, ← Nat.card_congr (injectionEquiv (Y := Y) (V := V))]
  apply Nat.card_congr
  apply Equiv.trans _ (Equiv.sigmaEquivProd _ _)
  apply Equiv.sigmaCongrRight
  intro S
  let e : S.val ≃ₗ[K] V := ofDimension (K := K) (A := S.val) (B := V) S.property.2
  exact {
    toFun := fun f => f.trans e
    invFun := fun g => g.trans e.symm
    left_inv := by intro f; ext; simp
    right_inv := by intro g; ext; simp }

end VertexAlgebraTools.Triples
