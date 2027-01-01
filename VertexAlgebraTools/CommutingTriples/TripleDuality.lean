module

public import VertexAlgebraTools.CommutingTriples.TripleBlocks
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.LinearAlgebra.Projection

/-!
# Counting maps vanishing on a prescribed subspace

Split off the subspace, transpose the three quotient operators,
and choose the upper right blocks by the row correspondence.
This uses a duality on spaces of all maps, without any injectivity
requirement.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.Triples

open Module LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {U W : Type*} [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]

variable {Z : Type*} [AddCommGroup Z] [Module K Z]
  (Y : Fin 3 → Module.End K W) (B : Fin 3 → Module.End K Z)

/-- Frames for which the given subspace lies in all four kernels. -/
abbrev Killing (S : Submodule K V) := {F : Frame Y V // S ≤ F.common}

/-- Express the vanishing conditions in coordinates adapted to the subspace. -/
def killingEquiv {S C : Submodule K V} (h : IsCompl S C) :
    Killing Y S ≃ Above Y S C := by
  let e := S.prodEquivOfIsCompl C h
  have he (s : S) : e (s, 0) = s := by change s.val + (0 : C).val = s.val; exact add_zero _
  refine {
    toFun := fun F => ⟨F.val.pull e, fun u => (F.val.pull_common e _).mpr (by rw [he]; exact F.property u.property)⟩
    invFun := fun G => ⟨G.val.pull e.symm, fun x hx => (G.val.pull_common e.symm x).mpr ?_⟩
    left_inv := fun F => Subtype.ext (F.val.pull_symm e)
    right_inv := fun G => Subtype.ext (G.val.pull_symm e.symm) }
  have hx' : e.symm x = (⟨x, hx⟩, 0) := e.symm_apply_eq.mpr (he ⟨x, hx⟩).symm
  rw [hx']
  exact G.property _

universe u

/-- `DualCounts Y B n`: for every commuting nilpotent triple `D` on a finite space of dimension at most `n` there is a
bijection between the linear maps that intertwine `D` with `Y` and those that intertwine the transposed triple `D.dual`
with `B`. -/
def DualCounts (n : ℕ) : Prop :=
  ∀ (A : Type u) [AddCommGroup A] [Module K A] [Finite A] [FiniteDimensional K A],
    finrank K A ≤ n → ∀ D : Rep K A, Nonempty (Maps D.act Y ≃ Maps D.dual.act B)

variable {Y B} {n : ℕ}

/-- The count over all quotient triples is the same on both sides. -/
theorem DualCounts.above {A : Type u} [AddCommGroup A] [Module K A] [Finite A] [FiniteDimensional K A]
    [FiniteDimensional K U] (h : DualCounts.{u} Y B n) (hn : finrank K A ≤ n) :
    Nonempty (Above Y U A ≃ Above B U A) := by
  let e : Dual K A ≃ₗ[K] A := (finBasis K A).toDualEquiv.symm
  refine ⟨blockEquiv.trans ((Equiv.sigmaCongr (Rep.mirror e) ?_).trans blockEquiv.symm)⟩
  intro D
  have he (i x) : e (D.dual.act i x) = (D.dual.move e).act i (e x) := (D.dual.move_act e i x).symm
  exact Equiv.prodCongr (mirrorRows D e) ((h A hn D).some.trans (mapsEquiv e he B).symm)

/-- Equal counts with each prescribed subspace in the common kernel. -/
theorem DualCounts.killing {A : Type u} [AddCommGroup A] [Module K A] [Finite A] [FiniteDimensional K A]
    (h : DualCounts.{u} Y B n) (hn : finrank K A ≤ n) (S : Submodule K A) :
    Nat.card (Killing Y S) = Nat.card (Killing B S) := by
  obtain ⟨C, hc⟩ := S.exists_isCompl
  obtain ⟨e⟩ := h.above (U := S) (C.finrank_le.trans hn)
  exact Nat.card_congr ((killingEquiv Y hc).trans (e.trans (killingEquiv B hc).symm))

end VertexAlgebraTools.Triples
