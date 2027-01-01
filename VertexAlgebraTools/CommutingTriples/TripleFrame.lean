module

public import VertexAlgebraTools.CommutingTriples.NilpotentTriple

/-!
# Testing a map on the common kernel

A nonzero invariant subspace for three commuting nilpotent
operators contains a nonzero vector killed by all three.
This detects injectivity of a map into any target.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.Triples

open Module LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {U W : Type*} [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]

variable (Y : Fin 3 → Module.End K W)

/-- A choice of the source operators and an intertwining map to a fixed target. -/
@[ext] structure Frame (V : Type*) [AddCommGroup V] [Module K V] where
  source : Rep K V
  map : V →ₗ[K] W
  intertwine : ∀ i v, map (source.act i v) = Y i (map v)

attribute [local instance] finite_linear

instance [Finite V] [Finite W] : Finite (Frame Y V) := by
  apply Finite.of_injective (fun f : Frame Y V => (f.source, f.map))
  exact fun f g h => Frame.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

namespace Frame

variable {Y} (F : Frame Y V)

/-- Intersection of the four kernels. -/
def common : Submodule K V := ker F.map ⊓ ⨅ i, ker (F.source.act i)

/-- The membership test uses just four evaluations. -/
theorem mem_common (x : V) : x ∈ F.common ↔ F.map x = 0 ∧ ∀ i, F.source.act i x = 0 := by
  simp only [common, Submodule.mem_inf, Submodule.mem_iInf, mem_ker]

private theorem nil_step (X : Module.End K V) (hX : IsNilpotent X)
    (P : V → Prop) (hp : ∀ x, P x → P (X x)) (v : V) (hv : v ≠ 0) (h : P v) :
    ∃ w : V, w ≠ 0 ∧ P w ∧ X w = 0 := by
  obtain ⟨n, hn⟩ := hX
  have he : (X^n) v = 0 := by rw [hn]; rfl
  clear hn
  induction n generalizing v with
  | zero => exact (hv he).elim
  | succ n ih =>
    by_cases hx : X v = 0
    · exact ⟨v, hv, h, hx⟩
    rw [pow_succ] at he
    exact ih _ hx (hp _ h) he

/-- It suffices to check injectivity on the common kernel of the source operators. -/
theorem common_eq_bot : F.common = ⊥ ↔ Function.Injective F.map := by
  rw [← ker_eq_bot]
  constructor
  · intro h
    apply bot_unique
    intro v hv
    rw [mem_ker] at hv
    by_contra hn
    let X := F.source.act
    have hm (i) (x) (hx : F.map x = 0) : F.map (X i x) = 0 := by
      rw [show X = _ from rfl, F.intertwine, hx, map_zero]
    have hc (i j) (x) (hx : X j x = 0) : X j (X i x) = 0 := by
      rw [show X j (X i x) = X i (X j x) from F.source.comm _ _ _, hx, map_zero]
    obtain ⟨a, ha, fa, ea⟩ := nil_step _ (F.source.nil 0) (fun x => F.map x = 0) (hm 0) v hn hv
    obtain ⟨b, hb, ⟨fb, eb⟩, eb'⟩ := nil_step _ (F.source.nil 1) (fun x => F.map x = 0 ∧ X 0 x = 0)
      (fun x hx => ⟨hm 1 x hx.1, hc 1 _ x hx.2⟩) a ha ⟨fa, ea⟩
    obtain ⟨c, hc', ⟨fc, ec, ec'⟩, ec''⟩ := nil_step _ (F.source.nil 2)
      (fun x => F.map x = 0 ∧ X 0 x = 0 ∧ X 1 x = 0)
      (fun x hx => ⟨hm 2 x hx.1, hc 2 _ x hx.2.1, hc 2 _ x hx.2.2⟩) b hb ⟨fb, eb, eb'⟩
    have hx : c ∈ F.common := by
      refine (F.mem_common c).mpr ⟨fc, fun i => ?_⟩
      fin_cases i
      · exact ec
      · exact ec'
      · exact ec''
    rw [h, Submodule.mem_bot] at hx
    exact hc' hx
  · intro h
    exact bot_unique (le_trans inf_le_left h.le)

/-- Pull back the frame along a change of coordinates on the source. -/
def pull (e : U ≃ₗ[K] V) : Frame Y U where
  source := F.source.move e.symm
  map := F.map.comp e.toLinearMap
  intertwine i u := by
    change F.map (e (e.symm (F.source.act i (e u)))) = Y i (F.map (e u))
    rw [e.apply_symm_apply, F.intertwine]

/-- Pullback identifies the common kernels. -/
theorem pull_common (e : U ≃ₗ[K] V) (x : U) :
    x ∈ (F.pull e).common ↔ e x ∈ F.common := by
  rw [mem_common, mem_common]
  change (_ ∧ ∀ i, e.symm (F.source.act i (e x)) = 0) ↔ _
  simp only [LinearEquiv.map_eq_zero_iff]
  rfl

/-- Undoing the change of coordinates restores the frame. -/
theorem pull_symm (e : U ≃ₗ[K] V) : (F.pull e).pull e.symm = F := by
  apply Frame.ext
  · apply Rep.ext
    funext i
    apply LinearMap.ext
    intro x
    change e (e.symm (F.source.act i (e (e.symm x)))) = _
    rw [e.apply_symm_apply, e.apply_symm_apply]
  · apply LinearMap.ext
    intro x
    change F.map (e (e.symm x)) = _
    rw [e.apply_symm_apply]

end Frame

end VertexAlgebraTools.Triples
