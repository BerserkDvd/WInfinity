module

public import W1Infinity.Yangian.VertexModules.ModuleBound
public import W1Infinity.Yangian.Modes.FullyFaithful
import W1Infinity.WeightGrading

/-!
# A single family testing each finite stage

A fixed bound on lowering words gives a common truncation bound on
each state. In the module of uniformly truncated families put the
vectors killed by a fixed lowering ideal in their own coordinates.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Inf

open VertexAlgebraTools VertexModule Yangian.AffineYangian

variable {R : Type*} [CommRing R] [Algebra ℚ R] {a b z : R} (M : Type)
  [AddCommGroup M] [Module R M] [VertexModule R (W1Inf R a b z) M]

local notation "W" => W1Inf R a b z
local notation "π" => yangianAction a b z M
local notation "A" => VertexModule.act (R := R) (M := M)

/-- Uniform truncation on all vectors of a given bound. -/
theorem uniform_truncation (d : ℕ) (c : W) :
    ∃ N : ℕ, ∀ n : ℤ, N ≤ n → ∀ v ∈ boundFiltration (π) (d : ℤ), A n c v = 0 := by
  have hc : c ∈ ⨆ i, wt R a b z i := by
    rw [(isInternal_wt R a b z).submodule_iSup_eq_top]
    exact Submodule.mem_top
  induction hc using Submodule.iSup_induction' with
  | zero => exact ⟨0, fun _ _ _ _ => by rw [map_zero, LinearMap.zero_apply]⟩
  | add c c' _ _ h k =>
    obtain ⟨N, hN⟩ := h
    obtain ⟨N', hN'⟩ := k
    refine ⟨N+N', fun n hn v hv => ?_⟩
    rw [map_add, LinearMap.add_apply, hN n (by omega) v hv, hN' n (by omega) v hv, add_zero]
  | mem i c hi =>
    refine ⟨d+i.toNat, fun n hn v hv => ?_⟩
    have e := (generatorSteps_canonical a b z M).modes i c hi n d v hv
    rwa [boundFiltration_negative _ _ (by omega), Submodule.mem_bot] at e

/-- Testing the entire stage by one vector in a vertex module. -/
theorem stage_product :
    ∃ (U : Type) (_ : AddCommGroup U) (_ : Module R U) (_ : VertexModule R (W) U),
      ∀ d : ℕ, ∃ u : U, ∀ y, yangianAction a b z U y u = 0 →
        ∀ v : M, lowerIdeal (sigma₂ a b) (sigma₃ a b) d ≤ vectorIdeal (π) v → π y v = 0 := by
  classical
  let T := fun _ : M => M
  let U := boundedSeq R (W) T
  let := boundedSeqModule (R := R) (V := W) (M := T)
  refine ⟨U, inferInstance, inferInstance, inferInstance, ?_⟩
  intro d
  let w : ∀ i, T i := fun v => if v ∈ boundFiltration (π) d then v else 0
  have hw : w ∈ U := by
    intro c
    obtain ⟨N, hN⟩ := uniform_truncation M d c
    refine ⟨N, fun n hn i => ?_⟩
    change A n c (w i) = 0
    unfold w
    split
    · exact hN n hn i ‹_›
    · exact map_zero _
  let u : U := ⟨w, hw⟩
  refine ⟨u, ?_⟩
  intro y hy v hv
  have hi : v ∈ boundFiltration (π) d :=
    (mem_boundFiltration _).mpr fun _ hk _ ht => hv (ht.mem_lowerIdeal hk.le)
  have he : IsHom R (W) (seqEval R (W) T v) := fun _ _ _ => rfl
  have e := FullyFaithful.map_yangianAction he y u
  rw [hy, map_zero] at e
  change 0 = π y (w v) at e
  rw [show w v = v from ite_eq_left hi] at e
  exact e.symm

end W1Infinity.W1Inf
