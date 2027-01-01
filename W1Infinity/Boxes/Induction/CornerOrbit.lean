module

public import W1Infinity.Boxes.Induction.CornerDeficit
public import W1Infinity.Yangian.InducedModules.InductionCharacter
public import W1Infinity.Boxes.Modules.DualModules

import Mathlib.Tactic.Ring

/-!
# Dependence of the orbit at a corner level

The negative words of a single weight already give too many vectors for the
corresponding eigenspace. The argument works unchanged for the conjugate
module because the duality fixes the energy operator.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.Shifted

open VertexAlgebraTools W1Infinity.Fock VertexSuperAlgebra GeneratingFunctions W1Infinity.W1Inf
open VertexModule (IsIrreducible)

variable {K M : Type*} [Field K] [Algebra ℚ K] [AddCommGroup M] [Module K M]

private theorem dependent_of_deficit {I : Type*} (b : Module.Basis I K M) (d : I → ℕ)
    (E : Module.End K M) (hb : ∀ i, E (b i) = (d i : K) • b i) (f : WMonomial → M)
    (hf : ∀ m, E (f m) = (wMonWeight m : K) • f m) (n : ℕ)
    (hn : Nat.card {i // d i = n} < numMonomials n) [Finite {i // d i = n}] :
    ¬ LinearIndependent K f := by
  intro h
  let g (m : {m : WMonomial // wMonWeight m = n}) : basisWt b d n :=
    ⟨f m.1, (mem_basisWt_iff_eigen hb).mpr (by rw [hf, m.2, Int.cast_natCast])⟩
  have hg : LinearIndependent K g := LinearIndependent.of_comp (basisWt b d n).subtype
    (h.comp (fun m : {m : WMonomial // wMonWeight m = n} => m.1) Subtype.val_injective)
  let _ := Fintype.ofFinite {m : WMonomial // wMonWeight m = n}
  let _ := Fintype.ofFinite {i // d i = n}
  have _ := Module.Finite.of_basis (basisWtBasis b d n)
  have hc := hg.fintype_card_le_finrank
  rw [Module.finrank_eq_nat_card_basis (basisWtBasis b d n), ← Nat.card_eq_fintype_card] at hc
  exact hn.not_ge hc

variable {a b z : K} [VertexModule K (W1Inf K a b z) M]

/-- The Yangian action on the charge conjugate of the given module. -/
def conjugateAction (a b z : K) (M : Type*) [AddCommGroup M] [Module K M]
    [VertexModule K (W1Inf K a b z) M] :
    AffineYangian (sigma₂ a b) (sigma₃ a b) →ₐ[K] Module.End K M :=
  letI := dualModule a b z M
  yangianAction a b z M

private theorem conjugate_two :
    conjugateAction a b z M (AffineYangian.psi _ _ 2) = (2 : K) • modeL a b z M 0 := by
  unfold conjugateAction
  rw [yangianAction_psi, yangianPsi_two, modeL_dualModule]

private theorem word_eigen {h : K} {v : M} (hh : modeL a b z M 0 v = h • v) (m : WMonomial) :
    relativeDegree (2*h) ((2 : K) • modeL a b z M 0)
      (conjugateAction a b z M (lowerWord _ _ m) v) =
    (wMonWeight m : K) • conjugateAction a b z M (lowerWord _ _ m) v := by
  apply relativeDegree_apply
  have hc : AffineYangian.psi (sigma₂ a b) (sigma₃ a b) 2 * lowerWord _ _ m -
      lowerWord _ _ m * AffineYangian.psi _ _ 2 = (2 * (wMonWeight m : K)) • lowerWord _ _ m :=
    lowerWord_charge _ _ m
  have he := congrArg (conjugateAction a b z M) hc
  rw [map_sub, map_mul, map_mul, conjugate_two, map_smul, sub_eq_iff_eq_add] at he
  have e := LinearMap.congr_fun he v
  simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply, hh, map_smul, smul_smul] at e
  rw [add_smul, add_comm]
  exact e

/-- At a corner level the negative words acting on the conjugate highest vector
are dependent for any initial lower set admitting the skew state basis. -/
theorem dependent_corner_orbit (hab : LinearIndependent ℚ ![a, b]) {N : Box}
    (hz : sigma₃ a b * z + boxWeight a b N = 0) {S : BoxSet} {Z P : Multiset K}
    (hS : S.HasDivisor a b Z P) (hr : ∀ c, S.IsRemovable c → sigma₃ a b * z + boxWeight a b c = 0)
    (hM : IsIrreducible K (W1Inf K a b z) M) {ω : ℕ → K} {v : M}
    (hv : W1Inf.IsHighestWeight a b z M ω v) (hv0 : v ≠ 0)
    (hω : highestPsi a b z ω = divisorSeq a b z Z P) :
    ¬ LinearIndependent K (fun m => conjugateAction a b z M (lowerWord _ _ m) v) := by
  obtain ⟨h, hh⟩ := hv.exists_modeL_zero
  obtain ⟨x, _, _, -, -, -, -, -, -, hx⟩ := exists_basis_skewStates hab hS hr hM hv hv0 hω
  obtain ⟨n, hn⟩ := AvoidStates.exists_deficit (S.firstOutside_notMem N)
  let d (T : SkewStates S a b z) := T.1.size
  let g (T : {T : SkewStates S a b z // d T = n}) :
      {U : AvoidStates S (S.firstOutside N) // U.1.size = n} :=
    ⟨⟨T.1.1, (avoid_iff (S.firstOutside_notMem N) _).mpr
      ((SkewPartition.forall_added_iff hab hz).mp T.1.2)⟩, T.2⟩
  have hg : Function.Injective g := fun _ _ e =>
    Subtype.ext (Subtype.ext (congrArg (fun t => t.val.val) e))
  have _ := Finite.of_injective _ hg
  refine dependent_of_deficit x d _ ?_ _ (word_eigen hh) n ((Nat.card_le_card_of_injective _ hg).trans_lt hn)
  intro T
  apply relativeDegree_apply
  rw [LinearMap.smul_apply, hx h hh, smul_smul, mul_add]

open VertexAlgebraTools.Induction

/-- With the negative-word right basis, any injection out of induction
sends the orbit of a nonzero inducing vector to an independent family. -/
theorem independent_induced_orbit {X : Type*} [AddCommGroup X] [Module K X] {s p : K}
    (ρ : shifted s p →ₐ[K] Module.End K X) {x : X} (hx : x ≠ 0)
    (w : Module.Basis WMonomial (shifted s p).op (AffineYangian s p)) (hw : ∀ m, w m = lowerWord s p m)
    (F : Induced ρ →ₗ[K] M) (hF : Function.Injective F) :
    LinearIndependent K (fun m => F (Induction.pure ρ (lowerWord s p m) x)) := by
  classical
  have h : LinearIndependent K (fun m : WMonomial => Finsupp.single m x) := by
    refine linearIndependent_iff'.mpr fun t c hc i hi => ?_
    have e := DFunLike.congr_fun hc i
    simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply, Finsupp.zero_apply] at e
    simp [smul_ite, hi] at e
    exact e.resolve_right hx
  have hl := (h.map' (directSum ρ w).toLinearMap (LinearMap.ker_eq_bot.mpr (directSum ρ w).injective)).map'
    F (LinearMap.ker_eq_bot.mpr hF)
  simpa only [Function.comp_def, LinearEquiv.coe_coe, directSum_single, hw] using hl

end W1Infinity.Yangian.Shifted
