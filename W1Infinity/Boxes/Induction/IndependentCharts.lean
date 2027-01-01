module

public import W1Infinity.Yangian.Cuts.Overlap
public import W1Infinity.Yangian.Modes.Action
import W1Infinity.Boxes.Recognition.HighestFunctionals
import W1Infinity.Boxes.Annihilators.LevelChange
import W1Infinity.Yangian.HighestWeight.SingularVectors
import W1Infinity.Yangian.Homomorphisms
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.Module

/-!
# The two charts need one extra relation

Reflect the vacuum line and conjugate the chart at infinity
by that reflection. The overlap is unchanged. On the vacuum the
missing commutator changes sign at every nonzero level.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.SphereGluing

open VertexAlgebraTools VertexSuperAlgebra GeneratingFunctions W1Infinity.W1Inf Shifted AffineYangian

attribute [local instance] VertexModule.adjoint
attribute [local instance 100] LieRing.ofAssociativeRing

section Agreement

variable {R D : Type*} [CommRing R] [Ring D] [Algebra R D] {s p : R}
  (F : shifted s p →ₐ[R] D) (G : shiftedInf s p →ₐ[R] D)

/-- Agreement on the three families is agreement on the entire doubly shifted algebra. -/
theorem agree_iff_overlap : Agree F G ↔
    F.comp (Subalgebra.inclusion (overlap_zero s p)) = G.comp (Subalgebra.inclusion (overlap_inf s p)) := by
  constructor
  · intro h
    apply AlgHom.ext
    rintro ⟨x, hx⟩
    induction hx using Algebra.adjoin_induction with
    | mem _ hx =>
      rcases hx with ((⟨i, rfl⟩|⟨i, rfl⟩)|⟨i, rfl⟩)
      · exact h.e i
      · exact h.f i
      · exact h.p i
    | algebraMap r =>
      exact (AlgHom.commutes F r).trans (AlgHom.commutes G r).symm
    | add x y hx hy ha hb =>
      change F (⟨x, overlap_zero s p hx⟩ + ⟨y, overlap_zero s p hy⟩) =
        G (⟨x, overlap_inf s p hx⟩ + ⟨y, overlap_inf s p hy⟩)
      rw [map_add, map_add]
      exact congrArg₂ (· + ·) ha hb
    | mul x y hx hy ha hb =>
      change F (⟨x, overlap_zero s p hx⟩ * ⟨y, overlap_zero s p hy⟩) =
        G (⟨x, overlap_inf s p hx⟩ * ⟨y, overlap_inf s p hy⟩)
      rw [map_mul, map_mul]
      exact congrArg₂ (· * ·) ha hb
  · intro h
    obtain ⟨he, hf, hp⟩ := (overlap_le_iff s p).mp (le_refl _)
    exact ⟨fun j => DFunLike.congr_fun h ⟨_, he j⟩, fun j => DFunLike.congr_fun h ⟨_, hf j⟩,
      fun j => DFunLike.congr_fun h ⟨_, hp j⟩⟩

end Agreement

section Reflection

variable {K U : Type*} [Field K] [AddCommGroup U] [Module K U]
  (v : U) (l : U →ₗ[K] K) (h : l v = 1)

private def reflect : Module.End K U :=
  LinearMap.id - (2 : K) • l.smulRight v

private theorem reflect_apply (x : U) : reflect v l x = x - (2 : K) • l x • v := rfl

include h in
private theorem reflect_twice (x : U) : reflect v l (reflect v l x) = x := by
  rw [reflect_apply, reflect_apply, map_sub, map_smul, map_smul, h, smul_eq_mul, smul_eq_mul, mul_one]
  module

private def reflection (h : l v = 1) : U ≃ₗ[K] U :=
  LinearEquiv.ofInvolutive (reflect v l) (reflect_twice v l h)

include h in
private theorem fixed (A : Module.End K U) (c : K) (hv : A v = c • v)
    (hl : ∀ x, l (A x) = c * l x) : A = (reflection v l h).conjAlgEquiv K A := by
  ext x
  have he (y : U) : reflect v l (A y) = A (reflect v l y) := by
    rw [reflect_apply, reflect_apply, map_sub, map_smul, map_smul, hv, hl]
    module
  change A x = reflect v l (A (reflect v l x))
  rw [he, reflect_twice v l h]

end Reflection

variable {K : Type*} [Field K] [Algebra ℚ K] (a b z : K)

local notation "s" => sigma₂ a b
local notation "p" => sigma₃ a b
local notation "V" => W1Inf K a b z
local notation "v" => (vac (𝕜 := K) : V)
local notation "π" => yangianAction a b z (V)
local notation "E" => yangianE a b z (V)
local notation "L" => yangianF a b z (V)

private theorem positive_vac (i : ℕ) : E (i+1) v = 0 := by
  induction i with
  | zero =>
    rw [yangianE_one]
    exact prod_vac_nonneg _ _ (by decide)
  | succ i ih =>
    change ⁅yangianT a b z (V), E (i+1)⁆ v = 0
    rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, ih, yangianT_vac,
      map_zero, map_zero, sub_zero]

/-- At any nonzero level there are actions on the universal vacuum which agree on the
overlap but violate the remaining mixed commutator. -/
theorem independent_relation (hz : z ≠ 0) :
    ∃ (F : shifted (s) (p) →ₐ[K] Module.End K (V)) (G : shiftedInf (s) (p) →ₐ[K] Module.End K (V)),
      Agree F G ∧ ⁅G ⟨_, e_mem₁ (s) (p) 0⟩, F ⟨_, f_mem₀ (s) (p) 0⟩⁆ ≠ F ⟨_, p_mem₀ (s) (p) 0⟩ := by
  have : CharZero K := algebraRat.charZero K
  have hv : v ≠ 0 := by
    intro h
    have he := congrArg (vacCoeff K a b z) h
    rw [vacCoeff_vac, map_zero] at he
    exact one_ne_zero he
  have hw := isHighestWeight_vac a b z
  have hgen : VertexModule.generated K (V) (v) = ⊤ := VertexModule.generated_vac K (V)
  obtain ⟨l, hl, he⟩ := hw.exists_functional_eq_one hgen hv
  have hf (i : ℕ) (x : V) : l (L (i+1) x) = 0 := by
    refine hw.functional_ext hgen (φ := l ∘ₗ L (i+1)) (φ' := 0) ?_ ?_ x
    · rw [LinearMap.comp_apply, hw.yangianF_apply, map_zero, LinearMap.zero_apply]
    · intro j y
      rw [LinearMap.comp_apply, hw.functional_yangianF_yangianE hgen he, highestPsi_vac,
        ite_eq_right (by omega), zero_mul, neg_zero, LinearMap.zero_apply]
  let g := reflection (v) l hl
  refine ⟨(π).comp (shifted (s) (p)).val, ((g.conjAlgEquiv K).toAlgHom.comp (π)).comp
    (shiftedInf (s) (p)).val, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i
    change π (e (s) (p) (i+1)) = g.conjAlgEquiv K (π (e (s) (p) (i+1)))
    rw [yangianAction_e]
    exact fixed (v) l hl _ 0 (by rw [positive_vac, zero_smul]) (fun x => by rw [he, zero_mul])
  · intro i
    change π (f (s) (p) (i+1)) = g.conjAlgEquiv K (π (f (s) (p) (i+1)))
    rw [yangianAction_f]
    exact fixed (v) l hl _ 0 (by rw [hw.yangianF_apply, zero_smul]) (fun x => by rw [hf, zero_mul])
  · intro i
    change π (psi (s) (p) i) = g.conjAlgEquiv K (π (psi (s) (p) i))
    rw [yangianAction_psi]
    exact fixed (v) l hl _ _ (hw.yangianPsi_apply i) (hw.functional_yangianPsi hgen he i)
  · change ⁅g.conjAlgEquiv K (π (e (s) (p) 0)), π (f (s) (p) 0)⁆ ≠ π (psi (s) (p) 0)
    rw [yangianAction_e, yangianAction_f, yangianAction_psi]
    have key : g.conjAlgEquiv K (E 0) v = -(E 0 v) := by
      change reflect (v) l (E 0 (reflect (v) l v)) = _
      rw [reflect_apply, reflect_apply, hl, one_smul, map_sub, map_smul, map_sub, map_smul, he]
      module
    have rel := LinearMap.congr_fun ((yangian_relations a b z (V)).ef 0 0) (v)
    intro h
    have hu := LinearMap.congr_fun h (v)
    rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, hw.yangianF_apply,
      map_zero, hw.yangianPsi_apply, highestPsi_vac, ite_eq_left rfl] at rel
    rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, hw.yangianF_apply,
      map_zero, key, map_neg, hw.yangianPsi_apply, highestPsi_vac, ite_eq_left rfl] at hu
    have hne := smul_ne_zero (two_ne_zero : (2 : K) ≠ 0) (smul_ne_zero hz hv)
    apply hne
    rw [two_smul]
    exact (congrArg₂ (· + ·) rel.symm hu.symm).trans (by abel)

end W1Infinity.Yangian.SphereGluing
