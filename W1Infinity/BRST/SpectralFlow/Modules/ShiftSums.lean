module

public import VertexAlgebraTools.Modules.Submodules
public import W1Infinity.Yangian.Automorphisms.SpectralShift

import W1Infinity.Boxes.Modules.ShiftedModules
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Sums of spectral shifts

Let `M` be a module of `W_{1+∞}`, and let the module shifted by the current `pJ` be the space `M` with the action
`shiftModule ε₁ ε₂ ψ M p`. This is the shift `u ↦ u - p` of the spectral parameter of the affine Yangian. This file
contains the following elementary statements.

* `shiftModule_zero`, `shiftModule_shiftModule`: the shift by zero does not change the action, and the shift by `p`
  followed by the shift by `p'` is the shift by `p + p'`.
* `VertexModule.IsHom.shift`: a homomorphism of modules is also a homomorphism between the modules shifted by the same
  current.
* `isHom_shiftModule_neg`: if a linear map is a homomorphism from `M` to the module `M'`, shifted by `pJ`, then it is
  a homomorphism from the module `M`, shifted by `-pJ`, to `M'`.

*Proof.* An action of `W_{1+∞}` is determined by the modes of the generators `J`, `T`, `V`. The shift by `p` changes
them by `J'_n = J_n + pψ δ`, `L'_n = L_n + p J_n + (p²ψ/2) δ`, `V'_n = V_n + 2p L_n + p² J_n + (p³ψ/3) δ` with
`δ = δ_{n,0}`, and these formulas are compatible with sums.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools VertexSuperAlgebra GeneratingFunctions W1Infinity.W1Inf

/-! ### Homomorphisms -/

/-- **Homomorphisms of shifted modules.** Let `h` be a current of an even vertex algebra `V` whose zero mode vanishes on
`V` and whose positive modes are locally nilpotent on `V`. A homomorphism between two modules over `V` is also a
homomorphism between the modules shifted by `h`. -/
theorem _root_.VertexAlgebraTools.VertexModule.IsHom.shift {R V M M' : Type*} [CommRing R] [Algebra ℚ R]
    [AddCommGroup V] [Module R V]
    [VertexAlgebra R V] [AddCommGroup M] [Module R M] [VertexModule R V M] [AddCommGroup M'] [Module R M']
    [VertexModule R V M'] {f : M →ₗ[R] M'} (hf : VertexModule.IsHom R V f) {h : V} {κ : R}
    (hh : IsCurrent (R := R) h κ) (h0 : ∀ x : V, prod (𝕜 := R) 0 h x = 0) (hnil : ∀ x : V, ∃ N, IsKilledByModes R h N x)
      :
    letI := (VertexModule.shift hh h0 hnil : VertexModule R V M)
    letI := (VertexModule.shift hh h0 hnil : VertexModule R V M')
    VertexModule.IsHom R V f := fun n a v =>
  (map_finiteSum f (ModuleShift.exists_act_shiftCoeff hh h0 hnil a n v)).trans (finiteSum_congr fun _ => hf _ _ _)

/-! ### Sums of shifts -/

variable {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₂ ψ : R} {M : Type*} [AddCommGroup M] [Module R M]
  [VertexModule R (W1Inf R ε₁ ε₂ ψ) M]

omit [VertexModule R (W1Inf R ε₁ ε₂ ψ) M] in
/-- Two actions of `W_{1+∞}` on the same space are equal, if the modes of `J`, `T` and `V` agree. The modes are numbered
by the conformal weights. -/
private theorem act_eq_of_modes {S S' : VertexModule R (W1Inf R ε₁ ε₂ ψ) M}
    (hJ : ∀ n, (letI := S; modeJ ε₁ ε₂ ψ M n) = (letI := S'; modeJ ε₁ ε₂ ψ M n))
    (hL : ∀ n, (letI := S; modeL ε₁ ε₂ ψ M n) = (letI := S'; modeL ε₁ ε₂ ψ M n))
    (hV : ∀ n, (letI := S; modeV ε₁ ε₂ ψ M n) = (letI := S'; modeV ε₁ ε₂ ψ M n)) (n : ℤ) (x : W1Inf R ε₁ ε₂ ψ)
    (v : M) : S.act n x v = S'.act n x v := by
  refine VertexModule.act_eq_of_vertexClosure (vertexClosure_lowSpin ε₁ ε₂ ψ) ?_ n x v
  rintro _ ⟨i, rfl⟩ n v
  fin_cases i
  · exact LinearMap.congr_fun (hJ n) v
  · have h := LinearMap.congr_fun (hL (n - 1)) v
    change S.act (n - 1 + 1) _ v = S'.act (n - 1 + 1) _ v at h
    rwa [sub_add_cancel] at h
  · have h := LinearMap.congr_fun (hV (n - 2)) v
    change S.act (n - 2 + 2) _ v = S'.act (n - 2 + 2) _ v at h
    rwa [sub_add_cancel] at h

/-- **The shift by zero** does not change the action. -/
theorem shiftModule_zero (n : ℤ) (x : W1Inf R ε₁ ε₂ ψ) (v : M) :
    (shiftModule ε₁ ε₂ ψ M 0).act n x v = VertexModule.act (R := R) n x v := by
  refine act_eq_of_modes (S := shiftModule ε₁ ε₂ ψ M 0) (S' := inferInstance) (fun n => ?_) (fun n => ?_) (fun n => ?_)
    n x v
  · refine (shift_modeJ ε₁ ε₂ ψ M 0 n).trans ?_
    split_ifs <;> module
  · refine (shift_modeL ε₁ ε₂ ψ M 0 n).trans ?_
    split_ifs <;> module
  · refine (shift_modeV ε₁ ε₂ ψ M 0 n).trans ?_
    split_ifs <;> module

/-- **Shifts can be added**: the shift by `p`, followed by the shift by `p'`, is the shift by `p + p'`. -/
theorem shiftModule_shiftModule (p p' : R) (n : ℤ) (x : W1Inf R ε₁ ε₂ ψ) (v : M) :
    (letI := shiftModule ε₁ ε₂ ψ M p; shiftModule ε₁ ε₂ ψ M p').act n x v =
      (shiftModule ε₁ ε₂ ψ M (p + p')).act n x v := by
  have h2 := two_mul_ratHalf (R := R)
  have h3 := three_mul_ratThird (R := R)
  refine act_eq_of_modes (S := letI := shiftModule ε₁ ε₂ ψ M p; shiftModule ε₁ ε₂ ψ M p')
    (S' := shiftModule ε₁ ε₂ ψ M (p + p')) (fun n => ?_) (fun n => ?_) (fun n => ?_) n x v
  · have h : (letI := shiftModule ε₁ ε₂ ψ M p; letI := shiftModule ε₁ ε₂ ψ M p'; modeJ ε₁ ε₂ ψ M n) =
        modeJ ε₁ ε₂ ψ M n + (if n = 0 then p * ψ else 0) • (1 : Module.End R M) +
          (if n = 0 then p' * ψ else 0) • (1 : Module.End R M) :=
      (letI := shiftModule ε₁ ε₂ ψ M p; shift_modeJ ε₁ ε₂ ψ M p' n).trans (by rw [shift_modeJ])
    refine h.trans (Eq.trans ?_ (shift_modeJ ε₁ ε₂ ψ M (p + p') n).symm)
    split_ifs <;> module
  · have h : (letI := shiftModule ε₁ ε₂ ψ M p; letI := shiftModule ε₁ ε₂ ψ M p'; modeL ε₁ ε₂ ψ M n) =
        modeL ε₁ ε₂ ψ M n + p • modeJ ε₁ ε₂ ψ M n +
          (if n = 0 then ratHalf R * p ^ 2 * ψ else 0) • (1 : Module.End R M) +
            p' • (modeJ ε₁ ε₂ ψ M n + (if n = 0 then p * ψ else 0) • (1 : Module.End R M)) +
              (if n = 0 then ratHalf R * p' ^ 2 * ψ else 0) • (1 : Module.End R M) :=
      (letI := shiftModule ε₁ ε₂ ψ M p; shift_modeL ε₁ ε₂ ψ M p' n).trans (by rw [shift_modeL, shift_modeJ])
    refine h.trans (Eq.trans ?_ (shift_modeL ε₁ ε₂ ψ M (p + p') n).symm)
    split_ifs
    · match_scalars <;> first | ring1 | linear_combination -(p * p' * ψ) * h2
    · module
  · have h : (letI := shiftModule ε₁ ε₂ ψ M p; letI := shiftModule ε₁ ε₂ ψ M p'; modeV ε₁ ε₂ ψ M n) =
        modeV ε₁ ε₂ ψ M n + (2 * p) • modeL ε₁ ε₂ ψ M n + p ^ 2 • modeJ ε₁ ε₂ ψ M n +
          (if n = 0 then ratThird R * p ^ 3 * ψ else 0) • (1 : Module.End R M) + (2 * p') • (modeL ε₁ ε₂ ψ M n +
            p • modeJ ε₁ ε₂ ψ M n + (if n = 0 then ratHalf R * p ^ 2 * ψ else 0) • (1 : Module.End R M)) +
              p' ^ 2 • (modeJ ε₁ ε₂ ψ M n + (if n = 0 then p * ψ else 0) • (1 : Module.End R M)) +
                (if n = 0 then ratThird R * p' ^ 3 * ψ else 0) • (1 : Module.End R M) :=
      (letI := shiftModule ε₁ ε₂ ψ M p; shift_modeV ε₁ ε₂ ψ M p' n).trans (by
        rw [shift_modeV, shift_modeL, shift_modeJ])
    refine h.trans (Eq.trans ?_ (shift_modeV ε₁ ε₂ ψ M (p + p') n).symm)
    split_ifs
    · match_scalars <;> first
        | ring1
        | linear_combination (p' * p ^ 2 * ψ) * h2 - (p' * p ^ 2 * ψ + p * p' ^ 2 * ψ) * h3
    · module

/-- **Moving a shift to the other side.** If a linear map `f` is a homomorphism from `M` to the module `M'`, shifted by
the current `pJ`, then it is a homomorphism from the module `M`, shifted by the current `-pJ`, to `M'`. -/
theorem isHom_shiftModule_neg {M' : Type*} [AddCommGroup M'] [Module R M'] [VertexModule R (W1Inf R ε₁ ε₂ ψ) M']
    {f : M →ₗ[R] M'} {p : R}
    (hf : letI := shiftModule ε₁ ε₂ ψ M' p; VertexModule.IsHom R (W1Inf R ε₁ ε₂ ψ) f) :
    letI := shiftModule ε₁ ε₂ ψ M (-p); VertexModule.IsHom R (W1Inf R ε₁ ε₂ ψ) f := by
  intro n x v
  have h1 := letI := shiftModule ε₁ ε₂ ψ M' p
    hf.shift (ModuleShift.isCurrent_smul (-p) (isCurrent_J ε₁ ε₂ ψ))
      (ModuleShift.prod_zero_smul (-p) (current_zero ε₁ ε₂ ψ))
        (ModuleShift.exists_isKilledByModes_smul (-p) (exists_isNil ε₁ ε₂))
      n x v
  refine h1.trans ((shiftModule_shiftModule p (-p) n x (f v)).trans ?_)
  rw [add_neg_cancel]
  exact shiftModule_zero n x (f v)

end W1Infinity
