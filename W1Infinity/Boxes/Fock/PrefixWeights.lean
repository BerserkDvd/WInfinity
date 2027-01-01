module

public import W1Infinity.Boxes.Model.BoxSeries
public import W1Infinity.Boxes.TensorProducts.TensorProjection
public import W1Infinity.Yangian.InducedModules.VacuumPrefix
public import W1Infinity.Yangian.Restriction.M2Highest
import W1Infinity.Yangian.HighestWeight.Existence
import W1Infinity.Yangian.HighestWeight.SingularVectors

/-!
# Explicit change of level by a vacuum tensor factor

Prefix a vacuum module of level c. The M2 action on the embedded module
does not change. The new highest function is the vacuum function of level c
times the old function evaluated at the translated spectral parameter.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools VertexSuperAlgebra GeneratingFunctions W1Infinity.Yangian Yangian.Shifted Yangian.AffineYangian
open TensorProduct

attribute [local instance] W1Inf.tensorModule VertexModule.adjoint

universe u

namespace Yangian.Shifted

variable {K : Type u} [Field K]

/-- The positive-index coefficients of the vacuum product after shifting by a level c. -/
def prefixWeights (p z c : K) (w : ℕ → K) (j : ℕ) :=
  mulSeq p (vacSeq c) (shiftSeq (-(p*c)) (levelSequence z w)) (j+1)

end Yangian.Shifted

namespace W1Inf

variable {K : Type u} [Field K] [Algebra ℚ K] {M : Type*} [AddCommGroup M] [Module K M]
  {a b z : K} [VertexModule K (W1Inf K a b z) M] {ω : ℕ → K} {v : M}
  (hi : Function.Bijective (centralEvaluation (sigma₂ a b) (sigma₃ a b)))

local notation "s" => sigma₂ a b
local notation "σ" => sigma₃ a b
local notation "B" => shifted (s) (σ)
local notation "π" => m2Action a b z M

/-- Highest vectors of irreducible vertex modules restrict to M2 highest vectors. -/
theorem IsHighestWeight.m2Highest (hv : IsHighestWeight a b z M ω v) (hv0 : v ≠ 0)
    (hM : VertexModule.IsIrreducible K (W1Inf K a b z) M) {w : ℕ → K}
    (hw : highestPsi a b z ω = levelSequence z w) : M2Highest hi z (π) w v := by
  let ρ := yangianAction a b z M
  have hz : ρ (psi (s) (σ) 0) = algebraMap K (Module.End K M) z := by
    simp only [ρ, yangianAction_psi, yangianPsi_zero, Algebra.algebraMap_eq_smul_one]
  have hf (j : ℕ) : ρ (f (s) (σ) j) v = 0 := by rw [yangianAction_f, hv.yangianF_apply]
  have hp (j : ℕ) : ρ (psi (s) (σ) j) v = levelSequence z w j • v := by
    rw [yangianAction_psi, hv.yangianPsi_apply, hw]
  have ret := m2_returns ρ hz
    (fun N hn stable => ((isIrreducible_iff_yangian.mp hM).2 N stable).resolve_left hn) hv0 hf hp
  unfold M2Highest
  refine ⟨hv0, ?_, ?_, ?_⟩
  · rw [m2Action, atLevel_factor hi z ρ hz]; exact hf
  · rw [m2Action, atLevel_factor hi z ρ hz]; exact hp
  · intro x hx
    obtain ⟨y, hy⟩ := ret _ hx
    exact ⟨intoShifted (s) (σ) y, by simp only [AlgHom.comp_apply, atLevel_intoShifted]; exact hy⟩

/-- Tensoring with a vacuum on the left gives a second highest-weight description of the same M2 vector. -/
theorem IsHighestWeight.prefix (c : K) (hv : IsHighestWeight a b z M ω v)
    {w : ℕ → K} (hw : highestPsi a b z ω = levelSequence z w) (h : M2Highest hi z (π) w v) :
    M2Highest hi (c+z) (π) (prefixWeights (σ) z c w) v := by
  let u : W1Inf K a b c := vac (𝕜 := K)
  let ρ := yangianAction a b (c+z) (W1Inf K a b c ⊗[K] M)
  have hz : ρ (psi (s) (σ) 0) = algebraMap K (Module.End K (W1Inf K a b c ⊗[K] M)) (c+z) := by
    simp only [ρ, yangianAction_psi, yangianPsi_zero, Algebra.algebraMap_eq_smul_one]
  have hiu : Function.Injective (fun y : M => u ⊗ₜ[K] y) := by
    intro x y he
    by_contra hne
    exact RationalModules.tmul_ne_zero (K := K) (show u ≠ 0 from vac_ne_zero) (sub_ne_zero.mpr hne)
      (by rw [tmul_sub, show u ⊗ₜ[K] x = u ⊗ₜ[K] y from he, sub_self])
  have ht (x : B) : u ⊗ₜ[K] (π) (atLevel hi (c+z) x) v = ρ x.val (u ⊗ₜ[K] v) := by
    rw [← m2Action_vac_tmul a b c z]
    exact DFunLike.congr_fun (DFunLike.congr_fun (atLevel_factor hi (c+z) ρ hz) x) _
  have hv0 : v ≠ 0 := (show SimpleHighest _ _ _ from h).ne
  obtain ⟨η, hη, he⟩ := (isHighestWeight_vac a b c).exists_tensor vac_ne_zero hv hv0
  rw [show highestPsi a b c 0 = vacSeq c from funext (highestPsi_vac a b c), shiftedPsi, hw] at he
  refine ⟨hv0, ?_, ?_, ?_⟩
  · intro j
    apply hiu
    dsimp only
    rw [AlgHom.comp_apply, ht, tmul_zero]
    change ρ (f (s) (σ) j) (u ⊗ₜ[K] v) = 0
    rw [yangianAction_f, hη.yangianF_apply]
  · intro j
    apply hiu
    dsimp only
    rw [AlgHom.comp_apply, ht, tmul_smul]
    change ρ (psi (s) (σ) j) (u ⊗ₜ[K] v) = _
    rw [yangianAction_psi, hη.yangianPsi_apply]
    cases j with
    | zero => rw [highestPsi_zero]; rfl
    | succ j => rw [he]; rfl
  · intro x hx
    obtain ⟨y, hy⟩ := h.returns (atLevel hi (c+z) x) hx
    exact ⟨intoShifted (s) (σ) y, by simpa only [AlgHom.comp_apply, atLevel_intoShifted] using hy⟩

/-- For every sequence, both descriptions are realized by a common representation. -/
theorem exists_prefix (a b z c : K) (w : ℕ → K)
    (hb : Function.Bijective (centralEvaluation (sigma₂ a b) (sigma₃ a b))) :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module K V)
      (τ : M2 (sigma₂ a b) (sigma₃ a b) →ₐ[K] Module.End K V) (x : V),
      M2Highest hb z τ w x ∧ M2Highest hb (c+z) τ (prefixWeights (sigma₃ a b) z c w) x := by
  obtain ⟨V, _, _, _, η, x, hV, hx, hη, hw⟩ :=
    exists_irreducible_of_psi (ε₁ := a) (ε₂ := b) (ψ := z) (p := levelSequence z w) rfl
  have h := hη.m2Highest hb hx hV hw
  exact ⟨V, _, _, _, x, h, hη.prefix hb c hw h⟩

end W1Inf

end W1Infinity
