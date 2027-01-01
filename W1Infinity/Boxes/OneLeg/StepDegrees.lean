module

public import W1Infinity.Boxes.OneLeg.StepStates
public import W1Infinity.Yangian.InducedModules.InductionCharacter
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Degrees on a subspace stable under the shifted algebra

A homogeneous basis counts the degrees of the subspace in the ambient module. Commuting `ψ₂` through a raising
polynomial or `f₀` proves the two shift properties.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.Shifted

open VertexAlgebraTools GeneratingFunctions Polynomial

variable {I K M : Type*} [Field K] [Algebra ℚ K] [AddCommGroup M] [Module K M]
  {S : Submodule K M} (b : Module.Basis I K S) (w : I → ℕ)

/-- Degree n regarded as a subspace of the ambient representation. -/
def piece (n : ℤ) := (basisWt b w n).map S.subtype

/-- A basis for the degree in the ambient representation. -/
def pieceBasis (n : ℕ) : Module.Basis {i // w i = n} K (piece b w n) :=
  (basisWtBasis b w n).map (Submodule.equivMapOfInjective S.subtype S.subtype_injective _)

variable {D : Module.End K S} {h a c : K} {E F Ψ : ℕ → Module.End K M}

/-- The intrinsic degree agrees with the ambient Cartan eigenvalue test. -/
theorem mem_piece (hd : ∀ x : S, (D x).val = Ψ 2 x.val)
    (hb : ∀ i, relativeDegree h D (b i) = (w i : K) • b i) (n : ℤ) (x : M) :
    x ∈ piece b w n ↔ x ∈ S ∧ Ψ 2 x = (h + 2*(n : K)) • x := by
  have e (y : S) : y ∈ basisWt b w n ↔ Ψ 2 y.val = (h + 2*(n : K)) • y.val := by
    rw [mem_basisWt_iff_eigen hb]
    constructor
    · intro he
      have h1 := congrArg Subtype.val (congrArg (fun z : S => (2 : K) • z) he)
      dsimp only [relativeDegree, LinearMap.smul_apply] at h1
      rw [← ratHalf_eq_ratInv, smul_smul, two_mul_ratHalf, one_smul] at h1
      change Ψ 2 y.val = _
      rw [← hd]
      rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, Submodule.coe_sub,
        Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower] at h1
      linear_combination (norm := module) h1
    · intro he
      have hd' : D y = (h + 2*(n : K)) • y := Subtype.ext ((hd y).trans he)
      rw [relativeDegree, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
        hd', add_smul, add_sub_cancel_left, mul_smul, smul_smul, ← ratHalf_eq_ratInv, ratHalf_mul_two, one_smul]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.property, (e y).mp hy⟩
  · rintro ⟨hx, he⟩
    exact ⟨⟨x, hx⟩, (e _).mpr he, rfl⟩

/-- A homogeneous basis and stability under the shifted currents give the degree conditions. -/
theorem step_grading [∀ n, Finite {i // w i = n}]
    (hY : Relations (sigma₂ a c) (sigma₃ a c) E F Ψ)
    (hd : ∀ x : S, (D x).val = Ψ 2 x.val)
    (hb : ∀ i, relativeDegree h D (b i) = (w i : K) • b i)
    (he : ∀ x ∈ S, ∀ p, polyOp E (X*p) x ∈ S) (hf : ∀ x ∈ S, F 0 x ∈ S) :
    StepGrading E F (fun n => piece b w n) w := by
  have low (n : ℤ) (x : M) (hx : x ∈ piece b w (n+1)) : F 0 x ∈ piece b w n := by
    rw [mem_piece b w hd hb] at hx ⊢
    refine ⟨hf _ hx.1, ?_⟩
    have h1 := LinearMap.congr_fun (hY.psi2_f 0) x
    rw [lie_apply_of_eigenvector hx.2, LinearMap.neg_apply, LinearMap.smul_apply] at h1
    push_cast at h1
    linear_combination (norm := module) h1
  refine ⟨fun n => Module.Finite.of_basis (pieceBasis b w n),
    fun n => Module.finrank_eq_nat_card_basis (pieceBasis b w n), ?_, ?_, ?_⟩
  · intro n x hx p
    rw [mem_piece b w hd hb] at hx ⊢
    refine ⟨he _ hx.1 _, ?_⟩
    rw [apply_polyOp_of_lie hY.psi2_e hx.2]
    congr 1
    push_cast
    ring
  · intro x hx
    have h1 := low (-1) x (by simpa using hx)
    simpa [piece, basisWt_neg (by decide : (-1 : ℤ) < 0)] using h1
  · intro n x hx
    exact low n x (by simpa using hx)

end W1Infinity.Yangian.Shifted
