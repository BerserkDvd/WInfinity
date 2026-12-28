module

public import W1Infinity.Yangian.M2Vacuum

import W1Infinity.ParameterRoots
import Mathlib.RingTheory.Adjoin.Polynomial.Basic

/-!
# The mode omitted by the shifted affine Yangian

The commuting modes `ψ₀` and `e₀` generate a polynomial ring over the base. It meets
the shifted algebra in `R[ψ₀]` and the M2 image in `R`. Thus over any nonzero rational
algebra both inclusions in `M2 image < shifted < affine Yangian` are strict.

On the vacuum module of `W_{1+∞}`, the only polynomials in `e₀` belonging to the image
of the shifted algebra are scalars, at every level including zero.

The shifted modes preserve the vacuum line. In contrast, applying `e₀ⁿ` to the vacuum
produces the PBW vector of `n` undifferentiated currents. Its coefficient detects the
coefficient of degree `n` without dividing by the level or assuming a field. An injective
extension splitting the parameter cubic then gives the result for arbitrary `σ₂, σ₃`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Inf

open W1Infinity.VOA W1Infinity.Fock VertexSuperAlgebra
open Yangian.Shifted Polynomial

attribute [local instance] VertexModule.adjoint

variable {R : Type*} [CommRing R] [Algebra ℚ R] (ε₁ ε₂ ψ : R)

local notation "V" => W1Inf R ε₁ ε₂ ψ
local notation "E" => modeJ ε₁ ε₂ ψ V (-1)

/-- Repeated creation by the current gives the corresponding ordered PBW monomial. -/
theorem modeJ_pow_vac (n : ℕ) :
    (E ^ n) (vac (𝕜 := R)) = basis (Finsupp.single (0, 0) n) := by
  have hw (k : ℕ) : wMonList (Finsupp.single (0, 0) k) = List.replicate k (0, 0) := by
    by_cases hk : k = 0
    · simp [hk, wMonList_zero]
    · simp [wMonList, Finsupp.support_single _ hk]
  induction n with
  | zero => rw [pow_zero, one_apply_eq_self, Finsupp.single_zero, vac_eq_basis]
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, basis_eq_derivWord, basis_eq_derivWord,
      hw, hw, List.replicate_succ, derivWord_cons]
    rfl

/-- Read a polynomial in `J₋₁` off its value on the vacuum, coefficient by coefficient. -/
theorem coeff_aeval_modeJ_vac (p : R[X]) (n : ℕ) :
    ((aeval E p) (vac (𝕜 := R))).coeff (Finsupp.single (0, 0) n) = p.coeff n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, LinearMap.add_apply, coeff_add, Finsupp.add_apply, hp, hq, Polynomial.coeff_add]
  | monomial k a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, aeval_C, map_pow, aeval_X,
      mul_apply_eq_comp, modeJ_pow_vac, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
      one_apply_eq_self, coeff_smul, coeff_basis, Finsupp.smul_apply, smul_eq_mul,
      C_mul_X_pow_eq_monomial, coeff_monomial_apply]
    by_cases h : k = n
    · simp [h]
    · have hn : (Finsupp.single (0, 0) n : WMonomial) ≠ Finsupp.single (0, 0) k :=
        fun eq => h (Finsupp.single_injective _ eq.symm)
      rw [Finsupp.single_eq_of_ne hn, mul_zero, ite_eq_right h]

/-- In the vacuum representation the M2 image contains precisely the constant polynomials
in the missing current mode. This statement includes the level-zero representation. -/
theorem aeval_modeJ_mem_m2Action_iff (p : R[X]) :
    aeval E p ∈ (m2Action ε₁ ε₂ ψ V).range ↔ p = C (p.coeff 0) := by
  constructor
  · rw [AlgHom.mem_range]
    rintro ⟨a, ha⟩
    obtain ⟨r, hr⟩ := m2Action_vac ε₁ ε₂ a
    have hv : (aeval E p) (vac (𝕜 := R)) = (aeval E (C r)) (vac (𝕜 := R)) := by
      rw [← ha, hr, aeval_C, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self]
    have hp : p = C r := by
      ext n
      rw [← coeff_aeval_modeJ_vac ε₁ ε₂ ψ p n, hv, coeff_aeval_modeJ_vac]
    simp [hp]
  · intro h
    rw [h, aeval_C]
    exact Subalgebra.algebraMap_mem _ _

end W1Infinity.W1Inf

namespace W1Infinity.Yangian.Shifted

open AffineYangian Polynomial

attribute [local instance] VertexModule.adjoint

variable {R : Type*} [CommRing R] (σ₂ σ₃ : R)

/-- Evaluate a polynomial in two variables, the inner variable at the central mode `ψ₀`
and the outer variable at `e₀`. -/
def evalPsiE : Polynomial R[X] →+* AffineYangian σ₂ σ₃ :=
  eval₂RingHom' (aeval (psi σ₂ σ₃ 0)).toRingHom (e σ₂ σ₃ 0) fun p => by
    change Commute (aeval (psi σ₂ σ₃ 0) p) (e σ₂ σ₃ 0)
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact hp.add_left hq
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, aeval_C, map_pow, aeval_X]
      have hc : Commute (psi σ₂ σ₃ 0) (e σ₂ σ₃ 0) := (psi_zero_comm _).symm
      exact (Algebra.commute_algebraMap_left a _).mul_left (hc.pow_left n)

/-- A polynomial independent of the outer variable evaluates in the central subalgebra. -/
@[simp] theorem evalPsiE_C (p : R[X]) :
    evalPsiE σ₂ σ₃ (C p) = aeval (psi σ₂ σ₃ 0) p :=
  eval₂_C _ _

/-- A polynomial independent of the inner variable evaluates at the missing mode. -/
@[simp] theorem evalPsiE_map_C (p : R[X]) :
    evalPsiE σ₂ σ₃ (p.map C) = aeval (e σ₂ σ₃ 0) p := by
  change eval₂ (aeval (psi σ₂ σ₃ 0)).toRingHom _ (p.map C) = _
  rw [eval₂_map, aeval_def]
  have h : (aeval (psi σ₂ σ₃ 0)).toRingHom.comp C = algebraMap R _ :=
    RingHom.ext fun r => aeval_C _ r
  rw [h]

/-- The outer indeterminate represents `e₀`. -/
@[simp] theorem evalPsiE_X : evalPsiE σ₂ σ₃ X = e σ₂ σ₃ 0 :=
  eval₂_X _ _

/-- Every element generated by the two commuting modes admits a polynomial expression. -/
theorem exists_evalPsiE_of_mem {x : AffineYangian σ₂ σ₃}
    (hx : x ∈ Algebra.adjoin R {psi σ₂ σ₃ 0, e σ₂ σ₃ 0}) :
    ∃ p, evalPsiE σ₂ σ₃ p = x := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact ⟨C X, by rw [evalPsiE_C, aeval_X]⟩
    · exact ⟨X, evalPsiE_X _ _⟩
  | algebraMap r => exact ⟨C (C r), by rw [evalPsiE_C, aeval_C]⟩
  | add x y _ _ hx hy =>
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := hy
    exact ⟨p + q, map_add _ _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := hy
    exact ⟨p * q, map_mul _ _ _⟩

/-- Evaluation in the vacuum representation at the indeterminate level. Only the
coefficients of the outer polynomial change under the extension splitting the cubic. -/
theorem action_evalPsiE {S : Type*} [CommRing S] [Algebra ℚ S] (g : R[X] →+* S) {a b : S}
    (h₂ : g (C σ₂) = sigma₂ a b) (h₃ : g (C σ₃) = sigma₃ a b) (p : Polynomial R[X]) :
    W1Inf.yangianAction a b (g X) (W1Inf S a b (g X))
      (specialize (g.comp C) h₂ h₃ (evalPsiE σ₂ σ₃ p)) =
      aeval (W1Inf.modeJ a b (g X) (W1Inf S a b (g X)) (-1)) (p.map g) := by
  let ρ := W1Inf.yangianAction a b (g X) (W1Inf S a b (g X))
  let i := g.comp (C : R →+* R[X])
  let φ := ρ.toRingHom.comp (specialize i h₂ h₃)
  have hc : (algebraMap S _).comp i = (specialize i h₂ h₃).comp (algebraMap R _) :=
    RingHom.ext fun r => (specialize_scalar i h₂ h₃ r).symm
  have he : φ (e σ₂ σ₃ 0) = W1Inf.modeJ a b (g X) (W1Inf S a b (g X)) (-1) := by
    change ρ (specialize i h₂ h₃ _) = _
    rw [specialize_e, W1Inf.yangianAction_e]
    rfl
  have hcoef : φ.comp (aeval (psi σ₂ σ₃ 0)).toRingHom = (algebraMap S _).comp g := by
    apply RingHom.ext
    intro q
    change ρ (specialize i h₂ h₃ (aeval (psi σ₂ σ₃ 0) q)) = algebraMap S _ (g q)
    rw [map_aeval_eq_aeval_map hc, specialize_psi, ← aeval_algHom_apply,
      W1Inf.yangianAction_psi, W1Inf.yangianPsi_zero, ← Algebra.algebraMap_eq_smul_one,
      aeval_algebraMap_apply_eq_algebraMap_eval, eval_map]
    unfold i
    rw [← hom_eval₂, eval₂_C_X]
  change φ (eval₂ (aeval (psi σ₂ σ₃ 0)).toRingHom (e σ₂ σ₃ 0) p) = _
  rw [hom_eval₂, hcoef, he, aeval_def, eval₂_map]

variable [Algebra ℚ R]

/-- Inside the affine Yangian, `R[ψ₀,e₀]` meets the shifted algebra in `R[ψ₀]`. -/
theorem evalPsiE_mem_shifted_iff (p : Polynomial R[X]) :
    evalPsiE σ₂ σ₃ p ∈ shifted σ₂ σ₃ ↔ p = C (p.coeff 0) := by
  constructor
  · intro h
    nontriviality R
    obtain ⟨S, _, g, hg, a, b, h₂, h₃⟩ := exists_parameter_roots (C σ₂) (C σ₃)
    let : Algebra ℚ S := ((g.comp (C : R →+* R[X])).comp (algebraMap ℚ R)).toAlgebra
    have hs := specialize_mem_shifted (g.comp C) h₂ h₃ h
    apply Polynomial.map_injective g hg
    rw [map_C, ← coeff_map]
    apply (W1Inf.aeval_modeJ_mem_m2Action_iff a b (g X) _).mp
    rw [← W1Inf.shiftedAction_eq_m2Action]
    exact ⟨_, hs, action_evalPsiE σ₂ σ₃ g h₂ h₃ p⟩
  · intro h
    rw [h, evalPsiE_C]
    have hz := (shifted_le_iff.mp (le_refl (shifted σ₂ σ₃))).2.2 0
    apply (Algebra.adjoin_singleton_le hz)
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact ⟨_, rfl⟩

/-- The two commuting modes `ψ₀` and `e₀` generate a polynomial algebra. -/
theorem evalPsiE_injective : Function.Injective (evalPsiE σ₂ σ₃) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  have h := (evalPsiE_mem_shifted_iff σ₂ σ₃ p).mp (hp ▸ zero_mem _)
  rw [h, evalPsiE_C] at hp
  have hz := aeval_psi_injective σ₂ σ₃ (hp.trans (map_zero _).symm)
  rw [h, hz, map_zero]

/-- The M2 image meets `R[ψ₀,e₀]` only in the scalars. -/
theorem evalPsiE_mem_range_iff (p : Polynomial R[X]) :
    evalPsiE σ₂ σ₃ p ∈ (m2ToYangian σ₂ σ₃).range ↔ p = C (C ((p.coeff 0).coeff 0)) := by
  constructor
  · intro h
    have hp := (evalPsiE_mem_shifted_iff σ₂ σ₃ p).mp (range_le_shifted _ _ h)
    rw [hp, evalPsiE_C, aeval_psi_mem_range_iff] at h
    exact hp.trans (congrArg C h)
  · intro h
    rw [h, evalPsiE_C, aeval_C]
    exact Subalgebra.algebraMap_mem _ _

/-- Intersection with the shifted subalgebra removes exactly the outer variable. -/
theorem shifted_inf_adjoin_psi_e :
    shifted σ₂ σ₃ ⊓ Algebra.adjoin R {psi σ₂ σ₃ 0, e σ₂ σ₃ 0} = Algebra.adjoin R {psi σ₂ σ₃ 0} := by
  apply le_antisymm
  · rintro x ⟨hs, hx⟩
    obtain ⟨p, rfl⟩ := exists_evalPsiE_of_mem σ₂ σ₃ hx
    rw [(evalPsiE_mem_shifted_iff σ₂ σ₃ p).mp hs, evalPsiE_C, Algebra.adjoin_singleton_eq_range_aeval]
    exact ⟨_, rfl⟩
  · apply Algebra.adjoin_singleton_le
    exact ⟨(shifted_le_iff.mp (le_refl _)).2.2 0, Algebra.subset_adjoin (.inl rfl)⟩

/-- Intersection with the M2 image removes both variables. -/
theorem range_inf_adjoin_psi_e :
    (m2ToYangian σ₂ σ₃).range ⊓ Algebra.adjoin R {psi σ₂ σ₃ 0, e σ₂ σ₃ 0} = ⊥ := by
  rw [← range_inf_adjoin_psi σ₂ σ₃, ← shifted_inf_adjoin_psi_e, ← inf_assoc,
    inf_eq_left.mpr (range_le_shifted _ _)]

/-- A polynomial in `e₀` belongs to the shifted algebra exactly when it is constant. -/
theorem aeval_e_zero_mem_shifted_iff (p : R[X]) :
    aeval (e σ₂ σ₃ 0) p ∈ shifted σ₂ σ₃ ↔ p = C (p.coeff 0) := by
  rw [← evalPsiE_map_C, evalPsiE_mem_shifted_iff, coeff_map, ← map_C]
  exact (Polynomial.map_injective C C_injective).eq_iff

/-- The omitted mode lies outside the shifted algebra over any nonzero rational algebra. -/
theorem e_zero_notMem_shifted [Nontrivial R] : e σ₂ σ₃ 0 ∉ shifted σ₂ σ₃ := by
  simpa using mt (aeval_e_zero_mem_shifted_iff σ₂ σ₃ X).mp (by simp)

/-- The shifted algebra is a proper subalgebra of the affine Yangian. -/
theorem shifted_lt_top [Nontrivial R] : shifted σ₂ σ₃ < ⊤ := by
  exact lt_of_le_not_ge le_top fun h => e_zero_notMem_shifted σ₂ σ₃ (h Algebra.mem_top)

end W1Infinity.Yangian.Shifted
