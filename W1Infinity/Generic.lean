module

public import W1Infinity.NullVectors
public import W1Infinity.Scaling
public import Mathlib.RingTheory.AlgebraicIndependent.Basic

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# `W_{1+∞}` is simple at generic parameters

Rescaling `(ε₁, ε₂, ψ) ↦ (t ε₁, t ε₂, t⁻² ψ)` does not change the algebra, so it depends on two parameters, for
example `g = ε₁/ε₃` and `λ = -ε₁ε₂ψ`. If these two are algebraically independent over `ℚ`, the algebra has no null
vectors and is simple (`isSimple_of_algebraicIndependent`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.VOA W1Infinity.Fock VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact

namespace W1Inf

/-! ### Null vectors under rescaling -/

section Transport

variable {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₂ ψ ε₁' ε₂' ψ' : R}
  {φ : VertexAlgHom R (W1Inf R ε₁ ε₂ ψ) (W1Inf R ε₁' ε₂' ψ')} {c : ℕ → R}

/-- A homomorphism that rescales the generators rescales the monomials. -/
theorem hom_basis (h : ∀ s, φ (gen ε₁ ε₂ ψ s) = c s • gen ε₁' ε₂' ψ' s) (m : WMonomial) :
    φ (basis m) = ((wMonList m).map fun p => c p.1).prod • basis m := by
  rw [basis_eq_derivWord, basis_eq_derivWord, ← derivWord_smul]
  refine ((isVertexHom_of_hom φ).map_derivWord (gen ε₁ ε₂ ψ) (wMonList m)).trans ?_
  congr 1
  exact funext h

theorem hom_mem_wt (h : ∀ s, φ (gen ε₁ ε₂ ψ s) = c s • gen ε₁' ε₂' ψ' s) {d : ℤ} {x : W1Inf R ε₁ ε₂ ψ}
    (hx : x ∈ wt R ε₁ ε₂ ψ d) : φ x ∈ wt R ε₁' ε₂' ψ' d := by
  refine wt_induction (p := fun x => φ x ∈ wt R ε₁' ε₂' ψ' d) ?_ ?_ ?_ ?_ hx
  · rw [map_zero]; exact zero_mem _
  · intro x y hx hy; rw [map_add]; exact add_mem hx hy
  · intro r x hx; rw [map_smul]; exact Submodule.smul_mem _ r hx
  · intro m hm
    rw [hom_basis h]
    refine Submodule.smul_mem _ _ ?_
    have h1 := basis_mem_wt (R := R) (ε₁ := ε₁') (ε₂ := ε₂') (ψ := ψ') m
    rwa [hm] at h1

theorem vacCoeff_hom (h : ∀ s, φ (gen ε₁ ε₂ ψ s) = c s • gen ε₁' ε₂' ψ' s) (x : W1Inf R ε₁ ε₂ ψ) :
    vacCoeff R ε₁' ε₂' ψ' (φ x) = vacCoeff R ε₁ ε₂ ψ x := by
  induction x using homogeneous_induction with
  | h0 => rw [map_zero, map_zero, map_zero]
  | hadd x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | hhom d x hx =>
    by_cases hd : (d : ℤ) = 0
    · rw [hd] at hx
      rw [eq_smul_vac hx, map_smul, VertexAlgHom.map_vac, map_smul, map_smul, vacCoeff_vac, vacCoeff_vac]
    · rw [vacCoeff_of_wt hd hx, vacCoeff_of_wt hd (hom_mem_wt h hx)]

theorem hom_mem_rad (h : ∀ s, φ (gen ε₁ ε₂ ψ s) = c s • gen ε₁' ε₂' ψ' s) (hs : Function.Surjective φ)
    {x : W1Inf R ε₁ ε₂ ψ} (hx : x ∈ rad (vacCoeff R ε₁ ε₂ ψ)) : φ x ∈ rad (vacCoeff R ε₁' ε₂' ψ') :=
  fun b n => by
    obtain ⟨a, rfl⟩ := hs b
    rw [← VertexAlgHom.map_prod, vacCoeff_hom h]
    exact hx a n

/-- The radical in weight `d` vanishes when the specialized discriminant is a non-zero-divisor
at a point obtained by rescaling by a unit. -/
theorem eq_zero_of_mem_rad_rescaled {d : ℕ} (u : Rˣ) {ψ₀ : R} (hψ : ψ = (u : R) ^ 2 * ψ₀)
    (hd : ∀ r : R, paramHom ((u : R) * ε₁) ((u : R) * ε₂) ψ₀ (discriminant d) * r = 0 → r = 0)
    {x : W1Inf R ε₁ ε₂ ψ} (hx : x ∈ wt R ε₁ ε₂ ψ d) (h : x ∈ rad (vacCoeff R ε₁ ε₂ ψ)) : x = 0 := by
  subst hψ
  have hs : Function.Surjective (scaleInv ε₁ ε₂ ψ₀ u) := fun y => ⟨_, scaleInv_scaleHom ε₁ ε₂ ψ₀ u y⟩
  have h1 := eq_zero_of_mem_rad_of_mem_wt hd (hom_mem_wt (scaleInv_gen ε₁ ε₂ ψ₀ u) hx)
    (hom_mem_rad (scaleInv_gen ε₁ ε₂ ψ₀ u) hs h)
  rw [← scaleHom_scaleInv ε₁ ε₂ ψ₀ u x, h1, map_zero]

end Transport

/-! ### Two algebraically independent parameters -/

section Independent

/-- Clearing denominators in `P(-tg, t(g+1), l/(t²g(g+1)))`, written as an identity of polynomials in `t`, `g` and
`ψ = l/(t²g(g+1))`. -/
theorem exists_clear (P : Par) : ∃ (m : ℕ) (Q : Par),
    paramHom Par.e₁ Par.e₂ (Par.e₁ ^ 2 * (Par.e₂ * (Par.e₂ + 1)) * Par.ψ) Q =
      (Par.e₁ ^ 2 * (Par.e₂ * (Par.e₂ + 1))) ^ m *
        paramHom (-(Par.e₁ * Par.e₂)) (Par.e₁ * (Par.e₂ + 1)) Par.ψ P := by
  set D : Par := Par.e₁ ^ 2 * (Par.e₂ * (Par.e₂ + 1)) with hD
  have hDD : ∀ m : ℕ, paramHom Par.e₁ Par.e₂ (D * Par.ψ) (D ^ m) = D ^ m := fun m => by
    rw [map_pow]
    congr 1
    rw [hD]
    simp only [map_mul, map_pow, map_add, map_one, paramHom_e₁, paramHom_e₂]
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, MvPolynomial.C a, by simp [paramHom]⟩
  | add p q hp hq =>
    obtain ⟨m, Q, hQ⟩ := hp
    obtain ⟨m', Q', hQ'⟩ := hq
    refine ⟨m + m', D ^ m' * Q + D ^ m * Q', ?_⟩
    rw [map_add, map_mul, map_mul, hDD, hDD, hQ, hQ', map_add]
    ring
  | mul_X p i hp =>
    obtain ⟨m, Q, hQ⟩ := hp
    fin_cases i
    · refine ⟨m, Q * -(Par.e₁ * Par.e₂), ?_⟩
      have e : paramHom (-(Par.e₁ * Par.e₂)) (Par.e₁ * (Par.e₂ + 1)) Par.ψ (MvPolynomial.X 0) =
        -(Par.e₁ * Par.e₂) := paramHom_e₁ _ _ _
      rw [map_mul, hQ, map_neg, map_mul, paramHom_e₁, paramHom_e₂, map_mul]
      change _ = _ * (_ * paramHom _ _ _ (MvPolynomial.X 0))
      rw [e, mul_assoc]
    · refine ⟨m, Q * (Par.e₁ * (Par.e₂ + 1)), ?_⟩
      have e : paramHom (-(Par.e₁ * Par.e₂)) (Par.e₁ * (Par.e₂ + 1)) Par.ψ (MvPolynomial.X 1) =
        Par.e₁ * (Par.e₂ + 1) := paramHom_e₂ _ _ _
      rw [map_mul, hQ, map_mul, map_add, map_one, paramHom_e₁, paramHom_e₂, map_mul]
      change _ = _ * (_ * paramHom _ _ _ (MvPolynomial.X 1))
      rw [e, mul_assoc]
    · refine ⟨m + 1, Q * Par.ψ, ?_⟩
      have e : paramHom (-(Par.e₁ * Par.e₂)) (Par.e₁ * (Par.e₂ + 1)) Par.ψ (MvPolynomial.X 2) = Par.ψ :=
        paramHom_ψ _ _ _
      rw [map_mul, hQ, paramHom_ψ, map_mul]
      change _ = _ * (_ * paramHom _ _ _ (MvPolynomial.X 2))
      rw [e]
      ring

/-- The identity `exists_clear` at elements of a ring. -/
theorem clear_apply {m : ℕ} {P Q : Par}
    (h : paramHom Par.e₁ Par.e₂ (Par.e₁ ^ 2 * (Par.e₂ * (Par.e₂ + 1)) * Par.ψ) Q =
      (Par.e₁ ^ 2 * (Par.e₂ * (Par.e₂ + 1))) ^ m *
        paramHom (-(Par.e₁ * Par.e₂)) (Par.e₁ * (Par.e₂ + 1)) Par.ψ P)
    {F : Type*} [CommRing F] [Algebra ℚ F] (t g z : F) :
    paramHom t g (t ^ 2 * (g * (g + 1)) * z) Q =
      (t ^ 2 * (g * (g + 1))) ^ m * paramHom (-(t * g)) (t * (g + 1)) z P := by
  have h1 := congrArg (paramHom t g z) h
  rw [map_mul, map_pow, ← RingHom.comp_apply, ← RingHom.comp_apply, ringHom_comp_paramHom,
    ringHom_comp_paramHom] at h1
  simpa only [map_mul, map_pow, map_add, map_one, map_neg, paramHom_e₁, paramHom_e₂, paramHom_ψ] using h1

theorem ne_zero_of_independent {K : Type*} [Field K] [Algebra ℚ K] {g l : K}
    (h : AlgebraicIndependent ℚ ![g, l]) : g ≠ 0 ∧ g + 1 ≠ 0 := by
  have hinj : Function.Injective (MvPolynomial.aeval (R := ℚ) ![g, l]) := h
  have hg : g ≠ 0 := fun h0 => by
    have h1 : MvPolynomial.aeval ![g, l] (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) =
        MvPolynomial.aeval ![g, l] (0 : MvPolynomial (Fin 2) ℚ) := by simp [h0]
    exact MvPolynomial.X_ne_zero 0 (hinj h1)
  have hg1 : g + 1 ≠ 0 := fun h0 => by
    have h1 : MvPolynomial.aeval ![g, l] (MvPolynomial.X 0 + 1 : MvPolynomial (Fin 2) ℚ) =
        MvPolynomial.aeval ![g, l] (0 : MvPolynomial (Fin 2) ℚ) := by simp [h0]
    have h2 := congrArg (MvPolynomial.eval ![(0 : ℚ), 0]) (hinj h1)
    simp at h2
  exact ⟨hg, hg1⟩

/-- A polynomial that vanishes at all rescalings `(-tg, t(g+1), λ/(t²g(g+1)))`, `t ∈ ℚ`, of one point is zero if `g` and
`λ` are algebraically independent. -/
theorem eq_zero_of_rescaled {K : Type*} [Field K] [Algebra ℚ K] {g l : K}
    (h : AlgebraicIndependent ℚ ![g, l]) {P : Par}
    (hP : ∀ t : ℚ, t ≠ 0 → paramHom (-(algebraMap ℚ K t * g)) (algebraMap ℚ K t * (g + 1))
      (l / (algebraMap ℚ K t ^ 2 * (g * (g + 1)))) P = 0) : P = 0 := by
  have hinj : Function.Injective (MvPolynomial.aeval (R := ℚ) ![g, l]) := h
  obtain ⟨hg, hg1⟩ := ne_zero_of_independent h
  obtain ⟨m, Q, hQ⟩ := exists_clear P
  -- `Q(t, g', l')` vanishes for all rational arguments with `t ≠ 0`
  have hQ0 : ∀ t g' l' : ℚ, t ≠ 0 → paramHom t g' l' Q = 0 := fun t g' l' ht => by
    let Qt : MvPolynomial (Fin 2) ℚ := paramHom (MvPolynomial.C t) (MvPolynomial.X 0) (MvPolynomial.X 1) Q
    have ht' : algebraMap ℚ K t ≠ 0 := (map_ne_zero _).mpr ht
    have h1 : MvPolynomial.aeval ![g, l] Qt = 0 := by
      have h2 := RingHom.congr_fun (ringHom_comp_paramHom (MvPolynomial.C t) (MvPolynomial.X 0)
        (MvPolynomial.X 1) (MvPolynomial.aeval (R := ℚ) ![g, l]).toRingHom) Q
      refine h2.trans ?_
      have e1 : (MvPolynomial.aeval (R := ℚ) ![g, l]).toRingHom (MvPolynomial.C t) = algebraMap ℚ K t :=
        MvPolynomial.aeval_C _ _
      have e2 : (MvPolynomial.aeval (R := ℚ) ![g, l]).toRingHom (MvPolynomial.X 0) = g :=
        MvPolynomial.aeval_X _ _
      have e3 : (MvPolynomial.aeval (R := ℚ) ![g, l]).toRingHom (MvPolynomial.X 1) = l :=
        MvPolynomial.aeval_X _ _
      have hd : algebraMap ℚ K t ^ 2 * (g * (g + 1)) ≠ 0 :=
        mul_ne_zero (pow_ne_zero 2 ht') (mul_ne_zero hg hg1)
      have h3 := clear_apply hQ (algebraMap ℚ K t) g (l / (algebraMap ℚ K t ^ 2 * (g * (g + 1))))
      rw [mul_div_cancel₀ _ hd, hP t ht, mul_zero] at h3
      rw [e1, e2, e3, h3]
    have h4 : Qt = 0 := hinj (h1.trans (map_zero _).symm)
    have h5 := RingHom.congr_fun (ringHom_comp_paramHom (MvPolynomial.C t) (MvPolynomial.X 0)
      (MvPolynomial.X 1) (MvPolynomial.aeval (R := ℚ) ![g', l']).toRingHom) Q
    have e1 : (MvPolynomial.aeval (R := ℚ) ![g', l']).toRingHom (MvPolynomial.C t) = t :=
      MvPolynomial.aeval_C _ _
    have e2 : (MvPolynomial.aeval (R := ℚ) ![g', l']).toRingHom (MvPolynomial.X 0) = g' :=
      MvPolynomial.aeval_X _ _
    have e3 : (MvPolynomial.aeval (R := ℚ) ![g', l']).toRingHom (MvPolynomial.X 1) = l' :=
      MvPolynomial.aeval_X _ _
    rw [e1, e2, e3] at h5
    rw [← h5]
    change (MvPolynomial.aeval (R := ℚ) ![g', l']) Qt = 0
    rw [h4, map_zero]
  -- hence `P` vanishes at rational points in general position
  have hP0 : P * (MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 0 + MvPolynomial.X 1)) = 0 := by
    refine MvPolynomial.funext fun x => ?_
    have hx : ∀ p : Par, MvPolynomial.eval x p = paramHom (x 0) (x 1) (x 2) p := fun p => by
      have e : MvPolynomial.eval x = paramHom (x 0) (x 1) (x 2) := by
        apply MvPolynomial.ringHom_ext
        · intro q; simp [paramHom]
        · intro i; fin_cases i <;> simp [paramHom]
      rw [e]
    rw [map_zero, map_mul, map_mul, map_mul, map_add, MvPolynomial.eval_X, MvPolynomial.eval_X, hx P]
    by_cases h0 : x 0 = 0
    · rw [h0]; ring
    by_cases h1 : x 1 = 0
    · rw [h1]; ring
    by_cases h2 : x 0 + x 1 = 0
    · rw [h2]; ring
    have h3 := clear_apply hQ (x 0 + x 1) (-x 0 / (x 0 + x 1)) (x 2)
    have e1 : -((x 0 + x 1) * (-x 0 / (x 0 + x 1))) = x 0 := by field_simp
    have e2 : (x 0 + x 1) * (-x 0 / (x 0 + x 1) + 1) = x 1 := by field_simp; ring
    have e3 : (x 0 + x 1) ^ 2 * (-x 0 / (x 0 + x 1) * (-x 0 / (x 0 + x 1) + 1)) = -(x 0 * x 1) := by
      linear_combination (-(x 0 + x 1) * (-x 0 / (x 0 + x 1))) * -e2 - x 1 * e1
    rw [hQ0 _ _ _ h2, e1, e2, e3] at h3
    have h4 := (mul_eq_zero.mp h3.symm).resolve_left (pow_ne_zero m (neg_ne_zero.mpr (mul_ne_zero h0 h1)))
    rw [h4, zero_mul]
  refine (mul_eq_zero.mp hP0).resolve_right (mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero 0)
    (MvPolynomial.X_ne_zero 1)) fun h0 => ?_)
  have h1 := congrArg (MvPolynomial.eval ![(1 : ℚ), 0, 0]) h0
  simp at h1

variable {K : Type*} [Field K] [Algebra ℚ K] {ε₁ ε₂ ψ : K}

/-- **`W_{1+∞}` has no null vectors at generic parameters**: it is enough that the two scale-invariant parameters
`g = ε₁/ε₃` and `λ = -ε₁ε₂ψ` are algebraically independent over `ℚ`. -/
theorem eq_zero_of_mem_rad_of_algebraicIndependent (h₃ : eps₃ ε₁ ε₂ ≠ 0)
    (h : AlgebraicIndependent ℚ ![ε₁ / eps₃ ε₁ ε₂, -(ε₁ * ε₂ * ψ)]) {x : W1Inf K ε₁ ε₂ ψ}
    (hx : x ∈ rad (vacCoeff K ε₁ ε₂ ψ)) : x = 0 := by
  obtain ⟨S, -, h2⟩ := wt_decomp x
  rw [h2]
  refine Finset.sum_eq_zero fun d _ => ?_
  by_cases hd0 : 0 ≤ d
  swap
  · exact eq_zero_of_wt_neg (by omega) (wtProj_mem d x)
  obtain ⟨e, rfl⟩ := Int.eq_ofNat_of_zero_le hd0
  -- some rescaling avoids the zeros of the discriminant
  obtain ⟨t, ht, hdisc⟩ : ∃ t : ℚ, t ≠ 0 ∧ paramHom (-(algebraMap ℚ K t * (ε₁ / eps₃ ε₁ ε₂)))
      (algebraMap ℚ K t * (ε₁ / eps₃ ε₁ ε₂ + 1)) (-(ε₁ * ε₂ * ψ) / (algebraMap ℚ K t ^ 2 *
        (ε₁ / eps₃ ε₁ ε₂ * (ε₁ / eps₃ ε₁ ε₂ + 1)))) (discriminant e) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact discriminant_ne_zero e (eq_zero_of_rescaled h hcon)
  obtain ⟨hg, hg1⟩ := ne_zero_of_independent h
  have ht' : algebraMap ℚ K t ≠ 0 := (map_ne_zero _).mpr ht
  have h1 : ε₁ ≠ 0 := fun h0 => hg (by rw [h0, zero_div])
  have e2 : ε₁ / eps₃ ε₁ ε₂ + 1 = -ε₂ / eps₃ ε₁ ε₂ := by
    rw [div_add_one h₃]
    congr 1
    unfold eps₃; ring
  have h2' : ε₂ ≠ 0 := fun h0 => hg1 (by rw [e2, h0, neg_zero, zero_div])
  let u : Kˣ := Units.mk0 (-(algebraMap ℚ K t) / eps₃ ε₁ ε₂) (div_ne_zero (neg_ne_zero.mpr ht') h₃)
  refine eq_zero_of_mem_rad_rescaled u (ψ₀ := -(ε₁ * ε₂ * ψ) / (algebraMap ℚ K t ^ 2 *
    (ε₁ / eps₃ ε₁ ε₂ * (ε₁ / eps₃ ε₁ ε₂ + 1)))) ?_ (fun r hr => ?_) (wtProj_mem _ _) (wtProj_mem_rad hx _)
  · change ψ = (-(algebraMap ℚ K t) / eps₃ ε₁ ε₂) ^ 2 * _
    rw [e2]
    field_simp
  · have e3 : (u : K) * ε₁ = -(algebraMap ℚ K t * (ε₁ / eps₃ ε₁ ε₂)) := by
      change -(algebraMap ℚ K t) / eps₃ ε₁ ε₂ * ε₁ = _
      ring
    have e4 : (u : K) * ε₂ = algebraMap ℚ K t * (ε₁ / eps₃ ε₁ ε₂ + 1) := by
      change -(algebraMap ℚ K t) / eps₃ ε₁ ε₂ * ε₂ = _
      rw [e2]; ring
    rw [e3, e4] at hr
    exact (mul_eq_zero.mp hr).resolve_left hdisc

/-- **`W_{1+∞}` is simple at generic parameters.** -/
theorem isSimple_of_algebraicIndependent (h₃ : eps₃ ε₁ ε₂ ≠ 0)
    (h : AlgebraicIndependent ℚ ![ε₁ / eps₃ ε₁ ε₂, -(ε₁ * ε₂ * ψ)]) : IsSimple K ε₁ ε₂ ψ :=
  isSimple_iff.mpr fun _ hx => eq_zero_of_mem_rad_of_algebraicIndependent h₃ h hx

end Independent

end W1Inf

end W1Infinity
