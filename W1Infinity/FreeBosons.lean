module

public import W1Infinity.Compare

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Free bosons of the third kind

Let `ε₁, ε₂` be units and `φ = -1/(ε₁ε₂)`. At `ψ = N φ` there is a homomorphism `W1Inf.toFock` from `W1Inf R ε₁ ε₂ ψ` to
`N` free bosons `j₀, …, j_{N-1}` of level `φ`. The images of the generators `u_1, …, u_N` are given by the expansion
`(ε₃∂ - ε₁ε₂ j₀) ⋯ (ε₃∂ - ε₁ε₂ j_{N-1}) = (ε₃∂)^N + ε₁ε₂ ∑_{s=1}^N (-1)^s u_s (ε₃∂)^{N-s}`, and the `u_s` with `s > N`
map to zero. The images are computed by the recursion `miura`.

* `W1Inf.toFock_eq_zero`: the map is injective on weights at most `N`.
* `W1Inf.eq_zero_of_fock`: an element of the universal algebra over `ℚ[ε₁, ε₂, ψ]` vanishes if its
  images in `N` free bosons vanish for all `N` and all nonzero rational `ε₁, ε₂`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.VOA W1Infinity.Fock VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact

/-! ### The Miura recursion -/

section Miura

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The fields `u_s = miura p q φ N s` in the expansion `(q∂ - p j₀) ⋯ (q∂ - p j_{N-1}) = p ∑ₛ (-1)^s u_s (q∂)^{N-s}`
for `N` bosons of level `φ` with `p φ = -1`. The entry `s = 0` is `1/p = -φ`. Here `p = ε₁ε₂` and `q = ε₃`. -/
def miura (p q φ : R) : (N : ℕ) → ℕ → MultiHeisenbergVOA R N φ
  | _, 0 => -(φ • vac (𝕜 := R))
  | 0, _ + 1 => 0
  | N + 1, s + 1 =>
    MultiHeisenbergVOA.embedSucc (miura p q φ N (s + 1)) +
      p • prod (𝕜 := R) (-1) (MultiHeisenbergVOA.J 0)
        (MultiHeisenbergVOA.embedSucc (miura p q φ N s)) -
      q • T (𝕜 := R) (MultiHeisenbergVOA.embedSucc (miura p q φ N s))

variable (p q φ : R)

theorem miura_zero (N : ℕ) : miura p q φ N 0 = -(φ • vac (𝕜 := R)) := by cases N <;> rfl

theorem miura_rank_zero (s : ℕ) : miura p q φ 0 (s + 1) = 0 := rfl

theorem miura_succ_succ (N s : ℕ) :
    miura p q φ (N + 1) (s + 1) =
      MultiHeisenbergVOA.embedSucc (miura p q φ N (s + 1)) +
        p • prod (𝕜 := R) (-1) (MultiHeisenbergVOA.J 0)
          (MultiHeisenbergVOA.embedSucc (miura p q φ N s)) -
        q • T (𝕜 := R) (MultiHeisenbergVOA.embedSucc (miura p q φ N s)) := rfl

end Miura

/-! ### The homomorphism -/

section Level

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The level `-1/(ε₁ε₂)` of a boson of the third kind. -/
def level₃ (ε₁ ε₂ : Rˣ) : R := -((ε₁⁻¹ * ε₂⁻¹ : Rˣ) : R)

omit [Algebra ℚ R] in
theorem mul_level₃ (ε₁ ε₂ : Rˣ) : (ε₁ * ε₂ : R) * level₃ ε₁ ε₂ = -1 := by
  unfold level₃
  have h : ((ε₁ * ε₂ : Rˣ) : R) * ((ε₁⁻¹ * ε₂⁻¹ : Rˣ) : R) = 1 := by
    rw [← Units.val_mul, ← mul_inv, mul_inv_cancel, Units.val_one]
  rw [Units.val_mul] at h
  linear_combination -h

omit [Algebra ℚ R] in
theorem alphaOf_add_one (ε₁ ε₂ : Rˣ) : alphaOf ε₁ ε₂ + 1 = (ε₂ : R) ^ 2 * level₃ ε₁ ε₂ := by
  unfold alphaOf level₃
  rw [Units.val_mul]
  have h : (ε₂ : R) * ((ε₂⁻¹ : Rˣ) : R) = 1 := Units.mul_inv _
  linear_combination ((ε₂ : R) * ((ε₁⁻¹ : Rˣ) : R)) * h

omit [Algebra ℚ R] in
theorem lamOf_level₃ (ε₁ ε₂ : Rˣ) (N : ℕ) : lamOf (ε₁ : R) ε₂ (N * level₃ ε₁ ε₂) = N := by
  unfold lamOf
  linear_combination (-(N : R)) * mul_level₃ ε₁ ε₂

/-- Rescaling the bosons commutes with adding a boson. -/
theorem scaleBoson_embedSucc {L : ℕ} (u κ κ' : R) (v : MultiHeisenbergVOA R L κ) :
    scaleBoson u κ κ' (MultiHeisenbergVOA.embedSucc v) =
      MultiHeisenbergVOA.embedSucc (scaleBoson u κ κ' v) := by
  apply MultiHeisenbergVOA.ext
  rw [scaleBoson_val, MultiHeisenbergVOA.embedSucc_apply, MultiHeisenbergVOA.embedSucc_apply,
    MultiHeisenbergVOA.renameBosons_val, MultiHeisenbergVOA.renameBosons_val, scaleBoson_val]
  exact scaleBoson_embedSucc_val v.val

theorem scaleBoson_miuraU_eq (ε₁ ε₂ : Rˣ) (N s : ℕ) :
    ((ε₁ : R) ^ s * ((ε₁⁻¹ * ε₂⁻¹ : Rˣ) : R)) •
      scaleBoson (ε₂ : R) (alphaOf ε₁ ε₂ + 1) (level₃ ε₁ ε₂)
        (MultiHeisenbergVOA.miuraU (alphaOf ε₁ ε₂) N s) =
      miura (ε₁ * ε₂ : R) (-ε₁ - ε₂) (level₃ ε₁ ε₂) N s := by
  have hκ := alphaOf_add_one ε₁ ε₂
  have hvac : ∀ N : ℕ, scaleBoson (ε₂ : R) (alphaOf ε₁ ε₂ + 1) (level₃ ε₁ ε₂)
      (MultiHeisenbergVOA.vac : MultiHeisenbergVOA R N _) = vac (𝕜 := R) :=
    fun N => (scaleBoson_isVertexHom hκ).map_vac
  have h0 : ∀ N : ℕ, ((ε₁ : R) ^ 0 * ((ε₁⁻¹ * ε₂⁻¹ : Rˣ) : R)) •
      scaleBoson (ε₂ : R) (alphaOf ε₁ ε₂ + 1) (level₃ ε₁ ε₂)
        (MultiHeisenbergVOA.miuraU (alphaOf ε₁ ε₂) N 0) =
      miura (ε₁ * ε₂ : R) (-ε₁ - ε₂) (level₃ ε₁ ε₂) N 0 := by
    intro N
    rw [MultiHeisenbergVOA.miuraU_zero_spin, hvac, miura_zero, pow_zero, one_mul]
    unfold level₃
    rw [neg_smul, neg_neg]
  induction N generalizing s with
  | zero =>
    cases s with
    | zero => exact h0 0
    | succ s => rw [MultiHeisenbergVOA.miuraU_zero_rank, map_zero, smul_zero, miura_rank_zero]
  | succ N ih =>
    cases s with
    | zero => exact h0 _
    | succ s =>
      have hh := scaleBoson_isVertexHom (L := N + 1) hκ
      have e1 := hh.map_T
        (MultiHeisenbergVOA.embedSucc (MultiHeisenbergVOA.miuraU (alphaOf ε₁ ε₂) N s))
      have e2 := scaleBoson_mode hκ (0 : Fin (N + 1)) (-1)
        (MultiHeisenbergVOA.embedSucc (MultiHeisenbergVOA.miuraU (alphaOf ε₁ ε₂) N s))
      rw [scaleBoson_embedSucc] at e1 e2
      rw [MultiHeisenbergVOA.miuraU_succ_succ, map_sub, map_add, scaleBoson_embedSucc, e2,
        map_smul (scaleBoson _ _ _), ← MultiHeisenbergVOA.T_eq, e1, miura_succ_succ, ← ih, ← ih]
      simp only [map_smul, LinearMap.smul_apply]
      have hα : (ε₁ : R) * alphaOf ε₁ ε₂ = -ε₁ - ε₂ := by
        unfold alphaOf
        have h : (ε₁ : R) * ((ε₁⁻¹ : Rˣ) : R) = 1 := Units.mul_inv _
        linear_combination (-(ε₂ : R)) * h
      rw [← hα]
      module

end Level

namespace W1Inf

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- **Free-field realization.** The homomorphism from `W_{1+∞}` at `ψ = N φ`, `φ = -1/(ε₁ε₂)`, to
`N` free bosons of level `φ`. -/
def toFock (ε₁ ε₂ : Rˣ) (N : ℕ) :
    VertexAlgHom R (W1Inf R ε₁ ε₂ (N * level₃ ε₁ ε₂)) (MultiHeisenbergVOA R N (level₃ ε₁ ε₂)) :=
  (scaleBoson_isVertexHom (alphaOf_add_one ε₁ ε₂)).toHom.comp
    ((truncationWInfToBoson (alphaOf ε₁ ε₂) N).comp
      ((UniversalW1InfAt.castParamHom (lamOf_level₃ ε₁ ε₂ N)).comp
        (toRational ε₁ ε₂ (N * level₃ ε₁ ε₂)).hom))

theorem toFock_basis (ε₁ ε₂ : Rˣ) (N : ℕ) (m : WMonomial) :
    toFock ε₁ ε₂ N (basis m) = scaleBoson (ε₂ : R) (alphaOf ε₁ ε₂ + 1) (level₃ ε₁ ε₂)
      ((monUnit ε₁ ε₂ m : R) • evalMiuraPBW (alphaOf ε₁ ε₂) N m) := by
  change scaleBoson (ε₂ : R) (alphaOf ε₁ ε₂ + 1) (level₃ ε₁ ε₂)
    (truncationWInfToBoson (alphaOf ε₁ ε₂) N (UniversalW1InfAt.castParamHom _
      (toRational ε₁ ε₂ (N * level₃ ε₁ ε₂) (basis m)))) = _
  rw [toRational_basis, map_smul, UniversalW1InfAt.castParamHom_basisVec, map_smul,
    truncationWInfToBoson_basisVec]

theorem toFock_gen (ε₁ ε₂ : Rˣ) (N s : ℕ) :
    toFock ε₁ ε₂ N (gen (ε₁ : R) ε₂ _ s) =
      miura (ε₁ * ε₂ : R) (-ε₁ - ε₂) (level₃ ε₁ ε₂) N (s + 1) := by
  rw [gen_eq_basis, toFock_basis, evalMiuraPBW_single_one, Function.iterate_zero_apply, map_smul,
    ← scaleBoson_miuraU_eq, monUnit_single]
  congr 1
  unfold genUnit
  rw [Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val]
  have h : (ε₁ : R) * ((ε₁⁻¹ : Rˣ) : R) = 1 := Units.mul_inv _
  linear_combination (-(ε₁ : R) ^ s * ((ε₂⁻¹ : Rˣ) : R)) * h

omit [Algebra ℚ R] in
theorem scaleBoson_injective {L : ℕ} (u : Rˣ) (κ κ' : R) :
    Function.Injective (scaleBoson (L := L) (u : R) κ κ') := by
  intro v w h
  apply MultiHeisenbergVOA.ext
  have h1 : scalePoly L (u : R) v.val = scalePoly L (u : R) w.val :=
    congrArg MultiHeisenbergVOA.val h
  have h2 : (scalePoly L ((u⁻¹ : Rˣ) : R)).comp (scalePoly L (u : R)) = AlgHom.id R _ := by
    apply MvPolynomial.algHom_ext
    intro p
    simp only [scalePoly, AlgHom.comp_apply, MvPolynomial.aeval_X, map_mul, AlgHom.id_apply]
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq, ← mul_assoc,
      ← map_mul, Units.mul_inv, map_one, one_mul]
  have h3 := congrArg (scalePoly L ((u⁻¹ : Rˣ) : R)) h1
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, h2] at h3
  exact h3

/-- The free-field realization is injective on weights at most `N`. -/
theorem toFock_eq_zero {ε₁ ε₂ : Rˣ} {N : ℕ} {x : W1Inf R ε₁ ε₂ (N * level₃ ε₁ ε₂)}
    (hx : ∀ m, x.coeff m ≠ 0 → wMonWeight m ≤ N) (h : toFock ε₁ ε₂ N x = 0) : x = 0 := by
  classical
  have h1 : scaleBoson (ε₂ : R) (alphaOf ε₁ ε₂ + 1) (level₃ ε₁ ε₂)
      (∑ m ∈ x.coeff.support, (x.coeff m * monUnit ε₁ ε₂ m) •
        evalMiuraPBW (alphaOf ε₁ ε₂) N m) = 0 := by
    rw [← h]
    conv_rhs => rw [eq_sum_basis x, map_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smul (toFock ε₁ ε₂ N), toFock_basis, mul_smul, map_smul]
  have h2 := scaleBoson_injective ε₂ _ _ (h1.trans (map_zero _).symm)
  have h3 := linearIndependent_iff'.mp (evalMiuraPBW_linearIndependent_general (alphaOf ε₁ ε₂) N)
    (x.coeff.support.attach.image fun m =>
      ⟨m.1, inFilt_of_weight_le (hx m.1 (Finsupp.mem_support_iff.mp m.2))⟩)
    (fun m => x.coeff m.1 * monUnit ε₁ ε₂ m.1) (by
      rw [Finset.sum_image fun a _ b _ hab => Subtype.ext (congrArg (fun y => y.1) hab)]
      rw [← Finset.sum_attach] at h2
      exact h2)
  apply W1Inf.ext
  ext m
  by_contra hm
  have hm' : m ∈ x.coeff.support := Finsupp.mem_support_iff.mpr hm
  have h4 := h3 ⟨m, inFilt_of_weight_le (hx m hm)⟩
    (Finset.mem_image.mpr ⟨⟨m, hm'⟩, Finset.mem_attach _ _, rfl⟩)
  exact hm (by simpa using h4)

/-! ### Detection of identities -/

/-- A polynomial in `ε₁, ε₂, ψ` that vanishes at `ψ = -N/(ε₁ε₂)` for all large `N` is zero. -/
theorem par_eq_zero {P : Par} (N₀ : ℕ)
    (h : ∀ (a b : ℚˣ) (N : ℕ), N₀ ≤ N →
      paramHom (a : ℚ) b ((N : ℚ) * level₃ a b) P = 0) : P = 0 := by
  have hinf : ({x : ℚ | x ≠ 0}).Infinite := by
    have : ({x : ℚ | x ≠ 0}) = ({0} : Set ℚ)ᶜ := by ext; simp
    rw [this]; exact (Set.finite_singleton 0).infinite_compl
  refine MvPolynomial.funext_set (R := ℚ) (σ := Fin 3)
    ![{x : ℚ | x ≠ 0}, {x : ℚ | x ≠ 0}, Set.univ] ?_ fun x hx => ?_
  · intro i
    fin_cases i
    · exact hinf
    · exact hinf
    · exact Set.infinite_univ
  · have h0 : x 0 ≠ 0 := hx 0 trivial
    have h1 : x 1 ≠ 0 := hx 1 trivial
    let a : ℚˣ := Units.mk0 _ h0
    let b : ℚˣ := Units.mk0 _ h1
    -- the polynomial in the last variable
    let F : Polynomial ℚ :=
      MvPolynomial.aeval ![Polynomial.C (x 0), Polynomial.C (x 1), Polynomial.X] P
    have hF : ∀ t, F.eval t = MvPolynomial.eval ![x 0, x 1, t] P := by
      intro t
      have e : (Polynomial.evalRingHom t).comp
          (MvPolynomial.aeval ![Polynomial.C (x 0), Polynomial.C (x 1), Polynomial.X] :
            Par →ₐ[ℚ] Polynomial ℚ).toRingHom = MvPolynomial.eval ![x 0, x 1, t] := by
        apply MvPolynomial.ringHom_ext
        · intro q; simp
        · intro i; fin_cases i <;> simp
      exact RingHom.congr_fun e P
    have hP : ∀ t, paramHom (x 0) (x 1) t P = MvPolynomial.eval ![x 0, x 1, t] P := by
      intro t
      have e : paramHom (x 0) (x 1) t = MvPolynomial.eval ![x 0, x 1, t] := by
        apply MvPolynomial.ringHom_ext
        · intro q; simp [paramHom]
        · intro i; simp [paramHom]
      rw [e]
    have hF0 : F = 0 := by
      refine Polynomial.eq_zero_of_infinite_isRoot F ?_
      have hl : level₃ a b ≠ 0 := by
        intro h'
        have := mul_level₃ a b
        rw [h', mul_zero] at this
        exact absurd this (by norm_num)
      refine Set.Infinite.mono (s := Set.range fun k : ℕ => ((k + N₀ : ℕ) : ℚ) * level₃ a b) ?_
        (Set.infinite_range_of_injective fun k k' hk => by
          have := mul_right_cancel₀ hl hk
          have := Nat.cast_injective (R := ℚ) this
          omega)
      rintro _ ⟨k, rfl⟩
      rw [Set.mem_ofPred_eq, Polynomial.IsRoot, hF, ← hP]
      exact h a b (k + N₀) (by omega)
    have hx3 : x = ![x 0, x 1, x 2] := by ext i; fin_cases i <;> rfl
    rw [map_zero, hx3, ← hF, hF0, Polynomial.eval_zero]

/-- The universal algebra over `ℚ[ε₁, ε₂, ψ]`. -/
abbrev Univ : Type := W1Inf Par Par.e₁ Par.e₂ Par.ψ

/-- Specialization of the universal algebra. -/
abbrev ofUniv (ε₁ ε₂ ψ : R) : Univ →ₛₗ[paramHom ε₁ ε₂ ψ] W1Inf R ε₁ ε₂ ψ :=
  map (paramHom ε₁ ε₂ ψ) (paramHom_e₁ ε₁ ε₂ ψ) (paramHom_e₂ ε₁ ε₂ ψ) (paramHom_ψ ε₁ ε₂ ψ)

theorem ofUniv_isVertexHom (ε₁ ε₂ ψ : R) : IsVertexHom (ofUniv ε₁ ε₂ ψ) := map_isVertexHom _ _ _ _

/-- **Detection principle.** An element of the universal algebra vanishes if its images in `N` free
bosons vanish, for all `N` and all nonzero rational `ε₁, ε₂`. -/
theorem eq_zero_of_fock {x : Univ}
    (h : ∀ (a b : ℚˣ) (N : ℕ), toFock a b N (ofUniv (a : ℚ) b (N * level₃ a b) x) = 0) : x = 0 := by
  apply W1Inf.ext
  refine Finsupp.ext fun m => ?_
  refine par_eq_zero (x.coeff.support.sup wMonWeight) fun a b N hN => ?_
  have h1 := toFock_eq_zero (x := ofUniv (a : ℚ) b (N * level₃ a b) x) (fun m' hm' => ?_) (h a b N)
  · have h2 := congrArg (fun y => y.coeff m) h1
    exact h2
  · refine le_trans ?_ hN
    refine Finset.le_sup (f := wMonWeight) (Finsupp.mem_support_iff.mpr fun h0 => hm' ?_)
    change paramHom (a : ℚ) b (N * level₃ a b) (x.coeff m') = 0
    rw [h0, map_zero]

/-- Two elements of the universal algebra agree if their images in free bosons agree. -/
theorem eq_of_fock {x y : Univ}
    (h : ∀ (a b : ℚˣ) (N : ℕ), toFock a b N (ofUniv (a : ℚ) b (N * level₃ a b) x) =
      toFock a b N (ofUniv (a : ℚ) b (N * level₃ a b) y)) : x = y := by
  rw [← sub_eq_zero]
  refine eq_zero_of_fock fun a b N => ?_
  rw [map_sub, map_sub, h, sub_self]

end W1Inf

end W1Infinity
