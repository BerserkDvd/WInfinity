module

public import W1Infinity.VertexAlgebra.Adjoint
public import W1Infinity.MiuraVacuum

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The contravariant form on free bosons

The Fock space of `N` free bosons of level `κ` is the polynomial ring in the creation modes. The form for which the
monomials are orthogonal, with the usual norms, is contravariant: the adjoint of `j₍ₙ₎` is `j₍₋ₙ₎`. Over an ordered
field with `κ > 0`, only the zero vector has norm zero (`polyForm_definite`).

At `(ε₁, ε₂, ψ) = (1, -1, N)`, where `ε₃ = 0`, the Miura fields are the elementary symmetric polynomials in `N`
bosons of level one, without derivatives, and they have adjoint modes. Hence null vectors of `W_{1+∞}` map to zero in
the Fock space, and `W_{1+∞}` has no null vectors of weight at most `N` at this point (`eq_zero_of_mem_rad_special`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.VOA W1Infinity.Fock VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact

/-! ### The form on polynomials -/

section Polynomial

variable {K : Type*} [CommRing K] {L : ℕ}

/-- The norm of a monomial in the creation modes. -/
def monNorm (κ : K) (m : (Fin L × ℕ) →₀ ℕ) : K :=
  m.prod fun p k => (k.factorial : K) * (((p.2 + 1 : ℕ) : K) * κ) ^ k

theorem monNorm_zero (κ : K) : monNorm (L := L) κ 0 = 1 := Finsupp.prod_zero_index

theorem monNorm_add_single (κ : K) (m : (Fin L × ℕ) →₀ ℕ) (p : Fin L × ℕ) :
    monNorm κ (m + Finsupp.single p 1) =
      ((m p + 1 : ℕ) : K) * (((p.2 + 1 : ℕ) : K) * κ) * monNorm κ m := by
  classical
  have h : ∀ m : (Fin L × ℕ) →₀ ℕ, ∀ S : Finset (Fin L × ℕ), m.support ⊆ S →
      monNorm κ m = ∏ q ∈ S, ((m q).factorial : K) * (((q.2 + 1 : ℕ) : K) * κ) ^ m q := fun m S hS =>
    Finsupp.prod_of_support_subset _ hS _ fun q _ => by rw [Nat.factorial_zero, Nat.cast_one, pow_zero, one_mul]
  have hS : (m + Finsupp.single p 1).support ⊆ insert p m.support := fun q hq => by
    by_cases hqp : q = p
    · rw [hqp]; exact Finset.mem_insert_self _ _
    · rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_of_ne hqp, add_zero] at hq
      exact Finset.mem_insert_of_mem (Finsupp.mem_support_iff.mpr hq)
  rw [h _ _ hS, h m _ (Finset.subset_insert p _),
    ← Finset.mul_prod_erase _ _ (Finset.mem_insert_self p _),
    ← Finset.mul_prod_erase (insert p m.support) _ (Finset.mem_insert_self p _)]
  have e : ∏ q ∈ (insert p m.support).erase p, (((m + Finsupp.single p 1 : (Fin L × ℕ) →₀ ℕ) q).factorial : K) *
      (((q.2 + 1 : ℕ) : K) * κ) ^ (m + Finsupp.single p 1 : (Fin L × ℕ) →₀ ℕ) q =
      ∏ q ∈ (insert p m.support).erase p, ((m q).factorial : K) * (((q.2 + 1 : ℕ) : K) * κ) ^ m q :=
    Finset.prod_congr rfl fun q hq => by
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hq), add_zero]
  rw [e, Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ, pow_succ]
  push_cast
  ring

/-- The form on polynomials with orthogonal monomials. -/
def polyForm (L : ℕ) (κ : K) :
    MvPolynomial (Fin L × ℕ) K →ₗ[K] MvPolynomial (Fin L × ℕ) K →ₗ[K] K :=
  (MvPolynomial.basisMonomials (Fin L × ℕ) K).constr K fun m => monNorm κ m • MvPolynomial.lcoeff K m

theorem polyForm_monomial (κ : K) (m : (Fin L × ℕ) →₀ ℕ) (g : MvPolynomial (Fin L × ℕ) K) :
    polyForm L κ (MvPolynomial.monomial m 1) g = monNorm κ m * g.coeff m := by
  have h := (MvPolynomial.basisMonomials (Fin L × ℕ) K).constr_basis K
    (fun m => monNorm κ m • MvPolynomial.lcoeff K m) m
  rw [MvPolynomial.coe_basisMonomials] at h
  unfold polyForm
  rw [h]
  rfl

theorem polyForm_symm (κ : K) (f g : MvPolynomial (Fin L × ℕ) K) : polyForm L κ f g = polyForm L κ g f := by
  classical
  have h : polyForm L κ = (polyForm L κ).flip := by
    refine (MvPolynomial.basisMonomials (Fin L × ℕ) K).ext fun m =>
      (MvPolynomial.basisMonomials (Fin L × ℕ) K).ext fun m' => ?_
    rw [LinearMap.flip_apply, MvPolynomial.coe_basisMonomials, polyForm_monomial, polyForm_monomial,
      MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    by_cases hm : m = m'
    · rw [hm]
    · rw [ite_eq_right hm, ite_eq_right (Ne.symm hm), mul_zero, mul_zero]
  exact congrArg (fun B => B f g) h

theorem polyForm_X_mul (κ : K) (p : Fin L × ℕ) (f g : MvPolynomial (Fin L × ℕ) K) :
    polyForm L κ (MvPolynomial.X p * f) g =
      polyForm L κ f ((((p.2 + 1 : ℕ) : K) * κ) • MvPolynomial.pderiv p g) := by
  have h : ((polyForm L κ).flip g).comp (LinearMap.mulLeft K (MvPolynomial.X p)) =
      (polyForm L κ).flip ((((p.2 + 1 : ℕ) : K) * κ) • MvPolynomial.pderiv p g) := by
    refine (MvPolynomial.basisMonomials (Fin L × ℕ) K).ext fun m => ?_
    rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.flip_apply, LinearMap.flip_apply,
      MvPolynomial.coe_basisMonomials]
    have e : (MvPolynomial.X p : MvPolynomial (Fin L × ℕ) K) * MvPolynomial.monomial m 1 =
        MvPolynomial.monomial (m + Finsupp.single p 1) 1 := by
      rw [mul_comm]
      exact MvPolynomial.monomial_mul_monomial.trans (by rw [one_mul])
    rw [e, polyForm_monomial, polyForm_monomial, monNorm_add_single, MvPolynomial.coeff_smul,
      MvPolynomial.coeff_pderiv, smul_eq_mul]
    push_cast
    ring
  exact congrArg (fun φ => φ f) h

theorem polyForm_eq_sum (κ : K) (f g : MvPolynomial (Fin L × ℕ) K) :
    polyForm L κ f g = ∑ m ∈ f.support, f.coeff m * (monNorm κ m * g.coeff m) := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  have e : MvPolynomial.monomial m (f.coeff m) = f.coeff m • MvPolynomial.monomial m (1 : K) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [e, map_smul, LinearMap.smul_apply, polyForm_monomial, smul_eq_mul]

end Polynomial

/-- Over an ordered field, if the level is positive, `(f, f) = 0` holds only for `f = 0`. -/
theorem polyForm_definite {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {L : ℕ} {κ : K}
    (hκ : 0 < κ) {f : MvPolynomial (Fin L × ℕ) K} (hf : polyForm L κ f f = 0) : f = 0 := by
  have hpos : ∀ m : (Fin L × ℕ) →₀ ℕ, 0 < monNorm κ m := fun m => by
    unfold monNorm
    exact Finset.prod_pos fun p _ => mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
      (pow_pos (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) hκ) _)
  rw [polyForm_eq_sum] at hf
  have h1 : ∀ m ∈ f.support, 0 ≤ f.coeff m * (monNorm κ m * f.coeff m) := fun m _ => by
    have e : f.coeff m * (monNorm κ m * f.coeff m) = monNorm κ m * (f.coeff m * f.coeff m) := by ring
    rw [e]
    exact mul_nonneg (hpos m).le (mul_self_nonneg _)
  refine MvPolynomial.ext _ _ fun m => ?_
  by_contra hm
  have hm' : m ∈ f.support := MvPolynomial.mem_support_iff.mpr hm
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg h1).mp hf m hm'
  rcases mul_eq_zero.mp h2 with h | h
  · exact hm h
  · exact hm ((mul_eq_zero.mp h).resolve_left (hpos m).ne')

/-! ### The form on Fock space -/

section Fock

variable {K : Type*} [CommRing K] [Algebra ℚ K] {L : ℕ} {κ : K}

/-- The underlying polynomial. -/
def fockVal (K : Type*) [CommRing K] (L : ℕ) (κ : K) :
    MultiHeisenbergVOA K L κ →ₗ[K] MvPolynomial (Fin L × ℕ) K where
  toFun v := v.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The contravariant form on the Fock space of `L` bosons of level `κ`. -/
def fockForm (K : Type*) [CommRing K] (L : ℕ) (κ : K) :
    MultiHeisenbergVOA K L κ →ₗ[K] MultiHeisenbergVOA K L κ →ₗ[K] K :=
  (polyForm L κ).compl₁₂ (fockVal K L κ) (fockVal K L κ)

omit [Algebra ℚ K] in
theorem fockForm_apply (v w : MultiHeisenbergVOA K L κ) : fockForm K L κ v w = polyForm L κ v.val w.val := rfl

theorem fockForm_vac (w : MultiHeisenbergVOA K L κ) :
    fockForm K L κ (vac (𝕜 := K)) w = MultiHeisenbergVOA.counit w := by
  rw [fockForm_apply, MultiHeisenbergVOA.counit_apply, MvPolynomial.aeval_zero, Algebra.algebraMap_self_apply]
  have e : (vac (𝕜 := K) : MultiHeisenbergVOA K L κ).val = MvPolynomial.monomial 0 1 := rfl
  rw [e, polyForm_monomial, monNorm_zero, one_mul]
  rfl

/-- The adjoint of `j₍ₙ₎` is `j₍₋ₙ₎`. -/
theorem fockForm_J (i : Fin L) :
    HasAdjoint (fockForm K L κ) (MultiHeisenbergVOA.J i) 1 := fun n x y => by
  have key : ∀ (r : ℕ) (x y : MultiHeisenbergVOA K L κ),
      fockForm K L κ (MultiHeisenbergVOA.aMode i (-1 - (r : ℤ)) x) y =
        fockForm K L κ x (MultiHeisenbergVOA.aMode i ((r : ℤ) + 1) y) := fun r x y => by
    rw [fockForm_apply, fockForm_apply, MultiHeisenbergVOA.aMode_neg_val, MultiHeisenbergVOA.aMode_pos_val,
      polyForm_X_mul]
  rw [MultiHeisenbergVOA.prod_J, MultiHeisenbergVOA.prod_J]
  have e : (2 : ℤ) * 1 - 2 - n = -n := by ring
  rw [e]
  rcases lt_trichotomy n 0 with hn | hn | hn
  · obtain ⟨r, rfl⟩ : ∃ r : ℕ, n = -1 - (r : ℤ) := ⟨(-1 - n).toNat, by omega⟩
    have e1 : -(-1 - (r : ℤ)) = r + 1 := by ring
    rw [key, e1]
  · subst hn
    rw [neg_zero, MultiHeisenbergVOA.aMode_zero, LinearMap.zero_apply, LinearMap.zero_apply, map_zero, map_zero,
      LinearMap.zero_apply]
  · obtain ⟨r, rfl⟩ : ∃ r : ℕ, n = (r : ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
    have e1 : -((r : ℤ) + 1) = -1 - r := by ring
    rw [e1, fockForm_apply, polyForm_symm, ← fockForm_apply, ← key, fockForm_apply, polyForm_symm]
    rfl

end Fock

/-! ### The Miura fields without background charge -/

section Miura

variable {R : Type*} [CommRing R] [Algebra ℚ R] {p φ : R}

/-- At `q = 0` the Miura fields are the elementary symmetric polynomials in the multiples `p Jᵢ` of the bosons. -/
theorem fockU_eq_esymField (hp : p * φ = -1) (N s : ℕ) :
    fockU p 0 φ N s = esymField p (List.ofFn fun i : Fin N => MultiHeisenbergVOA.J i) s := by
  induction N generalizing s with
  | zero =>
    cases s with
    | zero => rw [fockU_zero hp, esymField_zero]
    | succ s =>
      rw [List.ofFn_zero]
      unfold fockU
      rw [miura_rank_zero, smul_zero]
      rfl
  | succ N ih =>
    cases s with
    | zero => rw [fockU_zero hp, esymField_zero]
    | succ s =>
      have h1 : ∀ s, MultiHeisenbergVOA.embedSucc (fockU p 0 φ N s) =
          esymField p (List.ofFn fun i : Fin N => MultiHeisenbergVOA.J i.succ) s := fun s => by
        rw [ih, map_esymField, List.map_ofFn]
        congr 1
        congr 1
        funext i
        exact MultiHeisenbergVOA.renameBosons_J _ _
      rw [fockU_succ_succ, neg_zero, zero_smul, add_zero,
        add_comm (MultiHeisenbergVOA.embedSucc _), h1, h1, List.ofFn_succ]
      rfl

/-- Different bosons commute. -/
theorem boson_comm {N : ℕ} {i j : Fin N} (hij : i ≠ j) (k : ℕ) :
    prod (𝕜 := R) (k : ℤ) (MultiHeisenbergVOA.J (κ := φ) i) (MultiHeisenbergVOA.J j) = 0 := by
  rw [MultiHeisenbergVOA.prod_J]
  rcases k with _ | r
  · rw [Nat.cast_zero, MultiHeisenbergVOA.aMode_zero, LinearMap.zero_apply]
  · apply MultiHeisenbergVOA.ext
    have e : ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 := by push_cast; rfl
    have e1 : (MultiHeisenbergVOA.J (κ := φ) j).val = MvPolynomial.X (j, 0) := by
      have h := MultiHeisenbergVOA.aMode_neg_val (κ := φ) j 0 MultiHeisenbergVOA.vac
      rw [Nat.cast_zero, sub_zero] at h
      exact h.trans (mul_one _)
    rw [e, MultiHeisenbergVOA.aMode_pos_val, e1, MvPolynomial.pderiv_X_of_ne, smul_zero]
    · rfl
    · exact fun h => hij (congrArg Prod.fst h).symm

/-- At `q = 0` the Miura fields have adjoint modes. -/
theorem fockU_hasAdjoint (hp : p * φ = -1) (N s : ℕ) :
    HasAdjoint (fockForm R N φ) (fockU p 0 φ N s) s := by
  rw [fockU_eq_esymField hp]
  refine HasAdjoint.esymField p (fun a ha => ?_) ?_ s
  · obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp ha
    exact fockForm_J i
  · exact List.pairwise_ofFn.mpr fun i j hij k => boson_comm hij.ne k

end Miura

/-! ### The point `(1, -1, N)` -/

namespace W1Inf

/-- At `(ε₁, ε₂, ψ) = (1, -1, N)` the null vectors of `W_{1+∞}` map to zero in `N` free bosons. -/
theorem toFock_eq_zero_of_mem_rad (N : ℕ) {x : W1Inf ℚ ((1 : ℚˣ) : ℚ) ((-1 : ℚˣ) : ℚ) (N * level₃ 1 (-1))}
    (hx : x ∈ rad (vacCoeff ℚ ((1 : ℚˣ) : ℚ) ((-1 : ℚˣ) : ℚ) (N * level₃ 1 (-1)))) :
    toFock 1 (-1) N x = 0 := by
  have hq : eps₃ ((1 : ℚˣ) : ℚ) ((-1 : ℚˣ) : ℚ) = 0 := by unfold eps₃; norm_num
  have hφ : (0 : ℚ) < level₃ (1 : ℚˣ) (-1) := by unfold level₃; norm_num
  have hu : IsUnit (((1 : ℚˣ) : ℚ) * ((-1 : ℚˣ) : ℚ)) := (Units.isUnit 1).mul (Units.isUnit (-1))
  have h := form_eq_zero_of_mem_rad (toFock 1 (-1) N) (B := fockForm ℚ N (level₃ 1 (-1)))
    (fun y => (fockForm_vac _).trans (counit_toFock 1 (-1) N y)) (s := fun s : ℕ => (s : ℤ))
    (vertexClosure_tgen hu _) (fun s => by
      rw [toFock_tgen, hq]
      exact fockU_hasAdjoint (mul_level₃ 1 (-1)) N s) hx x
  exact MultiHeisenbergVOA.ext (polyForm_definite hφ h)

/-- **At `(1, -1, N)` there are no null vectors of weight at most `N`.** -/
theorem eq_zero_of_mem_rad_special (N : ℕ)
    {x : W1Inf ℚ ((1 : ℚˣ) : ℚ) ((-1 : ℚˣ) : ℚ) (N * level₃ 1 (-1))}
    (hw : ∀ m, x.coeff m ≠ 0 → wMonWeight m ≤ N)
    (hx : x ∈ rad (vacCoeff ℚ ((1 : ℚˣ) : ℚ) ((-1 : ℚˣ) : ℚ) (N * level₃ 1 (-1)))) : x = 0 :=
  toFock_eq_zero hw (toFock_eq_zero_of_mem_rad N hx)

end W1Inf

end W1Infinity
