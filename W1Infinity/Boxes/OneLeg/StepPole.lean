module

public import W1Infinity.Boxes.OneLeg.StepFunctional
public import VertexAlgebraTools.Series.HankelForms

/-!
# Forcing a positive-index transition at a pole

In the absence of the desired eigenvector we can divide a polynomial
recurrence for the positive raising modes by all factors at the chosen
point. Pair the commutator with a functional detecting the source.
If no return from below uses the same point this produces a Hankel
relation nonzero at the pole, a contradiction.
-/

@[expose] public section

namespace W1Infinity.Yangian

open VertexAlgebraTools GeneratingFunctions Polynomial

variable {K M : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  {a b : K} {E F Ψ : ℕ → Module.End K M} {χ : ℕ → K} {x : M}
  {L : Submodule K M} {ξ : M →ₗ[K] K} {s : K}

private theorem annihilate_multiple (hY : Relations (sigma₂ a b) (sigma₃ a b) E F Ψ)
    (hx : ∀ n, Ψ n x = χ n • x) {D : K[X]} (hd : polyOp E D x = 0) (q : K[X]) :
    polyOp E (q * D) x = 0 := by
  have h (k : ℕ) : polyOp E (X ^ k * D) x = 0 := by
    induction k with
    | zero => rwa [pow_zero, one_mul]
    | succ k ih =>
      have e := hY.polyOp_X_mul hx (X ^ k * D)
      rw [ih, map_zero, smul_zero, sub_zero, ← mul_assoc, ← pow_succ'] at e
      exact (smul_eq_zero.mp e).resolve_left (by norm_num)
  induction q using Polynomial.induction_on' with
  | add q r hq hr => rw [add_mul, map_add, LinearMap.add_apply, hq, hr, add_zero]
  | monomial k c =>
    rw [← C_mul_X_pow_eq_monomial, mul_assoc, ← smul_eq_C_mul, map_smul, LinearMap.smul_apply, h, smul_zero]

private theorem absence (hY : Relations (sigma₂ a b) (sigma₃ a b) E F Ψ) (hσ : sigma₃ a b ≠ 0)
    (hx : ∀ n, Ψ n x = χ n • x) [FiniteDimensional K L] (hL : ∀ p, polyOp E (X*p) x ∈ L)
    (he : ¬∃ y ∈ L, y ≠ 0 ∧ ∀ n, Ψ n y = boxPsi a b χ {s} n • y) :
    ∃ D : K[X], D.eval s ≠ 0 ∧ polyOp E (X*D) x = 0 := by
  have key (p) (hp : polyOp E (X*((X-C s)*p)) x = 0) : polyOp E (X*p) x = 0 := by
    rw [mul_left_comm] at hp
    exact by_contra fun h => he ⟨_, hL p, h, hY.psi_polyOp_E hσ hx hp⟩
  obtain ⟨D, hD, hz⟩ : ∃ D : K[X], D ≠ 0 ∧ polyOp E (X*D) x = 0 := by
    by_contra! h
    let f : K[X] →ₗ[K] L := (((polyOp E).flip x).comp (LinearMap.mul K K[X] X)).codRestrict L hL
    have hf : Function.Injective f := (injective_iff_map_eq_zero f).mpr fun p hp => by_contra fun h0 =>
      h p h0 (congrArg Subtype.val hp)
    exact Polynomial.not_finite (Module.Finite.of_injective f hf)
  obtain ⟨q, hq, hn⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd D hD s
  rw [dvd_iff_isRoot] at hn
  refine ⟨q, hn, ?_⟩
  have h (k : ℕ) : polyOp E (X*((X-C s)^k*q)) x = 0 → polyOp E (X*q) x = 0 := by
    induction k with
    | zero => intro e; rwa [pow_zero, one_mul] at e
    | succ k ih => intro e; rw [pow_succ', mul_assoc] at e; exact ih (key _ e)
  exact h _ (hq ▸ hz)

omit [CharZero K] in
private theorem moment_apply (hx : ∀ n, Ψ n x = χ n • x) (q : K[X]) :
    polyOp Ψ q x = moment χ q • x := by
  induction q using Polynomial.induction_on' with
  | add q r hq hr => rw [map_add, LinearMap.add_apply, hq, hr, map_add, add_smul]
  | monomial k c => rw [polyOp_monomial, LinearMap.smul_apply, hx, smul_smul, moment_monomial]

/-- Every nonzero pole with no return from below forces a joint eigenvector in the next space. -/
theorem eigenvector_at_pole (hY : Relations (sigma₂ a b) (sigma₃ a b) E F Ψ) (hσ : sigma₃ a b ≠ 0)
    (hx : ∀ n, Ψ n x = χ n • x) [FiniteDimensional K L] (hL : ∀ p, polyOp E (X*p) x ∈ L)
    (hξ : ξ x ≠ 0) (hs : s ≠ 0) (hp : ∀ q ∈ hankelIdeal χ, q.eval s = 0)
    (hf : ∃ D : K[X], D.eval s ≠ 0 ∧ ∀ p, ξ (polyOp E (X*(D*p)) (F 0 x)) = 0) :
    ∃ y ∈ L, y ≠ 0 ∧ ∀ n, Ψ n y = boxPsi a b χ {s} n • y := by
  by_contra he
  obtain ⟨D, hd, h⟩ := absence hY hσ hx hL he
  obtain ⟨P, hP, hf⟩ := hf
  have hI : X*(P*D) ∈ hankelIdeal χ := by
    intro q
    rw [mul_assoc, mul_assoc]
    have ha : polyOp E (X*(P*(D*q))) x = 0 := by
      rw [mul_comm D, ← mul_assoc P, mul_left_comm X]
      exact annihilate_multiple hY hx h _
    have hb := BoxModel.F_polyOp hY 0 (X*(P*(D*q))) x
    rw [ha, map_zero, eq_comm, sub_eq_zero] at hb
    simp only [Nat.add_zero, moment_apply hx] at hb
    have hc := hf (D*q)
    rw [hb, map_smul, smul_eq_mul] at hc
    exact (mul_eq_zero.mp hc).resolve_right hξ
  have h0 := hp _ hI
  rw [eval_mul, eval_mul, eval_X] at h0
  exact mul_ne_zero hs (mul_ne_zero hP hd) h0

end W1Infinity.Yangian
