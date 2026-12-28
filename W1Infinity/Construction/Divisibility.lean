module

public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Monic division and cancellation of differences
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Fock

section MonicAndDiv

/-- Split out a single variable `v : σ` from `MvPolynomial σ ℚ` into `Polynomial (MvPolynomial σ ℚ)`,
sending `X v ↦ Polynomial.X` and `X w ↦ Polynomial.C (X w)` for `w ≠ v`. -/
def toPolyVar {σ : Type*} [DecidableEq σ] (v : σ) :
    MvPolynomial σ ℚ →ₐ[ℚ] Polynomial (MvPolynomial σ ℚ) :=
  MvPolynomial.aeval fun w : σ =>
    if w = v then Polynomial.X else Polynomial.C (MvPolynomial.X w)

theorem aeval_toPolyVar {σ : Type*} [DecidableEq σ] (v : σ) (p : MvPolynomial σ ℚ) :
    Polynomial.aeval (MvPolynomial.X v : MvPolynomial σ ℚ) (toPolyVar v p) = p := by
  let lhs : MvPolynomial σ ℚ →ₐ[ℚ] MvPolynomial σ ℚ :=
    ((Polynomial.aeval (R := MvPolynomial σ ℚ) (MvPolynomial.X v)).restrictScalars ℚ).comp
      (toPolyVar v)
  have heq : lhs = AlgHom.id ℚ (MvPolynomial σ ℚ) := by
    apply MvPolynomial.algHom_ext; intro w
    simp only [lhs, AlgHom.comp_apply, AlgHom.id_apply, AlgHom.coe_restrictScalars',
      toPolyVar, MvPolynomial.aeval_X]
    split_ifs with h
    · subst h; simp
    · simp
  exact AlgHom.congr_fun heq p

theorem toPolyVar_eq_C_of_notMem_vars {σ : Type*} [DecidableEq σ] (v : σ)
    {p : MvPolynomial σ ℚ} (hv : v ∉ p.vars) :
    toPolyVar v p = Polynomial.C p := by
  classical
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [MvPolynomial.monomial_eq, map_mul, map_mul, ← MvPolynomial.algebraMap_eq,
    AlgHom.commutes, Finsupp.prod, map_prod, map_prod]
  have hC : algebraMap ℚ (Polynomial (MvPolynomial σ ℚ)) (p.coeff m) =
      Polynomial.C (algebraMap ℚ (MvPolynomial σ ℚ) (p.coeff m)) := by
    rw [IsScalarTower.algebraMap_apply ℚ (MvPolynomial σ ℚ) (Polynomial (MvPolynomial σ ℚ)),
      Polynomial.algebraMap_eq]
  rw [hC]
  congr 1
  refine Finset.prod_congr rfl fun w hw => ?_
  rw [map_pow, map_pow]
  have hne : w ≠ v := fun h =>
    hv (h ▸ (MvPolynomial.mem_vars_iff_mem_support w).mpr ⟨m, hm, hw⟩)
  simp only [toPolyVar, MvPolynomial.aeval_X, ite_eq_right hne]

/-- **Monic Polynomial Subalgebra Cancellation:**
if `S` is a `ℚ`-subalgebra of a commutative `ℚ`-algebra `A`, `P : Polynomial A` is monic with all
coefficients in `S`, and `P * Q` has all coefficients in `S`, then all coefficients of `Q` lie in `S`. -/
theorem mem_of_monic_mul_mem {A : Type*} [CommRing A] [Algebra ℚ A]
    (S : Subalgebra ℚ A) {P Q : Polynomial A}
    (hP_mon : P.Monic) (hP_mem : ∀ i, P.coeff i ∈ S) (hPQ_mem : ∀ i, (P * Q).coeff i ∈ S) :
    ∀ i, Q.coeff i ∈ S := by
  set d := P.natDegree
  have hdesc : ∀ m : ℕ, ∀ k : ℕ, Q.natDegree < k + m → Q.coeff k ∈ S := by
    intro m
    induction m with
    | zero =>
      intro k hk
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      exact S.zero_mem
    | succ m ih =>
      intro k hk
      have hmul : (P * Q).coeff (d + k) =
          Q.coeff k + ∑ a ∈ Finset.range d, P.coeff a * Q.coeff (d + k - a) := by
        rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b => P.coeff a * Q.coeff b) (d + k)]
        have hsplit : ∑ a ∈ Finset.range (d + k + 1), P.coeff a * Q.coeff (d + k - a) =
            ∑ a ∈ Finset.range (d + 1), P.coeff a * Q.coeff (d + k - a) := by
          symm
          refine Finset.sum_subset (Finset.range_mono (by omega)) fun a ha hnot => ?_
          have hgt : d < a := by simp only [Finset.mem_range] at hnot; omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
        rw [hsplit, Finset.sum_range_succ, Nat.add_sub_cancel_left]
        have hlead : P.coeff d = 1 := hP_mon.coeff_natDegree
        rw [hlead, one_mul, add_comm]
      have hQeq : Q.coeff k =
          (P * Q).coeff (d + k) - ∑ a ∈ Finset.range d, P.coeff a * Q.coeff (d + k - a) :=
        eq_sub_of_add_eq hmul.symm
      rw [hQeq]
      refine S.sub_mem (hPQ_mem (d + k)) (S.sum_mem fun a ha => ?_)
      have had : a < d := Finset.mem_range.mp ha
      exact S.mul_mem (hP_mem a) (ih (d + k - a) (by omega))
  intro i
  exact hdesc (Q.natDegree + 1) i (by omega)

/-- Subalgebra factor cancellation for a multivariate polynomial `P` whose `toPolyVar v P` is monic. -/
theorem mem_subalg_of_monic_toPolyVar {σ : Type*} [DecidableEq σ] (v : σ)
    (S : Subalgebra ℚ (MvPolynomial σ ℚ))
    (hXv : MvPolynomial.X v ∈ S)
    (hcoeff : ∀ F ∈ S, ∀ i, (toPolyVar v F).coeff i ∈ S)
    {P Q : MvPolynomial σ ℚ}
    (hP_mon : (toPolyVar v P).Monic) (hPS : P ∈ S) (hPQS : P * Q ∈ S) :
    Q ∈ S := by
  have hQcoeff : ∀ i, (toPolyVar v Q).coeff i ∈ S :=
    mem_of_monic_mul_mem S hP_mon (hcoeff P hPS) (by
      intro i; rw [← map_mul]; exact hcoeff (P * Q) hPQS i)
  rw [← aeval_toPolyVar v Q, Polynomial.aeval_eq_sum_range]
  exact S.sum_mem fun i _ => by
    rw [Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply]
    exact S.mul_mem (hQcoeff i) (S.pow_mem hXv i)

/-- Specialization homomorphism `substVar b a : MvPolynomial (Fin L) ℚ →ₐ[ℚ] MvPolynomial (Fin L) ℚ`
replacing variable `X b` by `X a` and fixing all other variables. -/
def substVar {L : ℕ} (b a : Fin L) :
    MvPolynomial (Fin L) ℚ →ₐ[ℚ] MvPolynomial (Fin L) ℚ :=
  MvPolynomial.aeval fun i : Fin L => if i = b then MvPolynomial.X a else MvPolynomial.X i

theorem substVar_eq_eval_toPolyVar {L : ℕ} (b a : Fin L) (p : MvPolynomial (Fin L) ℚ) :
    substVar b a p = Polynomial.eval (MvPolynomial.X a) (toPolyVar b p) := by
  let rhs : MvPolynomial (Fin L) ℚ →ₐ[ℚ] MvPolynomial (Fin L) ℚ :=
    ((Polynomial.aeval (R := MvPolynomial (Fin L) ℚ) (MvPolynomial.X a)).restrictScalars ℚ).comp
      (toPolyVar b)
  have heq : substVar b a = rhs := by
    apply MvPolynomial.algHom_ext; intro i
    simp only [substVar, rhs, AlgHom.comp_apply, AlgHom.coe_restrictScalars',
      toPolyVar, MvPolynomial.aeval_X]
    split_ifs <;> simp
  have h := AlgHom.congr_fun heq p
  simpa [rhs, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_id] using h

/-- Hyperplane divisibility in `MvPolynomial (Fin L) ℚ`:
if `substVar b a P = 0`, then `(X b - X a) ∣ P`. -/
theorem sub_X_dvd_of_substVar_eq_zero {L : ℕ} {a b : Fin L} {P : MvPolynomial (Fin L) ℚ}
    (h0 : substVar b a P = 0) :
    (MvPolynomial.X b - MvPolynomial.X a) ∣ P := by
  have hroot : Polynomial.IsRoot (toPolyVar b P) (MvPolynomial.X a) := by
    rw [Polynomial.IsRoot, ← substVar_eq_eval_toPolyVar b a P]; exact h0
  obtain ⟨R, hR⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  refine ⟨Polynomial.aeval (MvPolynomial.X b : MvPolynomial (Fin L) ℚ) R, ?_⟩
  have h := congrArg (Polynomial.aeval (MvPolynomial.X b : MvPolynomial (Fin L) ℚ)) hR
  rw [aeval_toPolyVar b P, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at h
  exact h

/-- **Product-of-Hyperplanes Cancellation Lemma** in `MvPolynomial (Fin L) ℚ`:
if `pairs : List (Fin L × Fin L)` consists of distinct-index pairs `a ≠ b`, and for each `(a, b) ∈ pairs`
there exist `G, Q` with `substVar b a G ≠ 0` and `(∏_{(u,v) ∈ pairs} (X v - X u)) * Q = G * P`,
then `(∏_{(u,v) ∈ pairs} (X v - X u)) ∣ P`. -/
theorem dvd_prod_sub_X_of_substVar_ne_zero {L : ℕ} :
    ∀ (pairs : List (Fin L × Fin L)) (P : MvPolynomial (Fin L) ℚ),
      (∀ p ∈ pairs, p.1 ≠ p.2) →
      (∀ p ∈ pairs, ∃ G Q : MvPolynomial (Fin L) ℚ,
        substVar p.2 p.1 G ≠ 0 ∧
        (pairs.map fun q => MvPolynomial.X q.2 - MvPolynomial.X q.1).prod * Q = G * P) →
      (pairs.map fun q => MvPolynomial.X q.2 - MvPolynomial.X q.1).prod ∣ P := by
  intro pairs
  induction pairs with
  | nil => intro P _ _; simp
  | cons hd tl ih =>
    intro P hne hcond
    rcases hd with ⟨a, b⟩
    have hab : a ≠ b := hne (a, b) List.mem_cons_self
    have hlin_ne : (MvPolynomial.X b - MvPolynomial.X a : MvPolynomial (Fin L) ℚ) ≠ 0 := by
      intro h0
      have heq : (MvPolynomial.X b : MvPolynomial (Fin L) ℚ) = MvPolynomial.X a := sub_eq_zero.mp h0
      exact hab (MvPolynomial.X_injective heq).symm
    obtain ⟨G, Q, hG_ne, hGQ⟩ := hcond (a, b) List.mem_cons_self
    simp only [List.map_cons, List.prod_cons] at hGQ ⊢
    have heval0 : substVar b a (G * P) = 0 := by
      rw [← hGQ, map_mul, map_mul, map_sub]
      simp [substVar]
    rw [map_mul] at heval0
    have hP0 : substVar b a P = 0 := (mul_eq_zero.mp heval0).resolve_left hG_ne
    obtain ⟨P', hP'⟩ := sub_X_dvd_of_substVar_eq_zero hP0
    have htl_dvd : (tl.map fun q => MvPolynomial.X q.2 - MvPolynomial.X q.1).prod ∣ P' := by
      refine ih P' (fun p hp => hne p (List.mem_cons_of_mem _ hp)) fun p hp => ?_
      obtain ⟨Gp, Qp, hGp_ne, hGpQp⟩ := hcond p (List.mem_cons_of_mem _ hp)
      simp only [List.map_cons, List.prod_cons] at hGpQp
      refine ⟨Gp, Qp, hGp_ne, ?_⟩
      apply mul_left_cancel₀ hlin_ne
      calc (MvPolynomial.X b - MvPolynomial.X a) *
              ((tl.map fun q => MvPolynomial.X q.2 - MvPolynomial.X q.1).prod * Qp)
          = (MvPolynomial.X b - MvPolynomial.X a) *
              (tl.map fun q => MvPolynomial.X q.2 - MvPolynomial.X q.1).prod * Qp := by ring
        _ = Gp * P := hGpQp
        _ = Gp * ((MvPolynomial.X b - MvPolynomial.X a) * P') := by rw [hP']
        _ = (MvPolynomial.X b - MvPolynomial.X a) * (Gp * P') := by ring
    obtain ⟨R, rfl⟩ := htl_dvd
    exact ⟨R, by rw [hP']; ring⟩

end MonicAndDiv

end W1Infinity.Fock
