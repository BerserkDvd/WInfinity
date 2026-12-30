module

public import VertexAlgebraTools.DifferentialOperators.Conjugation
public import VertexAlgebraTools.Algebra.PolynomialFunctions
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fractional powers by finite differences

Let `P` be a formal pseudodifferential operator in `n` variables with the leading term `L₀ = ξ₁ ⋯ ξₙ`, the product of
the formal derivatives: the order of `P - L₀` is at most `n - 1` (`IsMonic`). This file defines the power `P^λ` for
every element `λ` of the base ring `𝕜`, a commutative `ℚ`-algebra, by Newton's interpolation formula

`P^λ = A(λ) L₀^λ`,   `A(λ) = ∑_{j ≥ 0} C(λ, j) Δʲ(1)`,   `Δ(X) = P X L₀⁻¹ - X`.

The coefficients of `P` lie in an associative `𝕜`-algebra with commuting derivations. It need not be commutative.

* `fractionalPowFactor` is the operator `A(λ)`, and `fractionalPow` is `P^λ`, a formal product with the power `L₀^λ`
  (`PsiDSTwisted` in `VertexAlgebraTools.DifferentialOperators.Conjugation`). The map `Δ` (`diffStep`) lowers the order
  (`ordTot_diffStep_le`). So `A(λ)` is a finite sum in every order, and the order of `A(λ) - 1` is negative
  (`fractionalPowFactor_sub_one_ordTot_le`).
* `fractionalPowFactor_nat`: `A(k) = P^k L₀^(-k)` for `k ∈ ℕ`, with the usual power `P^k`.
* `fractionalPowFactor_isPolyFun`: in every order `A(λ)` is a polynomial in `λ`.
* `fractionalPow_tmul`: `P^a P^b = P^(a+b)` for all `a, b ∈ 𝕜`. In particular `A(λ)` is invertible
  (`fractionalPowFactor_mul_inv`, `fractionalPowFactor_inv_mul`).
* `fractionalPow_smul_comm_of_comm`: if an operator `Q` commutes with `P`, then `Q P^λ = P^λ Q`. In terms of `A(λ)` this
  is `fractionalPow_comm_of_comm`.

*Proof.* `P^k L₀^(-k)` is `(1 + Δ)^k`, applied to `1`, which gives the formula for `k ∈ ℕ`
(`pow_mul_prodDerivPow_neg_eq_sum`). The other rules hold for natural exponents. In every order both sides are
polynomials in the exponents, so they are equal (`IsPolyFun.eq_of_nat` and, for two exponents, `IsPolyFun.eq_of_nat₂` in
`VertexAlgebraTools.Algebra.PolynomialFunctions`). Gaiotto, Rapčák and Zhou, arXiv:2309.16929v3, Proposition 4.1.2,
treat general leading terms `∂₁^μ₁ ⋯ ∂ₙ^μₙ` and also prove that the powers are unique. The uniqueness is not stated
here.

*Sources.* Complex powers in one variable, with the rule `P^a P^b = P^(a+b)`, are in J. M. Figueroa-O'Farrill, J. Mas
and E. Ramos, arXiv:hep-th/9207092v3, Proposition 2.22. Fractional powers of differential operators appear in
I. M. Gelfand and L. A. Dikii, *Fractional powers of operators and Hamiltonian systems*, Funct. Anal. Appl. 10 (1976),
259–273.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.PsiDS

section FractionalPower

variable {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] {n : ℕ} {R : Type*} [Ring R] [Algebra 𝕜 R]
  {D : CommDerivFamily 𝕜 n R}

/-- The condition that the operator `P` has the leading term `L₀ = ξ₁ ⋯ ξₙ`, with the coefficient `1`: the order of
`P L₀⁻¹ - 1` is at most `-1`. Equivalently, the order of `P - L₀` is at most `n - 1`. -/
def IsMonic (P : PsiDS D) : Prop :=
  ordTot (P * prodDerivPow (-1) - 1) ≤ ((-1 : ℤ) : WithBot ℤ)

/-- The map `Δ(X) = P X L₀⁻¹ - X` on operators, for a fixed operator `P` and `L₀ = ξ₁ ⋯ ξₙ`. The powers of `P` satisfy
`P^(k+1) L₀^(-k-1) = (1 + Δ)(P^k L₀^(-k))`, so `Δ` gives the differences in Newton's interpolation formula for these
powers. In the definition `P X L₀⁻¹` is written as `(P L₀⁻¹)(L₀ X L₀⁻¹)`, with the conjugation by `L₀` (`tauDiag`). -/
def diffStep (P X : PsiDS D) : PsiDS D :=
  (P * prodDerivPow (-1)) * tauDiag 1 X - X

theorem diffStep_add (P X Y : PsiDS D) :
    diffStep P (X + Y) = diffStep P X + diffStep P Y := by
  unfold diffStep; rw [map_add, mul_add]; abel

theorem diffStep_smul (P : PsiDS D) (c : 𝕜) (X : PsiDS D) :
    diffStep P (c • X) = c • diffStep P X := by
  unfold diffStep; rw [map_smul, mul_smul_comm, smul_sub]

/-- If the operator `P` has the leading term `L₀` (`IsMonic`), then the map `Δ(X) = P X L₀⁻¹ - X` (`diffStep P`)
lowers the order: if the order of `X` is at most `d`, then the order of `Δ(X)` is at most `d - 1`. -/
theorem ordTot_diffStep_le {P : PsiDS D} (hP : IsMonic P) {d : ℤ} {X : PsiDS D}
    (hX : ordTot X ≤ (d : WithBot ℤ)) :
    ordTot (diffStep P X) ≤ ((d - 1 : ℤ) : WithBot ℤ) := by
  have hdecomp : diffStep P X = (P * prodDerivPow (-1) - 1) * tauDiag 1 X + (tauDiag 1 X - X) := by
    unfold diffStep; rw [sub_mul, one_mul]; abel
  rw [hdecomp]
  refine le_trans (ordTot_add_le _ _) (max_le ?_ (tauDiag_sub_self_ordTot_le 1 X hX))
  calc ordTot ((P * prodDerivPow (-1) - 1) * tauDiag 1 X)
      ≤ ordTot (P * prodDerivPow (-1) - 1) + ordTot (tauDiag 1 X) := ordTot_mul_le _ _
    _ ≤ ((-1 : ℤ) : WithBot ℤ) + (d : WithBot ℤ) := by
        rw [tauDiag_ordTot]; exact add_le_add hP hX
    _ = ((d - 1 : ℤ) : WithBot ℤ) := by
        change (((-1 + d : ℤ) : WithBot ℤ)) = _; congr 1; omega

/-- If the operator `P` has the leading term `L₀` (`IsMonic`), then the order of `Δʲ(1)` is at most `-j` for every
natural number `j`, where `Δ` is the map `Δ(X) = P X L₀⁻¹ - X` (`diffStep P`). -/
theorem ordTot_diffStep_iter_one {P : PsiDS D} (hP : IsMonic P) (j : ℕ) :
    ordTot ((diffStep P)^[j] 1) ≤ ((-(j : ℤ) : ℤ) : WithBot ℤ) := by
  induction j with
  | zero => simpa using ordTot_one_le (D := D)
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have h := ordTot_diffStep_le hP ih
    convert h using 2
    omega

/-- For every operator `P` and every natural number `k` the usual power `P^k` satisfies
`P^k L₀^(-k) = ∑_{j ≤ k} C(k, j) Δʲ(1)`, where `Δ` is the map `Δ(X) = P X L₀⁻¹ - X` (`diffStep P`). This is the
binomial theorem for `(1 + Δ)^k`. -/
theorem pow_mul_prodDerivPow_neg_eq_sum (P : PsiDS D) (k : ℕ) :
    P ^ k * prodDerivPow (-(k : ℤ)) =
      ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : 𝕜) • (diffStep P)^[j] 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hrec : P ^ (k + 1) * prodDerivPow (-((k + 1 : ℕ) : ℤ)) =
        P ^ k * prodDerivPow (-(k : ℤ)) + diffStep P (P ^ k * prodDerivPow (-(k : ℤ))) := by
      unfold diffStep
      rw [add_sub_cancel, show (1 : 𝕜) = ((1 : ℤ) : 𝕜) by simp, tauDiag_int (D := D) 1, prodDerivPow_one]
      have hL : prodDerivPow (D := D) (-((k + 1 : ℕ) : ℤ)) = prodDerivPow (-(k : ℤ)) * prodDerivPow (-1) := by
        rw [← prodDerivPow_add]; congr 1; omega
      rw [pow_succ', hL]
      calc P * P ^ k * (prodDerivPow (-(k : ℤ)) * prodDerivPow (-1))
          = P * (1 * (P ^ k * prodDerivPow (-(k : ℤ)))) * prodDerivPow (-1) := by simp only [one_mul, mul_assoc]
        _ = P * ((prodDerivPow (-1) * prodDeriv) * (P ^ k * prodDerivPow (-(k : ℤ)))) * prodDerivPow (-1) := by
              rw [← prodDerivPow_one, ← prodDerivPow_add, neg_add_cancel, prodDerivPow_zero]
        _ = (P * prodDerivPow (-1)) * (prodDeriv * (P ^ k * prodDerivPow (-(k : ℤ))) * prodDerivPow (-1)) := by
              simp only [mul_assoc]
    rw [hrec, ih]
    have hstep_sum : ∀ (s : Finset ℕ) (f : ℕ → PsiDS D),
        diffStep P (∑ j ∈ s, f j) = ∑ j ∈ s, diffStep P (f j) := by
      intro s f
      classical
      induction s using Finset.induction_on with
      | empty => simp [diffStep]
      | insert a s ha ihs => rw [Finset.sum_insert ha, Finset.sum_insert ha, diffStep_add, ihs]
    rw [hstep_sum]
    have hT : ∑ j ∈ Finset.range (k + 1), diffStep P ((Nat.choose k j : 𝕜) • (diffStep P)^[j] 1) =
        ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : 𝕜) • (diffStep P)^[j + 1] 1 := by
      refine Finset.sum_congr rfl fun j _ => by
        rw [diffStep_smul, ← Function.iterate_succ_apply' (diffStep P) j 1]
    rw [hT]
    -- Regroup the terms with Pascal's rule.
    rw [Finset.sum_range_succ' (fun j => (Nat.choose k j : 𝕜) • (diffStep P)^[j] 1),
      Finset.sum_range_succ (fun j => (Nat.choose k j : 𝕜) • (diffStep P)^[j + 1] 1),
      Finset.sum_range_succ (fun j => (Nat.choose (k + 1) j : 𝕜) • (diffStep P)^[j] 1),
      Finset.sum_range_succ' (fun j => (Nat.choose (k + 1) j : 𝕜) • (diffStep P)^[j] 1)]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_smul]
    have hmid :
        (∑ j ∈ Finset.range k, (Nat.choose k (j + 1) : 𝕜) • (diffStep P)^[j + 1] 1) +
        (∑ j ∈ Finset.range k, (Nat.choose k j : 𝕜) • (diffStep P)^[j + 1] 1) =
        ∑ j ∈ Finset.range k, (Nat.choose (k + 1) (j + 1) : 𝕜) • (diffStep P)^[j + 1] 1 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by
        rw [Nat.choose_succ_succ, Nat.cast_add, add_smul, add_comm]
    rw [← hmid]
    abel

/-- The part of order `-c` of the operator `A(λ) = ∑_{j ≥ 0} C(λ, j) Δʲ(1)`, where `Δ` is the map `Δ(X) = P X L₀⁻¹ - X`
(`diffStep P`). It is defined as zero for `c < 0`, and as the finite sum over `j ≤ c` for `c ≥ 0`. If `P` has the
leading term `L₀`, the terms with `j > c` have no part of order `-c`, because the order of `Δʲ(1)` is at most `-j`
(`ordTot_diffStep_iter_one`). -/
def fractionalPowCoeff (P : PsiDS D) (lam : 𝕜) (c : ℤ) : RawSymbol n R :=
  if c < 0 then 0
  else ∑ j ∈ Finset.range (c.toNat + 1), genChoose lam j • ((diffStep P)^[j] 1).toHahn.coeff c

theorem fractionalPowCoeff_bddBelow (P : PsiDS D) (lam : 𝕜) :
    BddBelow (Function.support (fractionalPowCoeff P lam)) := by
  refine ⟨0, fun c hc => ?_⟩
  by_contra hlt
  exact hc (by simp [fractionalPowCoeff, not_le.mp hlt])

theorem fractionalPowCoeff_isHomog (P : PsiDS D) (lam : 𝕜) (c : ℤ) :
    RawSymbol.IsHomog (-c) (fractionalPowCoeff P lam c) := by
  unfold fractionalPowCoeff
  split_ifs
  · exact RawSymbol.isHomog_zero _
  · exact RawSymbol.IsHomog.sum fun j _ => (((diffStep P)^[j] 1).isHomog c).smul _

/-- The operator `A(λ) = ∑_{j ≥ 0} C(λ, j) Δʲ(1)`, where `Δ` is the map `Δ(X) = P X L₀⁻¹ - X` (`diffStep P`), and
`C(λ, j)` is the binomial coefficient. Here `P` is an operator with the leading term `L₀ = ξ₁ ⋯ ξₙ`, and `λ` is an
arbitrary element of the commutative `ℚ`-algebra `𝕜`. The sum is finite in every order. The power of `P` is
`P^λ = A(λ) L₀^λ` (`fractionalPow`), so `A(λ)` is `P^λ L₀^(-λ)`. -/
def fractionalPowFactor (P : PsiDS D) (_hP : IsMonic P) (lam : 𝕜) : PsiDS D :=
  ofHahnCoeff (fractionalPowCoeff P lam) (fractionalPowCoeff_bddBelow P lam)
    (fractionalPowCoeff_isHomog P lam)

/-- The power `P^λ` of an operator `P` with the leading term `L₀ = ξ₁ ⋯ ξₙ`, for an arbitrary element `λ` of the
commutative `ℚ`-algebra `𝕜`. It is the formal product `A(λ) L₀^λ`, an element of `PsiDSTwisted D λ`, where the
operator `A(λ)` is given by Newton's interpolation formula (`fractionalPowFactor`). If `λ` is a natural number, it
is the usual power (`fractionalPowFactor_nat`). Compare Gaiotto, Rapčák and Zhou, arXiv:2309.16929v3,
Proposition 4.1.2. -/
def fractionalPow (P : PsiDS D) (hP : IsMonic P) (lam : 𝕜) : PsiDSTwisted D lam :=
  ⟨fractionalPowFactor P hP lam⟩

theorem fractionalPowFactor_coeff_eq_sum {P : PsiDS D} (hP : IsMonic P) (lam : 𝕜)
    (c : ℤ) (N : ℕ) (hN : c ≤ N) :
    (fractionalPowFactor P hP lam).toHahn.coeff c =
      ∑ j ∈ Finset.range (N + 1), genChoose lam j • ((diffStep P)^[j] 1).toHahn.coeff c := by
  change fractionalPowCoeff P lam c = _
  unfold fractionalPowCoeff
  split_ifs with hc
  · symm
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [toHahn_coeff_eq_zero_of_ordTot_le (ordTot_diffStep_iter_one hP j) (by omega), smul_zero]
  · refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (by omega))) ?_
    intro j _ hj'
    have hgt : c.toNat < j := by rw [Finset.mem_range] at hj'; omega
    rw [toHahn_coeff_eq_zero_of_ordTot_le (ordTot_diffStep_iter_one hP j) (by omega), smul_zero]

/-- Let `P` be an operator with the leading term `L₀ = ξ₁ ⋯ ξₙ`, and let `A(λ) = P^λ L₀^(-λ)` (`fractionalPowFactor`).
The order of `A(λ) - 1` is at most `-1`. So the power `P^λ` has the leading term `L₀^λ`, with the coefficient `1`. -/
theorem fractionalPowFactor_sub_one_ordTot_le {P : PsiDS D} (hP : IsMonic P) (lam : 𝕜) :
    ordTot (fractionalPowFactor P hP lam - 1) ≤ ((-1 : ℤ) : WithBot ℤ) := by
  refine ordTot_le_of_toHahn_coeff_eq_zero fun c hc => ?_
  rw [toHahn_sub, HahnSeries.coeff_sub]
  change fractionalPowCoeff P lam c - (1 : PsiDS D).toHahn.coeff c = 0
  by_cases hc0 : c = 0
  · subst hc0; simp [fractionalPowCoeff]
  · have hlt : c < 0 := by omega
    rw [fractionalPowCoeff, ite_eq_left hlt, toHahn_one, HahnSeries.coeff_single_of_ne hc0, sub_self]

theorem fractionalPowFactor_ordTot_le {P : PsiDS D} (hP : IsMonic P) (lam : 𝕜) :
    ordTot (fractionalPowFactor P hP lam) ≤ ((0 : ℤ) : WithBot ℤ) := by
  refine ordTot_le_of_toHahn_coeff_eq_zero fun c hc => ?_
  change fractionalPowCoeff P lam c = 0
  rw [fractionalPowCoeff, ite_eq_left (by omega)]

/-- Let `P` be an operator with the leading term `L₀ = ξ₁ ⋯ ξₙ`. For a natural number `k` the operator `A(k)`
(`fractionalPowFactor`) is `P^k L₀^(-k)`, with the usual power `P^k` in the algebra of operators. -/
theorem fractionalPowFactor_nat {P : PsiDS D} (hP : IsMonic P) (k : ℕ) :
    fractionalPowFactor P hP (k : 𝕜) = P ^ k * prodDerivPow (-(k : ℤ)) := by
  refine ext_coeff fun c => ?_
  rw [pow_mul_prodDerivPow_neg_eq_sum, toHahn_sum, HahnSeries.coeff_sum]
  let N := max k c.toNat
  rw [fractionalPowFactor_coeff_eq_sum hP (k : 𝕜) c N (by omega)]
  symm
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_left k c.toNat)))]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [toHahn_smul, HahnSeries.coeff_smul, genChoose_natCast]
  · intro j _ hj'
    have hgt : k < j := by rw [Finset.mem_range] at hj'; omega
    rw [genChoose_natCast, Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, zero_smul]

@[simp]
theorem fractionalPowFactor_zero {P : PsiDS D} (hP : IsMonic P) :
    fractionalPowFactor P hP 0 = 1 := by
  simpa using fractionalPowFactor_nat hP 0

@[simp]
theorem fractionalPowFactor_one {P : PsiDS D} (hP : IsMonic P) :
    fractionalPowFactor P hP 1 = P * prodDerivPow (-1) := by
  simpa using fractionalPowFactor_nat hP 1

/-- Let `P` be an operator with the leading term `L₀ = ξ₁ ⋯ ξₙ`. In every order `A(λ) = P^λ L₀^(-λ)`
(`fractionalPowFactor`) is a polynomial in `λ`: its part of order `-c` is a finite sum `∑_d λ^d S_d`, where the
Laurent polynomials `S_d` do not depend on `λ`. -/
theorem fractionalPowFactor_isPolyFun {P : PsiDS D} (hP : IsMonic P) (c : ℤ) :
    IsPolyFun 𝕜 (fun lam => (fractionalPowFactor P hP lam).toHahn.coeff c) := by
  have heq : (fun lam => (fractionalPowFactor P hP lam).toHahn.coeff c) =
      (fun lam => ∑ j ∈ Finset.range (c.toNat + 1), genChoose lam j • ((diffStep P)^[j] 1).toHahn.coeff c) :=
    funext fun lam => fractionalPowFactor_coeff_eq_sum hP lam c c.toNat (by omega)
  rw [heq]
  exact IsPolyFun.sum _ fun j _ => IsPolyFun.genChoose_smul j (IsPolyFun.const _)

/-- Let `F(a)` and `G(a)` be operators that depend on a parameter `a ∈ 𝕜`. Suppose that in every order they are
polynomials in `a`, and that their orders have upper bounds that do not depend on `a`. Then the composition
`F(a) G(a)` is a polynomial in `a` in every order. -/
theorem mul_isPolyFun {F G : 𝕜 → PsiDS D} {a₀ b₀ : ℤ}
    (hFo : ∀ a, ∀ x < a₀, (F a).toHahn.coeff x = 0)
    (hGo : ∀ a, ∀ y < b₀, (G a).toHahn.coeff y = 0)
    (hF : ∀ x, IsPolyFun 𝕜 (fun a => (F a).toHahn.coeff x))
    (hG : ∀ y, IsPolyFun 𝕜 (fun a => (G a).toHahn.coeff y)) (c : ℤ) :
    IsPolyFun 𝕜 (fun a => (F a * G a).toHahn.coeff c) := by
  have heq : (fun a => (F a * G a).toHahn.coeff c) =
      (fun a => ∑ m ∈ Finset.range ((c - a₀ - b₀).toNat + 1), ∑ x ∈ Finset.Icc a₀ (c - b₀),
        symMulDropBilin D m ((F a).toHahn.coeff x) ((G a).toHahn.coeff (c - x - m))) :=
    funext fun a => mul_toHahn_coeff_box (F a) (G a) c a₀ b₀ (c - b₀) (c - a₀ - b₀).toNat
      (hFo a) (hGo a) (by omega) le_rfl
  rw [heq]
  exact IsPolyFun.sum _ fun m _ => IsPolyFun.sum _ fun x _ =>
    IsPolyFun.mul_bilinear (symMulDropBilin D m) (hF x) (hG (c - x - m))

/-- Let `F(a)` be operators that depend on a parameter `a ∈ 𝕜`. Suppose that in every order they are polynomials in `a`,
and that their orders have an upper bound that does not depend on `a`. Then the conjugation of `F(a)` by `L₀^a`
(`tauDiag`), that is, `L₀^a F(a) L₀^(-a)`, is a polynomial in `a` in every order. -/
theorem tauDiag_isPolyFun {F : 𝕜 → PsiDS D} {a₀ : ℤ}
    (hFo : ∀ a, ∀ x < a₀, (F a).toHahn.coeff x = 0)
    (hF : ∀ x, IsPolyFun 𝕜 (fun a => (F a).toHahn.coeff x)) (c : ℤ) :
    IsPolyFun 𝕜 (fun a => (tauDiag a (F a)).toHahn.coeff c) := by
  have heq : (fun a => (tauDiag a (F a)).toHahn.coeff c) =
      (fun a => ∑ m ∈ Finset.range ((c - a₀).toNat + 1),
        ∑ γ ∈ multiIdxOfSum n m,
          multiGenChooseVec (fun _ : Fin n => a) γ • symShiftDeriv D γ ((F a).toHahn.coeff (c - m))) := by
    funext a
    rw [tauDiag_toHahn_coeff_box a (F a) c a₀ (c - a₀).toNat (hFo a) (by omega)]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [symTauDrop, LinearMap.sum_apply]
  rw [heq]
  exact IsPolyFun.sum _ fun m _ => IsPolyFun.sum _ fun γ _ =>
    IsPolyFun.multiGenChooseDiag_smul γ (IsPolyFun.map_linear (symShiftDeriv D γ) (hF (c - m)))

/-- Let `P` be an operator with the leading term `L₀ = ξ₁ ⋯ ξₙ`, and let `A(λ) = P^λ L₀^(-λ)` (`fractionalPowFactor`).
Then `A(a) τ(A(b)) = A(a+b)` for all `a, b ∈ 𝕜`, where `τ` is the conjugation by `L₀^a` (`tauDiag`). In other words,
`P^a P^b = P^(a+b)`. For natural numbers `a` and `b` this is the rule for the usual powers. In every order both
sides are polynomials in `a` and in `b`, so the rule holds for all exponents. -/
theorem fractionalPowFactor_add {P : PsiDS D} (hP : IsMonic P) (a b : 𝕜) :
    fractionalPowFactor P hP a * tauDiag a (fractionalPowFactor P hP b) =
      fractionalPowFactor P hP (a + b) := by
  refine ext_coeff fun c => ?_
  have hord : ∀ x : 𝕜, ∀ k < 0, (fractionalPowFactor P hP x).toHahn.coeff k = 0 := fun x k hk =>
    toHahn_coeff_eq_zero_of_ordTot_le (fractionalPowFactor_ordTot_le hP x) (by omega)
  have htau_ord : ∀ x y : 𝕜, ∀ k < 0, (tauDiag x (fractionalPowFactor P hP y)).toHahn.coeff k = 0 :=
    fun x y k hk => toHahn_coeff_eq_zero_of_ordTot_le
      (by rw [tauDiag_ordTot]; exact fractionalPowFactor_ordTot_le hP y) (by omega)
  -- The parts of order `-c` of the two sides are functions `L` and `R'` of the two exponents. Each of them is a
  -- polynomial in one exponent when the other one is fixed.
  let L : 𝕜 → 𝕜 → RawSymbol n R := fun x y =>
    (fractionalPowFactor P hP x * tauDiag x (fractionalPowFactor P hP y)).toHahn.coeff c
  let R' : 𝕜 → 𝕜 → RawSymbol n R := fun x y =>
    (fractionalPowFactor P hP (x + y)).toHahn.coeff c
  have hL_r : ∀ x : 𝕜, IsPolyFun 𝕜 (L x) := fun x => by
    have htau_y : ∀ k, IsPolyFun 𝕜 (fun y => (tauDiag x (fractionalPowFactor P hP y)).toHahn.coeff k) := by
      intro k
      have heq : (fun y => (tauDiag x (fractionalPowFactor P hP y)).toHahn.coeff k) =
          (fun y => ∑ m ∈ Finset.range (k.toNat + 1),
            symTauDrop D (fun _ => x) m ((fractionalPowFactor P hP y).toHahn.coeff (k - m))) :=
        funext fun y => tauDiag_toHahn_coeff_box x (fractionalPowFactor P hP y) k 0 k.toNat
          (hord y) (by omega)
      rw [heq]
      exact IsPolyFun.sum _ fun m _ =>
        IsPolyFun.map_linear (symTauDrop D (fun _ => x) m) (fractionalPowFactor_isPolyFun hP (k - m))
    exact mul_isPolyFun (fun _ => hord x) (fun y => htau_ord x y)
      (fun _ => IsPolyFun.const _) htau_y c
  have hR_r : ∀ x : 𝕜, IsPolyFun 𝕜 (R' x) := fun x => by
    have heq : R' x = fun y => ∑ j ∈ Finset.range (c.toNat + 1),
        genChoose (y + x) j • ((diffStep P)^[j] 1).toHahn.coeff c := by
      funext y; dsimp only [R']; rw [add_comm x y]
      exact fractionalPowFactor_coeff_eq_sum hP (y + x) c c.toNat (by omega)
    rw [heq]
    exact IsPolyFun.sum _ fun j _ => IsPolyFun.genChoose_shift_smul x j (IsPolyFun.const _)
  have hL_l : ∀ y : 𝕜, IsPolyFun 𝕜 (fun x => L x y) := fun y =>
    mul_isPolyFun hord (fun x => htau_ord x y)
      (fractionalPowFactor_isPolyFun hP)
      (fun k => tauDiag_isPolyFun (fun _ => hord y) (fun _ => IsPolyFun.const _) k) c
  have hR_l : ∀ y : 𝕜, IsPolyFun 𝕜 (fun x => R' x y) := fun y => by
    have heq : (fun x => R' x y) = fun x => ∑ j ∈ Finset.range (c.toNat + 1),
        genChoose (x + y) j • ((diffStep P)^[j] 1).toHahn.coeff c :=
      funext fun x => fractionalPowFactor_coeff_eq_sum hP (x + y) c c.toNat (by omega)
    rw [heq]
    exact IsPolyFun.sum _ fun j _ => IsPolyFun.genChoose_shift_smul y j (IsPolyFun.const _)
  have hnat : ∀ m k : ℕ, L (m : 𝕜) (k : 𝕜) = R' (m : 𝕜) (k : 𝕜) := by
    intro m k
    dsimp only [L, R']
    refine congrArg (fun X : PsiDS D => X.toHahn.coeff c) ?_
    rw [← Nat.cast_add, fractionalPowFactor_nat hP m, fractionalPowFactor_nat hP k,
      fractionalPowFactor_nat hP (m + k), show (m : 𝕜) = ((m : ℤ) : 𝕜) by simp, tauDiag_int (m : ℤ)]
    calc P ^ m * prodDerivPow (-(m : ℤ)) *
        (prodDerivPow (m : ℤ) * (P ^ k * prodDerivPow (-(k : ℤ))) * prodDerivPow (-(m : ℤ)))
        = P ^ m * (prodDerivPow (-(m : ℤ)) * prodDerivPow (m : ℤ)) * P ^ k *
            (prodDerivPow (-(k : ℤ)) * prodDerivPow (-(m : ℤ))) := by
            simp only [mul_assoc]
      _ = P ^ (m + k) * prodDerivPow (-((m + k : ℕ) : ℤ)) := by
            rw [← prodDerivPow_add, neg_add_cancel, prodDerivPow_zero, mul_one, ← pow_add,
              ← prodDerivPow_add, show -(k : ℤ) + -(m : ℤ) = -((m + k : ℕ) : ℤ) by omega]
  exact IsPolyFun.eq_of_nat₂ hL_r hR_r hL_l hR_l hnat a b

/-- The powers of an operator `P` with the leading term `L₀ = ξ₁ ⋯ ξₙ` satisfy `P^a P^b = P^(a+b)` for all exponents `a`
and `b` in the commutative `ℚ`-algebra `𝕜`. The left side is the product of formal products `PsiDSTwisted.tmul`. -/
theorem fractionalPow_tmul {P : PsiDS D} (hP : IsMonic P) (a b : 𝕜) :
    PsiDSTwisted.tmul (fractionalPow P hP a) (fractionalPow P hP b) =
      fractionalPow P hP (a + b) :=
  PsiDSTwisted.ext (fractionalPowFactor_add hP a b)

/-- Let `P` be an operator with the leading term `L₀ = ξ₁ ⋯ ξₙ`. Then `A(λ) = P^λ L₀^(-λ)` (`fractionalPowFactor`) has a
right inverse: `A(λ) τ(A(-λ)) = 1`, where `τ` is the conjugation by `L₀^λ` (`tauDiag`). -/
theorem fractionalPowFactor_mul_inv {P : PsiDS D} (hP : IsMonic P) (lam : 𝕜) :
    fractionalPowFactor P hP lam * tauDiag lam (fractionalPowFactor P hP (-lam)) = 1 := by
  rw [fractionalPowFactor_add hP lam (-lam), add_neg_cancel, fractionalPowFactor_zero]

/-- Let `P` be an operator with the leading term `L₀ = ξ₁ ⋯ ξₙ`. The right inverse of `A(λ) = P^λ L₀^(-λ)`
(`fractionalPowFactor`) is also a left inverse: `τ(A(-λ)) A(λ) = 1`, where `τ` is the conjugation by `L₀^λ`
(`tauDiag`). -/
theorem fractionalPowFactor_inv_mul {P : PsiDS D} (hP : IsMonic P) (lam : 𝕜) :
    tauDiag lam (fractionalPowFactor P hP (-lam)) * fractionalPowFactor P hP lam = 1 := by
  have h := congrArg (tauDiag lam) (fractionalPowFactor_add hP (-lam) lam)
  rw [map_mul, tauDiag_comp, add_neg_cancel, tauDiag_zero, neg_add_cancel,
    fractionalPowFactor_zero, map_one] at h
  exact h

/-- Let `P` be an operator with the leading term `L₀ = ξ₁ ⋯ ξₙ`, and let `Q` be an operator that commutes with `P`. Then
`Q A(λ) = A(λ) τ(Q)` for every `λ ∈ 𝕜`, where `A(λ) = P^λ L₀^(-λ)` is the operator `fractionalPowFactor`, and `τ` is
the conjugation by `L₀^λ` (`tauDiag`). In other words, `Q` commutes with all powers of `P`. In the form
`Q P^λ = P^λ Q` this is `fractionalPow_smul_comm_of_comm`. -/
theorem fractionalPow_comm_of_comm {P Q : PsiDS D} (hP : IsMonic P)
    (hcomm : Q * P = P * Q) (lam : 𝕜) :
    Q * fractionalPowFactor P hP lam = fractionalPowFactor P hP lam * tauDiag lam Q := by
  refine ext_coeff fun c => ?_
  have hAord : ∀ a : 𝕜, ∀ k < 0, (fractionalPowFactor P hP a).toHahn.coeff k = 0 := fun a k hk =>
    toHahn_coeff_eq_zero_of_ordTot_le (fractionalPowFactor_ordTot_le hP a) (by omega)
  have hQord : ∀ k < Q.toHahn.order, Q.toHahn.coeff k = 0 := fun _ h =>
    HahnSeries.coeff_eq_zero_of_lt_order h
  have htQord : ∀ a : 𝕜, ∀ k < Q.toHahn.order, (tauDiag a Q).toHahn.coeff k = 0 := fun a k hk =>
    tauVecFun_coeff_eq_zero_of_lt (fun _ => a) Q hQord hk
  have hL : IsPolyFun 𝕜 (fun a => (Q * fractionalPowFactor P hP a).toHahn.coeff c) :=
    mul_isPolyFun (fun _ => hQord) hAord (fun _ => IsPolyFun.const _) (fractionalPowFactor_isPolyFun hP) c
  have hR : IsPolyFun 𝕜 (fun a => (fractionalPowFactor P hP a * tauDiag a Q).toHahn.coeff c) :=
    mul_isPolyFun hAord htQord (fractionalPowFactor_isPolyFun hP)
      (fun k => tauDiag_isPolyFun (fun _ => hQord) (fun _ => IsPolyFun.const _) k) c
  have hnat : ∀ k : ℕ, (Q * fractionalPowFactor P hP (k : 𝕜)).toHahn.coeff c =
      (fractionalPowFactor P hP (k : 𝕜) * tauDiag (k : 𝕜) Q).toHahn.coeff c := by
    intro k
    refine congrArg (fun X : PsiDS D => X.toHahn.coeff c) ?_
    rw [fractionalPowFactor_nat hP k, show (k : 𝕜) = ((k : ℤ) : 𝕜) by simp, tauDiag_int (k : ℤ)]
    have hpow : Q * P ^ k = P ^ k * Q := ((show Commute Q P from hcomm).pow_right k).eq
    calc Q * (P ^ k * prodDerivPow (-(k : ℤ)))
        = (P ^ k * Q) * prodDerivPow (-(k : ℤ)) := by rw [← mul_assoc, hpow]
      _ = P ^ k * (1 * Q) * prodDerivPow (-(k : ℤ)) := by rw [one_mul]
      _ = P ^ k * ((prodDerivPow (-(k : ℤ)) * prodDerivPow (k : ℤ)) * Q) * prodDerivPow (-(k : ℤ)) := by
            rw [← prodDerivPow_add, neg_add_cancel, prodDerivPow_zero]
      _ = P ^ k * prodDerivPow (-(k : ℤ)) * (prodDerivPow (k : ℤ) * Q * prodDerivPow (-(k : ℤ))) := by
            simp only [mul_assoc]
  exact IsPolyFun.eq_of_nat hL hR hnat lam

/-- Let `P` be an operator with the leading term `L₀ = ξ₁ ⋯ ξₙ`, and let `Q` be an operator that commutes with `P`. Then
`Q P^λ = P^λ Q` for every `λ ∈ 𝕜`. Here `P^λ` is the formal product `fractionalPow P hP λ`, and the two sides are
the actions of `Q` on the formal products from the left and from the right (`PsiDSTwisted`). -/
theorem fractionalPow_smul_comm_of_comm {P Q : PsiDS D} (hP : IsMonic P)
    (hcomm : Q * P = P * Q) (lam : 𝕜) :
    Q • fractionalPow P hP lam = MulOpposite.op Q • fractionalPow P hP lam :=
  PsiDSTwisted.ext (fractionalPow_comm_of_comm hP hcomm lam)

end FractionalPower

end VertexAlgebraTools.PsiDS
