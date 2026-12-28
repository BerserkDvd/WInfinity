module

public import W1Infinity.Operators.Twisting
public import W1Infinity.Operators.PolynomialIdentity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fractional powers by finite differences
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Algebra.PsiDS

section FractionalPower

variable {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] {n : ℕ} {R : Type*} [Ring R] [Algebra 𝕜 R]
  {D : CommDerivFamily 𝕜 n R}

/-- Predicate that `P : PsiDS D` is monic with leading symbol `L_0 = \prod_{r=1}^n \xi_r`,
i.e. `P * L_0⁻¹ - 1` has strictly negative total `\xi`-order (`≤ -1`). -/
def IsMonicL0 (P : PsiDS D) : Prop :=
  ordTot (P * L0Pow (-1) - 1) ≤ ((-1 : ℤ) : WithBot ℤ)

/-- Forward-difference step operator `T_P(X) := (P * L_0⁻¹) * τ_1(X) - X` on `PsiDS D`.
Since `A_k := P^k * L_0^{-k}` satisfies `A_{k+1} = (I + T_P)(A_k)`, we have `(\Delta^j A)_0 = T_P^j(1)`. -/
def diffStep (P X : PsiDS D) : PsiDS D :=
  (P * L0Pow (-1)) * tauDiag 1 X - X

theorem diffStep_add (P X Y : PsiDS D) :
    diffStep P (X + Y) = diffStep P X + diffStep P Y := by
  unfold diffStep; rw [map_add, mul_add]; abel

theorem diffStep_smul (P : PsiDS D) (c : 𝕜) (X : PsiDS D) :
    diffStep P (c • X) = c • diffStep P X := by
  unfold diffStep; rw [map_smul, mul_smul_comm, smul_sub]

/-- `diffStep P` strictly lowers total `\xi`-order by `≥ 1` whenever `IsMonicL0 P`. -/
theorem ordTot_diffStep_le {P : PsiDS D} (hP : IsMonicL0 P) {d : ℤ} {X : PsiDS D}
    (hX : ordTot X ≤ (d : WithBot ℤ)) :
    ordTot (diffStep P X) ≤ ((d - 1 : ℤ) : WithBot ℤ) := by
  have hdecomp : diffStep P X = (P * L0Pow (-1) - 1) * tauDiag 1 X + (tauDiag 1 X - X) := by
    unfold diffStep; rw [sub_mul, one_mul]; abel
  rw [hdecomp]
  refine le_trans (ordTot_add_le _ _) (max_le ?_ (tauDiag_sub_self_ordTot_le 1 X hX))
  calc ordTot ((P * L0Pow (-1) - 1) * tauDiag 1 X)
      ≤ ordTot (P * L0Pow (-1) - 1) + ordTot (tauDiag 1 X) := ordTot_mul_le _ _
    _ ≤ ((-1 : ℤ) : WithBot ℤ) + (d : WithBot ℤ) := by
        rw [tauDiag_ordTot]; exact add_le_add hP hX
    _ = ((d - 1 : ℤ) : WithBot ℤ) := by
        change (((-1 + d : ℤ) : WithBot ℤ)) = _; congr 1; omega

/-- By induction, `(diffStep P)^[j] 1` has total `\xi`-order `≤ -j`. -/
theorem ordTot_diffStep_iter_one {P : PsiDS D} (hP : IsMonicL0 P) (j : ℕ) :
    ordTot ((diffStep P)^[j] 1) ≤ ((-(j : ℤ) : ℤ) : WithBot ℤ) := by
  induction j with
  | zero => simpa using ordTot_one_le (D := D)
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have h := ordTot_diffStep_le hP ih
    convert h using 2
    omega

/-- Exact finite binomial expansion for natural-number powers `P^k * L_0^{-k}`:
`P^k * L_0^{-k} = \sum_{j=0}^k \binom{k}{j} (diffStep P)^[j] 1`. -/
theorem pow_mul_L0Pow_neg_eq_sum (P : PsiDS D) (k : ℕ) :
    P ^ k * L0Pow (-(k : ℤ)) =
      ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : 𝕜) • (diffStep P)^[j] 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hrec : P ^ (k + 1) * L0Pow (-((k + 1 : ℕ) : ℤ)) =
        P ^ k * L0Pow (-(k : ℤ)) + diffStep P (P ^ k * L0Pow (-(k : ℤ))) := by
      unfold diffStep
      rw [add_sub_cancel, show (1 : 𝕜) = ((1 : ℤ) : 𝕜) by simp, tauDiag_int (D := D) 1, L0Pow_one]
      have hL : L0Pow (D := D) (-((k + 1 : ℕ) : ℤ)) = L0Pow (-(k : ℤ)) * L0Pow (-1) := by
        rw [← L0Pow_add]; congr 1; omega
      rw [pow_succ', hL]
      calc P * P ^ k * (L0Pow (-(k : ℤ)) * L0Pow (-1))
          = P * (1 * (P ^ k * L0Pow (-(k : ℤ)))) * L0Pow (-1) := by simp only [one_mul, mul_assoc]
        _ = P * ((L0Pow (-1) * L0) * (P ^ k * L0Pow (-(k : ℤ)))) * L0Pow (-1) := by
              rw [← L0Pow_one, ← L0Pow_add, neg_add_cancel, L0Pow_zero]
        _ = (P * L0Pow (-1)) * (L0 * (P ^ k * L0Pow (-(k : ℤ))) * L0Pow (-1)) := by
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
    -- Standard Pascal's triangle regrouping.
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

/-- Raw Hahn coefficient at `c` of the Newton interpolation dressing factor
`A(λ) = ∑_{j=0}^∞ \binom{λ}{j} (diffStep P)^[j] 1` (terminating at `j = c.toNat`). -/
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

/-- **Newton forward-difference fractional power dressing factor** `A(λ) = P^λ · L_0^{-λ} ∈ 1 + (PsiDS)_{< 0}` (Gaiotto,
Rapčák and Zhou, arXiv:2309.16929v3, Proposition 4.1.2), for any associative coefficient algebra `R` and any monic
operator `P` with leading symbol `L_0 = ∏ ξ_r`. -/
def fractionalPowFactor (P : PsiDS D) (_hP : IsMonicL0 P) (lam : 𝕜) : PsiDS D :=
  ofHahnCoeff (fractionalPowCoeff P lam) (fractionalPowCoeff_bddBelow P lam)
    (fractionalPowCoeff_isHomog P lam)

/-- **Fractional power** `P^λ = A(λ) · L_0^λ ∈ PsiDSTwisted D lam` (Gaiotto–Rapčák–Zhou, Proposition 4.1.2). -/
def fractionalPow (P : PsiDS D) (hP : IsMonicL0 P) (lam : 𝕜) : PsiDSTwisted D lam :=
  ⟨fractionalPowFactor P hP lam⟩

theorem fractionalPowFactor_coeff_eq_sum {P : PsiDS D} (hP : IsMonicL0 P) (lam : 𝕜)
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

/-- `fractionalPowFactor P hP lam - 1` has strictly negative total `\xi`-order `≤ -1`. -/
theorem fractionalPowFactor_sub_one_ordTot_le {P : PsiDS D} (hP : IsMonicL0 P) (lam : 𝕜) :
    ordTot (fractionalPowFactor P hP lam - 1) ≤ ((-1 : ℤ) : WithBot ℤ) := by
  refine ordTot_le_of_toHahn_coeff_eq_zero fun c hc => ?_
  rw [toHahn_sub, HahnSeries.coeff_sub]
  change fractionalPowCoeff P lam c - (1 : PsiDS D).toHahn.coeff c = 0
  by_cases hc0 : c = 0
  · subst hc0; simp [fractionalPowCoeff]
  · have hlt : c < 0 := by omega
    rw [fractionalPowCoeff, ite_eq_left hlt, toHahn_one, HahnSeries.coeff_single_of_ne hc0, sub_self]

theorem fractionalPowFactor_ordTot_le {P : PsiDS D} (hP : IsMonicL0 P) (lam : 𝕜) :
    ordTot (fractionalPowFactor P hP lam) ≤ ((0 : ℤ) : WithBot ℤ) := by
  refine ordTot_le_of_toHahn_coeff_eq_zero fun c hc => ?_
  change fractionalPowCoeff P lam c = 0
  rw [fractionalPowCoeff, ite_eq_left (by omega)]

/-- **Natural-number agreement (`fractionalPowFactor_nat`)**:
for every `k : ℕ`, `fractionalPowFactor P hP (k : 𝕜) = P^k * L_0^{-k}`. -/
theorem fractionalPowFactor_nat {P : PsiDS D} (hP : IsMonicL0 P) (k : ℕ) :
    fractionalPowFactor P hP (k : 𝕜) = P ^ k * L0Pow (-(k : ℤ)) := by
  refine ext_coeff fun c => ?_
  rw [pow_mul_L0Pow_neg_eq_sum, toHahn_sum, HahnSeries.coeff_sum]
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
theorem fractionalPowFactor_zero {P : PsiDS D} (hP : IsMonicL0 P) :
    fractionalPowFactor P hP 0 = 1 := by
  simpa using fractionalPowFactor_nat hP 0

@[simp]
theorem fractionalPowFactor_one {P : PsiDS D} (hP : IsMonicL0 P) :
    fractionalPowFactor P hP 1 = P * L0Pow (-1) := by
  simpa using fractionalPowFactor_nat hP 1

/-- Every Hahn coefficient of `fractionalPowFactor P hP lam` is polynomial in `lam`. -/
theorem fractionalPowFactor_isPolyFun {P : PsiDS D} (hP : IsMonicL0 P) (c : ℤ) :
    IsPolyFun 𝕜 (fun lam => (fractionalPowFactor P hP lam).toHahn.coeff c) := by
  have heq : (fun lam => (fractionalPowFactor P hP lam).toHahn.coeff c) =
      (fun lam => ∑ j ∈ Finset.range (c.toNat + 1), genChoose lam j • ((diffStep P)^[j] 1).toHahn.coeff c) :=
    funext fun lam => fractionalPowFactor_coeff_eq_sum hP lam c c.toNat (by omega)
  rw [heq]
  exact IsPolyFun.sum _ fun j _ => IsPolyFun.genChoose_smul j (IsPolyFun.const _)

/-- Polynomiality of `F(a) * G(a)` at every fixed Hahn exponent `c` when both families have
uniformly bounded-above total order. -/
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

/-- Polynomiality of `tauDiag a (F a)` at every fixed Hahn exponent `c`. -/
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

/-- **1-Parameter Group Law (`fractionalPowFactor_add`)**: `A(a) * τ_a(A(b)) = A(a + b)` for all `a b : 𝕜`, where `τ_a`
is the conjugation by `L_0^a`. In other words `P^a ∘ P^b = P^{a + b}`. For natural numbers `a`, `b` this is the rule for
powers, and the coefficients of both sides are polynomials in `a` and `b`. -/
theorem fractionalPowFactor_add {P : PsiDS D} (hP : IsMonicL0 P) (a b : 𝕜) :
    fractionalPowFactor P hP a * tauDiag a (fractionalPowFactor P hP b) =
      fractionalPowFactor P hP (a + b) := by
  refine ext_coeff fun c => ?_
  have hord : ∀ x : 𝕜, ∀ k < 0, (fractionalPowFactor P hP x).toHahn.coeff k = 0 := fun x k hk =>
    toHahn_coeff_eq_zero_of_ordTot_le (fractionalPowFactor_ordTot_le hP x) (by omega)
  have htau_ord : ∀ x y : 𝕜, ∀ k < 0, (tauDiag x (fractionalPowFactor P hP y)).toHahn.coeff k = 0 :=
    fun x y k hk => toHahn_coeff_eq_zero_of_ordTot_le
      (by rw [tauDiag_ordTot]; exact fractionalPowFactor_ordTot_le hP y) (by omega)
  -- Check polynomiality in `b` (for fixed `a`) and in `a` (for fixed `b`).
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
    calc P ^ m * L0Pow (-(m : ℤ)) * (L0Pow (m : ℤ) * (P ^ k * L0Pow (-(k : ℤ))) * L0Pow (-(m : ℤ)))
        = P ^ m * (L0Pow (-(m : ℤ)) * L0Pow (m : ℤ)) * P ^ k * (L0Pow (-(k : ℤ)) * L0Pow (-(m : ℤ))) := by
            simp only [mul_assoc]
      _ = P ^ (m + k) * L0Pow (-((m + k : ℕ) : ℤ)) := by
            rw [← L0Pow_add, neg_add_cancel, L0Pow_zero, mul_one, ← pow_add,
              ← L0Pow_add, show -(k : ℤ) + -(m : ℤ) = -((m + k : ℕ) : ℤ) by omega]
  exact IsPolyFun.eq_of_nat₂ hL_r hR_r hL_l hR_l hnat a b

/-- **Twisted 1-parameter group law**: `P^a ∘ P^b = P^{a + b}` in `PsiDSTwisted`. -/
theorem fractionalPow_tmul {P : PsiDS D} (hP : IsMonicL0 P) (a b : 𝕜) :
    PsiDSTwisted.tmul (fractionalPow P hP a) (fractionalPow P hP b) =
      fractionalPow P hP (a + b) :=
  PsiDSTwisted.ext (fractionalPowFactor_add hP a b)

/-- Right inverse of `fractionalPowFactor P hP lam`: `A(λ) * τ_λ(A(-λ)) = 1`. -/
theorem fractionalPowFactor_mul_inv {P : PsiDS D} (hP : IsMonicL0 P) (lam : 𝕜) :
    fractionalPowFactor P hP lam * tauDiag lam (fractionalPowFactor P hP (-lam)) = 1 := by
  rw [fractionalPowFactor_add hP lam (-lam), add_neg_cancel, fractionalPowFactor_zero]

/-- Left inverse of `fractionalPowFactor P hP lam`: `τ_λ(A(-λ)) * A(λ) = 1`. -/
theorem fractionalPowFactor_inv_mul {P : PsiDS D} (hP : IsMonicL0 P) (lam : 𝕜) :
    tauDiag lam (fractionalPowFactor P hP (-lam)) * fractionalPowFactor P hP lam = 1 := by
  have h := congrArg (tauDiag lam) (fractionalPowFactor_add hP (-lam) lam)
  rw [map_mul, tauDiag_comp, add_neg_cancel, tauDiag_zero, neg_add_cancel,
    fractionalPowFactor_zero, map_one] at h
  exact h

/-- **Commutator lifting (`fractionalPow_comm_of_comm`)**:
if `Q` commutes with `P` (`Q * P = P * Q`), then `Q` commutes with `P^λ` for all `λ : 𝕜`
(i.e. `Q • P^λ = (P^λ) •ᵣ Q`, or equivalently `Q * A(λ) = A(λ) * τ_λ(Q)`). -/
theorem fractionalPow_comm_of_comm {P Q : PsiDS D} (hP : IsMonicL0 P)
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
    calc Q * (P ^ k * L0Pow (-(k : ℤ)))
        = (P ^ k * Q) * L0Pow (-(k : ℤ)) := by rw [← mul_assoc, hpow]
      _ = P ^ k * (1 * Q) * L0Pow (-(k : ℤ)) := by rw [one_mul]
      _ = P ^ k * ((L0Pow (-(k : ℤ)) * L0Pow (k : ℤ)) * Q) * L0Pow (-(k : ℤ)) := by
            rw [← L0Pow_add, neg_add_cancel, L0Pow_zero]
      _ = P ^ k * L0Pow (-(k : ℤ)) * (L0Pow (k : ℤ) * Q * L0Pow (-(k : ℤ))) := by
            simp only [mul_assoc]
  exact IsPolyFun.eq_of_nat hL hR hnat lam

theorem fractionalPow_smul_comm_of_comm {P Q : PsiDS D} (hP : IsMonicL0 P)
    (hcomm : Q * P = P * Q) (lam : 𝕜) :
    Q • fractionalPow P hP lam = MulOpposite.op Q • fractionalPow P hP lam :=
  PsiDSTwisted.ext (fractionalPow_comm_of_comm hP hcomm lam)

end FractionalPower

end W1Infinity.Algebra.PsiDS
