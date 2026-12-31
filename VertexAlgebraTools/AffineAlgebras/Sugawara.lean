module

public import VertexAlgebraTools.AffineAlgebras.LieSuperalgebras

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Sugawara operator

Let `J_a` be currents of a Lie superalgebra with the form `κ`, and let `Y` be the inverse of the form
`κ' = 2κ + killing` (`IsSugawaraForm κ κ'`), which is `κ.sugawaraForm`. The Sugawara vector is
`Ω = ∑_{a,c} Y_ac J_a₍₋₁₎J_c`, and `L = Ω₍₁₎` is the Sugawara operator (`AffineCurrents.L`). The main statement is

    [L, J_a₍ₘ₎] = -m J_a₍ₘ₎      (`AffineCurrents.L_X`).

*Proof.* The operator product of `J_d` with `J_a₍₋₁₎J_c` follows from the commutation relations. In the sum over `a`
and `c` the simple pole vanishes, because `Y` is invariant. The pole of order three vanishes, because `Y` is
supersymmetric and the bracket is skew-symmetric. The pole of order two is
`∑ (2κ + killing)(x_d, x_c) Y_ca J_a = J_d`.

For `𝔤𝔩(M|L)` with the form `(Ψ - d) str(xy) + str(x) str(y)`, `d = M - L`, the form `κ'` is `2Ψ str(xy)`, and `Y`
exists if `Ψ` is a unit. See `isSugawaraForm_glForm` and `glInverse` in `VertexAlgebraTools.GeneralLinear.Definition`.

*Sources.* For any Lie algebra with an invariant form this is the construction of Mohammedi, arXiv:hep-th/9312182,
section 2; see also equations (2.17)-(2.22) of Figueroa-O'Farrill and Stanciu, arXiv:hep-th/9506151. Lie superalgebras
are treated in section 7 there and in Mohammedi, arXiv:hep-th/9404132.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra
open scoped BigOperators

variable {I 𝕜 V : Type*} [Fintype I] [DecidableEq I] [CommRing 𝕜] [Algebra ℚ 𝕜] [AddCommGroup V] [Module 𝕜 V]
  [VertexSuperAlgebra 𝕜 V] {g : SuperLie I 𝕜} {κ κ' : InvariantForm g} (X : AffineCurrents κ V) (Y : InverseForm κ')

/-- The relation `κ' = 2κ + killing` between the form of the currents and the form whose inverse enters the Sugawara
vector. -/
def IsSugawaraForm (κ κ' : InvariantForm g) : Prop := ∀ a b, κ'.B a b = 2 * κ.B a b + g.killing a b

/-- The form `2κ + killing`, whose inverse enters the Sugawara vector. -/
def InvariantForm.sugawaraForm (κ : InvariantForm g) : InvariantForm g where
  B a b := 2 * κ.B a b + g.killing a b
  even a b h := by
    by_cases h1 : κ.B a b = 0
    · exact g.killingForm.even a b fun h2 => h (by rw [h1, mul_zero, zero_add]; exact h2)
    · exact κ.even a b h1
  symm a b := by
    rw [κ.symm a b, show g.killing a b = g.ε a b * g.killing b a from g.killingForm.symm a b]
    ring
  inv a b c := by
    simp only [mul_add, Finset.sum_add_distrib, mul_left_comm _ (2 : 𝕜), ← Finset.mul_sum, κ.inv]
    exact congrArg _ (g.killingForm.inv a b c)

omit [DecidableEq I] [Algebra ℚ 𝕜] in
/-- The form `κ.sugawaraForm` has the property that the Sugawara construction requires. -/
theorem InvariantForm.isSugawaraForm (κ : InvariantForm g) : IsSugawaraForm κ κ.sugawaraForm := fun _ _ => rfl

namespace AffineCurrents

/-- The Sugawara vector `Ω = ∑_{a,c} Y_ac J_a₍₋₁₎J_c`. -/
def Ω : V := ∑ a, ∑ c, Y.Y a c • prod (𝕜 := 𝕜) (-1) (X.X a) (X.X c)

/-- The Sugawara operator `L = Ω₍₁₎`. -/
def L : Module.End 𝕜 V := prod (𝕜 := 𝕜) 1 (X.Ω Y)

/-- The Sugawara vector is even. -/
theorem Ω_even : proj (𝕜 := 𝕜) Parity.even (X.Ω Y) = X.Ω Y := by
  simp only [Ω, map_sum, map_smul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  by_cases h : Y.Y a c = 0
  · rw [h, zero_smul, zero_smul]
  · have h1 := isHomog_prod (𝕜 := 𝕜) (-1) (X.par a) (X.par c)
    rw [Y.even h, Parity.add_self] at h1
    rw [h1]

omit [DecidableEq I] in
/-- The products of `J_d` with `J_a₍₋₁₎J_c`. -/
private theorem X_XX (d a c : I) (n : ℕ) : prod (𝕜 := 𝕜) (n : ℤ) (X.X d) (prod (𝕜 := 𝕜) (-1) (X.X a) (X.X c)) =
    g.ε d a • prod (𝕜 := 𝕜) (-1) (X.X a) (prod (𝕜 := 𝕜) (n : ℤ) (X.X d) (X.X c)) +
      (∑ l, g.f d a l • prod (𝕜 := 𝕜) ((n : ℤ) - 1) (X.X l) (X.X c) +
        (if n = 1 then κ.B d a • X.X c else 0)) := by
  rw [comm_two (X.par d) (X.par a) (X.high d a), X.zero, X.one, prod_sum_left, ← sub_eq_add_neg]
  congr 1
  congr 1
  · exact Finset.sum_congr rfl fun l _ => by rw [map_smul, LinearMap.smul_apply]
  · rw [map_smul, LinearMap.smul_apply]
    by_cases h : n = 1
    · subst h; simp [vac_neg_one]
    · by_cases h0 : n = 0
      · subst h0; simp
      · rw [vac_prod_ne _ _ (by omega), smul_zero, smul_zero, ite_eq_right h]

/-- The currents have no simple pole with the Sugawara vector. -/
theorem X_Ω_zero (d : I) : prod (𝕜 := 𝕜) 0 (X.X d) (X.Ω Y) = 0 := by
  have h0 : ∀ a c, prod (𝕜 := 𝕜) 0 (X.X d) (prod (𝕜 := 𝕜) (-1) (X.X a) (X.X c)) =
      ∑ l, (g.ε d a * g.f d c l) • prod (𝕜 := 𝕜) (-1) (X.X a) (X.X l) +
        ∑ l, g.f d a l • prod (𝕜 := 𝕜) (-1) (X.X l) (X.X c) := fun a c => by
    have h1 := X.X_XX d a c 0
    simp only [Nat.cast_zero, zero_sub, X.zero, map_sum, map_smul, Finset.smul_sum, smul_smul, zero_ne_one, ite_false,
      add_zero] at h1
    exact h1
  simp only [Ω, map_sum, map_smul, h0, smul_add, Finset.smul_sum, smul_smul, Finset.sum_add_distrib]
  -- collect the coefficients of `J_a₍₋₁₎J_l`
  have e1 : ∑ a, ∑ c, ∑ l, (Y.Y a c * (g.ε d a * g.f d c l)) • prod (𝕜 := 𝕜) (-1) (X.X a) (X.X l) =
      ∑ a, ∑ l, (∑ c, Y.Y a c * (g.ε d a * g.f d c l)) • prod (𝕜 := 𝕜) (-1) (X.X a) (X.X l) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => (Finset.sum_smul ..).symm
  have e2 : ∑ a, ∑ c, ∑ l, (Y.Y a c * g.f d a l) • prod (𝕜 := 𝕜) (-1) (X.X l) (X.X c) =
      ∑ l, ∑ c, (∑ a, Y.Y a c * g.f d a l) • prod (𝕜 := 𝕜) (-1) (X.X l) (X.X c) := by
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun c _ => Finset.sum_comm).trans ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun c _ => (Finset.sum_smul ..).symm
  rw [e1, e2, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun l _ => ?_
  -- the coefficient vanishes, because `Y` is invariant
  rw [← add_smul, show ∑ c, Y.Y a c * (g.ε d a * g.f d c l) = ∑ c, g.ε d c * (Y.Y a c * g.f d c l) from
      Finset.sum_congr rfl fun c _ => by linear_combination -(g.f d c l) * Y.ε_mul d a c,
    Y.inv d a l, Finset.sum_congr rfl fun c _ => mul_comm (Y.Y c l) (g.f d c a), neg_add_cancel, zero_smul]

omit [DecidableEq I] [Algebra ℚ 𝕜] in
private theorem sum3 {M : Type*} [AddCommGroup M] [Module 𝕜 M] (B : I → I → I → 𝕜) (x : I → M) :
    ∑ a, ∑ c, ∑ l, B a c l • x l = ∑ l, (∑ a, ∑ c, B a c l) • x l := by
  simp only [Finset.sum_smul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun l a => ∑ c, B a c l • x l)]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

/-- The double pole of the current `J_d` with the Sugawara vector is `J_d`. -/
theorem X_Ω_one (hs : IsSugawaraForm κ κ') (d : I) : prod (𝕜 := 𝕜) 1 (X.X d) (X.Ω Y) = X.X d := by
  have h0 : ∀ a c, prod (𝕜 := 𝕜) 1 (X.X d) (prod (𝕜 := 𝕜) (-1) (X.X a) (X.X c)) =
      (g.ε d a * κ.B d c) • X.X a + (∑ l, ∑ m, (g.f d a l * g.f l c m) • X.X m + κ.B d a • X.X c) := fun a c => by
    have h1 := X.X_XX d a c 1
    simp only [Nat.cast_one, sub_self, X.zero, X.one, map_smul, prod_vac_neg_one, smul_smul, Finset.smul_sum,
      ite_true] at h1
    exact h1
  simp only [Ω, map_sum, map_smul, h0, smul_add, Finset.smul_sum, smul_smul, Finset.sum_add_distrib]
  -- the coefficients of `J_m` in the three sums are `κY`, `killing Y` and `κY`
  have t1 : ∑ a, ∑ c, (Y.Y a c * (g.ε d a * κ.B d c)) • X.X a = ∑ m, (∑ c, κ.B d c * Y.Y c m) • X.X m := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Y.symm a c]
    by_cases h1 : Y.Y c a = 0
    · rw [h1]; ring
    by_cases h2 : κ.B d c = 0
    · rw [h2]; ring
    have h3 : g.ε a c * g.ε d a = 1 := by
      unfold SuperLie.ε; rw [← Y.even h1, κ.even d c h2]; exact Parity.koszulSign_mul_self _ _ _
    linear_combination Y.Y c a * κ.B d c * h3
  have t3 : ∑ a, ∑ c, (Y.Y a c * κ.B d a) • X.X c = ∑ m, (∑ c, κ.B d c * Y.Y c m) • X.X m := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_smul]
    exact congrArg (· • X.X m) (Finset.sum_congr rfl fun c _ => mul_comm _ _)
  have t2 : ∑ a, ∑ c, ∑ l, ∑ m, (Y.Y a c * (g.f d a l * g.f l c m)) • X.X m =
      ∑ m, (∑ c, g.killing d c * Y.Y c m) • X.X m := by
    have e : ∑ a, ∑ c, ∑ l, ∑ m, (Y.Y a c * (g.f d a l * g.f l c m)) • X.X m =
        ∑ m, (∑ a, ∑ l, g.f d a l * ∑ c, Y.Y a c * g.f l c m) • X.X m := by
      calc _ = ∑ a, ∑ m, (∑ c, ∑ l, Y.Y a c * (g.f d a l * g.f l c m)) • X.X m :=
            Finset.sum_congr rfl fun a _ => sum3 (fun c l m => Y.Y a c * (g.f d a l * g.f l c m)) X.X
        _ = _ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [← Finset.sum_smul]
            congr 1
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun c _ => by ring
    rw [e]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    -- move the bracket from the second to the first index of `Y`
    have h1 : ∀ a l, ∑ c, Y.Y a c * g.f l c m = -(g.ε l a * ∑ c, g.f l c a * Y.Y c m) := fun a l => by
      have h2 := Y.inv l a m
      rw [Finset.sum_congr rfl fun c _ => show g.ε l c * (Y.Y a c * g.f l c m) = g.ε l a * (Y.Y a c * g.f l c m) by
        linear_combination g.f l c m * Y.ε_mul l a c, ← Finset.mul_sum] at h2
      linear_combination g.ε l a * h2 - (∑ c, Y.Y a c * g.f l c m) * g.ε_mul_self l a
    simp only [h1, SuperLie.killing, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib, mul_neg]
    refine (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
    rw [g.skew l c a, show Parity.koszulSign 𝕜 (g.par l) (g.par c) = g.ε l c from rfl]
    have h5 := g.f_mul_congr (a := c) (b := l) (c := a) (x := g.ε l a * g.ε l c) (y := g.s l) (fun h => by
      unfold SuperLie.s SuperLie.ε; rw [h]; cases g.par c <;> cases g.par l <;> simp)
    linear_combination g.f d a l * Y.Y c m * h5
  rw [t1, t2, t3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  simp only [← add_smul, ← Finset.sum_add_distrib]
  have h : ∀ m, ∑ c, (κ.B d c * Y.Y c m + (g.killing d c * Y.Y c m + κ.B d c * Y.Y c m)) =
      if d = m then 1 else 0 := fun m => by
    rw [← Y.right d m]
    exact Finset.sum_congr rfl fun c _ => by rw [hs]; ring
  simp only [h, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- There are no poles of higher order between the currents and the Sugawara vector. -/
theorem X_Ω_high (d : I) (n : ℕ) (hn : 2 ≤ n) : prod (𝕜 := 𝕜) (n : ℤ) (X.X d) (X.Ω Y) = 0 := by
  have h0 : ∀ a c, prod (𝕜 := 𝕜) (n : ℤ) (X.X d) (prod (𝕜 := 𝕜) (-1) (X.X a) (X.X c)) =
      if n = 2 then (∑ l, g.f d a l * κ.B l c) • vac (𝕜 := 𝕜) else 0 := fun a c => by
    rw [X.X_XX, X.high d c n hn, map_zero, smul_zero, zero_add, ite_eq_right (by omega), add_zero]
    by_cases h : n = 2
    · subst h
      simp only [show ((2 : ℕ) : ℤ) - 1 = 1 by norm_num, X.one, smul_smul, ← Finset.sum_smul, ite_true]
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega, X.high l c _ (by omega), smul_zero]
  simp only [Ω, map_sum, map_smul, h0]
  by_cases h : n = 2
  · simp only [h, ite_true, smul_smul, ← Finset.sum_smul]
    -- `∑ Y_ac κ([x_d, x_a], x_c) = κ(x_d, ∑ Y_ac [x_a, x_c])`, and `∑ Y_ac [x_a, x_c] = 0`
    have hz : ∀ l, ∑ a, ∑ c, Y.Y a c * g.f a c l = 0 := fun l => by
      have h1 : ∑ a, ∑ c, Y.Y a c * g.f a c l = -∑ a, ∑ c, Y.Y a c * g.f a c l := by
        conv_lhs => rw [Finset.sum_comm]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Y.symm c a, g.skew c a l, show Parity.koszulSign 𝕜 (g.par c) (g.par a) = g.ε c a from rfl]
        linear_combination -(Y.Y a c * g.f a c l) * g.ε_mul_self c a
      linear_combination ratHalf 𝕜 * h1 - (∑ a, ∑ c, Y.Y a c * g.f a c l) * two_mul_ratHalf (R := 𝕜)
    have h2 : ∑ a, ∑ c, Y.Y a c * ∑ l, g.f d a l * κ.B l c = ∑ l, κ.B d l * ∑ a, ∑ c, Y.Y a c * g.f a c l := by
      simp only [κ.inv, Finset.mul_sum]
      refine (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring
    rw [h2]
    simp only [hz, mul_zero, Finset.sum_const_zero, zero_smul]
  · simp [h]

/-- **The Sugawara operator counts the modes of the currents**: `[L, J_d₍ₘ₎] = -m J_d₍ₘ₎`. -/
theorem L_X (hs : IsSugawaraForm κ κ') (d : I) (m : ℤ) (x : V) :
    X.L Y (prod (𝕜 := 𝕜) m (X.X d) x) = prod (𝕜 := 𝕜) m (X.X d) (X.L Y x) - (m : 𝕜) • prod (𝕜 := 𝕜) m (X.X d) x := by
  have h := comm_two (X.par d) (X.Ω_even Y) (X.X_Ω_high Y d) m 1 x
  rw [Parity.koszulSign_even_right, one_smul, X.X_Ω_zero Y, X.X_Ω_one Y hs, map_zero, LinearMap.zero_apply, zero_add,
    add_sub_cancel_right] at h
  rw [L, h, add_sub_cancel_right]

/-- The Sugawara vector commutes with every homogeneous field that commutes with the currents. -/
theorem Ω_regular {r : Parity} {w : V} (hw : proj (𝕜 := 𝕜) r w = w)
    (h : ∀ (a : I) (n : ℕ), prod (𝕜 := 𝕜) (n : ℤ) w (X.X a) = 0) (n : ℕ) :
    prod (𝕜 := 𝕜) (n : ℤ) w (X.Ω Y) = 0 := by
  simp only [Ω, map_sum, map_smul]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun c _ => ?_
  rw [super_modes_comm hw (X.par a) (h a), h, map_zero, smul_zero, smul_zero]

/-- The Sugawara operator commutes with the modes of every homogeneous field that commutes with the currents. -/
theorem L_commute {r : Parity} {w : V} (hw : proj (𝕜 := 𝕜) r w = w)
    (h : ∀ (a : I) (n : ℕ), prod (𝕜 := 𝕜) (n : ℤ) w (X.X a) = 0) (m : ℤ) (x : V) :
    X.L Y (prod (𝕜 := 𝕜) m w x) = prod (𝕜 := 𝕜) m w (X.L Y x) := by
  have h1 := super_modes_comm hw (X.Ω_even Y) (X.Ω_regular Y hw h) m 1 x
  rw [Parity.koszulSign_even_right, one_smul] at h1
  exact h1.symm

/-- The Sugawara operator annihilates every vector that commutes with the currents. -/
theorem L_eq_zero {x : V} (h : ∀ (a : I) (n : ℕ), prod (𝕜 := 𝕜) (n : ℤ) (X.X a) x = 0) : X.L Y x = 0 := by
  simp only [L, Ω, prod_sum_left, map_smul, LinearMap.smul_apply]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun c _ => ?_
  have h1 := normal_of_killed (X.par a) (X.par c) (h a) (h c) 1
  rw [Nat.cast_one] at h1
  rw [h1, smul_zero]

end AffineCurrents

end VertexAlgebraTools
