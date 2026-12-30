module

public import VertexAlgebraTools.BRST.RelativeCohomology
public import VertexAlgebraTools.AffineAlgebras.Sugawara

import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The homotopy

Let `X₁`, `X₂` be two commuting families of currents of `𝔤` with the forms `κ₁`, `κ₂`, where `κ₁ + κ₂ = -killing`, and
let there be ghosts that commute with them (`BRSTData`). In the complex `A ⊗ U ⊗ ghosts` of
`VertexAlgebraTools.BRST.Complex` the `X₁_a` are the currents of the matter algebra `A`, and the `X₂_a` are those of
the auxiliary algebra `U`. The matter currents of the BRST operator are `K_a = X₁_a + X₂_a`.

Let `Y` be the inverse of the form `κ₁ - κ₂ = 2κ₁ + killing`, and

    P^a = ∑_c Y_ac (X₁_c - X₂_c),      g = ∑_a b_a₍₋₁₎P^a,      G = g₍₁₎.

* `Q_gst`: `Qg = Ω₁ + Ω₂ + Ω_gh`, the sum of the Sugawara vectors of `X₁`, `X₂` and the conformal vector of the
  ghosts. For Lie algebras see S. Hwang and H. Rhedin, arXiv:hep-th/9305174, (2.14), D. Gaiotto and M. Rapčák,
  arXiv:1703.00982, (4.4), and J. M. Figueroa-O'Farrill and S. Stanciu, arXiv:hep-th/9506151, (5.29) and (5.30); for Lie
  superalgebras I. P. Ennes, J. M. Isidro and A. V. Ramallo, arXiv:hep-th/9508030, (2.46).
* `energy_apply`: so `E = QG + GQ` is the sum of the three energies, `E = L₁ + L₂ + L_gh`.
* `gst_mem_Rel`: the vector `g` belongs to the relative complex, so `G` preserves the complex relative to every set `J`.

*Proof of the first statement.* `Qb_a = J^tot_a`, and `QP^a = ± ∂c^a - ∑ ± f_il^a c^i P^l`. In `Qg` the terms with the
ghost currents cancel the terms `b c P`, because the form is invariant. What is left is `∑ K_a P^a - ∑ b_a ∂c^a`. In
the first sum the mixed terms with `X₁` and `X₂` cancel, because `Y` is supersymmetric.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra
open scoped BigOperators

variable {I 𝕜 W : Type*} [Fintype I] [DecidableEq I] [CommRing 𝕜] [Algebra ℚ 𝕜] [AddCommGroup W] [Module 𝕜 W]
  [VertexSuperAlgebra 𝕜 W] {g : SuperLie I 𝕜} {κ₁ κ₂ : InvariantForm g}

omit [DecidableEq I] [Algebra ℚ 𝕜] in
/-- If `κ₁ + κ₂ = -killing`, then `κ₁ - κ₂ = 2κ₁ + killing`. -/
theorem isSugawaraForm_sub (h : ∀ a b, κ₁.B a b + κ₂.B a b = -g.killing a b) : IsSugawaraForm κ₁ (κ₁.sub κ₂) :=
    fun a b => by
  change κ₁.B a b - κ₂.B a b = _; linear_combination -(h a b)

/-- The inverse of the form with the opposite sign. -/
def InverseForm.neg (Y : InverseForm (κ₁.sub κ₂)) : InverseForm (κ₂.sub κ₁) where
  Y a b := -Y.Y a b
  left a b := by
    rw [← Y.left a b]
    exact Finset.sum_congr rfl fun c _ => by simp only [InvariantForm.sub]; ring

/-- **The input of the BRST construction in one vertex superalgebra**: ghosts of `𝔤`, and two commuting families of
currents that commute with the ghosts and have the forms `κ₁`, `κ₂` with `κ₁ + κ₂ = -killing`. -/
structure BRSTData {g : SuperLie I 𝕜} (κ₁ κ₂ : InvariantForm g) (W : Type*) [AddCommGroup W] [Module 𝕜 W]
    [VertexSuperAlgebra 𝕜 W] where
  /-- The ghosts. -/
  F : GhostFields g W
  /-- The currents of the matter algebra. -/
  X₁ : AffineCurrents κ₁ W
  /-- The currents of the auxiliary algebra. -/
  X₂ : AffineCurrents κ₂ W
  /-- The forms of the two families add up to the negative of the Killing form. -/
  level : ∀ a b, κ₁.B a b + κ₂.B a b = -g.killing a b
  /-- The two families of currents commute. -/
  h₁₂ : ∀ (a e : I) (n : ℕ), prod (𝕜 := 𝕜) (n : ℤ) (X₁.X a) (X₂.X e) = 0
  /-- The ghosts `b` commute with the currents of the matter algebra. -/
  b₁ : ∀ (a e : I) (n : ℕ), prod (𝕜 := 𝕜) (n : ℤ) (F.b a) (X₁.X e) = 0
  /-- The ghosts `c` commute with the currents of the matter algebra. -/
  c₁ : ∀ (a e : I) (n : ℕ), prod (𝕜 := 𝕜) (n : ℤ) (F.c a) (X₁.X e) = 0
  /-- The ghosts `b` commute with the currents of the auxiliary algebra. -/
  b₂ : ∀ (a e : I) (n : ℕ), prod (𝕜 := 𝕜) (n : ℤ) (F.b a) (X₂.X e) = 0
  /-- The ghosts `c` commute with the currents of the auxiliary algebra. -/
  c₂ : ∀ (a e : I) (n : ℕ), prod (𝕜 := 𝕜) (n : ℤ) (F.c a) (X₂.X e) = 0

namespace BRSTData

variable (S : BRSTData κ₁ κ₂ W)

/-- The two families of currents commute. -/
theorem h₂₁ (a e : I) (n : ℕ) : prod (𝕜 := 𝕜) (n : ℤ) (S.X₂.X a) (S.X₁.X e) = 0 :=
  super_prod_nonneg_symm (S.X₁.par e) (S.X₂.par a) (S.h₁₂ e a) n

/-- The matter currents `K_a = X₁_a + X₂_a`. -/
def matter : MatterCurrents S.F where
  K a := S.X₁.X a + S.X₂.X a
  par a := by rw [map_add, S.X₁.par, S.X₂.par]
  bK a e n := by rw [map_add, S.b₁, S.b₂, add_zero]
  cK a e n := by rw [map_add, S.c₁, S.c₂, add_zero]
  zero a e := by
    have h1 := S.h₁₂ a e 0
    have h2 := S.h₂₁ a e 0
    rw [Nat.cast_zero] at h1 h2
    simp only [map_add, LinearMap.add_apply, h1, h2, S.X₁.zero, S.X₂.zero, smul_add, Finset.sum_add_distrib, zero_add,
      add_zero]
  one a e := by
    have h1 := S.h₁₂ a e 1
    have h2 := S.h₂₁ a e 1
    rw [Nat.cast_one] at h1 h2
    simp only [map_add, LinearMap.add_apply, h1, h2, S.X₁.one, S.X₂.one, zero_add, add_zero, ← add_smul, S.level]
  high a e n hn := by
    simp only [map_add, LinearMap.add_apply, S.h₁₂, S.h₂₁, S.X₁.high a e n hn, S.X₂.high a e n hn, add_zero]

variable (Y : InverseForm (κ₁.sub κ₂))

/-! ### The dual vectors -/

/-- The vector `P^a = ∑_c Y_ac (X₁_c - X₂_c)`. -/
def P (a : I) : W := ∑ c, Y.Y a c • (S.X₁.X c - S.X₂.X c)

private theorem P_par (a : I) : proj (𝕜 := 𝕜) (g.par a) (S.P Y a) = S.P Y a := by
  rw [P, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases h : Y.Y a c = 0
  · rw [h, zero_smul, map_zero]
  · rw [map_smul, map_sub, Y.even h, S.X₁.par, S.X₂.par]

private theorem b_P (a e : I) (n : ℕ) : prod (𝕜 := 𝕜) (n : ℤ) (S.F.b a) (S.P Y e) = 0 := by
  rw [P, map_sum]
  exact Finset.sum_eq_zero fun c _ => by rw [map_smul, map_sub, S.b₁, S.b₂, sub_zero, smul_zero]

private theorem c_P (a e : I) (n : ℕ) : prod (𝕜 := 𝕜) (n : ℤ) (S.F.c a) (S.P Y e) = 0 := by
  rw [P, map_sum]
  exact Finset.sum_eq_zero fun c _ => by rw [map_smul, map_sub, S.c₁, S.c₂, sub_zero, smul_zero]

/-- `K_a₍₀₎P^e = -(-1)^{|a||e|} ∑ f_al^e P^l`: the vectors `P^e` transform in the coadjoint representation. -/
private theorem K_P_zero (a e : I) :
    prod (𝕜 := 𝕜) 0 (S.matter.K a) (S.P Y e) = -(g.ε a e • ∑ l, g.f a l e • S.P Y l) := by
  have hK : ∀ c, prod (𝕜 := 𝕜) 0 (S.X₁.X a + S.X₂.X a) (S.X₁.X c - S.X₂.X c) =
      ∑ l, g.f a c l • (S.X₁.X l - S.X₂.X l) := fun c => by
    have h1 := S.h₁₂ a c 0
    have h2 := S.h₂₁ a c 0
    rw [Nat.cast_zero] at h1 h2
    simp only [map_add, map_sub, LinearMap.add_apply, h1, h2, S.X₁.zero, S.X₂.zero, smul_sub,
      Finset.sum_sub_distrib, zero_add]
    abel
  change prod (𝕜 := 𝕜) 0 (S.X₁.X a + S.X₂.X a) (∑ c, Y.Y e c • (S.X₁.X c - S.X₂.X c)) = _
  simp only [P, map_sum, map_smul, hK, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.sum_smul, ← Finset.sum_smul, ← neg_smul]
  congr 1
  have h3 := Y.inv a e m
  rw [Finset.sum_congr rfl fun c _ => show g.ε a c * (Y.Y e c * g.f a c m) = g.ε a e * (Y.Y e c * g.f a c m) by
    linear_combination g.f a c m * Y.ε_mul a e c, ← Finset.mul_sum] at h3
  rw [← Finset.mul_sum]
  linear_combination g.ε a e * h3 - (∑ c, Y.Y e c * g.f a c m) * g.ε_mul_self a e

/-- `K_a₍₁₎P^e = (-1)^{|a|} δ_ae|0⟩`: the vectors `P^e` are dual to the currents `K_a`. -/
private theorem K_P_one (a e : I) :
    prod (𝕜 := 𝕜) 1 (S.matter.K a) (S.P Y e) = if a = e then g.s a • vac (𝕜 := 𝕜) else 0 := by
  have hK : ∀ c, prod (𝕜 := 𝕜) 1 (S.X₁.X a + S.X₂.X a) (S.X₁.X c - S.X₂.X c) =
      (κ₁.sub κ₂).B a c • vac (𝕜 := 𝕜) := fun c => by
    have h1 := S.h₁₂ a c 1
    have h2 := S.h₂₁ a c 1
    rw [Nat.cast_one] at h1 h2
    simp only [map_add, map_sub, LinearMap.add_apply, h1, h2, S.X₁.one, S.X₂.one, zero_add, InvariantForm.sub, sub_smul]
    abel
  change prod (𝕜 := 𝕜) 1 (S.X₁.X a + S.X₂.X a) (∑ c, Y.Y e c • (S.X₁.X c - S.X₂.X c)) = _
  simp only [map_sum, map_smul, hK, smul_smul, ← Finset.sum_smul]
  have h : ∑ c, Y.Y e c * (κ₁.sub κ₂).B a c = g.s a * ∑ c, Y.Y e c * (κ₁.sub κ₂).B c a := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [(κ₁.sub κ₂).symm a c]
    by_cases h : (κ₁.sub κ₂).B c a = 0
    · rw [h]; ring
    · rw [show g.ε a c = g.s a by unfold SuperLie.ε SuperLie.s; rw [(κ₁.sub κ₂).even c a h]]; ring
  rw [h, Y.left]
  by_cases hae : a = e
  · simp [hae]
  · simp [hae, Ne.symm hae]

private theorem K_P_high (a e : I) (n : ℕ) (hn : 2 ≤ n) : prod (𝕜 := 𝕜) (n : ℤ) (S.matter.K a) (S.P Y e) = 0 := by
  change prod (𝕜 := 𝕜) (n : ℤ) (S.X₁.X a + S.X₂.X a) (∑ c, Y.Y e c • (S.X₁.X c - S.X₂.X c)) = _
  rw [map_sum]
  refine Finset.sum_eq_zero fun c _ => ?_
  simp only [map_smul, map_sub, map_add, LinearMap.add_apply, S.h₁₂, S.h₂₁, S.X₁.high a c n hn, S.X₂.high a c n hn,
    add_zero, sub_zero, smul_zero]

/-- `QP^e = (-1)^{|e|} ∂c^e - ∑ (-1)^{|a||e|} f_al^e c^a₍₋₁₎P^l`. -/
private theorem Q_P (e : I) : S.matter.Q (S.P Y e) = g.s e • T (𝕜 := 𝕜) (S.F.c e) -
    ∑ a, ∑ l, (g.ε a e * g.f a l e) • prod (𝕜 := 𝕜) (-1) (S.F.c a) (S.P Y l) := by
  have h : ∀ a, prod (𝕜 := 𝕜) (-2) (S.F.c a) (if a = e then g.s a • vac (𝕜 := 𝕜) else 0) =
      if a = e then g.s e • T (𝕜 := 𝕜) (S.F.c e) else 0 := fun a => by
    split_ifs with h
    · rw [h, map_smul, prod_neg_two_vac]
    · exact map_zero _
  rw [S.matter.Q_of_no_ghosts (S.b_P Y · e) (S.c_P Y · e) (S.K_P_high Y · e), Finset.sum_add_distrib, add_comm,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simp only [S.K_P_one Y, h, Finset.sum_ite_eq', Finset.mem_univ, ite_true, S.K_P_zero Y, map_neg, map_smul, map_sum,
    Finset.smul_sum, smul_smul]

/-! ### The homotopy and the energy -/

/-- The vector `g = ∑_a b_a₍₋₁₎P^a`. -/
def gst : W := ∑ a, prod (𝕜 := 𝕜) (-1) (S.F.b a) (S.P Y a)

/-- The homotopy `G = g₍₁₎`. -/
def G : Module.End 𝕜 W := prod (𝕜 := 𝕜) 1 (S.gst Y)

/-- The operator `E = (Qg)₍₁₎ = QG + GQ`. -/
def energy : Module.End 𝕜 W := prod (𝕜 := 𝕜) 1 (S.matter.Q (S.gst Y))

/-- The vector `g` is odd. -/
private theorem gst_par : proj (𝕜 := 𝕜) Parity.odd (S.gst Y) = S.gst Y := by
  rw [gst, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h := isHomog_prod (𝕜 := 𝕜) (-1) (S.F.b_par a) (S.P_par Y a)
  rwa [show g.ghostPar a + g.par a = Parity.odd by unfold SuperLie.ghostPar; cases g.par a <;> rfl] at h

/-- The vector `g` has the ghost number `-1`. -/
theorem num_gst : S.F.num (S.gst Y) = -S.gst Y := by
  rw [gst, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [S.F.num_prod, S.F.num_b, S.F.num_eq_zero (fun e n => S.b_P Y e a n) fun e n => S.c_P Y e a n, map_zero, add_zero,
    map_neg, LinearMap.neg_apply]

/-- **The homotopy identity** `E = QG + GQ`. -/
theorem energy_eq (x : W) : S.energy Y x = S.matter.Q (S.G Y x) + S.G Y (S.matter.Q x) := by
  rw [MatterCurrents.Q, G, prod_zero_deriv (𝕜 := 𝕜) x 1 S.matter.q_par (S.gst_par Y), Parity.koszulSign_odd_odd,
    neg_smul, one_smul, neg_add_cancel_right]
  rfl

/-- `Qg = ∑ K_a P^a - ∑ b_a ∂c^a`. -/
private theorem Q_gst_aux : S.matter.Q (S.gst Y) =
    ∑ a, prod (𝕜 := 𝕜) (-1) (S.matter.K a) (S.P Y a) + S.F.Ω := by
  -- the terms with the ghost currents
  have hJ : ∑ a, prod (𝕜 := 𝕜) (-1) (S.F.J a) (S.P Y a) = ∑ a, ∑ i, ∑ j,
      (g.s a * g.f a i j) • prod (𝕜 := 𝕜) (-1) (S.F.b j) (prod (𝕜 := 𝕜) (-1) (S.F.c i) (S.P Y a)) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [GhostFields.J, GhostFields.matrixCurrent, map_smul, LinearMap.smul_apply, prod_sum_left,
      Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    refine congrArg _ ?_
    rw [GhostFields.E, borcherds_normal_order (𝕜 := 𝕜) _ _ (S.F.b_par j) (S.F.c_par i), finiteSum_eq_single 0]
    · rw [S.b_P, map_zero, smul_zero, add_zero, Nat.cast_zero, sub_zero, add_zero]
    · intro r hr
      rw [S.b_P, map_zero, smul_zero, add_zero, show (-1 : ℤ) + r = ((r - 1 : ℕ) : ℤ) by omega, S.c_P, map_zero]
  have hterm : ∀ a, S.matter.Q (prod (𝕜 := 𝕜) (-1) (S.F.b a) (S.P Y a)) =
      prod (𝕜 := 𝕜) (-1) (S.matter.K a) (S.P Y a) + prod (𝕜 := 𝕜) (-1) (S.F.J a) (S.P Y a) -
        prod (𝕜 := 𝕜) (-1) (S.F.b a) (T (𝕜 := 𝕜) (S.F.c a)) +
        ∑ i, ∑ l, (g.s a * (g.ε i a * g.f i l a)) •
          prod (𝕜 := 𝕜) (-1) (S.F.b a) (prod (𝕜 := 𝕜) (-1) (S.F.c i) (S.P Y l)) := by
    intro a
    have hQb : prod (𝕜 := 𝕜) 0 S.matter.q (S.F.b a) = S.matter.tot a := S.matter.Q_b a
    have hQP : prod (𝕜 := 𝕜) 0 S.matter.q (S.P Y a) = _ := S.Q_P Y a
    rw [MatterCurrents.Q, prod_zero_deriv (𝕜 := 𝕜) _ _ S.matter.q_par (S.F.b_par a), hQb, hQP, g.sign_odd_ghost,
      MatterCurrents.tot, map_add, LinearMap.add_apply]
    simp only [map_sub, map_smul, map_sum, smul_sub, smul_smul, Finset.smul_sum, neg_mul, neg_smul, g.s_mul_s,
      one_smul, Finset.sum_neg_distrib]
    abel
  -- the terms `b c P` cancel
  have hcancel : ∑ a, ∑ i, ∑ j, (g.s a * g.f a i j) •
      prod (𝕜 := 𝕜) (-1) (S.F.b j) (prod (𝕜 := 𝕜) (-1) (S.F.c i) (S.P Y a)) +
      ∑ a, ∑ i, ∑ l, (g.s a * (g.ε i a * g.f i l a)) •
        prod (𝕜 := 𝕜) (-1) (S.F.b a) (prod (𝕜 := 𝕜) (-1) (S.F.c i) (S.P Y l)) = 0 := by
    have e : ∑ a, ∑ i, ∑ j, (g.s a * g.f a i j) •
        prod (𝕜 := 𝕜) (-1) (S.F.b j) (prod (𝕜 := 𝕜) (-1) (S.F.c i) (S.P Y a)) =
        ∑ j, ∑ i, ∑ a, (g.s a * g.f a i j) •
          prod (𝕜 := 𝕜) (-1) (S.F.b j) (prod (𝕜 := 𝕜) (-1) (S.F.c i) (S.P Y a)) := by
      rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans ?_
      exact Finset.sum_comm
    rw [e, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [← add_smul]
    have h := g.f_mul_congr (a := i) (b := a) (c := j)
      (x := g.s j * g.ε i j - g.s a * g.ε a i) (y := 0) (fun h => by
        unfold SuperLie.s SuperLie.ε; rw [h]; cases g.par i <;> cases g.par a <;> simp)
    rw [g.skew a i j, show Parity.koszulSign 𝕜 (g.par a) (g.par i) = g.ε a i from rfl,
      show g.s a * -(g.ε a i * g.f i a j) + g.s j * (g.ε i j * g.f i a j) = 0 by linear_combination h, zero_smul]
  rw [gst, map_sum]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hJ, show ∀ x y z t : W, x + y - z + t = x - z + (y + t) by intros; abel, hcancel, add_zero, GhostFields.Ω,
    sub_eq_add_neg]

/-- **The vector `Qg` is the sum of the Sugawara vectors of the two families of currents and of the conformal vector
of the ghosts.** -/
theorem Q_gst : S.matter.Q (S.gst Y) = S.X₁.Ω Y + S.X₂.Ω Y.neg + S.F.Ω := by
  rw [Q_gst_aux]
  congr 1
  change ∑ a, prod (𝕜 := 𝕜) (-1) (S.X₁.X a + S.X₂.X a) (∑ c, Y.Y a c • (S.X₁.X c - S.X₂.X c)) = _
  -- the mixed terms cancel
  have hmix : ∑ a, ∑ c, Y.Y a c • prod (𝕜 := 𝕜) (-1) (S.X₂.X a) (S.X₁.X c) =
      ∑ a, ∑ c, Y.Y a c • prod (𝕜 := 𝕜) (-1) (S.X₁.X a) (S.X₂.X c) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
    have h0 := S.h₁₂ c a 0
    rw [Nat.cast_zero] at h0
    rw [normal_swap (S.X₂.par a) (S.X₁.par c) (c := 0) (by rw [h0, zero_smul]) (fun j _ => S.h₁₂ c a j), smul_smul,
      Y.symm c a, show Parity.koszulSign 𝕜 (g.par a) (g.par c) = g.ε c a from g.ε_comm a c]
    congr 1
    ring
  simp only [map_sum, map_smul, map_add, map_sub, LinearMap.add_apply, smul_sub, smul_add, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  rw [hmix]
  simp only [AffineCurrents.Ω, InverseForm.neg, neg_smul, Finset.sum_neg_distrib]
  abel

/-- **The operator `E` is the sum of the three energies.** -/
theorem energy_apply (x : W) : S.energy Y x = S.X₁.L Y x + (S.X₂.L Y.neg x + S.F.L x) := by
  rw [energy, S.Q_gst, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, add_assoc]
  rfl

/-- The operator `E` preserves the ghost number. -/
theorem num_energy (x : W) : S.F.num (S.energy Y x) = S.energy Y (S.F.num x) := by
  have h : S.F.num (S.matter.Q (S.gst Y)) = 0 := by rw [S.matter.num_Q, num_gst, map_neg, neg_add_cancel]
  rw [energy, S.F.num_prod, h, map_zero, LinearMap.zero_apply, zero_add]

/-- The homotopy lowers the ghost number by one. -/
theorem num_G (x : W) : S.F.num (S.G Y x) = S.G Y (S.F.num x) - S.G Y x := by
  rw [G, S.F.num_prod, num_gst, map_neg, LinearMap.neg_apply, neg_add_eq_sub]

/-- **The vector `g` belongs to the relative complex.** -/
theorem gst_mem_Rel (J : Set I) : S.gst Y ∈ (S.matter.Rel J).carrier := by
  have hb : ∀ a, prod (𝕜 := 𝕜) 0 (S.F.b a) (S.gst Y) = 0 := fun a => by
    rw [gst, map_sum]
    refine Finset.sum_eq_zero fun e _ => ?_
    have h := S.b_P Y a e 0
    rw [Nat.cast_zero] at h
    rw [super_modes_comm (S.F.b_par a) (S.F.b_par e) (S.F.bb a e), h, map_zero, smul_zero]
  refine S.matter.mem_Rel.mpr fun a _ => ⟨hb a, ?_⟩
  -- by the Cartan relation `J^tot_a₍₀₎g = ± b_a₍₀₎Qg`, and `b_a₍₀₎` annihilates the three conformal vectors
  have h := S.matter.cartan a 0 (S.gst Y)
  have h1 := S.X₁.Ω_regular Y (S.F.b_par a) (S.b₁ a) 0
  have h2 := S.X₂.Ω_regular Y.neg (S.F.b_par a) (S.b₂ a) 0
  have h3 := S.F.b_Ω a 0
  rw [Nat.cast_zero] at h1 h2 h3
  rw [hb, map_zero, smul_zero, neg_zero, zero_add, S.Q_gst, map_add, map_add, h1, h2, h3, ite_eq_right zero_ne_one,
    add_zero, add_zero] at h
  have h4 := congrArg (fun y => g.s a • y) h.symm
  simpa only [smul_smul, g.s_mul_s, one_smul, smul_zero] using h4

/-- The homotopy maps the relative complex to itself. -/
theorem G_mem_Rel {J : Set I} {x : W} (hx : x ∈ (S.matter.Rel J).carrier) : S.G Y x ∈ (S.matter.Rel J).carrier :=
  (S.matter.Rel J).prod_mem' 1 (S.gst_mem_Rel Y J) hx

end BRSTData

end VertexAlgebraTools
