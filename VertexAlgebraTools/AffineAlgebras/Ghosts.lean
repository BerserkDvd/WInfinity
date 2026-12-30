module

public import VertexAlgebraTools.Algebra.LocallyFiniteOperators
public import VertexAlgebraTools.AffineAlgebras.LieSuperalgebras

import VertexAlgebraTools.Basic.EvenAlgebras
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.Module

/-!
# Ghosts

For every basis element `x_a` of the Lie superalgebra `𝔤` there is a pair of ghosts `b_a`, `c^a` of the parity
`|a| + 1` with

    c^a(z)b_e(w) ~ δ^a_e/(z-w).

So the ghosts of even elements are fermions, and those of odd elements are symplectic bosons. In this file they are
fields in an arbitrary vertex superalgebra `W` (`GhostFields`).

* `GhostFields.E`: the bilinears `b_j₍₋₁₎c^i`. Their linear combinations are the currents in the ghosts, see
  `AffineAlgebras.GhostCurrents`.
* `GhostFields.num`: the ghost number, `+1` for `c` and `-1` for `b`.
* `GhostFields.L`: the energy of the ghosts, that is the mode `Ω₍₁₎` of the conformal vector `Ω = -∑ b_a₍₋₁₎∂c^a`, for
  which `b` has the weight one and `c` the weight zero.
* `GhostFields.detect`: a vector of positive ghost number vanishes if all modes `b_a₍ₘ₎`, `m ≥ 0`, annihilate it. It is
  assumed that the energy of the ghosts is diagonalizable on `W` with the eigenvalues `0, 1, 2, …`
  (`GhostFields.Positive`).

*Proof of the last statement.* The modes `c^a₍ₘ₎`, `m ≥ 0`, lower the energy and raise the ghost number, and up to a
sign they commute with the modes `b_e₍ₙ₎`, `n ≥ 0`. By induction on the energy they annihilate the vector, too. But a
vector that is annihilated by all these modes of `b` and `c` has the ghost number zero, because the ghost number is
the zero mode of `-∑ b_a₍₋₁₎c^a`.

*Source.* These are the charged free superfermions of Example 1.3 of Kac, Roan and Wakimoto, arXiv:math-ph/0302015.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra LinearOPE
open scoped BigOperators

variable {I 𝕜 W : Type*} [Fintype I]

/-! ### Signs -/

namespace SuperLie

variable [CommRing 𝕜] (g : SuperLie I 𝕜)

/-- The parity `|a| + 1` of the ghosts `b_a` and `c^a`. -/
def ghostPar (a : I) : Parity := g.par a + Parity.odd

/-- The sign for the exchange of an odd vector and a ghost. -/
theorem sign_odd_ghost (a : I) : Parity.koszulSign 𝕜 Parity.odd (g.ghostPar a) = -g.s a := by
  unfold ghostPar s; cases g.par a <;> simp

end SuperLie

variable [DecidableEq I]

/-- Ghosts of the Lie superalgebra `g` in a vertex superalgebra `W`: vectors `b_a`, `c^a` of the parity `|a| + 1` with
`c^a(z)b_e(w) ~ δ/(z-w)`. -/
structure GhostFields [CommRing 𝕜] [Algebra ℚ 𝕜] (g : SuperLie I 𝕜) (W : Type*) [AddCommGroup W] [Module 𝕜 W]
    [VertexSuperAlgebra 𝕜 W] where
  /-- The family of the ghosts: `c^a` has the index `inl a`, and `b_a` has the index `inr a`. -/
  φ : I ⊕ I → W
  /-- Their operator products. -/
  ope : HasOPE (pairOPE 𝕜 g.ghostPar) φ

/-- The image of the ghosts under a homomorphism. -/
def GhostFields.map {V : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] {g : SuperLie I 𝕜} [AddCommGroup V] [Module 𝕜 V]
    [VertexSuperAlgebra 𝕜 V] [AddCommGroup W] [Module 𝕜 W] [VertexSuperAlgebra 𝕜 W] (f : VertexAlgHom 𝕜 V W)
    (F : GhostFields g V) : GhostFields g W := ⟨fun a => f (F.φ a), F.ope.map f⟩

namespace GhostFields

section Ring

variable [CommRing 𝕜] [Algebra ℚ 𝕜] [AddCommGroup W] [Module 𝕜 W] [VertexSuperAlgebra 𝕜 W] {g : SuperLie I 𝕜}
  (F : GhostFields g W)

/-- The ghost `b_a`. -/
def b (a : I) : W := F.φ (.inr a)

/-- The ghost `c^a`. -/
def c (a : I) : W := F.φ (.inl a)

/-- `b_a` has the parity `|a| + 1`. -/
theorem b_par (a : I) : proj (𝕜 := 𝕜) (g.ghostPar a) (F.b a) = F.b a := F.ope.homog (.inr a)

/-- `c^a` has the parity `|a| + 1`. -/
theorem c_par (a : I) : proj (𝕜 := 𝕜) (g.ghostPar a) (F.c a) = F.c a := F.ope.homog (.inl a)

/-- The products `c^a₍ₙ₎b_e`. -/
theorem cb (a e : I) (n : ℕ) :
    prod (𝕜 := 𝕜) (n : ℤ) (F.c a) (F.b e) = if a = e ∧ n = 0 then vac (𝕜 := 𝕜) else 0 := by
  rw [c, b, pair_xy F.ope]; simp only [and_comm]

/-- The products `b_e₍ₙ₎c^a`. -/
theorem bc (e a : I) (n : ℕ) :
    prod (𝕜 := 𝕜) (n : ℤ) (F.b e) (F.c a) = if e = a ∧ n = 0 then g.s a • vac (𝕜 := 𝕜) else 0 := by
  rw [b, c, pair_yx F.ope]
  by_cases h : e = a
  · subst h
    simp only [and_true, true_and]
    rw [show -sgn 𝕜 (g.ghostPar e) = g.s e by rw [sgn, g.sign_odd_ghost, neg_neg]]
  · simp [h]

/-- The ghosts `b` have regular products with each other. -/
theorem bb (a e : I) (n : ℕ) : prod (𝕜 := 𝕜) (n : ℤ) (F.b a) (F.b e) = 0 := pair_yy F.ope a e n

/-- The ghosts `c` have regular products with each other. -/
theorem cc (a e : I) (n : ℕ) : prod (𝕜 := 𝕜) (n : ℤ) (F.c a) (F.c e) = 0 := pair_xx F.ope a e n

/-! ### Normal ordered products and derivatives -/

/-- The bilinear `b_j₍₋₁₎c^i`. -/
def E (j i : I) : W := prod (𝕜 := 𝕜) (-1) (F.b j) (F.c i)

/-- The bilinear `b_j₍₋₁₎c^i` has the parity `|i| + |j|`. -/
theorem E_par (j i : I) : proj (𝕜 := 𝕜) (g.par j + g.par i) (F.E j i) = F.E j i := by
  have h := bilinear_homog F.ope (j, i)
  rwa [show g.ghostPar j + g.ghostPar i = g.par j + g.par i by
    unfold SuperLie.ghostPar; cases g.par j <;> cases g.par i <;> rfl] at h

/-- The products of a bilinear with the ghosts `b`. -/
theorem E_b (j i e : I) (n : ℕ) : prod (𝕜 := 𝕜) (n : ℤ) (F.E j i) (F.b e) = if i = e ∧ n = 0 then F.b j else 0 := by
  rw [show F.E j i = bilinear 𝕜 F.φ (j, i) from rfl, b, bilinear_y F.ope]; simp only [and_comm]; rfl

/-- The products of a bilinear with the ghosts `c`. -/
theorem E_c (j i d : I) (n : ℕ) : prod (𝕜 := 𝕜) (n : ℤ) (F.E j i) (F.c d) =
    if j = d ∧ n = 0 then -(g.ε j i * g.s i) • F.c i else 0 := by
  rw [show F.E j i = bilinear 𝕜 F.φ (j, i) from rfl, c, bilinear_x F.ope]
  by_cases h : j = d
  · subst h
    simp only [and_true, true_and]
    congr 2
    unfold SuperLie.ghostPar SuperLie.ε SuperLie.s
    cases g.par j <;> cases g.par i <;> simp
  · simp [h]

/-- The normally ordered products of the ghosts in the two orders: `c^a₍₋₁₎b_j = ± b_j₍₋₁₎c^a`. -/
theorem c_b_normal (a j : I) : prod (𝕜 := 𝕜) (-1) (F.c a) (F.b j) =
    Parity.koszulSign 𝕜 (g.ghostPar a) (g.ghostPar j) • F.E j a := by
  have h0 := F.bc j a 0
  rw [Nat.cast_zero] at h0
  exact normal_swap (F.c_par a) (F.b_par j) (c := if j = a then g.s j else 0)
    (by rw [h0]; by_cases h : j = a <;> simp [h]) fun k hk => by rw [F.bc, ite_eq_right (by omega)]

/-- The product of a mode `b_e₍ₘ₎`, `m ≥ 0`, with a normally ordered product `c^a₍₋₁₎w`. -/
theorem b_c_normal (e a : I) (m : ℕ) (w : W) : prod (𝕜 := 𝕜) (m : ℤ) (F.b e) (prod (𝕜 := 𝕜) (-1) (F.c a) w) =
    Parity.koszulSign 𝕜 (g.ghostPar e) (g.ghostPar a) •
        prod (𝕜 := 𝕜) (-1) (F.c a) (prod (𝕜 := 𝕜) (m : ℤ) (F.b e) w) +
      if e = a ∧ m = 0 then g.s e • w else 0 := by
  have h0 := F.bc e a 0
  rw [Nat.cast_zero] at h0
  rw [comm_one (F.b_par e) (F.c_par a) (fun j hj => by rw [F.bc, ite_eq_right (by omega)]), h0]
  congr 1
  by_cases h : e = a
  · by_cases hm : m = 0
    · subst hm
      simp [h, vac_neg_one]
    · simp only [h, hm, and_true, and_false, ite_true, ite_false, map_smul, LinearMap.smul_apply]
      rw [vac_prod_ne _ _ (by omega), smul_zero]
  · simp [h]

/-- The product of a mode `b_e₍ₘ₎`, `m ≥ 0`, with the derivative `∂c^a`. -/
theorem b_T_c (e a : I) (m : ℕ) : prod (𝕜 := 𝕜) (m : ℤ) (F.b e) (T (𝕜 := 𝕜) (F.c a)) =
    if e = a ∧ m = 1 then g.s e • vac (𝕜 := 𝕜) else 0 := by
  have h1 : T (𝕜 := 𝕜) (if e = a ∧ m = 0 then g.s a • vac (𝕜 := 𝕜) else (0 : W)) = 0 := by
    split
    · rw [map_smul, T_vac, smul_zero]
    · rw [map_zero]
  rw [prod_T_right, F.bc, h1, zero_add]
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · subst h0; simp
  · rw [show (m : ℤ) - 1 = ((m - 1 : ℕ) : ℤ) by omega, F.bc]
    by_cases hm : m = 1
    · subst hm
      by_cases h : e = a <;> simp [h]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), smul_zero]

/-! ### The ghost number -/

/-- The vector `∑ b_a₍₋₁₎c^a`. -/
def numState : W := ∑ a, F.E a a

/-- The operator of the ghost number: `num b_a = -b_a` and `num c^a = c^a`. -/
def num : W →ₗ[𝕜] W := -prod (𝕜 := 𝕜) 0 F.numState

/-- The vector `∑ b_a₍₋₁₎c^a` is even. -/
theorem numState_even : proj (𝕜 := 𝕜) Parity.even F.numState = F.numState := by
  rw [numState, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h := F.E_par a a
  rwa [Parity.add_self] at h

private theorem num_apply (x : W) : F.num x = -∑ a, prod (𝕜 := 𝕜) 0 (F.E a a) x := by
  rw [num, LinearMap.neg_apply, numState, prod_sum_left]

/-- `b_e` has the ghost number `-1`. -/
theorem num_b (e : I) : F.num (F.b e) = -F.b e := by
  have h : ∀ a, prod (𝕜 := 𝕜) 0 (F.E a a) (F.b e) = if a = e then F.b a else 0 := fun a => by
    simpa using F.E_b a a e 0
  rw [num_apply]; simp [h]

/-- `c^e` has the ghost number `1`. -/
theorem num_c (e : I) : F.num (F.c e) = F.c e := by
  have h : ∀ a, prod (𝕜 := 𝕜) 0 (F.E a a) (F.c e) = if a = e then -F.c a else 0 := fun a => by
    have h := F.E_c a a e 0
    rw [Nat.cast_zero] at h
    rw [h, show g.ε a a * g.s a = 1 from g.s_mul_s a]
    simp
  rw [num_apply]; simp [h]

/-- The ghost number is a derivation of all products. -/
theorem num_prod (n : ℤ) (x y : W) :
    F.num (prod (𝕜 := 𝕜) n x y) = prod (𝕜 := 𝕜) n (F.num x) y + prod (𝕜 := 𝕜) n x (F.num y) := by
  simp only [num, LinearMap.neg_apply, even_deriv F.numState_even, neg_add, map_neg]

/-- A vector that is annihilated by the modes `b_a₍ₙ₎`, `c^a₍ₙ₎`, `n ≥ 0`, has the ghost number zero. -/
theorem num_eq_zero {x : W} (hb : ∀ (a : I) (n : ℕ), prod (𝕜 := 𝕜) (n : ℤ) (F.b a) x = 0)
    (hc : ∀ (a : I) (n : ℕ), prod (𝕜 := 𝕜) (n : ℤ) (F.c a) x = 0) : F.num x = 0 := by
  rw [num_apply, Finset.sum_eq_zero fun a _ => ?_, neg_zero]
  exact normal_of_killed (F.b_par a) (F.c_par a) (hb a) (hc a) 0

/-- The vacuum has the ghost number zero. -/
theorem num_vac : F.num (vac (𝕜 := 𝕜)) = 0 :=
  F.num_eq_zero (fun _ n => prod_vac_nonneg _ _ (Int.natCast_nonneg n)) fun _ n =>
    prod_vac_nonneg _ _ (Int.natCast_nonneg n)

/-- The derivative `∂c^a` has the ghost number one. -/
theorem num_T_c (a : I) : F.num (T (𝕜 := 𝕜) (F.c a)) = T (𝕜 := 𝕜) (F.c a) := by
  rw [← prod_neg_two_vac, num_prod, num_c, num_vac, map_zero, add_zero]

/-! ### The energy of the ghosts -/

/-- The conformal vector `Ω_gh = -∑ b_a₍₋₁₎∂c^a` of the ghosts. -/
def Ω : W := -∑ a, prod (𝕜 := 𝕜) (-1) (F.b a) (T (𝕜 := 𝕜) (F.c a))

/-- The energy `L_gh = Ω_gh₍₁₎` of the ghosts, for the weights one of `b` and zero of `c`. -/
def L : Module.End 𝕜 W := prod (𝕜 := 𝕜) 1 F.Ω

/-- The conformal vector of the ghosts is even. -/
theorem Ω_even : proj (𝕜 := 𝕜) Parity.even F.Ω = F.Ω := by
  rw [Ω, map_neg, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
  have h := isHomog_prod (𝕜 := 𝕜) (-1) (F.b_par a) (isHomog_T (F.c_par a))
  rwa [Parity.add_self] at h

/-- The products of `b_d` with the conformal vector of the ghosts. -/
theorem b_Ω (d : I) (n : ℕ) : prod (𝕜 := 𝕜) (n : ℤ) (F.b d) F.Ω = if n = 1 then F.b d else 0 := by
  have h : ∀ a, prod (𝕜 := 𝕜) (n : ℤ) (F.b d) (prod (𝕜 := 𝕜) (-1) (F.b a) (T (𝕜 := 𝕜) (F.c a))) =
      if d = a ∧ n = 1 then -F.b a else 0 := fun a => by
    rw [super_modes_comm (F.b_par d) (F.b_par a) (F.bb d a), F.b_T_c]
    by_cases h : d = a ∧ n = 1
    · obtain ⟨rfl, rfl⟩ := h
      have hs : Parity.koszulSign 𝕜 (g.ghostPar d) (g.ghostPar d) * g.s d = -1 := by
        unfold SuperLie.ghostPar SuperLie.s; cases g.par d <;> simp
      simp [smul_smul, hs, prod_vac_neg_one]
    · simp [h]
  rw [Ω, map_neg, map_sum]
  simp only [h]
  by_cases hn : n = 1 <;> simp [hn]

/-- The products of `c^d` with the conformal vector of the ghosts. -/
theorem c_Ω (d : I) (n : ℕ) : prod (𝕜 := 𝕜) (n : ℤ) (F.c d) F.Ω =
    if n = 0 then -T (𝕜 := 𝕜) (F.c d) else 0 := by
  have h : ∀ a, prod (𝕜 := 𝕜) (n : ℤ) (F.c d) (prod (𝕜 := 𝕜) (-1) (F.b a) (T (𝕜 := 𝕜) (F.c a))) =
      if d = a ∧ n = 0 then T (𝕜 := 𝕜) (F.c a) else 0 := fun a => by
    have h0 := F.cb d a 0
    rw [Nat.cast_zero] at h0
    rw [comm_one (F.c_par d) (F.b_par a) (fun j hj => by rw [F.cb, ite_eq_right (by omega)]),
      prod_T_right_of_killed (F.cc d a), map_zero, smul_zero, zero_add, h0]
    by_cases hda : d = a
    · subst hda
      by_cases hn : n = 0
      · subst hn; simp [vac_neg_one]
      · simp only [true_and, ite_true, hn, ite_false]
        exact vac_prod_ne _ _ (by omega)
    · simp [hda]
  rw [Ω, map_neg, map_sum]
  simp only [h]
  by_cases hn : n = 0 <;> simp [hn]

/-- `[L_gh, b_d₍ₘ₎] = -m b_d₍ₘ₎` for the energy `L_gh` of the ghosts. -/
theorem L_b (d : I) (m : ℤ) (x : W) : F.L (prod (𝕜 := 𝕜) m (F.b d) x) =
    prod (𝕜 := 𝕜) m (F.b d) (F.L x) - (m : 𝕜) • prod (𝕜 := 𝕜) m (F.b d) x := by
  have h := comm_two (F.b_par d) F.Ω_even (fun j hj => by rw [F.b_Ω, ite_eq_right (by omega)]) m 1 x
  have h0 := F.b_Ω d 0
  have h1 := F.b_Ω d 1
  rw [Nat.cast_zero, ite_eq_right zero_ne_one] at h0
  rw [Nat.cast_one, ite_eq_left rfl] at h1
  rw [Parity.koszulSign_even_right, one_smul, h0, h1, map_zero, LinearMap.zero_apply, zero_add,
    add_sub_cancel_right] at h
  rw [L, h, add_sub_cancel_right]

/-- `[L_gh, c^d₍ₘ₎] = -(m+1) c^d₍ₘ₎` for the energy `L_gh` of the ghosts. -/
theorem L_c (d : I) (m : ℤ) (x : W) : F.L (prod (𝕜 := 𝕜) m (F.c d) x) =
    prod (𝕜 := 𝕜) m (F.c d) (F.L x) - ((m + 1 : ℤ) : 𝕜) • prod (𝕜 := 𝕜) m (F.c d) x := by
  have h := comm_one (F.c_par d) F.Ω_even (fun j hj => by rw [F.c_Ω, ite_eq_right (by omega)]) m 1 x
  have h0 := F.c_Ω d 0
  rw [Nat.cast_zero, ite_eq_left rfl] at h0
  rw [Parity.koszulSign_even_right, one_smul, h0, map_neg, LinearMap.neg_apply, prod_T_left, add_sub_cancel_right,
    neg_smul, neg_neg] at h
  rw [L, h, add_sub_cancel_right]

/-- The energy of the ghosts commutes with the modes of every field that commutes with the ghosts. -/
theorem L_commute {r : Parity} {w : W} (hw : proj (𝕜 := 𝕜) r w = w)
    (hb : ∀ (a : I) (n : ℕ), prod (𝕜 := 𝕜) (n : ℤ) w (F.b a) = 0)
    (hc : ∀ (a : I) (n : ℕ), prod (𝕜 := 𝕜) (n : ℤ) w (F.c a) = 0) (m : ℤ) (x : W) :
    F.L (prod (𝕜 := 𝕜) m w x) = prod (𝕜 := 𝕜) m w (F.L x) := by
  have h1 : ∀ n : ℕ, prod (𝕜 := 𝕜) (n : ℤ) w F.Ω = 0 := fun n => by
    rw [Ω, map_neg, map_sum, Finset.sum_eq_zero fun a _ => ?_, neg_zero]
    rw [super_modes_comm hw (F.b_par a) (hb a), prod_T_right_of_killed (hc a), map_zero, smul_zero]
  have h2 := super_modes_comm hw F.Ω_even h1 m 1 x
  rw [Parity.koszulSign_even_right, one_smul] at h2
  exact h2.symm

/-- The energy of the ghosts annihilates every vector that is annihilated by the modes `b_a₍ₙ₎`, `c^a₍ₙ₎`, `n ≥ 0`. -/
theorem L_eq_zero {x : W} (hb : ∀ (a : I) (n : ℕ), prod (𝕜 := 𝕜) (n : ℤ) (F.b a) x = 0)
    (hc : ∀ (a : I) (n : ℕ), prod (𝕜 := 𝕜) (n : ℤ) (F.c a) x = 0) : F.L x = 0 := by
  rw [L, Ω, map_neg, LinearMap.neg_apply, prod_sum_left, Finset.sum_eq_zero fun a _ => ?_, neg_zero]
  exact normal_of_killed (F.b_par a) (isHomog_T (F.c_par a)) (hb a) (prod_T_left_of_killed (hc a)) 1

/-- The energy and the ghost number commute. -/
private theorem num_L (x : W) : F.num (F.L x) = F.L (F.num x) := by
  have h : F.num F.Ω = 0 := by
    rw [Ω, map_neg, map_sum, Finset.sum_eq_zero fun a _ => ?_, neg_zero]
    rw [num_prod, num_b, num_T_c, map_neg, LinearMap.neg_apply, neg_add_cancel]
  rw [L, num_prod, h, map_zero, LinearMap.zero_apply, zero_add]

end Ring

/-! ### Detection -/

section Field

variable [Field 𝕜] [Algebra ℚ 𝕜] [AddCommGroup W] [Module 𝕜 W] [VertexSuperAlgebra 𝕜 W] {g : SuperLie I 𝕜}
  (F : GhostFields g W)

/-- The energy of the ghosts is diagonalizable on `W` with the eigenvalues `0, 1, 2, …`. -/
def Positive : Prop := ⨆ k : ℕ, Module.End.eigenspace F.L (k : 𝕜) = ⊤

/-- **A vector of positive ghost number vanishes, if all modes `b_a₍ₘ₎` with `m ≥ 0` annihilate it.** -/
theorem detect (hF : F.Positive) {d : ℕ} {x : W} (hd : F.num x = ((d + 1 : ℕ) : 𝕜) • x)
    (hb : ∀ (a : I) (m : ℕ), prod (𝕜 := 𝕜) (m : ℤ) (F.b a) x = 0) : x = 0 := by
  have : CharZero 𝕜 := algebraRat.charZero 𝕜
  -- eigenvectors of the energy, by induction on the energy
  have key : ∀ (n : ℕ) (k : ℤ), k < n → ∀ (d : ℕ) (x : W), F.L x = (k : 𝕜) • x → F.num x = ((d + 1 : ℕ) : 𝕜) • x →
      (∀ (a : I) (m : ℕ), prod (𝕜 := 𝕜) (m : ℤ) (F.b a) x = 0) → x = 0 := by
    intro n
    induction n with
    | zero =>
      intro k hk d x hx _ _
      have h := eigenspace_eq_bot_of_iSup (μ := fun k : ℕ => (k : 𝕜)) (fun _ => le_rfl) hF (c := (k : 𝕜)) fun j => by
        rw [← Int.cast_natCast]; exact fun h => by have := Int.cast_injective h; omega
      exact (Submodule.mem_bot 𝕜).mp (h ▸ Module.End.mem_eigenspace_iff.mpr hx)
    | succ n ih =>
      intro k hk d x hx hd hb
      have hc : ∀ (a : I) (m : ℕ), prod (𝕜 := 𝕜) (m : ℤ) (F.c a) x = 0 := by
        intro a m
        refine ih (k - (m + 1)) (by push_cast at hk; omega) (d + 1) _ ?_ ?_ fun e j => ?_
        · rw [F.L_c, hx, map_smul]; push_cast; module
        · rw [num_prod, num_c, hd, map_smul]; push_cast; module
        · have h0 := F.bc e a 0
          rw [Nat.cast_zero] at h0
          rw [comm_one (F.b_par e) (F.c_par a) (fun j hj => by rw [F.bc, ite_eq_right (by omega)]), hb, map_zero,
            smul_zero, zero_add, h0]
          split
          · rw [map_smul, LinearMap.smul_apply, vac_prod_ne _ _ (by omega), smul_zero]
          · rw [map_zero, LinearMap.zero_apply]
      rw [F.num_eq_zero hb hc] at hd
      exact (smul_eq_zero.mp hd.symm).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d))
  -- the components of `x` satisfy the same conditions
  let P : Submodule 𝕜 W := Module.End.eigenspace F.num ((d + 1 : ℕ) : 𝕜) ⊓
    ⨅ (a : I) (m : ℕ), LinearMap.ker (prod (𝕜 := 𝕜) (m : ℤ) (F.b a))
  have hP : ∀ x, x ∈ P ↔ F.num x = ((d + 1 : ℕ) : 𝕜) • x ∧ ∀ (a : I) (m : ℕ), prod (𝕜 := 𝕜) (m : ℤ) (F.b a) x = 0 :=
    fun x => by simp only [P, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, Module.End.mem_eigenspace_iff]
  have h : P ≤ ⨆ k : ℕ, P ⊓ Module.End.eigenspace F.L (k : 𝕜) :=
    le_iSup_inf (D := fun _ : Unit => F.L) (μ := fun (k : ℕ) _ => (k : 𝕜))
      (S := fun k => Module.End.eigenspace F.L (k : 𝕜)) (fun j k h => Nat.cast_injective (congrFun h ()))
      (fun k x hx _ => Module.End.mem_eigenspace_iff.mp hx) hF
      fun _ y hy => by
        obtain ⟨h1, h2⟩ := (hP y).mp hy
        refine (hP _).mpr ⟨by rw [F.num_L, h1, map_smul], fun a m => ?_⟩
        have h3 := F.L_b a m y
        rw [h2, map_zero, smul_zero, sub_zero] at h3
        exact h3.symm
  refine (Submodule.mem_bot 𝕜).mp (h.trans (iSup_le fun k y hy => ?_) ((hP x).mpr ⟨hd, hb⟩))
  obtain ⟨h1, h2⟩ := (hP y).mp hy.1
  exact (Submodule.mem_bot 𝕜).mpr (key (k + 1) k (by push_cast; omega) d y
    (by rw [Int.cast_natCast]; exact Module.End.mem_eigenspace_iff.mp hy.2) h1 h2)

end Field

end GhostFields

end VertexAlgebraTools
