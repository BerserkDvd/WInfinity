module

public import VertexAlgebraTools.AffineAlgebras.GhostCurrents

import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# The BRST operator

Let `K_a` be currents of the Lie superalgebra `𝔤` that commute with the ghosts and have the form `-killing`
(`MatterCurrents`). The total currents `J^tot_a = K_a + J_a`, where `J_a` are the ghost currents, have the level zero
(`tot_tot_zero`, `tot_tot_pos`). The BRST vector and the BRST operator are

    q = ∑ c^a₍₋₁₎(K_a + ½ J_a) = ½ ∑ c^a₍₋₁₎(K_a + J^tot_a),      Q = q₍₀₎.

* `b_q`: the operator product of `b_d` with `q` has only a simple pole, with the coefficient `(-1)^{|d|} J^tot_d`.
* `cartan`: the Cartan relation `b_d₍ₘ₎Q + (-1)^{|d|} Q b_d₍ₘ₎ = (-1)^{|d|} J^tot_d₍ₘ₎`, and `Q_b`: `Q b_d = J^tot_d`.
* `b_Q_c`: the products of the ghosts `b` with `Q c^d`.
* `Q_of_no_ghosts`: `Qx = ∑ (c^a₍₋₁₎K_a₍₀₎x + c^a₍₋₂₎K_a₍₁₎x)` for vectors `x` without ghosts with `K_a₍ₙ₎x = 0` for
  `n ≥ 2`. A vector is without ghosts if the modes `b_a₍ₙ₎`, `c^a₍ₙ₎`, `n ≥ 0`, annihilate it.
* `Q_eq_zero_iff`: for vectors `x` without ghosts, `Qx = 0` if and only if `x` commutes with the matter currents.
* `num_q`: the BRST vector `q` has the ghost number one. Over a field, if the energy of the ghosts is diagonalizable
  with the eigenvalues `0, 1, 2, …` (`GhostFields.Positive`), then the total currents commute with `q` (`tot_q`),
  `Qq = 0` (`Q_q`), and `Q² = 0` (`Q_sq`).

*Proof of the last statements.* The vectors `J^tot_a₍ₙ₎q`, `n ≥ 0`, have the ghost number one, and `Qq` has the ghost
number two. The modes `b_e₍ₖ₎`, `k ≥ 0`, annihilate them, by the products of `b` with `q` and the relations of the total
currents. So they vanish by `GhostFields.detect`. No calculation with terms of degree three in the ghosts is needed.

*Sources.* For Lie algebras see S. Hwang and H. Rhedin, arXiv:hep-th/9305174, (2.9) and (2.11), and for Lie
superalgebras I. P. Ennes, J. M. Isidro and A. V. Ramallo, arXiv:hep-th/9508030, (2.21)–(2.23). That the Cartan relation
determines the BRST operator and implies `Q² = 0` is a theorem of F. Akman, arXiv:hep-th/9302141, for graded Lie
algebras.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra
open scoped BigOperators

variable {I 𝕜 W : Type*} [Fintype I] [DecidableEq I]

/-- The currents that are coupled to the ghosts: vectors `K_a` that commute with the ghosts and satisfy the relations of
`𝔤` with the form `-killing`. -/
structure MatterCurrents [CommRing 𝕜] [Algebra ℚ 𝕜] {g : SuperLie I 𝕜} [AddCommGroup W] [Module 𝕜 W]
    [VertexSuperAlgebra 𝕜 W] (F : GhostFields g W) where
  /-- The current `K_a`. -/
  K : I → W
  /-- It has the parity `|a|`. -/
  par : ∀ a, proj (𝕜 := 𝕜) (g.par a) (K a) = K a
  /-- The ghosts `b` commute with the currents. -/
  bK : ∀ (a e : I) (n : ℕ), prod (𝕜 := 𝕜) (n : ℤ) (F.b a) (K e) = 0
  /-- The ghosts `c` commute with the currents. -/
  cK : ∀ (a e : I) (n : ℕ), prod (𝕜 := 𝕜) (n : ℤ) (F.c a) (K e) = 0
  /-- The simple poles are given by the bracket. -/
  zero : ∀ a e, prod (𝕜 := 𝕜) 0 (K a) (K e) = ∑ l, g.f a e l • K l
  /-- The double poles are given by the negative of the Killing form. -/
  one : ∀ a e, prod (𝕜 := 𝕜) 1 (K a) (K e) = -g.killing a e • vac (𝕜 := 𝕜)
  /-- There are no poles of higher order. -/
  high : ∀ (a e : I) (n : ℕ), 2 ≤ n → prod (𝕜 := 𝕜) (n : ℤ) (K a) (K e) = 0

namespace MatterCurrents

section Ring

variable [CommRing 𝕜] [Algebra ℚ 𝕜] [AddCommGroup W] [Module 𝕜 W] [VertexSuperAlgebra 𝕜 W] {g : SuperLie I 𝕜}
  {F : GhostFields g W} (M : MatterCurrents F)

/-! ### The total currents -/

/-- The ghost currents commute with the matter currents. -/
private theorem J_K (a e : I) (n : ℕ) : prod (𝕜 := 𝕜) (n : ℤ) (F.J a) (M.K e) = 0 :=
  F.J_eq_zero (fun i => M.bK i e) (fun i => M.cK i e) a n

/-- The matter currents commute with the ghost currents. -/
private theorem K_J (a e : I) (n : ℕ) : prod (𝕜 := 𝕜) (n : ℤ) (M.K a) (F.J e) = 0 :=
  super_prod_nonneg_symm (F.J_par e) (M.par a) (M.J_K e a) n

/-- The total current `J^tot_a = K_a + J_a`. -/
def tot (a : I) : W := M.K a + F.J a

/-- The total current has the parity `|a|`. -/
theorem tot_par (a : I) : proj (𝕜 := 𝕜) (g.par a) (M.tot a) = M.tot a := by
  rw [tot, map_add, M.par, F.J_par]

/-- The total currents satisfy the relations of `𝔤`. -/
theorem tot_tot_zero (a e : I) : prod (𝕜 := 𝕜) 0 (M.tot a) (M.tot e) = ∑ l, g.f a e l • M.tot l := by
  have h1 := M.K_J a e 0
  have h2 := M.J_K a e 0
  rw [Nat.cast_zero] at h1 h2
  simp only [tot, map_add, LinearMap.add_apply, M.zero, F.J_J_zero, h1, h2, smul_add, Finset.sum_add_distrib]
  abel

/-- **The total currents have the level zero.** -/
theorem tot_tot_pos (a e : I) (n : ℕ) (hn : 1 ≤ n) : prod (𝕜 := 𝕜) (n : ℤ) (M.tot a) (M.tot e) = 0 := by
  simp only [tot, map_add, LinearMap.add_apply, M.K_J, M.J_K, F.J_J_pos a e n hn, add_zero, zero_add]
  by_cases h : n = 1
  · subst h
    rw [ite_eq_left rfl, Nat.cast_one, M.one, neg_smul, neg_add_cancel]
  · rw [ite_eq_right h, M.high a e n (by omega), add_zero]

/-- The products of the ghosts `b` with the total currents. -/
private theorem b_tot (d a : I) (n : ℕ) : prod (𝕜 := 𝕜) (n : ℤ) (F.b d) (M.tot a) =
    if n = 0 then ∑ l, g.f d a l • F.b l else 0 := by
  rw [tot, map_add, M.bK, zero_add, F.b_J]

/-- The total currents have the ghost number zero. -/
theorem num_tot (a : I) : F.num (M.tot a) = 0 := by
  rw [tot, map_add, F.num_J, F.num_eq_zero (fun e n => M.bK e a n) fun e n => M.cK e a n, add_zero]

/-! ### The BRST vector -/

/-- The BRST vector `q = ∑ c^a₍₋₁₎(K_a + ½ J_a) = ½ ∑ c^a₍₋₁₎(K_a + J^tot_a)`. -/
def q : W := ratHalf 𝕜 • ∑ a, prod (𝕜 := 𝕜) (-1) (F.c a) (M.K a + M.tot a)

/-- **The BRST operator** `Q = q₍₀₎`. -/
def Q : Module.End 𝕜 W := prod (𝕜 := 𝕜) 0 M.q

/-- The BRST vector is odd. -/
theorem q_par : proj (𝕜 := 𝕜) Parity.odd M.q = M.q := by
  simp only [q, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  have h := isHomog_prod (𝕜 := 𝕜) (-1) (F.c_par a) (b := M.K a + M.tot a) (q := g.par a)
    (by rw [map_add, M.par, M.tot_par])
  rwa [show g.ghostPar a + g.par a = Parity.odd by unfold SuperLie.ghostPar; cases g.par a <;> rfl] at h

/-- The BRST vector has the ghost number one. -/
theorem num_q : F.num M.q = M.q := by
  simp only [q, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [F.num_prod, F.num_c, map_add F.num, F.num_eq_zero (fun e n => M.bK e a n) fun e n => M.cK e a n, M.num_tot,
    add_zero, map_zero, add_zero]

/-- **The operator product of `b_d` with the BRST vector** has only a simple pole, with the coefficient
`(-1)^{|d|} J^tot_d`. -/
theorem b_q (d : I) (n : ℕ) : prod (𝕜 := 𝕜) (n : ℤ) (F.b d) M.q = if n = 0 then g.s d • M.tot d else 0 := by
  -- the products with the summands of `q`; the bracket of `𝔤` gives the ghost current `J_d`
  have hterm : ∀ a, prod (𝕜 := 𝕜) (n : ℤ) (F.b d) (prod (𝕜 := 𝕜) (-1) (F.c a) (M.K a + M.tot a)) =
      if n = 0 then (if d = a then g.s d • (M.K a + M.tot a) else 0) + ∑ l, g.f d a l • F.E l a else 0 := by
    intro a
    rw [F.b_c_normal, map_add, M.bK, zero_add, M.b_tot]
    by_cases hn : n = 0
    · simp only [hn, and_true, ite_true, map_sum, map_smul, F.c_b_normal, Finset.smul_sum, smul_smul]
      rw [add_comm]
      refine congrArg _ (Finset.sum_congr rfl fun l _ => congrArg (· • _) ?_)
      have h := g.f_mul_congr (a := d) (b := a) (c := l)
        (x := Parity.koszulSign 𝕜 (g.ghostPar d) (g.ghostPar a) * Parity.koszulSign 𝕜 (g.ghostPar a) (g.ghostPar l))
        (y := 1) (fun h => by unfold SuperLie.ghostPar; rw [h]; cases g.par d <;> cases g.par a <;> simp)
      linear_combination h
    · simp [hn]
  rw [q, map_smul, map_sum]
  simp only [hterm]
  by_cases hn : n = 0
  · have hJ : ∑ a, ∑ l, g.f d a l • F.E l a = g.s d • F.J d := by
      rw [GhostFields.J, GhostFields.matrixCurrent, smul_smul]
      exact ((congrArg (· • _) (g.s_mul_s d)).trans (one_smul 𝕜 _)).symm
    simp only [hn, ite_true, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ]
    rw [hJ, ← smul_add, smul_comm, show M.K d + M.tot d + F.J d = (2 : 𝕜) • M.tot d by rw [tot, two_smul]; abel,
      smul_smul (ratHalf 𝕜), mul_comm, two_mul_ratHalf, one_smul]
  · simp [hn]

/-- **The Cartan relation** `b_d₍ₘ₎Q + (-1)^{|d|} Q b_d₍ₘ₎ = (-1)^{|d|} J^tot_d₍ₘ₎`. -/
theorem cartan (d : I) (m : ℤ) (x : W) : prod (𝕜 := 𝕜) m (F.b d) (M.Q x) =
    -(g.s d • M.Q (prod (𝕜 := 𝕜) m (F.b d) x)) + g.s d • prod (𝕜 := 𝕜) m (M.tot d) x := by
  have h0 := M.b_q d 0
  rw [Nat.cast_zero, ite_eq_left rfl] at h0
  rw [Q, comm_one (F.b_par d) M.q_par (fun j hj => by rw [M.b_q, ite_eq_right (by omega)]), h0, add_zero, map_smul,
    LinearMap.smul_apply, Parity.koszulSign_comm, g.sign_odd_ghost, neg_smul]

/-- `Q b_d = J^tot_d`. -/
theorem Q_b (d : I) : M.Q (F.b d) = M.tot d := by
  have h := M.cartan d (-1) (vac (𝕜 := 𝕜))
  rw [Q, prod_vac_nonneg 0 _ le_rfl, map_zero, prod_vac_neg_one, prod_vac_neg_one, eq_comm, neg_add_eq_zero] at h
  have h' := congrArg (fun y => g.s d • y) h
  simpa only [Q, smul_smul, g.s_mul_s, one_smul] using h'

/-- The images of `Q c^d` under the modes `b_e₍ₘ₎`, `m ≥ 0`. They determine `Q c^d` if `GhostFields.Positive` holds,
because this vector has the ghost number two (`GhostFields.detect`). -/
theorem b_Q_c (e d : I) (m : ℕ) : prod (𝕜 := 𝕜) (m : ℤ) (F.b e) (M.Q (F.c d)) =
    if m = 0 then -(g.s e * g.ε e d) • ∑ i, g.f e i d • F.c i else 0 := by
  have h1 : M.Q (prod (𝕜 := 𝕜) (m : ℤ) (F.b e) (F.c d)) = 0 := by
    rw [F.bc]
    split_ifs
    · rw [map_smul, Q, prod_vac_nonneg _ _ le_rfl, smul_zero]
    · exact map_zero _
  rw [M.cartan, h1, smul_zero, neg_zero, zero_add, tot, map_add, LinearMap.add_apply,
    super_prod_nonneg_symm (F.c_par d) (M.par e) (M.cK d e), zero_add, F.J_c]
  split_ifs
  · rw [smul_smul, mul_neg]
  · exact smul_zero _

/-- The BRST operator raises the ghost number by one. -/
theorem num_Q (x : W) : F.num (M.Q x) = M.Q (F.num x) + M.Q x := by
  rw [Q, F.num_prod, M.num_q, add_comm]

section NoGhosts

variable {x : W} (hb : ∀ (a : I) (n : ℕ), prod (𝕜 := 𝕜) (n : ℤ) (F.b a) x = 0)
  (hc : ∀ (a : I) (n : ℕ), prod (𝕜 := 𝕜) (n : ℤ) (F.c a) x = 0)
include hb hc

/-- On vectors that are annihilated by the modes `b_a₍ₙ₎`, `c^a₍ₙ₎`, `n ≥ 0`, the modes `J^tot_a₍ₙ₎` and `K_a₍ₙ₎` with
`n ≥ 0` agree. -/
private theorem tot_apply (a : I) (n : ℕ) :
    prod (𝕜 := 𝕜) (n : ℤ) (M.tot a) x = prod (𝕜 := 𝕜) (n : ℤ) (M.K a) x := by
  rw [tot, map_add, LinearMap.add_apply, F.J_eq_zero hb hc, add_zero]

/-- **The BRST operator on vectors without ghosts.** Let the modes `b_a₍ₙ₎`, `c^a₍ₙ₎` with `n ≥ 0` and `K_a₍ₙ₎` with
`n ≥ 2` annihilate `x`. Then `Qx = ∑_a (c^a₍₋₁₎K_a₍₀₎x + c^a₍₋₂₎K_a₍₁₎x)`. -/
theorem Q_of_no_ghosts (h : ∀ (a : I) (n : ℕ), 2 ≤ n → prod (𝕜 := 𝕜) (n : ℤ) (M.K a) x = 0) :
    M.Q x = ∑ a, (prod (𝕜 := 𝕜) (-1) (F.c a) (prod (𝕜 := 𝕜) 0 (M.K a) x) +
      prod (𝕜 := 𝕜) (-2) (F.c a) (prod (𝕜 := 𝕜) 1 (M.K a) x)) := by
  have h2 : ∀ a (n : ℕ), prod (𝕜 := 𝕜) (n : ℤ) (M.K a + M.tot a) x = (2 : 𝕜) • prod (𝕜 := 𝕜) (n : ℤ) (M.K a) x :=
    fun a n => by rw [map_add, LinearMap.add_apply, M.tot_apply hb hc, two_smul]
  have hterm : ∀ a, prod (𝕜 := 𝕜) 0 (prod (𝕜 := 𝕜) (-1) (F.c a) (M.K a + M.tot a)) x =
      (2 : 𝕜) • (prod (𝕜 := 𝕜) (-1) (F.c a) (prod (𝕜 := 𝕜) 0 (M.K a) x) +
        prod (𝕜 := 𝕜) (-2) (F.c a) (prod (𝕜 := 𝕜) 1 (M.K a) x)) := fun a => by
    rw [borcherds_normal_order (𝕜 := 𝕜) _ 0 (F.c_par a) (q := g.par a) (by rw [map_add, M.par, M.tot_par]),
      finiteSum_eq_sum_range (N := 2) fun j hj => by
        rw [zero_add, h2, h a j hj, hc, smul_zero, map_zero, map_zero, smul_zero, add_zero]]
    have h0 := h2 a 0
    have h1 := h2 a 1
    have c0 := hc a 0
    have c1 := hc a 1
    rw [Nat.cast_zero] at h0 c0
    rw [Nat.cast_one] at h1 c1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one, sub_zero, h0, h1,
      c0, c1, map_zero, smul_zero, add_zero, map_smul, smul_add, show (-1 : ℤ) - 1 = -2 by norm_num]
  rw [Q, q, map_smul, LinearMap.smul_apply, prod_sum_left]
  simp only [hterm]
  rw [← Finset.smul_sum, smul_smul, mul_comm, two_mul_ratHalf, one_smul]

/-- For vectors `x` that are annihilated by the modes `b_a₍ₙ₎`, `c^a₍ₙ₎`, `n ≥ 0`, one has `Qx = 0` if and only if `x`
commutes with the matter currents. -/
theorem Q_eq_zero_iff : M.Q x = 0 ↔ ∀ (a : I) (n : ℕ), prod (𝕜 := 𝕜) (n : ℤ) (M.K a) x = 0 := by
  constructor
  · intro h a n
    have h1 := M.cartan a (n : ℤ) x
    rw [h, hb, map_zero, map_zero, smul_zero, neg_zero, zero_add, M.tot_apply hb hc] at h1
    have h2 := congrArg (fun y => g.s a • y) h1
    simpa only [smul_smul, g.s_mul_s, one_smul, smul_zero] using h2.symm
  · intro h
    rw [M.Q_of_no_ghosts hb hc fun a n _ => h a n]
    refine Finset.sum_eq_zero fun a _ => ?_
    have h0 := h a 0
    have h1 := h a 1
    rw [Nat.cast_zero] at h0
    rw [Nat.cast_one] at h1
    rw [h0, h1, map_zero, map_zero, add_zero]

end NoGhosts

end Ring

/-! ### Nilpotency -/

section Field

variable [Field 𝕜] [Algebra ℚ 𝕜] [AddCommGroup W] [Module 𝕜 W] [VertexSuperAlgebra 𝕜 W] {g : SuperLie I 𝕜}
  {F : GhostFields g W} (M : MatterCurrents F) (hF : F.Positive)

include hF

/-- **The total currents commute with the BRST vector**, if the ghosts satisfy `GhostFields.Positive`. -/
theorem tot_q (a : I) (n : ℕ) : prod (𝕜 := 𝕜) (n : ℤ) (M.tot a) M.q = 0 := by
  refine F.detect hF (d := 0) ?_ fun e k => ?_
  · rw [F.num_prod, M.num_tot, M.num_q, map_zero, LinearMap.zero_apply, zero_add]; simp
  · have h0 := M.b_tot e a 0
    rw [Nat.cast_zero, ite_eq_left rfl] at h0
    rw [comm_one (F.b_par e) (M.tot_par a) (fun j hj => by rw [M.b_tot, ite_eq_right (by omega)]), M.b_q, h0,
      prod_sum_left]
    simp only [map_smul, LinearMap.smul_apply, ← Nat.cast_add, M.b_q]
    by_cases hk : k = 0
    · by_cases hn : n = 0
      · -- the two terms cancel, because the bracket is skew-symmetric
        subst hk hn
        rw [ite_eq_left rfl, map_smul, Nat.cast_zero, M.tot_tot_zero]
        simp only [add_zero, ite_true, Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib, ← add_smul]
        refine Finset.sum_eq_zero fun l _ => ?_
        have h := g.f_mul_congr (a := a) (b := e) (c := l)
          (x := Parity.koszulSign 𝕜 (g.ghostPar e) (g.par a) * g.s e - g.ε e a * g.s l) (y := 0) (fun h => by
            unfold SuperLie.ghostPar SuperLie.s SuperLie.ε; rw [h]; cases g.par a <;> cases g.par e <;> simp)
        rw [g.skew e a l, show Parity.koszulSign 𝕜 (g.par e) (g.par a) = g.ε e a from rfl,
          show Parity.koszulSign 𝕜 (g.ghostPar e) (g.par a) * (g.s e * g.f a e l) + -(g.ε e a * g.f a e l) * g.s l = 0
            by linear_combination h, zero_smul]
      · subst hk
        rw [ite_eq_left rfl, map_smul, M.tot_tot_pos a e n (by omega), smul_zero, smul_zero, zero_add]
        exact Finset.sum_eq_zero fun l _ => by rw [ite_eq_right (by omega), smul_zero]
    · rw [ite_eq_right hk, map_zero, smul_zero, zero_add]
      exact Finset.sum_eq_zero fun l _ => by rw [ite_eq_right (by omega), smul_zero]

/-- The BRST operator annihilates the total currents. -/
private theorem Q_tot (a : I) : M.Q (M.tot a) = 0 := by
  have h := super_prod_nonneg_symm (M.tot_par a) M.q_par (M.tot_q hF a) 0
  rwa [Nat.cast_zero] at h

/-- The zero mode of `J^tot_a` commutes with `Q` up to the sign `(-1)^{|a|}`, if `GhostFields.Positive` holds. -/
theorem tot_Q (a : I) (x : W) : prod (𝕜 := 𝕜) 0 (M.tot a) (M.Q x) =
    Parity.koszulSign 𝕜 (g.par a) Parity.odd • M.Q (prod (𝕜 := 𝕜) 0 (M.tot a) x) :=
  super_modes_comm (M.tot_par a) M.q_par (M.tot_q hF a) 0 0 x

/-- The BRST vector is closed, if the ghosts satisfy `GhostFields.Positive`. -/
theorem Q_q : M.Q M.q = 0 := by
  refine F.detect hF (d := 1) ?_ fun e k => ?_
  · rw [M.num_Q, M.num_q, ← two_smul 𝕜]; simp
  · rw [M.cartan, M.b_q, M.tot_q hF, smul_zero, add_zero]
    split
    · rw [map_smul, M.Q_tot hF, smul_zero, smul_zero, neg_zero]
    · rw [map_zero, smul_zero, neg_zero]

/-- **The BRST operator is nilpotent**, that is `Q² = 0`, over a field, if the ghosts satisfy `GhostFields.Positive`. -/
theorem Q_sq (x : W) : M.Q (M.Q x) = 0 := by
  have h := prod_zero_deriv (𝕜 := 𝕜) x 0 M.q_par M.q_par
  rw [show prod (𝕜 := 𝕜) 0 M.q M.q = 0 from M.Q_q hF, map_zero, LinearMap.zero_apply, zero_add,
    Parity.koszulSign_odd_odd, neg_smul, one_smul, eq_neg_iff_add_eq_zero, ← two_smul 𝕜] at h
  have h' := congrArg (fun y => ratHalf 𝕜 • y) h
  simpa only [Q, smul_smul, mul_comm (ratHalf 𝕜), two_mul_ratHalf, one_smul, smul_zero] using h'

end Field

end MatterCurrents

end VertexAlgebraTools
