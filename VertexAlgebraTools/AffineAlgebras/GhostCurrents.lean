module

public import VertexAlgebraTools.AffineAlgebras.Ghosts

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Currents in the ghosts

Let `b_i`, `c^i` be the ghosts for a superspace with the homogeneous basis `e_i`. A matrix `R` of the parity `r`, which
acts by `R e_i = ∑_j R_i^j e_j`, defines the current

    J_R = (-1)^r ∑ R_i^j b_j₍₋₁₎c^i        (`GhostFields.matrixCurrent`).

* `matrixCurrent_par`, `num_matrixCurrent`: `J_R` has the parity `r` and the ghost number zero.
* `matrixCurrent_b`, `matrixCurrent_c`: under `J_R` the ghosts `b` transform like the basis vectors `e_i`, and the
  ghosts `c` like the dual basis. `b_matrixCurrent` and `c_matrixCurrent` are the products in the other order.
* `matrixCurrent_zero`: `J_R₍₀₎J_S = J_{[R,S]}` with the supercommutator `[R,S] = RS - (-1)^{rs} SR`.
* `matrixCurrent_pos`: `J_R₍₁₎J_S = str(RS)|0⟩`, and the products `J_R₍ₙ₎J_S` for `n ≥ 2` vanish.

So a module of a Lie superalgebra defines currents of this algebra, and their form is the supertrace form of the
module. The *ghost currents* `J_a = (-1)^{|a|} ∑ f_ai^j b_j₍₋₁₎c^i` of a Lie superalgebra `𝔤` with the structure
constants `f_ai^j` are the case of the adjoint representation (`GhostFields.J`). They are currents of `𝔤` with the
Killing form (`J_J_zero`, `J_J_pos`). The ghosts `b` transform in the adjoint and the ghosts `c` in the coadjoint
representation (`J_b`, `J_c`).

*Source.* See Lemma 2.1 and Theorem 2.4 of Kac, Roan and Wakimoto, arXiv:math-ph/0302015.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra LinearOPE

variable {I 𝕜 W : Type*} [Fintype I]

/-! ### Homogeneous matrices -/

namespace SuperLie

variable [CommRing 𝕜] (g : SuperLie I 𝕜)

/-- The matrix `R` has the parity `r`: it maps the basis vector `e_i` to a combination of vectors `e_j` of the parity
`r + |i|`. -/
def IsHomogMatrix (r : Parity) (R : I → I → 𝕜) : Prop := ∀ i j, R i j ≠ 0 → g.par j = r + g.par i

variable {g} {r s : Parity} {R S : I → I → 𝕜}

/-- An equation `x = y` that holds under the condition `|j| = r + |i|` may be multiplied with `R_i^j`. -/
private theorem IsHomogMatrix.mul_congr (hR : g.IsHomogMatrix r R) {i j : I} {x y : 𝕜}
    (h : g.par j = r + g.par i → x = y) : R i j * x = R i j * y := by
  by_cases h0 : R i j = 0
  · rw [h0, zero_mul, zero_mul]
  · rw [h (hR i j h0)]

end SuperLie

namespace GhostFields

variable [DecidableEq I] [CommRing 𝕜] [Algebra ℚ 𝕜] [AddCommGroup W] [Module 𝕜 W] [VertexSuperAlgebra 𝕜 W]
  {g : SuperLie I 𝕜} (F : GhostFields g W) {r s : Parity} {R S : I → I → 𝕜}

/-- **The ghost current of a matrix** `R` of the parity `r`: `J_R = (-1)^r ∑ R_i^j b_j₍₋₁₎c^i`. -/
def matrixCurrent (r : Parity) (R : I → I → 𝕜) : W := Parity.koszulSign 𝕜 r r • ∑ i, ∑ j, R i j • F.E j i

/-- The current of a combination of matrices. -/
theorem matrixCurrent_sum {ι : Type*} (s : Finset ι) (a : ι → 𝕜) (R : ι → I → I → 𝕜) :
    F.matrixCurrent r (fun i j => ∑ l ∈ s, a l * R l i j) = ∑ l ∈ s, a l • F.matrixCurrent r (R l) := by
  simp only [matrixCurrent, Finset.sum_smul, mul_smul]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [← Finset.smul_sum]
  rw [smul_comm]

/-- The current of a difference of matrices. -/
theorem matrixCurrent_sub : F.matrixCurrent r (fun i j => R i j - S i j) =
    F.matrixCurrent r R - F.matrixCurrent r S := by
  simp only [matrixCurrent, sub_smul, Finset.sum_sub_distrib, smul_sub]

/-- The current of a matrix of the parity `r` has the parity `r`. -/
theorem matrixCurrent_par (hR : g.IsHomogMatrix r R) :
    proj (𝕜 := 𝕜) r (F.matrixCurrent r R) = F.matrixCurrent r R := by
  simp only [matrixCurrent, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h0 : R i j = 0
  · rw [h0, zero_smul, zero_smul]
  · have e : g.par j + g.par i = r := by rw [hR i j h0]; cases r <;> cases g.par i <;> rfl
    have h := F.E_par j i
    rw [e] at h
    rw [h]

/-- The current of a matrix has the ghost number zero. -/
theorem num_matrixCurrent (r : Parity) (R : I → I → 𝕜) : F.num (F.matrixCurrent r R) = 0 := by
  simp only [matrixCurrent, map_smul, map_sum]
  refine (congrArg _ (Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_)).trans (smul_zero _)
  rw [E, num_prod, num_b, num_c, map_neg, LinearMap.neg_apply, neg_add_cancel, smul_zero]

/-- The modes `J_R₍ₙ₎`, `n ≥ 0`, annihilate every vector that is annihilated by the modes `b_a₍ₙ₎`, `c^a₍ₙ₎`,
`n ≥ 0`. -/
theorem matrixCurrent_eq_zero (r : Parity) (R : I → I → 𝕜) {x : W}
    (hb : ∀ (a : I) (n : ℕ), prod (𝕜 := 𝕜) (n : ℤ) (F.b a) x = 0)
    (hc : ∀ (a : I) (n : ℕ), prod (𝕜 := 𝕜) (n : ℤ) (F.c a) x = 0) (n : ℕ) :
    prod (𝕜 := 𝕜) (n : ℤ) (F.matrixCurrent r R) x = 0 := by
  simp only [matrixCurrent, map_smul, LinearMap.smul_apply, prod_sum_left]
  refine (congrArg _ (Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_)).trans (smul_zero _)
  rw [E, normal_of_killed (F.b_par j) (F.c_par i) (hb j) (hc i), smul_zero]

/-! ### Products with the ghosts -/

/-- The ghosts `b` transform like the basis vectors: `J_R₍₀₎b_e = (-1)^r ∑ R_e^m b_m`. -/
theorem matrixCurrent_b (r : Parity) (R : I → I → 𝕜) (e : I) (n : ℕ) :
    prod (𝕜 := 𝕜) (n : ℤ) (F.matrixCurrent r R) (F.b e) =
      if n = 0 then Parity.koszulSign 𝕜 r r • ∑ m, R e m • F.b m else 0 := by
  simp only [matrixCurrent, map_smul, LinearMap.smul_apply, prod_sum_left, F.E_b]
  by_cases hn : n = 0
  · simp only [hn, and_true, ite_true, smul_ite, smul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq', Finset.mem_univ]
  · simp [hn]

/-- The ghosts `c` transform like the dual basis: `J_R₍₀₎c^d = -(-1)^{r|d|} ∑ R_i^d c^i`. -/
theorem matrixCurrent_c (hR : g.IsHomogMatrix r R) (d : I) (n : ℕ) :
    prod (𝕜 := 𝕜) (n : ℤ) (F.matrixCurrent r R) (F.c d) =
      if n = 0 then -Parity.koszulSign 𝕜 r (g.par d) • ∑ i, R i d • F.c i else 0 := by
  simp only [matrixCurrent, map_smul, LinearMap.smul_apply, prod_sum_left, F.E_c]
  by_cases hn : n = 0
  · simp only [hn, and_true, ite_true, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, Finset.smul_sum,
      smul_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    have h := hR.mul_congr (i := i) (j := d) (x := Parity.koszulSign 𝕜 r r * (g.ε d i * g.s i))
      (y := Parity.koszulSign 𝕜 r (g.par d)) (fun h => by
        unfold SuperLie.s SuperLie.ε; rw [h]
        cases r <;> cases g.par i <;> simp)
    linear_combination -h
  · simp [hn]

/-- The products of the ghosts `b` with the current of a matrix: `b_d₍₀₎J_R = -(-1)^{r|d|} ∑ R_d^l b_l`. -/
theorem b_matrixCurrent (hR : g.IsHomogMatrix r R) (d : I) (n : ℕ) :
    prod (𝕜 := 𝕜) (n : ℤ) (F.b d) (F.matrixCurrent r R) =
      if n = 0 then -Parity.koszulSign 𝕜 r (g.par d) • ∑ l, R d l • F.b l else 0 := by
  rw [simple_symm (F.matrixCurrent_par hR) (F.b_par d) (fun j hj => by
    rw [F.matrixCurrent_b, ite_eq_right (by omega)])]
  split_ifs
  · have h := F.matrixCurrent_b r R d 0
    rw [Nat.cast_zero, ite_eq_left rfl] at h
    have h2 : Parity.koszulSign 𝕜 r (g.ghostPar d) * Parity.koszulSign 𝕜 r r = Parity.koszulSign 𝕜 r (g.par d) := by
      unfold SuperLie.ghostPar; cases r <;> cases g.par d <;> simp
    rw [h, smul_smul, h2, neg_smul]
  · rfl

/-- The products of the ghosts `c` with the current of a matrix: `c^d₍₀₎J_R = (-1)^r ∑ R_i^d c^i`. -/
theorem c_matrixCurrent (hR : g.IsHomogMatrix r R) (d : I) (n : ℕ) :
    prod (𝕜 := 𝕜) (n : ℤ) (F.c d) (F.matrixCurrent r R) =
      if n = 0 then Parity.koszulSign 𝕜 r r • ∑ i, R i d • F.c i else 0 := by
  rw [simple_symm (F.matrixCurrent_par hR) (F.c_par d) (fun j hj => by
    rw [F.matrixCurrent_c hR, ite_eq_right (by omega)])]
  split_ifs
  · have h := F.matrixCurrent_c hR d 0
    rw [Nat.cast_zero, ite_eq_left rfl] at h
    have h2 : -(Parity.koszulSign 𝕜 r (g.ghostPar d) * -Parity.koszulSign 𝕜 r (g.par d)) =
        Parity.koszulSign 𝕜 r r := by
      unfold SuperLie.ghostPar; cases r <;> cases g.par d <;> simp
    rw [h, smul_smul, ← neg_smul, h2]
  · rfl

/-! ### Products of two currents -/

/-- The simple pole of the product of a current with a bilinear in the ghosts. -/
private theorem matrixCurrent_E_zero (hR : g.IsHomogMatrix r R) (l k : I) :
    prod (𝕜 := 𝕜) 0 (F.matrixCurrent r R) (F.E l k) = ∑ m, (Parity.koszulSign 𝕜 r r * R l m) • F.E m k -
      ∑ i, (Parity.koszulSign 𝕜 r (g.ghostPar l) * Parity.koszulSign 𝕜 r (g.par k) * R i k) • F.E l i := by
  have hb := F.matrixCurrent_b r R l 0
  have hc := F.matrixCurrent_c hR k 0
  simp only [Nat.cast_zero, ite_true] at hb hc
  rw [E, prod_zero_deriv (𝕜 := 𝕜) _ _ (F.matrixCurrent_par hR) (F.b_par l), hb, hc]
  simp only [map_smul, LinearMap.smul_apply, LinearMap.sum_apply, map_sum, E, neg_smul, map_neg, smul_neg, mul_smul,
    sub_eq_add_neg, Finset.smul_sum, Finset.sum_neg_distrib]

omit [DecidableEq I] [Algebra ℚ 𝕜] in
private theorem sum_perm {M : Type*} [AddCommGroup M] [Module 𝕜 M] (B : I → I → I → 𝕜) (x : I → I → M) :
    ∑ k, ∑ l, ∑ i, B k l i • x l i = ∑ i, ∑ l, (∑ k, B k l i) • x l i := by
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun l _ => Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => (Finset.sum_smul ..).symm

/-- **The simple pole of the product of two currents** is the current of the supercommutator:
`J_R₍₀₎J_S = J_{[R,S]}` with `[R,S] = RS - (-1)^{rs} SR`. -/
theorem matrixCurrent_zero (hR : g.IsHomogMatrix r R) (hS : g.IsHomogMatrix s S) :
    prod (𝕜 := 𝕜) 0 (F.matrixCurrent r R) (F.matrixCurrent s S) = F.matrixCurrent (r + s) fun k m =>
      ∑ l, S k l * R l m - Parity.koszulSign 𝕜 r s * ∑ l, R k l * S l m := by
  rw [show F.matrixCurrent s S = Parity.koszulSign 𝕜 s s • ∑ i, ∑ j, S i j • F.E j i from rfl]
  simp only [map_smul, map_sum, F.matrixCurrent_E_zero hR, Finset.smul_sum, smul_sub, smul_smul,
    Finset.sum_sub_distrib]
  rw [sum_perm (fun k l i => Parity.koszulSign 𝕜 s s * S k l *
    (Parity.koszulSign 𝕜 r (g.ghostPar l) * Parity.koszulSign 𝕜 r (g.par k) * R i k)) F.E, ← Finset.sum_sub_distrib,
    matrixCurrent, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.sum_smul, ← sub_smul, smul_smul]
  congr 1
  rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  have h2 : Parity.koszulSign 𝕜 (r + s) (r + s) = Parity.koszulSign 𝕜 r r * Parity.koszulSign 𝕜 s s := by
    cases r <;> cases s <;> simp
  refine congrArg₂ _ (Finset.sum_congr rfl fun l _ => by rw [h2]; ring) (Finset.sum_congr rfl fun l _ => ?_)
  have h := hS.mul_congr (i := l) (j := m)
    (x := Parity.koszulSign 𝕜 r (g.ghostPar m) * Parity.koszulSign 𝕜 r (g.par l))
    (y := Parity.koszulSign 𝕜 r s * Parity.koszulSign 𝕜 r r) (fun h => by
      unfold SuperLie.ghostPar; rw [h]
      cases r <;> cases s <;> cases g.par l <;> simp)
  rw [h2]
  linear_combination Parity.koszulSign 𝕜 s s * R k l * h

/-- **The form of the currents is the supertrace form**: `J_R₍₁₎J_S = str(RS)|0⟩`, and there are no poles of the order
three or more. -/
theorem matrixCurrent_pos (hR : g.IsHomogMatrix r R) (hS : g.IsHomogMatrix s S) (n : ℕ) (hn : 1 ≤ n) :
    prod (𝕜 := 𝕜) (n : ℤ) (F.matrixCurrent r R) (F.matrixCurrent s S) =
      if n = 1 then (∑ i, ∑ j, g.s j * (S j i * R i j)) • vac (𝕜 := 𝕜) else 0 := by
  have hE : ∀ l k : I, prod (𝕜 := 𝕜) (n : ℤ) (F.matrixCurrent r R) (F.E l k) =
      if n = 1 then (Parity.koszulSign 𝕜 r r * (R l k * g.s k)) • vac (𝕜 := 𝕜) else 0 := by
    intro l k
    have hb := F.matrixCurrent_b r R l 0
    simp only [Nat.cast_zero, ite_true] at hb
    rw [E, comm_one (F.matrixCurrent_par hR) (F.b_par l) (fun j hj => by
      rw [F.matrixCurrent_b, ite_eq_right (by omega)]), F.matrixCurrent_c hR, ite_eq_right (by omega), map_zero,
      smul_zero, zero_add, hb, show (n : ℤ) + -1 = ((n - 1 : ℕ) : ℤ) by omega]
    simp only [map_smul, LinearMap.smul_apply, prod_sum_left, F.bc]
    by_cases h : n = 1
    · subst h; simp [smul_smul]
    · simp [h, show n - 1 ≠ 0 by omega]
  rw [show F.matrixCurrent s S = Parity.koszulSign 𝕜 s s • ∑ i, ∑ j, S i j • F.E j i from rfl]
  simp only [map_smul, map_sum, hE]
  by_cases h : n = 1
  · simp only [h, ite_true, smul_smul, ← Finset.sum_smul]
    congr 1
    rw [Finset.sum_comm (f := fun i j => g.s j * (S j i * R i j)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases h1 : S k l = 0
    · rw [h1]; ring
    · have h := hR.mul_congr (i := l) (j := k) (x := Parity.koszulSign 𝕜 s s * Parity.koszulSign 𝕜 r r) (y := 1)
        (fun h => by
          have h2 := hS k l h1
          rw [h] at h2
          revert h2; cases r <;> cases s <;> cases g.par l <;> simp)
      linear_combination S k l * g.s k * h
  · simp [h]

/-! ### The ghost currents -/

/-- The ghost current `J_a = (-1)^{|a|} ∑ f_ai^j b_j₍₋₁₎c^i`: the current of the matrix of `ad x_a`. -/
def J (a : I) : W := F.matrixCurrent (g.par a) (g.f a)

omit [DecidableEq I] [Algebra ℚ 𝕜] in
/-- The matrix of `ad x_a` has the parity `|a|`. -/
private theorem isHomogMatrix_ad (a : I) : g.IsHomogMatrix (g.par a) (g.f a) := fun i j => g.hom a i j

/-- The ghost current `J_a` has the parity `|a|`. -/
theorem J_par (a : I) : proj (𝕜 := 𝕜) (g.par a) (F.J a) = F.J a := F.matrixCurrent_par (isHomogMatrix_ad a)

/-- The ghost currents have the ghost number zero. -/
theorem num_J (a : I) : F.num (F.J a) = 0 := F.num_matrixCurrent _ _

/-- The modes `J_a₍ₙ₎`, `n ≥ 0`, of the ghost currents annihilate every vector that is annihilated by the modes
`b_a₍ₙ₎`, `c^a₍ₙ₎`, `n ≥ 0`. -/
theorem J_eq_zero {x : W} (hb : ∀ (a : I) (n : ℕ), prod (𝕜 := 𝕜) (n : ℤ) (F.b a) x = 0)
    (hc : ∀ (a : I) (n : ℕ), prod (𝕜 := 𝕜) (n : ℤ) (F.c a) x = 0) (a : I) (n : ℕ) :
    prod (𝕜 := 𝕜) (n : ℤ) (F.J a) x = 0 := F.matrixCurrent_eq_zero _ _ hb hc n

/-- **The ghosts `b` transform in the adjoint representation**: `J_a₍₀₎b_e = (-1)^{|a|} ∑ f_ae^m b_m`. -/
theorem J_b (a e : I) (n : ℕ) : prod (𝕜 := 𝕜) (n : ℤ) (F.J a) (F.b e) =
    if n = 0 then g.s a • ∑ m, g.f a e m • F.b m else 0 := F.matrixCurrent_b _ _ e n

/-- **The ghosts `c` transform in the coadjoint representation**: `J_a₍₀₎c^d = -(-1)^{|a||d|} ∑ f_ai^d c^i`. -/
theorem J_c (a d : I) (n : ℕ) : prod (𝕜 := 𝕜) (n : ℤ) (F.J a) (F.c d) =
    if n = 0 then -g.ε a d • ∑ i, g.f a i d • F.c i else 0 := F.matrixCurrent_c (isHomogMatrix_ad a) d n

/-- The products of the ghosts `b` with the ghost currents: `b_d₍₀₎J_a = ∑ f_da^l b_l`. -/
theorem b_J (d a : I) (n : ℕ) : prod (𝕜 := 𝕜) (n : ℤ) (F.b d) (F.J a) =
    if n = 0 then ∑ l, g.f d a l • F.b l else 0 := by
  rw [J, F.b_matrixCurrent (isHomogMatrix_ad a), Finset.smul_sum]
  simp only [smul_smul, g.skew d a, Parity.koszulSign_comm 𝕜 (g.par d), neg_mul]

/-- **The ghost currents satisfy the relations of `𝔤`**: `J_a₍₀₎J_e = ∑ f_ae^l J_l`. This is the Jacobi identity. -/
theorem J_J_zero (a e : I) : prod (𝕜 := 𝕜) 0 (F.J a) (F.J e) = ∑ l, g.f a e l • F.J l := by
  rw [J, J, F.matrixCurrent_zero (isHomogMatrix_ad a) (isHomogMatrix_ad e)]
  simp only [g.jacobi, F.matrixCurrent_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases h : g.f a e c = 0
  · rw [h, zero_smul, zero_smul]
  · rw [J, g.hom a e c h]

/-- **The form of the ghost currents is the Killing form.** -/
theorem J_J_pos (a e : I) (n : ℕ) (hn : 1 ≤ n) : prod (𝕜 := 𝕜) (n : ℤ) (F.J a) (F.J e) =
    if n = 1 then g.killing a e • vac (𝕜 := 𝕜) else 0 :=
  F.matrixCurrent_pos (isHomogMatrix_ad a) (isHomogMatrix_ad e) n hn

end GhostFields

end VertexAlgebraTools
