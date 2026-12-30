module

public import RectangularW.Linear
public import VertexAlgebraTools.OperatorProducts.Commutants
public import VertexAlgebraTools.Constructions.GeneratedSubalgebras

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The algebra at `ε₁ = 0` in free fermions and symplectic bosons

Let `ψ^a_j`, `χ_{b,j}` be free fields, where `a, b ∈ I` are matrix indices and `j` numbers finitely many copies. In
some of the copies the fields are fermions with `ψ^a_j(z) χ_{b,j}(w) ~ δ_{ab}/(z - w)`, in the others they are
symplectic bosons with `ψ^a_j(z) χ_{b,j}(w) ~ -δ_{ab}/(z - w)`. The operator products of fields of different copies are
regular. Let `ε₃`, `c` be elements of a commutative `ℚ`-algebra such that `ε₃c` is the number of the copies of fermions
minus the number of the copies of symplectic bosons. Then the vectors

`uₛ^{ab} = ε₃ˢ ∑ⱼ ψ^a_j ∂ˢχ_{b,j}`, `s = 0, 1, 2, …`,

have the operator products of the generators of `W_{1+∞}` with matrix coefficients at `ε₁ = 0`. So they are the images
of the generators under a homomorphism from `MatW1Inf I R 0 ε₃ c` to the even part of the algebra of the free fields.
The matrices have at least two rows.

* `pairField`: the vectors `∑ⱼ ψ^a_j ∂ˢχ_{b,j}` for free pairs in an arbitrary vertex superalgebra. `evenField` are the
  same vectors as elements of the even part.
* `evenField_hasLinearProducts`, `evenField_matrixOPE`: the operator products of the vectors `uₛ^{ab}`.
* `freeFieldHom`, `freeFieldHom_gen`: the homomorphism.
* `fermionHom`: the case of `N` copies of free fermions, for `ε₃c = N`.
* `symplecticBosonHom`: the case of `N` copies of symplectic bosons, for `ε₃c = -N`.

This realization is in Gaiotto, Rapčák and Zhou, arXiv:2309.16929, §4.9, Theorem 8, for the coefficients on the other
side of the derivatives, and in Costello, arXiv:1610.04144, §15. Linear algebras with matrices and their realizations in
free fields go back to I. Bakas and E. Kiritsis, Mod. Phys. Lett. A 5 (1990) 2039, for the weights from two on, and to
S. Odake and T. Sano, Phys. Lett. B 258 (1991) 369, with the currents. For matrices of size one see also Frenkel, Kac,
Radul and Wang, arXiv:hep-th/9405121.

*Proof.* By `HasLinearProducts.smul` it is enough to consider `ε₃ = 1`. By `HasLinearProducts.of_zero_modes` one has to
compute only the products of the currents `J^{ab} = ∑ⱼ ψ^a_j χ_{b,j}` with the vectors `∑ⱼ ψ^c_j ∂ʳχ_{d,j}`, and the
operators `V^{ab}₍₀₎` with `V^{ab} = ∑ⱼ ψ^a_j ∂χ_{b,j}` on these vectors. The modes act on the free fields by

`J^{ab}₍ₙ₎ψ^c_j = δ_{n,0} δ_{bc} ψ^a_j`, `J^{ab}₍ₙ₎χ_{d,j} = -δ_{n,0} δ_{ad} χ_{b,j}`,
`V^{ab}₍₀₎ψ^c_j = -δ_{bc} ∂ψ^a_j`, `V^{ab}₍₀₎χ_{d,j} = -δ_{ad} ∂χ_{b,j}`.

The commutator formula gives their action on `∑ⱼ ψ^c_j ∂ʳχ_{d,j}`. The multiples of the vacuum come from the
contractions of `ψ^a_j` with `∂ʳχ_{a,j}`, summed over the copies.
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra LinearOPE

variable {R W : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup W] [Module R W] [VertexSuperAlgebra R W]

/-! ### Products with derivatives -/

section Derivatives

/-- Iterated derivatives commute with scalars. -/
private theorem iterate_T_smul (r : ℕ) (t : R) (x : W) :
    (T (𝕜 := R))^[r] (t • x) = t • (T (𝕜 := R))^[r] x := by
  rw [← pow_apply_eq_iterate, map_smul, pow_apply_eq_iterate]

/-- Let `x₍₀₎y = t z`, and let `x₍ₙ₎y = 0` for `n ≥ 1`. Then `x₍ₙ₎∂ˢy = t [s]ₙ ∂ˢ⁻ⁿz`. -/
private theorem prod_iter_T {x y z : W} {t : R}
    (h : ∀ n : ℕ, prod (𝕜 := R) (n : ℤ) x y = if n = 0 then t • z else 0) (s n : ℕ) :
    prod (𝕜 := R) (n : ℤ) x ((T (𝕜 := R))^[s] y) = (t * s.descFactorial n) • (T (𝕜 := R))^[s - n] z := by
  induction s generalizing n with
  | zero => rw [Function.iterate_zero, id_eq, h]; rcases n with _ | n <;> simp
  | succ s ih =>
    have h1 := T_prod (𝕜 := R) (n : ℤ) x ((T (𝕜 := R))^[s] y)
    rw [prod_T_left, Int.cast_natCast, ih, map_smul] at h1
    have h2 : (n : R) • prod (𝕜 := R) ((n : ℤ) - 1) x ((T (𝕜 := R))^[s] y) =
        (t * (n * s.descFactorial (n - 1))) • (T (𝕜 := R))^[s + 1 - n] z := by
      rcases n with _ | n
      · simp
      · rw [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by push_cast; ring, ih, Nat.add_sub_cancel, Nat.add_sub_add_right]
        module
    have h3 : (t * s.descFactorial n) • T (𝕜 := R) ((T (𝕜 := R))^[s - n] z) =
        (t * s.descFactorial n) • (T (𝕜 := R))^[s + 1 - n] z := by
      rcases le_or_gt n s with hn | hn
      · rw [Nat.succ_sub hn, Function.iterate_succ_apply']
      · rw [Nat.descFactorial_of_lt hn, Nat.cast_zero, mul_zero, zero_smul, zero_smul]
    rw [Function.iterate_succ_apply', cast_succ_descFactorial]
    linear_combination (norm := module) h2 + h3 - h1

end Derivatives

/-! ### The bilinears -/

section Pairs

variable {I J : Type*}

variable (R) in
/-- The vector `∑ⱼ ψ^a_j ∂ˢχ_{b,j}` for a family `φ`, where `ψ^a_j = φ (inr (a, j))` and `χ_{b,j} = φ (inl (b, j))`.
Below `φ` has the operator products `pairOPE` of free pairs, and `q j` is the parity of the fields of the copy `j`. -/
def pairField [Fintype J] (φ : (I × J) ⊕ (I × J) → W) (s : ℕ) (a b : I) : W :=
  ∑ j, prod (𝕜 := R) (-1) (φ (.inr (a, j))) ((T (𝕜 := R))^[s] (φ (.inl (b, j))))

variable [DecidableEq I] [DecidableEq J] {q : J → Parity} {φ : (I × J) ⊕ (I × J) → W}
  (h : HasOPE (pairOPE R fun x : I × J => q x.2) φ)

include h

/-- The derivatives of `χ_{b,j}` have the parity of `χ_{b,j}`. -/
private theorem iter_T_homog (s : ℕ) (b : I) (j : J) :
    proj (𝕜 := R) (q j) ((T (𝕜 := R))^[s] (φ (.inl (b, j)))) = (T (𝕜 := R))^[s] (φ (.inl (b, j))) := by
  induction s with
  | zero => exact h.homog (.inl (b, j))
  | succ s ih => rw [Function.iterate_succ_apply', proj_T, ih]

/-- The products of `ψ^a_j` with the derivatives of `χ_{d,j}`. -/
private theorem contract (a d : I) (j : J) (r n : ℕ) :
    prod (𝕜 := R) (n : ℤ) (φ (.inr (a, j))) ((T (𝕜 := R))^[r] (φ (.inl (d, j)))) =
      if n = r then (-(dl R a d * r.factorial) * sgn R (q j)) • vac (𝕜 := R) else 0 := by
  rw [prod_iter_T (t := -(dl R a d * sgn R (q j))) (z := vac (𝕜 := R)) fun n => by
    rw [pair_yx h]; by_cases hn : n = 0 <;> by_cases had : a = d <;> simp [hn, had, dl]]
  rcases lt_trichotomy n r with hn | rfl | hn
  · obtain ⟨k, hk⟩ : ∃ k, r - n = k + 1 := ⟨r - n - 1, by omega⟩
    rw [hk, Function.iterate_succ_apply, T_vac, Function.iterate_fixed (map_zero _), smul_zero, ite_eq_right hn.ne]
  · rw [Nat.sub_self, Nat.descFactorial_self, ite_eq_left rfl, Function.iterate_zero, id_eq]
    congr 1
    ring
  · rw [Nat.descFactorial_of_lt hn, Nat.cast_zero, mul_zero, zero_smul, ite_eq_right hn.ne']

variable [Fintype J]

/-- The bilinears are even. -/
theorem pairField_even (s : ℕ) (a b : I) :
    proj (𝕜 := R) Parity.even (pairField R φ s a b) = pairField R φ s a b := by
  rw [pairField, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 := isHomog_prod (𝕜 := R) (-1) (h.homog (.inr (a, j))) (iter_T_homog h s b j)
  rwa [show (pairOPE R fun x : I × J => q x.2).par (.inr (a, j)) + q j = Parity.even from Parity.add_self _] at h1

/-- The products of the current `∑ⱼ ψ^a_j χ_{b,j}` with `ψ^c_i`. -/
private theorem one_inr (a b c : I) (i : J) (n : ℕ) : prod (𝕜 := R) (n : ℤ) (pairField R φ 0 a b) (φ (.inr (c, i))) =
    if n = 0 then dl R c b • φ (.inr (a, i)) else 0 := by
  have h1 : ∀ j, prod (𝕜 := R) (n : ℤ) (prod (𝕜 := R) (-1) (φ (.inr (a, j))) (φ (.inl (b, j)))) (φ (.inr (c, i))) =
      if n = 0 ∧ (b, j) = (c, i) then φ (.inr (a, j)) else 0 := fun j => bilinear_y h ((a, j), (b, j)) (c, i) n
  rw [pairField, map_sum, LinearMap.sum_apply]
  simp only [Function.iterate_zero, id_eq, h1]
  rw [Finset.sum_eq_single i (fun j _ hj => ite_eq_right (by simp [hj])) (fun hi => absurd (Finset.mem_univ i) hi)]
  by_cases hn : n = 0 <;> by_cases hb : b = c <;> simp [hn, hb, dl, eq_comm]

/-- The products of the current `∑ⱼ ψ^a_j χ_{b,j}` with `χ_{d,i}`. -/
private theorem one_inl (a b d : I) (i : J) (n : ℕ) : prod (𝕜 := R) (n : ℤ) (pairField R φ 0 a b) (φ (.inl (d, i))) =
    if n = 0 then -dl R a d • φ (.inl (b, i)) else 0 := by
  have h1 : ∀ j, prod (𝕜 := R) (n : ℤ) (prod (𝕜 := R) (-1) (φ (.inr (a, j))) (φ (.inl (b, j)))) (φ (.inl (d, i))) =
      if n = 0 ∧ (a, j) = (d, i) then -φ (.inl (b, j)) else 0 := fun j => by
    have h2 := bilinear_x h ((a, j), (b, j)) (d, i) n
    rwa [Parity.add_self, Parity.koszulSign_even_left, neg_one_smul] at h2
  rw [pairField, map_sum, LinearMap.sum_apply]
  simp only [Function.iterate_zero, id_eq, h1]
  rw [Finset.sum_eq_single i (fun j _ hj => ite_eq_right (by simp [hj])) (fun hi => absurd (Finset.mem_univ i) hi)]
  by_cases hn : n = 0 <;> by_cases hb : a = d <;> simp [hn, hb, dl]

/-- The products of the currents with the bilinears. -/
private theorem one_prod (a b c d : I) (r n : ℕ) :
    prod (𝕜 := R) (n : ℤ) (pairField R φ 0 a b) (pairField R φ r c d) =
      (if n = 0 then dl R c b • pairField R φ r a d else 0) -
        (dl R a d * r.descFactorial n) • pairField R φ (r - n) c b +
      (dl R a d * dl R c b * if n = r + 1 then r.factorial * -sdim R q else 0) • vac (𝕜 := R) := by
  -- one term of the sum over the copies
  have h1 : ∀ i, prod (𝕜 := R) (n : ℤ) (pairField R φ 0 a b)
      (prod (𝕜 := R) (-1) (φ (.inr (c, i))) ((T (𝕜 := R))^[r] (φ (.inl (d, i))))) =
      (-dl R a d * r.descFactorial n) •
          prod (𝕜 := R) (-1) (φ (.inr (c, i))) ((T (𝕜 := R))^[r - n] (φ (.inl (b, i)))) +
        dl R c b • prod (𝕜 := R) (n - 1) (φ (.inr (a, i))) ((T (𝕜 := R))^[r] (φ (.inl (d, i)))) := fun i => by
    have h2 := borcherds_comm (𝕜 := R) ((T (𝕜 := R))^[r] (φ (.inl (d, i)))) n (-1) (pairField_even h 0 a b)
      (h.homog (.inr (c, i)))
    rw [finiteSum_eq_single 0 fun k hk => by
        rw [one_inr h, ite_eq_right hk, map_zero, LinearMap.zero_apply, smul_zero],
      one_inr h, ite_eq_left rfl, genChoose_zero_right, one_smul, Parity.koszulSign_even_left, one_smul, map_smul,
      LinearMap.smul_apply, Nat.cast_zero, sub_zero, ← sub_eq_add_neg, prod_iter_T (one_inl h a b d i), map_smul,
      sub_eq_iff_eq_add'] at h2
    exact h2
  have h2 : pairField R φ r c d =
    ∑ i, prod (𝕜 := R) (-1) (φ (.inr (c, i))) ((T (𝕜 := R))^[r] (φ (.inl (d, i)))) := rfl
  rw [h2, map_sum, Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum]
  change (-dl R a d * r.descFactorial n) • pairField R φ (r - n) c b + _ = _
  rcases n with _ | n
  · rw [Nat.cast_zero, zero_sub, ite_eq_left rfl, ite_eq_right (by omega)]
    change _ + dl R c b • pairField R φ r a d = _
    module
  · rw [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by push_cast; ring, Finset.sum_congr rfl fun i _ => contract h a d i r n,
      ite_eq_right (Nat.succ_ne_zero n), sdim]
    by_cases hn : n = r
    · simp only [hn, ite_true, ← Finset.sum_smul, ← Finset.mul_sum]
      module
    · simp only [hn, ite_false, Finset.sum_const_zero, Nat.add_right_cancel_iff]
      module

/-- The operator `V^{ab}₍₀₎`, `V^{ab} = ∑ⱼ ψ^a_j ∂χ_{b,j}`, on `ψ^c_i`. -/
private theorem two_inr (a b c : I) (i : J) : prod (𝕜 := R) 0 (pairField R φ 1 a b) (φ (.inr (c, i))) =
    -dl R c b • T (𝕜 := R) (φ (.inr (a, i))) := by
  have h1 : ∀ (j : J) (k : ℕ), prod (𝕜 := R) (0 + (k : ℤ)) (T (𝕜 := R) (φ (.inl (b, j)))) (φ (.inr (c, i))) =
      (if k = 1 ∧ j = i then -dl R c b else 0) • vac (𝕜 := R) := fun j k => by
    rw [zero_add, prod_T_left]
    rcases k with _ | k
    · simp
    · rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by push_cast; ring, pair_xy h, dl_comm]
      by_cases hk : k = 0 <;> by_cases hb : b = c <;> simp [hk, hb, dl]
  have h2 : ∀ j, prod (𝕜 := R) 0 (prod (𝕜 := R) (-1) (φ (.inr (a, j))) (T (𝕜 := R) (φ (.inl (b, j)))))
      (φ (.inr (c, i))) = if j = i then -dl R c b • T (𝕜 := R) (φ (.inr (a, i))) else 0 := fun j => by
    rw [borcherds_normal_order (𝕜 := R) _ _ (h.homog (.inr (a, j))) (isHomog_T (h.homog (.inl (b, j)))),
      finiteSum_eq_single 1 fun k hk => by
        rw [h1, ite_eq_right (by tauto), pair_yy h, zero_smul, map_zero, map_zero, smul_zero, add_zero],
      h1, pair_yy h, map_zero, smul_zero, add_zero, map_smul, show (-1 - ((1 : ℕ) : ℤ)) = -2 by norm_num,
      prod_neg_two_vac]
    by_cases hj : j = i <;> simp [hj]
  rw [pairField, map_sum, LinearMap.sum_apply]
  simp only [Function.iterate_one, h2, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The operator `V^{ab}₍₀₎`, `V^{ab} = ∑ⱼ ψ^a_j ∂χ_{b,j}`, on `χ_{d,i}`. -/
private theorem two_inl (a b d : I) (i : J) : prod (𝕜 := R) 0 (pairField R φ 1 a b) (φ (.inl (d, i))) =
    -dl R a d • T (𝕜 := R) (φ (.inl (b, i))) := by
  have h1 : ∀ (j : J) (k : ℕ), prod (𝕜 := R) (0 + (k : ℤ)) (T (𝕜 := R) (φ (.inl (b, j)))) (φ (.inl (d, i))) = 0 :=
    fun j k => by
      rw [zero_add, prod_T_left]
      rcases k with _ | k
      · simp
      · rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by push_cast; ring, pair_xx h, smul_zero]
  have h2 : ∀ j, prod (𝕜 := R) 0 (prod (𝕜 := R) (-1) (φ (.inr (a, j))) (T (𝕜 := R) (φ (.inl (b, j)))))
      (φ (.inl (d, i))) = if j = i then -dl R a d • T (𝕜 := R) (φ (.inl (b, i))) else 0 := fun j => by
    rw [borcherds_normal_order (𝕜 := R) _ _ (h.homog (.inr (a, j))) (isHomog_T (h.homog (.inl (b, j)))),
      finiteSum_eq_single 0 fun k hk => by
        rw [h1, pair_yx h, ite_eq_right (by tauto), map_zero, map_zero, smul_zero, add_zero],
      h1, map_zero, zero_add, pair_yx h]
    by_cases hj : j = i
    · subst hj
      by_cases had : a = d
      · have h3 : Parity.koszulSign R (q j) (q j) * sgn R (q j) = 1 := by rw [← sgn_eq, sgn_mul_self]
        simp [had, smul_smul, pairOPE, h3, prod_vac_neg_one]
      · simp [had, dl_ne]
    · simp [hj]
  rw [pairField, map_sum, LinearMap.sum_apply]
  simp only [Function.iterate_one, h2, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The operators `V^{ab}₍₀₎`, `V^{ab} = ∑ⱼ ψ^a_j ∂χ_{b,j}`, on the bilinears. -/
private theorem two_prod (a b c d : I) (r : ℕ) :
    prod (𝕜 := R) 0 (pairField R φ 1 a b) (pairField R φ r c d) =
      dl R c b • pairField R φ (r + 1) a d - dl R a d • pairField R φ (r + 1) c b -
        dl R c b • T (𝕜 := R) (pairField R φ r a d) := by
  have hT : ∀ v : W, prod (𝕜 := R) 0 (pairField R φ 1 a b) ((T (𝕜 := R))^[r] v) =
      (T (𝕜 := R))^[r] (prod (𝕜 := R) 0 (pairField R φ 1 a b) v) :=
    Function.Semiconj.iterate_right (fun v => by
      rw [T_prod, prod_T_left, Int.cast_zero, neg_zero, zero_smul, zero_add]) r
  -- one term of the sum over the copies
  have h1 : ∀ i, prod (𝕜 := R) 0 (pairField R φ 1 a b)
      (prod (𝕜 := R) (-1) (φ (.inr (c, i))) ((T (𝕜 := R))^[r] (φ (.inl (d, i))))) =
        dl R c b • prod (𝕜 := R) (-1) (φ (.inr (a, i))) ((T (𝕜 := R))^[r + 1] (φ (.inl (d, i)))) -
        dl R a d • prod (𝕜 := R) (-1) (φ (.inr (c, i))) ((T (𝕜 := R))^[r + 1] (φ (.inl (b, i)))) -
        dl R c b • T (𝕜 := R) (prod (𝕜 := R) (-1) (φ (.inr (a, i))) ((T (𝕜 := R))^[r] (φ (.inl (d, i))))) :=
    fun i => by
      rw [prod_zero_deriv (𝕜 := R) _ _ (pairField_even h 1 a b) (h.homog (.inr (c, i))), hT, two_inr h, two_inl h,
        T_prod, ← Function.iterate_succ_apply' (T (𝕜 := R)), Parity.koszulSign_even_left, iterate_T_smul,
        ← Function.iterate_succ_apply (T (𝕜 := R)), map_smul, map_smul, LinearMap.smul_apply]
      module
  have h2 : pairField R φ r c d =
    ∑ i, prod (𝕜 := R) (-1) (φ (.inr (c, i))) ((T (𝕜 := R))^[r] (φ (.inl (d, i)))) := rfl
  rw [h2, map_sum, Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.smul_sum, ← Finset.smul_sum, ← Finset.smul_sum, ← map_sum]
  rfl

/-- The bilinears `∑ⱼ ψ^a_j ∂ˢχ_{b,j}` as elements of the even part. -/
def evenField (s : ℕ) (a b : I) : (evenPart R W).carrier :=
  ⟨pairField R φ s a b, mem_evenPart.mpr (proj_eq_zero_of_homog (q := .even) (by decide) (pairField_even h s a b))⟩

variable [Nontrivial I]

/-- The products of the bilinears for `ε₃ = 1`. -/
private theorem evenField_hasLinearProducts_one : HasLinearProducts 1 (-sdim R q) (evenField h) := by
  refine .of_zero_modes (.one _) (fun r n a b c d => Subtype.ext ?_) fun a b _ r c d => Subtype.ext ?_
  · refine (one_prod h a b c d r n).trans ?_
    rw [linearProd_zero_left]
    rcases n with _ | n <;> simp only [one_pow, one_mul] <;> rfl
  · refine (two_prod h a b c d r).trans ?_
    rw [one_mul]
    rfl

variable {ε₃ c : R} (hc : ε₃ * c = (oddCount q : R) - evenCount q)

include hc in
/-- **The operator products of the bilinears.** Let `ε₃c` be the number of the copies of fermions minus the number of
the copies of symplectic bosons. The products of the vectors `ε₃ˢ ∑ⱼ ψ^a_j ∂ˢχ_{b,j}` are given by the formula
`linearProd` for `ε₁ = 0`. -/
theorem evenField_hasLinearProducts : HasLinearProducts ε₃ c fun s a b => ε₃ ^ s • evenField h s a b := by
  have h1 := evenField_hasLinearProducts_one h
  rw [sdim_eq, neg_sub, ← hc] at h1
  simpa only [mul_one] using h1.smul

include hc in
/-- The vectors `ε₃ˢ ∑ⱼ ψ^a_j ∂ˢχ_{b,j}` have the operator products `MatrixOPE 0 ε₃ c`. -/
theorem evenField_matrixOPE : MatrixOPE 0 ε₃ c fun s a b => ε₃ ^ s • evenField h s a b :=
  (evenField_hasLinearProducts h hc).matrixOPE

variable [Fintype I]

/-- **The realization in free fields.** Let `ψ^a_j`, `χ_{b,j}` be free pairs in a vertex superalgebra `W`, and let `ε₃c`
be the number of the copies of fermions minus the number of the copies of symplectic bosons. This is the homomorphism
from the algebra at `ε₁ = 0` to the even part of `W` that maps the generators `uₛ^{ab}` to `ε₃ˢ ∑ⱼ ψ^a_j ∂ˢχ_{b,j}`. -/
def freeFieldHom : VertexAlgHom R (MatW1Inf I R 0 ε₃ c) (evenPart R W).carrier :=
  (MatW1Inf.eval_isVertexHom_of_linear (evenField_hasLinearProducts h hc)).toHom

/-- The images of the generators are the vectors `ε₃ˢ ∑ⱼ ψ^a_j ∂ˢχ_{b,j}`. -/
theorem freeFieldHom_gen (s : ℕ) (a b : I) :
    (freeFieldHom h hc (MatW1Inf.gen 0 ε₃ c s a b)).1 = ε₃ ^ s • pairField R φ s a b :=
  congrArg Subtype.val (MatW1Inf.eval_gen (fun s a b => ε₃ ^ s • evenField h s a b) s a b)

end Pairs

/-! ### Free fermions, and symplectic bosons -/

section Examples

variable {I : Type*} [DecidableEq I] [Fintype I] [Nontrivial I] {ε₃ c : R} (N : ℕ)

omit [Algebra ℚ R] in
private theorem charge_odd (hc : ε₃ * c = N) :
    ε₃ * c = (oddCount (fun _ : Fin N => Parity.odd) : R) - evenCount fun _ : Fin N => Parity.odd := by
  rw [count_odd.1, count_odd.2, Fintype.card_fin, Nat.cast_zero, sub_zero, hc]

omit [Algebra ℚ R] in
private theorem charge_even (hc : ε₃ * c = -N) :
    ε₃ * c = (oddCount (fun _ : Fin N => Parity.even) : R) - evenCount fun _ : Fin N => Parity.even := by
  rw [count_even.1, count_even.2, Fintype.card_fin, Nat.cast_zero, zero_sub, hc]

/-- **The realization in free fermions**: the homomorphism from the algebra at `ε₁ = 0` and `ε₃c = N` to the even part
of the algebra of the free fermions `ψ^a_j(z) χ_{b,i}(w) ~ δ_{ab} δ_{ij}/(z - w)`, `1 ≤ i, j ≤ N`. -/
def fermionHom (hc : ε₃ * c = N) : VertexAlgHom R (MatW1Inf I R 0 ε₃ c)
    (evenPart R (FreePairs R fun _ : I × Fin N => Parity.odd)).carrier :=
  freeFieldHom (q := fun _ => Parity.odd) (gen_hasOPE _) (by exact charge_odd N hc)

/-- The images of the generators are the vectors `ε₃ˢ ∑ⱼ ψ^a_j ∂ˢχ_{b,j}`. -/
theorem fermionHom_gen (hc : ε₃ * c = N) (s : ℕ) (a b : I) : (fermionHom N hc (MatW1Inf.gen 0 ε₃ c s a b)).1 =
    ε₃ ^ s • pairField R (Voa.gen (pairOPE R fun _ : I × Fin N => Parity.odd)) s a b :=
  freeFieldHom_gen _ (charge_odd N hc) s a b

/-- **The realization in symplectic bosons**: the homomorphism from the algebra at `ε₁ = 0` and `ε₃c = -N` to the even
part of the algebra of the symplectic bosons `ψ^a_j(z) χ_{b,i}(w) ~ -δ_{ab} δ_{ij}/(z - w)`, `1 ≤ i, j ≤ N`. -/
def symplecticBosonHom (hc : ε₃ * c = -N) : VertexAlgHom R (MatW1Inf I R 0 ε₃ c)
    (evenPart R (FreePairs R fun _ : I × Fin N => Parity.even)).carrier :=
  freeFieldHom (q := fun _ => Parity.even) (gen_hasOPE _) (by exact charge_even N hc)

/-- The images of the generators are the vectors `ε₃ˢ ∑ⱼ ψ^a_j ∂ˢχ_{b,j}`. -/
theorem symplecticBosonHom_gen (hc : ε₃ * c = -N) (s : ℕ) (a b : I) :
    (symplecticBosonHom N hc (MatW1Inf.gen 0 ε₃ c s a b)).1 =
      ε₃ ^ s • pairField R (Voa.gen (pairOPE R fun _ : I × Fin N => Parity.even)) s a b :=
  freeFieldHom_gen _ (charge_even N hc) s a b

end Examples

end RectangularW
